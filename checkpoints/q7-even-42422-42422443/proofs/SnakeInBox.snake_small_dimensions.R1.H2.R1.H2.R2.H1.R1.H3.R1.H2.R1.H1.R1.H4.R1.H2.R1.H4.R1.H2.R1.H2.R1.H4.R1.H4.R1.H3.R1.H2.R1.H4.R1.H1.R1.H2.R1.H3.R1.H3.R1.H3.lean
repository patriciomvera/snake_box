import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s30992 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408175) (lf 8560027915313891016712) (lf 155653)) (node (lf 221199) (lf 927843788759089210) (lf 221199) (lf 221199)) (node (lf 516151) (lf 1080962874132037672) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 1099000913752653832) (lf 1990851) (lf 1990851))) (node (node (lf 684626317392527492) (lf 3440993) (lf 8560027917512914272268) (lf 684626317392527492)) (node (lf 88859811084653856798556166) (lf 79169132494864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634058123378647646346) (lf 963870381587218476) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131957100675276) (lf 860278799299035172) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 10035389081661512728584) (lf 89620398538776) (lf 8117315080136474017828) (lf 10035389081661512728584)) (node (lf 92487031301390908245950482) (lf 981868287690637336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512453668770955282) (lf 9150666023434607001652) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147479) (lf 1004406082942500914) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 119859854393384) (lf 9002956961756329164850) (lf 1253401)) (node (lf 3691323417) (lf 1008892084880769052) (lf 3691323417) (lf 3691323417)) (node (lf 9224371956933029609626) (lf 8265123242996786741326) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 1004423676739420234) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597579) (lf 3440961) (lf 8117333079141820743688) (lf 1597579)) (node (lf 1826967) (lf 136350381572160) (lf 1826967) (lf 1826967)) (node (lf 6778626117) (lf 117653516058664) (lf 6778626117) (lf 6778626117)) (node (lf 16443547845) (lf 891817738975625228) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3539313) (lf 7453367388276404027404) (lf 13624270987)) (node (lf 2751766537) (lf 819734301314039824) (lf 2751766537) (lf 2751766537)) (node (lf 121509793849541) (lf 1008918473160097836) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 122606553006116) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 1008895936929988632) (lf 9002857874867945439268) (lf 10134659219)) (node (lf 29140480991253) (lf 8264961083723387158552) (lf 29140480991253) (lf 29140480991253)) (node (lf 2007261) (lf 8855446061760190873654) (lf 2007261) (lf 2007261)) (node (lf 8121131113) (lf 103360469008444) (lf 8121131113) (lf 8121131113))) (node (node (lf 6107389979) (lf 13086752812) (lf 8560280145480326545468) (lf 6107389979)) (node (lf 1531963) (lf 8264979100320919928860) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 8855446081551400173658) (lf 15101305051) (lf 15101305051)) (node (lf 3162371) (lf 134155384815696) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3293515) (lf 7748515291257270468616) (lf 11074084997)) (node (lf 15100813469) (lf 981902379597906006) (lf 15100813469) (lf 15100813469)) (node (lf 963883583311200390) (lf 1008923970718318632) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266164902) (lf 1098983321835044876) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112709673787531) (lf 3506557) (lf 8560027921910960783380) (lf 112709673787531)) (node (lf 1053944578863022218) (lf 8043744265628499492880) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998051014) (lf 810743594733699118) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17248952553) (lf 891817740720455718) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182836931263069331460) (lf 107212853215260) (lf 846767994779959334) (lf 10182836931263069331460)) (node (lf 99517816152213) (lf 9150503878454858579992) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650887) (lf 1080976068271767616) (lf 16577650887) (lf 16577650887)) (node (lf 16846119099) (lf 107764957970500) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569877) (lf 981880387217866798) (lf 9003056050843736145988) (lf 51131384569877)) (node (lf 9224227824150620029082) (lf 8855364982673246896156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 630578720997998600) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 1099005867393450088) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3342675) (lf 1098953083654373384) (lf 10134560903)) (node (lf 88255274414894044227608610) (lf 5756068777307456864272) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663051) (lf 95661806960684) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 1004411578487455764) (lf 7449960523) (lf 7449960523))) (node (node (lf 3154239495) (lf 878297594512916496) (lf 9002893894868871446548) (lf 3154239495)) (node (lf 16040452263) (lf 83567179005976) (lf 16040452263) (lf 16040452263)) (node (lf 7583965261) (lf 98964368523316) (lf 7583965261) (lf 7583965261)) (node (lf 2007157) (lf 882810541734133802) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 95668450738216) (lf 882798990822244394) (lf 1237015)) (node (lf 65424633258023) (lf 85764860084252) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 9150512914241415659596) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 108858027147334) (lf 974959) (lf 974959))) (node (node (lf 121506840682637) (lf 1116999922052169780) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221912093) (lf 119852807585832) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 1004411577682149384) (lf 876647) (lf 876647)) (node (lf 3490079) (lf 7305577260705321746440) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 7231871349203642138632) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 102265521143866) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 100059853537320) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 860277698176778252) (lf 7047258181) (lf 7047258181))) (node (node (lf 83572548509830) (lf 3539297) (lf 6936741460621285212172) (lf 83572548509830)) (node (lf 127005875298439) (lf 1080943082922639376) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132727140427) (lf 100063880069164) (lf 51132727140427) (lf 51132727140427)) (node (lf 15705342156) (lf 1004400584444756004) (lf 15705342156) (lf 15705342156))) (node (node (lf 9731956873) (lf 783715955561054232) (lf 7305676355290286866468) (lf 9731956873)) (node (lf 133603213631667) (lf 83571205570584) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 918834384642506806) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 1004413779524010034) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 131954482479144) (lf 882808886426894396) (lf 84122774184073)) (node (lf 4362510361) (lf 6715398554930970476572) (lf 4362510361) (lf 4362510361)) (node (lf 68725987057755) (lf 8855446074954330406990) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067553) (lf 1098989367538212938) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 872488965) (lf 3547567) (lf 801715505831755784) (lf 872488965)) (node (lf 2214830105) (lf 927853686511222860) (lf 2214830105) (lf 2214830105)) (node (lf 13758931077) (lf 136347495432232) (lf 13758931077) (lf 13758931077)) (node (lf 7047274567) (lf 1004413776973873164) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 891789697402585100) (lf 7453250302387237781643)) (node (lf 1400875) (lf 963849490866372624) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 1080977167783411756) (lf 13758980237) (lf 13758980237)) (node (lf 16040714415) (lf 1004423674189283364) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 107212585271320) (lf 8560172045895129923620) (lf 12013723795)) (node (lf 4094074901) (lf 918817891968090136) (lf 4094074901) (lf 4094074901)) (node (lf 2007189) (lf 1080966172667019322) (lf 2007189) (lf 2007189)) (node (lf 17249018101) (lf 990895278490615868) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698127515) (lf 119859854393388) (lf 8560181070686570725444) (lf 14698127515)) (node (lf 103916399648939) (lf 918820090991345692) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853149) (lf 9150666047623862812768) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 1044950569250971730) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 7453376393276635529224) (lf 13221601413)) (node (lf 1008894837687255184) (lf 117660831416406) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5436399685) (lf 1080983764853276712) (lf 5436399685) (lf 5436399685)) (node (lf 7584161833) (lf 1004392886789505044) (lf 7584161833) (lf 7584161833))) (node (node (lf 112710479126669) (lf 3408255) (lf 801722102901522452) (lf 112710479126669)) (node (lf 33538124898317) (lf 8855446040869469945872) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 8264961095818015064110) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 91265841102886) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339626131) (lf 963877533110681628) (lf 8117450189224807006246) (lf 99516339626131)) (node (lf 134702859460773) (lf 8855364980474223640600) (lf 134702859460773) (lf 134702859460773)) (node (lf 1843415) (lf 1008919572671742016) (lf 1843415) (lf 1843415)) (node (lf 14020102025499227619420) (lf 945863680263340100) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85837127663780156267462668) (lf 1116999921649516590) (lf 990900775847329862) (lf 85837127663780156267462668)) (node (lf 35738222026805) (lf 963856090486456348) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 860277697908342792) (lf 1843297) (lf 1843297)) (node (lf 3195157) (lf 6272523563778688778248) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 8560280116893024223240) (lf 13355835527)) (node (lf 125906229436549) (lf 684626312492679184) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855918146) (lf 837768490630152236) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7181262891) (lf 105013293219860) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745239183) (lf 89619861864464) (lf 9002902902068126203924) (lf 11745239183)) (node (lf 1425552) (lf 1008889885857480728) (lf 1425552) (lf 1425552)) (node (lf 62127843418129) (lf 8265060178308352278580) (lf 62127843418129) (lf 62127843418129)) (node (lf 13724936103172250681396) (lf 1004411579963850794) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5838659591) (lf 98960543219752) (lf 990885382684540970) (lf 5838659591)) (node (lf 855784546461073558) (lf 918820090991149084) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510733439179) (lf 963882478765523020) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 1004423676470984774) (lf 2105591) (lf 2105591))) (node (node (lf 121508719730829) (lf 107214598045750) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570810925) (lf 8321859624) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892581) (lf 122604673957896) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 8117233999950018412552) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 8560036922513145774088) (lf 1335429)) (node (lf 1564833) (lf 113262784528448) (lf 1564833) (lf 1564833)) (node (lf 581699) (lf 1080963973643681832) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 860280996711710732) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033271307) (lf 3342691) (lf 8560054939110678544396) (lf 5033271307)) (node (lf 1035927981061849222) (lf 79169132527632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458688525) (lf 1116994970222805036) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211047) (lf 882795693293994020) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715081) (lf 878301993096364056) (lf 7305712384087305895972) (lf 10805715081)) (node (lf 8929061900174174208146) (lf 8043591147639215128600) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728661) (lf 1116992771199598646) (lf 1728661) (lf 1728661)) (node (lf 16577880247) (lf 1004423675128807474) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805780629) (lf 13087244328) (lf 891816085681651772) (lf 10805780629)) (node (lf 8120606745) (lf 7527082315773431414812) (lf 8120606745) (lf 8120606745)) (node (lf 68725718605853) (lf 1080977168588996686) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 122609640030288) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3260741) (lf 7231970428395444469768) (lf 1409392645)) (node (lf 2214797329) (lf 112163273277516) (lf 2214797329) (lf 2214797329)) (node (lf 5839118407) (lf 981896874993221672) (lf 5839118407) (lf 5839118407)) (node (lf 16577798375) (lf 945860934504169484) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 3473785) (lf 945832893065330700) (lf 24740957921293)) (node (lf 90067113590792198824411146) (lf 8265060158517142978576) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990904631520952460) (lf 1008926169741606956) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657395039200723024) (lf 1098968476817285156) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 14161436819) (lf 107212853051420) (lf 9002902910864219226148) (lf 14161436819)) (node (lf 7852171285) (lf 1080947480969347096) (lf 7852171285) (lf 7852171285)) (node (lf 1098999269451923604) (lf 918836586887086138) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2056315) (lf 1099000917242314812) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 878300895061114926) (lf 945863679390908484) (lf 14698111115)) (node (lf 138001394393259) (lf 1116978477548437532) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709890863261) (lf 105013293342740) (lf 123709890863261) (lf 123709890863261)) (node (lf 3178761) (lf 1099000918718709842) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7231862348606289805445) (lf 3457359) (lf 8560181037701221892104) (lf 7231862348606289805445)) (node (lf 417827) (lf 119859854671962) (lf 417827) (lf 417827)) (node (lf 5436399625) (lf 1117015860944044072) (lf 5436399625) (lf 5436399625)) (node (lf 136905372803301) (lf 1004396185324437524) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918813498284261508) (lf 3539327) (lf 7305757411287486660628) (lf 918813498284261508)) (node (lf 1433647) (lf 7526974227183351070744) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 6863008549512073887796) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846332147) (lf 990896932522786854) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537345173) (lf 1008895937198424092) (lf 1044926379995037734) (lf 10537345173)) (node (lf 1098981675319574692) (lf 8265123213309972791320) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101255833) (lf 119855089664064) (lf 15101255833) (lf 15101255833)) (node (lf 14020088513050675216444) (lf 1004423676336767044) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 121506572230805) (lf 107214463828020) (lf 9003056051943247773766) (lf 121506572230805)) (node (lf 33539064504365) (lf 1080949680798302236) (lf 33539064504365) (lf 33539064504365)) (node (lf 106390194929471084095471648) (lf 1004396184519131144) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3424537) (lf 7748263089678137262088) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 7231790286609372577804) (lf 7305658333200028598407)) (node (lf 1026919682161262724) (lf 9150269686876188377104) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291233317385788735498) (lf 963869282075574316) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925291) (lf 1004418175557320724) (lf 1925291) (lf 1925291))) (node (node (lf 11745222791) (lf 927848735286345744) (lf 8560280123490093989908) (lf 11745222791)) (node (lf 16107552912) (lf 783709901133545496) (lf 16107552912) (lf 16107552912)) (node (lf 62128917192721) (lf 9150512901047276126260) (lf 62128917192721) (lf 62128917192721)) (node (lf 16712114419) (lf 945860936517435434) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282175639) (lf 102265520603176) (lf 9002857882564526833714) (lf 12282175639)) (node (lf 9076653868811560468630) (lf 1080949679992406044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139035) (lf 8855446073854818779212) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056439) (lf 1098987168514957382) (lf 2056439) (lf 2056439))) (node (node (lf 8117414157133615939724) (lf 1008906383028650038) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916332548252) (lf 819754091852234792) (lf 103916332548252) (lf 103916332548252)) (node (lf 1876131) (lf 990866690986729480) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 6272631650169745866760) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 7305676339897124077576) (lf 1335431)) (node (lf 1564827) (lf 123156241842240) (lf 1564827) (lf 1564827)) (node (lf 1630403) (lf 1080966172666970152) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 860290892316508172) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403029131) (lf 3441009) (lf 846753701128798220) (lf 10403029131)) (node (lf 57727112241189) (lf 7600869285471334072336) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458639373) (lf 131948912050220) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194347) (lf 909832139095752740) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 927848735823216664) (lf 7231970443788607258660) (lf 3422724115)) (node (lf 3557187621) (lf 819738699360550936) (lf 3557187621) (lf 3557187621)) (node (lf 16443400389) (lf 8265069186607118663734) (lf 16443400389) (lf 16443400389)) (node (lf 9150697582724241866934) (lf 882810542942093372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 107214463729708) (lf 945859281344397372) (lf 1269787)) (node (lf 8120508441) (lf 810733703155580956) (lf 8120508441) (lf 8120508441)) (node (lf 68725718491165) (lf 981902374833176662) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249018097) (lf 127550328922192) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630683653) (lf 3424585) (lf 8560136001704948105224) (lf 4630683653)) (node (lf 6509830161) (lf 1008919579315667022) (lf 6509830161) (lf 6509830161)) (node (lf 56630687883271) (lf 112158508154920) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911015) (lf 1004423672578670604) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 6567779561946705330196) (lf 81000833945388945089052676)) (node (lf 129205167055019) (lf 8043708236831480463376) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929432590) (lf 123153624596524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974511) (lf 1004400584578973734) (lf 1974511) (lf 1974511))) (node (node (lf 10182728842672787832836) (lf 819744752848519196) (lf 8560280132286187012132) (lf 10182728842672787832836)) (node (lf 64324987297813) (lf 7896125281440327368728) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672278) (lf 927853678659469376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315739) (lf 909834889686761540) (lf 16846315739) (lf 16846315739))) (node (node (lf 15944730714125) (lf 107214061174830) (lf 8117513256112264724548) (lf 15944730714125)) (node (lf 138001260109979) (lf 9150503880653881835548) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 115461539487826) (lf 794719) (lf 794719)) (node (lf 3260685) (lf 1098999263142862940) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764852231) (lf 3195219) (lf 9002920909869565952008) (lf 4764852231)) (node (lf 1466531) (lf 123158389555296) (lf 1466531) (lf 1466531)) (node (lf 7046995977) (lf 136347764326440) (lf 7046995977) (lf 7046995977)) (node (lf 136355080093924) (lf 1004406080929234964) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1171471) (lf 878287698908119056) (lf 7305793440084505690132) (lf 1171471)) (node (lf 11745452199) (lf 702645113075236888) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192783) (lf 837768491032854580) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880243) (lf 1098983323579875366) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626117) (lf 89620667662364) (lf 846770193803214890) (lf 99516339626117)) (node (lf 1098981675319459988) (lf 9150593950447406153752) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2039961) (lf 1117024657037197376) (lf 2039961) (lf 2039961)) (node (lf 1056863) (lf 1098986074036666436) (lf 1056863) (lf 1056863))) (node (node (lf 88521223348365) (lf 1080971125033140276) (lf 1044950569250865232) (lf 88521223348365)) (node (lf 68723570860061) (lf 102258474057768) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564941984) (lf 882780300131205128) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490077) (lf 6051198663690790535176) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2751668233) (lf 3293533) (lf 6936714439023520940044) (lf 2751668233)) (node (lf 30239724199943) (lf 702640715028725776) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314800843) (lf 98964368425004) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 1044957719029415956) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187857) (lf 1008913528579162128) (lf 6936723459416915230756) (lf 1187857)) (node (lf 32439284424723) (lf 83567179038744) (lf 32439284424723) (lf 32439284424723)) (node (lf 50033618214931) (lf 9150566944242804670516) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641205941) (lf 1044957720505810986) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12282159239) (lf 113260637044776) (lf 9002902918560800620594) (lf 12282159239)) (node (lf 8120623157) (lf 819740897712635932) (lf 8120623157) (lf 8120623157)) (node (lf 138003407790235) (lf 8043744299713359953998) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023663) (lf 122609103142986) (lf 2023663) (lf 2023663))) (node (node (lf 270359) (lf 100066497888310) (lf 270359) (lf 270359)) (node (lf 103916332548252) (lf 927840484519739432) (lf 103916332548252) (lf 103916332548252)) (node (lf 1892515) (lf 1044957718224109576) (lf 1892515) (lf 1892515)) (node (lf 3391789) (lf 7453223270889304653832) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155655) (lf 3457327) (lf 9002749773083725561864) (lf 155655)) (node (lf 778267) (lf 981886984287633466) (lf 778267) (lf 778267)) (node (lf 516143) (lf 1116991671687872552) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 860268902083624972) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 684626317392527492) (lf 3473761) (lf 6272640659568023879692) (lf 684626317392527492)) (node (lf 88859811120682653817520134) (lf 918813493921382416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 981884780365135916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16108044516) (lf 1004393987374891044) (lf 16108044516) (lf 16108044516))) (node (node (lf 10035389081661512712200) (lf 107212584583192) (lf 8560036937906308562980) (lf 10035389081661512712200)) (node (lf 92487031319405306755432466) (lf 1008889885857513496) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698602707) (lf 1116991671956865076) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 882810542271004722) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797333) (lf 123156241842216) (lf 9003001997752602951730) (lf 2214797333)) (node (lf 8120623145) (lf 1080949679992438812) (lf 8120623145) (lf 8120623145)) (node (lf 9224371956382669815962) (lf 8855419053356566134862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 1044946171204460618) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597587) (lf 3473729) (lf 8560054936911655288840) (lf 1597587)) (node (lf 1564815) (lf 136352529055808) (lf 1564815) (lf 1564815)) (node (lf 5167947781) (lf 119852807749672) (lf 5167947781) (lf 5167947781)) (node (lf 16443547813) (lf 891789698409218060) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3178869) (lf 882782498147827724) (lf 11476885643)) (node (lf 7046766629) (lf 9150404794865009737744) (lf 7046766629) (lf 7046766629)) (node (lf 13758980293) (lf 1117004865827602476) (lf 13758980293) (lf 13758980293)) (node (lf 16040943791) (lf 945860936114782244) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 1008913529116033048) (lf 7305793448880598712356) (lf 10403094675)) (node (lf 64324987412517) (lf 8855256894083166552088) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810581) (lf 9150593966940080570422) (lf 1810581) (lf 1810581)) (node (lf 13872528070710259515496) (lf 945860937725395004) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537361555) (lf 112161125400620) (lf 9003002003250161090620) (lf 10537361555)) (node (lf 33539064487979) (lf 8855274910680699322396) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890977997) (lf 9150593986731289870426) (lf 123709890977997) (lf 123709890977997)) (node (lf 3219847) (lf 990907379560972370) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3342667) (lf 8117450172732132589576) (lf 13221568645)) (node (lf 10805780625) (lf 1008923975214694486) (lf 10805780625) (lf 10805780625)) (node (lf 1035941177349128326) (lf 1117010363385823272) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 1098955282677751820) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093899) (lf 3539325) (lf 9002749779680795328532) (lf 112710479093899)) (node (lf 8633913991695749628042) (lf 8265105194513416765456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999912930287337614) (lf 9150395804158429397038) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 1004411579695415334) (lf 1990771) (lf 1990771))) (node (node (lf 86321931657363) (lf 918841536836894748) (lf 8117414160427787976742) (lf 86321931657363)) (node (lf 134702322573477) (lf 918817895189413912) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430036119) (lf 1117004865827602496) (lf 14430036119) (lf 14430036119)) (node (lf 1130536563082215610) (lf 107758515519556) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 51131384569869) (lf 1008901984982138926) (lf 909835981749305414) (lf 51131384569869)) (node (lf 9224227824150619963546) (lf 927827293467426844) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 1004379691844468744) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 5460866824533992112136) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 8117513223126915891208) (lf 11208302727)) (node (lf 88255274378863047984037892) (lf 684626310882066448) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 50033081294923) (lf 1008901980485435436) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449960491) (lf 909832138022010900) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301985295) (lf 878300893047848976) (lf 891794095449096212) (lf 5301985295)) (node (lf 131403384971431) (lf 918817891967893528) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448785) (lf 7600977391653600460852) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867109) (lf 882798991828877354) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691192343) (lf 107214061027368) (lf 8560172049193664806954) (lf 3691192343)) (node (lf 100617327796375) (lf 810733698323644444) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 8043744298613848326220) (lf 67626072694859) (lf 67626072694859)) (node (lf 909407) (lf 122608834707526) (lf 909407) (lf 909407))) (node (node (lf 103914386137229) (lf 107214464319540) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311917) (lf 123151745122344) (lf 68723839311917) (lf 68723839311917)) (node (lf 942183) (lf 1004413776705437704) (lf 942183) (lf 942183)) (node (lf 3522847) (lf 7453151213295266594824) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3309875) (lf 747672310303211528) (lf 1106053)) (node (lf 1319067) (lf 107214866972730) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601568) (lf 918834384642424872) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047258149) (lf 1004392886252634124) (lf 7047258149) (lf 7047258149))) (node (node (lf 83572548509828) (lf 3162467) (lf 7231889365801174908940) (lf 83572548509828)) (node (lf 819750800901554310) (lf 1116971880478474256) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 102258876825644) (lf 44535388921869) (lf 44535388921869)) (node (lf 16107995340) (lf 860290893927120932) (lf 16107995340) (lf 16107995340))) (node (node (lf 88520417976457) (lf 878297595049787416) (lf 765702101975515172) (lf 88520417976457)) (node (lf 6863008549520194945170) (lf 783709902341521432) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810643) (lf 927841584031465526) (lf 1810643) (lf 1810643)) (node (lf 16712130775) (lf 945860937054306354) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893333) (lf 136350381572136) (lf 8117450201319434911804) (lf 10268893333)) (node (lf 8120705077) (lf 6715425576528734748700) (lf 8120705077) (lf 8120705077)) (node (lf 53332555816989) (lf 9150593980134220103758) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067521) (lf 1099000918181838922) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 7748434226463977652232) (lf 1409359877)) (node (lf 2214830097) (lf 963882483530252364) (lf 2214830097) (lf 2214830097)) (node (lf 15369543813) (lf 8322023464) (lf 15369543813) (lf 15369543813)) (node (lf 7047274535) (lf 105012756348940) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3252619) (lf 8560181039900245147660) (lf 1155085)) (node (lf 32438747504683) (lf 1116971880478670864) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832738501) (lf 113258019799084) (lf 14832738501) (lf 14832738501)) (node (lf 1974385) (lf 1044940127917113380) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 89620666974236) (lf 891802891542118436) (lf 14161207443)) (node (lf 7852236853) (lf 927825091357048856) (lf 7852236853) (lf 7852236853)) (node (lf 16443482309) (lf 1116994970222854202) (lf 16443482309) (lf 16443482309)) (node (lf 16712114409) (lf 1004423675799896124) (lf 16712114409) (lf 16712114409))) (node (node (lf 12550627475) (lf 123156241842220) (lf 9002902928456405270596) (lf 12550627475)) (node (lf 103916399648923) (lf 981870486714056732) (lf 103916399648923) (lf 103916399648923)) (node (lf 121510733389981) (lf 1080987064193646688) (lf 121510733389981) (lf 121510733389981)) (node (lf 3318163) (lf 1044957723190165586) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3359055) (lf 891787498379329544) (lf 11074183301)) (node (lf 303139) (lf 1008926174237950042) (lf 303139) (lf 303139)) (node (lf 7047012421) (lf 1117012562409111592) (lf 7047012421) (lf 7047012421)) (node (lf 8121032745) (lf 860278798225293332) (lf 8121032745) (lf 8121032745))) (node (node (lf 112710479093893) (lf 3441023) (lf 8560090972305744085012) (lf 112710479093893)) (node (lf 33538124849165) (lf 702645107438092312) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465229) (lf 1116988373153087534) (lf 5436465229) (lf 5436465229)) (node (lf 8255332435) (lf 122606687223846) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537312403) (lf 981870486713819164) (lf 8560172046994641551398) (lf 10537312403)) (node (lf 134702859460757) (lf 8043744270026546003992) (lf 134702859460757) (lf 134702859460757)) (node (lf 2040023) (lf 1080977167783411776) (lf 2040023) (lf 2040023)) (node (lf 14020102025499227619388) (lf 1004418178778546244) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 85837127663781805736230924) (lf 95668451377198) (lf 1044943972181082182) (lf 85837127663781805736230924)) (node (lf 35738222026797) (lf 8855419025868775440412) (lf 35738222026797) (lf 35738222026797)) (node (lf 12987084341976450695248) (lf 1004392885984198664) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3277077) (lf 6936606350433440595976) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 9003001974662858768392) (lf 11208417415)) (node (lf 98967120789636) (lf 7526956208386795044880) (lf 98967120789636) (lf 98967120789636)) (node (lf 99739700883462732043010058) (lf 98960341893164) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958123) (lf 81370236452884) (lf 1958123) (lf 1958123))) (node (node (lf 13892722831) (lf 107212047908880) (lf 990873288056635412) (lf 13892722831)) (node (lf 1966254) (lf 1080947480969150488) (lf 1966254) (lf 1966254)) (node (lf 7584096337) (lf 9150503893848021368884) (lf 7584096337) (lf 7584096337)) (node (lf 13724918087124272316468) (lf 105014769614890) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5838921751) (lf 107214463729704) (lf 1044928579018293290) (lf 5838921751)) (node (lf 1107989974220161190) (lf 963856087935942684) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 121510733439131) (lf 8265123241897275113548) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105583) (lf 1044943978019749958) (lf 2105583) (lf 2105583))) (node (node (lf 6936696433977169445004) (lf 927841589735833654) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723570810909) (lf 819750793317302312) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 945860934235734024) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 8559955857719852957704) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 9002758780282980319240) (lf 1597573)) (node (lf 1826977) (lf 117660831105088) (lf 1826977) (lf 1826977)) (node (lf 614467) (lf 1116992771199516712) (lf 614467) (lf 614467)) (node (lf 1908965) (lf 765688908842614796) (lf 1908965) (lf 1908965))) (node (node (lf 5033287691) (lf 3211625) (lf 801717704855011340) (lf 5033287691)) (node (lf 8486322024707295297670) (lf 1008885487811002384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140421) (lf 102262903357484) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584211023) (lf 1004410480049553444) (lf 7584211023) (lf 7584211023))) (node (node (lf 720655664502898824) (lf 107212584779800) (lf 801730898994544676) (lf 720655664502898824)) (node (lf 8929061901273685835922) (lf 8264952076524132401176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832787653) (lf 100063880151094) (lf 14832787653) (lf 14832787653)) (node (lf 16577781975) (lf 1044957721042681906) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268876937) (lf 95668450738220) (lf 8560181066288524214332) (lf 10268876937)) (node (lf 4362412057) (lf 8043591149838238384156) (lf 4362412057) (lf 4362412057)) (node (lf 68725987057741) (lf 8265123247394833252438) (lf 68725987057741) (lf 68725987057741)) (node (lf 8657969249) (lf 120952655151184) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 7305757404690416893960) (lf 2483134469)) (node (lf 4362346521) (lf 963883583041880142) (lf 4362346521) (lf 4362346521)) (node (lf 6912925767) (lf 1008918473160097832) (lf 6912925767) (lf 6912925767)) (node (lf 15638257863) (lf 945832893937762316) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143965709) (lf 3506553) (lf 990868890010124300) (lf 42333143965709)) (node (lf 90068884478223274941366282) (lf 8855355968876922372112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 119855089664044) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209296) (lf 1099000915631702052) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1220629) (lf 783715955829489692) (lf 990882084149657636) (lf 1220629)) (node (lf 33538661720085) (lf 1116976278525181976) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 8265069188806141919290) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 891820491177246788) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 878301994572759086) (lf 990899676335702084) (lf 14698373275)) (node (lf 138001394393243) (lf 85770228989980) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832738461) (lf 122606552866852) (lf 14832738461) (lf 14832738461)) (node (lf 3293449) (lf 1044956066809110620) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3490127) (lf 9002902895471056437256) (lf 1105927)) (node (lf 1351843) (lf 1080987068958376032) (lf 1351843) (lf 1351843)) (node (lf 7047012361) (lf 123153624596520) (lf 7047012361) (lf 7047012361)) (node (lf 1117024664621465828) (lf 860285395295158292) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 918820095555379338) (lf 113262784528419) (lf 846758099175309332) (lf 918820095555379338)) (node (lf 61026049810471) (lf 8043483061248158040088) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223439) (lf 819754092523339828) (lf 6510223439) (lf 6510223439)) (node (lf 16443662547) (lf 1004423674323501094) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190661) (lf 1008913529384468508) (lf 8560280133385698639910) (lf 99516071190661)) (node (lf 1098981675319574676) (lf 9150566928849641881624) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711868569) (lf 1080987063388209216) (lf 16711868569) (lf 16711868569)) (node (lf 14020102025498824769596) (lf 1044942878508122180) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 103914386186381) (lf 927848737702264884) (lf 990902974870585418) (lf 103914386186381)) (node (lf 68723570860085) (lf 95660598984744) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450596896) (lf 1004400582565707784) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3375389) (lf 8117197971152999383048) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3178845) (lf 666609716033650700) (lf 1122313)) (node (lf 1026919682161262724) (lf 702640709391581200) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 120410416455883) (lf 1008905279020367916) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 990896931314827284) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892706439) (lf 963877532305375248) (lf 9003001981259928535060) (lf 13892706439)) (node (lf 1966224) (lf 810731499300421656) (lf 1966224) (lf 1966224)) (node (lf 101553901350691461298487312) (lf 8265105214304626065460) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905641320629) (lf 990896932791222314) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429659287) (lf 107214866432040) (lf 882803388868755506) (lf 14429659287)) (node (lf 4362526773) (lf 1116978477548240924) (lf 4362526773) (lf 4362526773)) (node (lf 138003407855819) (lf 9150593979034708475980) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056431) (lf 1099000917913403462) (lf 2056431) (lf 2056431))) (node (node (lf 8117414155484147122316) (lf 1008913531129298998) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685099188) (lf 837768490630152232) (lf 12685099188) (lf 12685099188)) (node (lf 1925351) (lf 1004423672310235144) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 6936714436824497684488) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 7453250292487068925960) (lf 1597575)) (node (lf 1826971) (lf 123158389325888) (lf 1826971) (lf 1826971)) (node (lf 1663171) (lf 1116994970222805032) (lf 1663171) (lf 1663171)) (node (lf 2007269) (lf 882810539720867852) (lf 2007269) (lf 2007269))) (node (node (lf 11476770955) (lf 3457393) (lf 8117414146134136815628) (lf 11476770955)) (node (lf 2751782921) (lf 8264952072126085890064) (lf 2751782921) (lf 2751782921)) (node (lf 12249052440094493458500) (lf 136347495432236) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16175194343) (lf 1004413778584485924) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 963859940656201752) (lf 846766895268331556) (lf 5570207763)) (node (lf 3557187605) (lf 7527091320773662916632) (lf 3557187605) (lf 3557187605)) (node (lf 14161584277) (lf 8855364996966898057270) (lf 14161584277) (lf 14161584277)) (node (lf 2039929) (lf 882808887433527356) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 100066497314860) (lf 990895278289190972) (lf 3959660571)) (node (lf 11511056562061215858712) (lf 819740898383806492) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 12839492374438441861196) (lf 8855446079352376918102) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 17249018081) (lf 127558314950736) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 9002857859474782650376) (lf 4630814725)) (node (lf 6510092321) (lf 1117005970372755534) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768159698950) (lf 1008919572671741992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 1044940126306500620) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 6936714443421567451156) (lf 81000834017446539126980612)) (node (lf 837765199679471754) (lf 8265069165716397735952) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717255) (lf 136347764326444) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952553) (lf 860290894061338662) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182836931263069331474) (lf 837759151358033948) (lf 9003056033251550101540) (lf 10182836931263069331474)) (node (lf 103915996995749) (lf 8043699234030272217112) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104422856248573974) (lf 963882476215304256) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846315707) (lf 909834883244310596) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143888187405) (lf 918829992434565166) (lf 8560235113882099269700) (lf 18143888187405)) (node (lf 138001260044443) (lf 918820094212669468) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 122610311200831) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 1099000919389798492) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3227987) (lf 945830694042075144) (lf 4764917767)) (node (lf 1351717) (lf 1117024662070427760) (lf 1351717) (lf 1351717)) (node (lf 7047094281) (lf 810743593928343596) (lf 7047094281) (lf 7047094281)) (node (lf 136355549880550) (lf 882810540257738772) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1140973579) (lf 89619861667856) (lf 882786896194338836) (lf 1140973579)) (node (lf 11745452175) (lf 83565836828696) (lf 11745452175) (lf 11745452175)) (node (lf 53331750412305) (lf 9150422829054728552500) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315731) (lf 1099000915765919782) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312389) (lf 107212853706780) (lf 8117414162626811232298) (lf 10537312389)) (node (lf 1499191) (lf 1008889887736987672) (lf 1499191) (lf 1499191)) (node (lf 16711950489) (lf 131949717749824) (lf 16711950489) (lf 16711950489)) (node (lf 1007735) (lf 1098986069003329604) (lf 1007735) (lf 1007735))) (node (node (lf 103914654638229) (lf 1116991671687872547) (lf 1044956066809086032) (lf 103914654638229)) (node (lf 35738221977645) (lf 4295327784) (lf 35738221977645) (lf 35738221977645)) (node (lf 843877) (lf 1004410478170505224) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 6272559592575707807752) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 7231862344203410636812) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 79167790317584) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478226456770) (lf 837769590141796396) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15772246187) (lf 1098983322371915796) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361882121) (lf 89619862355984) (lf 7231871364596804927524) (lf 44531361882121)) (node (lf 63225878470707) (lf 918817891967926296) (lf 63225878470707) (lf 63225878470707)) (node (lf 12470512453668972421186) (lf 8855446060660679245876) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712114357) (lf 1098983323848310826) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642887) (lf 113262784528424) (lf 9002920932959310135346) (lf 14429642887)) (node (lf 4362526761) (lf 837755296490553372) (lf 4362526761) (lf 4362526761)) (node (lf 9224371956933029675210) (lf 8265105228598277226574) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 945866978798223434) (lf 2023647) (lf 2023647))) (node (node (lf 270351) (lf 107214598537270) (lf 270351) (lf 270351)) (node (lf 12685050012) (lf 963869282075574312) (lf 12685050012) (lf 12685050012)) (node (lf 1990891) (lf 1098953083654234120) (lf 1990891) (lf 1990891)) (node (lf 3457325) (lf 738665111048454152) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155659) (lf 3506479) (lf 6272640657369000624136) (lf 155659)) (node (lf 188431) (lf 1008908582051905594) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 98964368425000) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 666609717040283660) (lf 1876069) (lf 1876069))) (node (node (lf 79174032212100) (lf 3490145) (lf 6936723446222775697420) (lf 79174032212100)) (node (lf 100617059360903) (lf 927820693310341136) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 1008906378532012076) (lf 1679437) (lf 1679437)) (node (lf 131957100675276) (lf 860280998322323492) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 79724190736521) (lf 89620398571544) (lf 6936741473815424745508) (lf 79724190736521)) (node (lf 102816619602099) (lf 1080947480969183256) (lf 102816619602099) (lf 102816619602099)) (node (lf 16309248211) (lf 837769590544482358) (lf 16309248211) (lf 16309248211)) (node (lf 7986667575) (lf 1004410480989077554) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677893641) (lf 123158389325864) (lf 9003056040948131495986) (lf 1677893641)) (node (lf 8120623129) (lf 1116978477548273692) (lf 8120623129) (lf 8120623129)) (node (lf 1810525) (lf 9150566958536455831630) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 1044957722653294666) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 9002776794681489833992) (lf 7158066364012550996100)) (node (lf 1826959) (lf 10939760704) (lf 1826959) (lf 1826959)) (node (lf 11953940561512599404548) (lf 123151745286184) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369543845) (lf 1004411577950584844) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624369291) (lf 3277173) (lf 8117450174931155845132) (lf 13624369291)) (node (lf 57727112224777) (lf 918813493921579024) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 112158508154924) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 1004418176631062564) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 1080971123154092056) (lf 882795692287361060) (lf 12013707411)) (node (lf 64324987412501) (lf 9150404799263056248856) (lf 64324987412501) (lf 64324987412501)) (node (lf 2007237) (lf 918836583665762362) (lf 2007237) (lf 2007237)) (node (lf 16712130805) (lf 1004418178241675324) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361547) (lf 113260637044780) (lf 9003056046445689634876) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 9150422815860589019164) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 1008926171620704346) (lf 123709890977949) (lf 123709890977949)) (node (lf 3227907) (lf 990907373118521426) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000375941) (lf 3391821) (lf 8560172030501967134728) (lf 10000375941)) (node (lf 15100813465) (lf 1008923977362178134) (lf 15100813465) (lf 15100813465)) (node (lf 1035945575395639430) (lf 117656066375720) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121098345) (lf 1099000914021089292) (lf 8121098345) (lf 8121098345))) (node (node (lf 86321394720901) (lf 3359103) (lf 765693305882492948) (lf 86321394720901)) (node (lf 33538124898341) (lf 9150548910053085855760) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998050958) (lf 819750793988456494) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255348851) (lf 1004413778718703654) (lf 8255348851) (lf 8255348851))) (node (node (lf 99516071190675) (lf 927831143905607708) (lf 8560136018197622521894) (lf 99516071190675)) (node (lf 134702322573461) (lf 7896134288639582126104) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 112158508154944) (lf 135804116066455) (lf 135804116066455)) (node (lf 70926889558109) (lf 122608700489796) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85837127663781805736280084) (lf 1008913530592428078) (lf 8117477228414757322822) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 8043744272225569259548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 860268901815189512) (lf 1827031) (lf 1827031)) (node (lf 3522833) (lf 6051162634893771505672) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 8560235080896750436360) (lf 13355786375)) (node (lf 88255274414891845003001860) (lf 6641512492847125954576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 58829979623499) (lf 95665833492524) (lf 58829979623499) (lf 58829979623499)) (node (lf 8255266891) (lf 909808494965243924) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731956875) (lf 878301992559493136) (lf 8117459186528457113620) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 927825091356852248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 7896125296833490157620) (lf 62128917192781) (lf 62128917192781)) (node (lf 13724936103172250681444) (lf 1004410480452206634) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5838675991) (lf 98959536488483) (lf 891806190077001770) (lf 5838675991)) (node (lf 135801968418983) (lf 819740897712603164) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 8265105227498765598796) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 945864779774967878) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572181645) (lf 837769597188259894) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311901) (lf 131948911886376) (lf 68723839311901) (lf 68723839311901)) (node (lf 942187) (lf 105012487913480) (lf 942187) (lf 942187)) (node (lf 3178789) (lf 666607517010395144) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 7748380183268449107976) (lf 1138821)) (node (lf 1319063) (lf 112163272884288) (lf 1319063) (lf 1319063)) (node (lf 1597507) (lf 927841584031383592) (lf 1597507) (lf 1597507)) (node (lf 7852564549) (lf 860278797688422412) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3260771) (lf 7305676342096147333132) (lf 1138699)) (node (lf 1035927981531652258) (lf 79173159026704) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458688581) (lf 918836583665713196) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 1004406082002976804) (lf 1957999) (lf 1957999))) (node (node (lf 9731940489) (lf 878300893584719896) (lf 8560054952304818077732) (lf 9731940489)) (node (lf 8929061901273753084066) (lf 6715425574329711493144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728709) (lf 1008906378532094006) (lf 1728709) (lf 1728709)) (node (lf 16712130743) (lf 1004418177570586674) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893321) (lf 136352529055784) (lf 8560172059089269456956) (lf 10268893321)) (node (lf 3557105689) (lf 6862999529118679597084) (lf 3557105689) (lf 3557105689)) (node (lf 68725718605901) (lf 1008919574550937678) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034801) (lf 115461539381328) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 8560090965708674318344) (lf 2483101701)) (node (lf 4362346525) (lf 1008918477656555596) (lf 4362346525) (lf 4362346525)) (node (lf 1026932878448541828) (lf 927853678659469352) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 76972189941772) (lf 6912794663) (lf 6912794663))) (node (node (lf 42332338626571) (lf 3424633) (lf 909804095912099852) (lf 42332338626571)) (node (lf 25841543503883) (lf 79173159223312) (lf 25841543503883) (lf 25841543503883)) (node (lf 13758931085) (lf 1008923970718318636) (lf 13758931085) (lf 13758931085)) (node (lf 1657395039200723048) (lf 1044957720103157796) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013756563) (lf 107212853018652) (lf 8117459195324550135844) (lf 12013756563)) (node (lf 3557072917) (lf 981868287690801176) (lf 3557072917) (lf 3557072917)) (node (lf 16443482261) (lf 102262903406650) (lf 16443482261) (lf 16443482261)) (node (lf 17249018089) (lf 1044957721713770556) (lf 17249018089) (lf 17249018089))) (node (node (lf 14698111123) (lf 131952334995500) (lf 909834882237677636) (lf 14698111123)) (node (lf 138001394393267) (lf 1008892084880932892) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101305037) (lf 105012488036360) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 1098993770618060882) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3408207) (lf 7748524298456525225992) (lf 13221666949)) (node (lf 319523) (lf 1008926176385433690) (lf 319523) (lf 319523)) (node (lf 4765294601) (lf 119855089664040) (lf 4765294601) (lf 4765294601)) (node (lf 108807751488355205487820840) (lf 1004393986301149204) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 702640716170477700) (lf 3473791) (lf 9002812830075578630164) (lf 702640716170477700)) (node (lf 1351112876580225036) (lf 702645107706527768) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 53331750412365) (lf 95665833639982) (lf 53331750412365) (lf 53331750412365)) (node (lf 7718199347) (lf 945860936248999974) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321931657349) (lf 981874339434151964) (lf 8560181054193896308774) (lf 86321931657349)) (node (lf 134702322458773) (lf 8265105198911463276568) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761433) (lf 981902372551442496) (lf 1761433) (lf 1761433)) (node (lf 114852675792889672658288700) (lf 990899682979577924) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 86322065875085) (lf 107214061666350) (lf 1098987168514834502) (lf 86322065875085)) (node (lf 35738222026781) (lf 8855446047466539712540) (lf 35738222026781) (lf 35738222026781)) (node (lf 12986944728738600452128) (lf 860278797419986952) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293461) (lf 7231754255613330292744) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 9003056017858387312648) (lf 13355901063)) (node (lf 125356406513826) (lf 7600743184681767469072) (lf 125356406513826) (lf 125356406513826)) (node (lf 99740291179273090748661770) (lf 918833285130780716) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056427) (lf 122605479264276) (lf 2056427) (lf 2056427))) (node (node (lf 11745222795) (lf 918841536031588368) (lf 1044916484390387732) (lf 11745222795)) (node (lf 16107552912) (lf 1116976278524985368) (lf 16107552912) (lf 16107552912)) (node (lf 6510223377) (lf 8265069185507607035956) (lf 6510223377) (lf 6510223377)) (node (lf 13724936101522781798452) (lf 93464864358442) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268893331) (lf 100066497314856) (lf 1098971775352045610) (lf 10268893331)) (node (lf 1107989974220161174) (lf 981870486713860124) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138003542139083) (lf 9150566957436944203852) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105567) (lf 1044943972181205062) (lf 2105567) (lf 2105567))) (node (node (lf 8117288054694580748428) (lf 927848737836482614) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570745373) (lf 918829986595848232) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 945830694914506760) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 9002677715489687502856) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 6936741458422261956616) (lf 1138823)) (node (lf 1269911) (lf 119857706909760) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 100063880069160) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 860285394758287372) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033517067) (lf 3285391) (lf 9002812825677532119052) (lf 5033517067)) (node (lf 2751782949) (lf 1116971880478507024) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 112155286831148) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 891817740586237988) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 918823944382414872) (lf 8560090981101837107236) (lf 1204243)) (node (lf 1482805) (lf 9150395792063801491480) (lf 1482805) (lf 1482805)) (node (lf 16443482323) (lf 8265060179407863906358) (lf 16443482323) (lf 16443482323)) (node (lf 16577781943) (lf 1098983324385181746) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780617) (lf 98966985670700) (lf 909830484191166524) (lf 10805780617)) (node (lf 8120705065) (lf 8264952078723155656732) (lf 8120705065) (lf 8120705065)) (node (lf 53332555702301) (lf 8855419057754612645974) (lf 53332555702301) (lf 53332555702301)) (node (lf 8657969217) (lf 122610311200848) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 846751502105542664) (lf 4630618117)) (node (lf 6509830169) (lf 981897981551394894) (lf 6509830169) (lf 6509830169)) (node (lf 5839052807) (lf 1080976068271767592) (lf 5839052807) (lf 5839052807)) (node (lf 15638257831) (lf 1004418175020449804) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 3187075) (lf 1044912086343876620) (lf 42334217707533)) (node (lf 90068884532266470469812234) (lf 9150503874056812068880) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523139655) (lf 1080987063388209196) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657395039200673872) (lf 860280998456541222) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 29139004497941) (lf 878297595318222876) (lf 1044925280483409956) (lf 29139004497941)) (node (lf 64325524299813) (lf 83571205734424) (lf 64325524299813) (lf 64325524299813)) (node (lf 47834326425623) (lf 8265105217603160948794) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615675) (lf 891820484734795844) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 837765199141748782) (lf 1044942872669454404) (lf 8043618171440365453450)) (node (lf 102816351084699) (lf 8043699236229295472668) (lf 102816351084699) (lf 102816351084699)) (node (lf 1008927827197264028) (lf 105015977697340) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3178765) (lf 1044957723861254236) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 7748542312855034740744) (lf 2617319431)) (node (lf 1368227) (lf 1117015863829921888) (lf 1368227) (lf 1368227)) (node (lf 7047094341) (lf 1117024657037197352) (lf 7047094341) (lf 7047094341)) (node (lf 1117024664621465828) (lf 1004400583371014164) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 918820095354028164) (lf 878285499884830736) (lf 8560136008302017871892) (lf 918820095354028164)) (node (lf 11142328850567594852366) (lf 8264843990133075312664) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583965263) (lf 9150404814656219037748) (lf 7583965263) (lf 7583965263)) (node (lf 16443662515) (lf 1044940128051331110) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876933) (lf 1080953531236483100) (lf 801734197529428010) (lf 10268876933)) (node (lf 1098977826827436180) (lf 981868289972715544) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2040033) (lf 1117015860944044096) (lf 2040033) (lf 2040033)) (node (lf 1056891) (lf 1044942872669577284) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230797) (lf 1008913530995081268) (lf 1044946171204337738) (lf 121506572230797)) (node (lf 33539064438813) (lf 98959536521256) (lf 33539064438813) (lf 33539064438813)) (node (lf 17248821469) (lf 1004406080123928584) (lf 17248821469) (lf 17248821469)) (node (lf 3391773) (lf 8559919828922833928200) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1677860873) (lf 3244381) (lf 8559955859918876213260) (lf 1677860873)) (node (lf 1368103) (lf 702640711002193936) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 1080962874132037676) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943787) (lf 1004423673115541524) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892968591) (lf 981891930814890000) (lf 9003056024455457079316) (lf 13892968591)) (node (lf 1466419) (lf 819738698689380376) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9150548929844295155764) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 1004423674591936554) (lf 16443662517) (lf 16443662517))) (node (node (lf 12282159251) (lf 10939269160) (lf 8560172053591711318066) (lf 12282159251)) (node (lf 3691421737) (lf 85770228793372) (lf 3691421737) (lf 3691421737)) (node (lf 120410684874907) (lf 1008918475039309900) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056415) (lf 111063492853834) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615890572) (lf 1116992774085738550) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 103916332548252) (lf 98960341893160) (lf 103916332548252) (lf 103916332548252)) (node (lf 1990887) (lf 1044940126038065160) (lf 1990887) (lf 1990887)) (node (lf 3162411) (lf 7231862342004387381256) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 765686708812726280) (lf 1204363)) (node (lf 1237135) (lf 131952334995520) (lf 1237135) (lf 1237135)) (node (lf 1728707) (lf 112155286831144) (lf 1728707) (lf 1728707)) (node (lf 1876165) (lf 882782499154460684) (lf 1876165) (lf 1876165))) (node (node (lf 13624254603) (lf 3482023) (lf 8560136003903971360780) (lf 13624254603)) (node (lf 7046766631) (lf 8855247882485865283600) (lf 7046766631) (lf 7046766631)) (node (lf 12249052440094493458444) (lf 8322023468) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175194319) (lf 105014366961700) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570256915) (lf 963877532842246168) (lf 8117414159328276348964) (lf 5570256915)) (node (lf 7852171315) (lf 7600878297068635340824) (lf 7852171315) (lf 7852171315)) (node (lf 16443400341) (lf 8043744286519220420662) (lf 16443400341) (lf 16443400341)) (node (lf 8121147509) (lf 1004410481660166204) (lf 8121147509) (lf 8121147509))) (node (node (lf 6107144219) (lf 102265520603180) (lf 1044938474622943292) (lf 6107144219)) (node (lf 11511308769138041061416) (lf 9150404801462079504412) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 12839366271999406604316) (lf 9150593984532266614870) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 17248952545) (lf 134153237332048) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 7305793433487435923464) (lf 9463472261)) (node (lf 10805813401) (lf 113262784905294) (lf 10805813401) (lf 10805813401)) (node (lf 127008023109831) (lf 1080977167783411752) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781927) (lf 1044912086343999500) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 7305649324896429572116) (lf 81000834017453136196747268)) (node (lf 1053944579064422562) (lf 8855364976076177129488) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 113813078204559) (lf 6715425586424339398702) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974505) (lf 882810541465698342) (lf 1974505) (lf 1974505))) (node (node (lf 10182836929063844724740) (lf 878304192388087836) (lf 6936741474914936373286) (lf 10182836929063844724740)) (node (lf 103915996995733) (lf 8265060162915189489688) (lf 103915996995733) (lf 103915996995733)) (node (lf 14430134471) (lf 981896874993221696) (lf 14430134471) (lf 14430134471)) (node (lf 16846250203) (lf 1004413780731969604) (lf 16846250203) (lf 16846250203))) (node (node (lf 33537050976269) (lf 927837191689322542) (lf 8560280149878373056580) (lf 33537050976269)) (node (lf 7010609527555859234970) (lf 8043708243428550230044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 127556167467103) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 1099005865245966440) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 990866690986868744) (lf 4765048839)) (node (lf 29140078370853) (lf 131954482577520) (lf 29140078370853) (lf 29140078370853)) (node (lf 1477224662940811272) (lf 819750793317302316) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 136355549880548) (lf 882786897200971796) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 3154255887) (lf 107212047712272) (lf 8117450179329202356244) (lf 3154255887)) (node (lf 16040452267) (lf 810731499300388888) (lf 16040452267) (lf 16040452267)) (node (lf 62127843434513) (lf 837768495059386420) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 860285396771553322) (lf 16846315699) (lf 16846315699))) (node (node (lf 12147990677) (lf 10939105320) (lf 8560136020396645777450) (lf 12147990677)) (node (lf 3691405351) (lf 9150666008041444212760) (lf 3691405351) (lf 3691405351)) (node (lf 136354475983000) (lf 8265069198701746569292) (lf 136354475983000) (lf 136354475983000)) (node (lf 1007727) (lf 1099000917779185732) (lf 1007727) (lf 1007727))) (node (node (lf 121506840682645) (lf 1116991674574110772) (lf 1098999263142838352) (lf 121506840682645)) (node (lf 35738221977629) (lf 112155286667304) (lf 35738221977629) (lf 35738221977629)) (node (lf 942181) (lf 891817738707189768) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 6936642379230459625480) (lf 3359007) (lf 3359007)))) (node (node (node (lf 84122371432583) (lf 3375457) (lf 7305649320498383061004) (lf 84122371432583)) (node (lf 88858040197222780681601030) (lf 810727101253877776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8043708269824413548682) (lf 100059853537324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175161549) (lf 1098959680724262932) (lf 16175161549) (lf 16175161549))) (node (node (lf 82209907356971112272592904) (lf 107212048400400) (lf 7305658340891777351716) (lf 82209907356971112272592904)) (node (lf 92484965266054652776169490) (lf 927825091356885016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12470404365078690807826) (lf 9150593965840568942644) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1117027414004498612) (lf 1099000916034355242) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14429905047) (lf 117660831105064) (lf 1044932977064804402) (lf 14429905047)) (node (lf 4362526745) (lf 85766202294300) (lf 4362526745) (lf 4362526745)) (node (lf 8191345281055680184474) (lf 8855401038958056620110) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 1004418179181199434) (lf 2023615) (lf 2023615))) (node (node (lf 778273) (lf 102265520652346) (lf 778273) (lf 778273)) (node (lf 532543) (lf 981883680853491752) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1098983321566609416) (lf 1925315) (lf 1925315)) (node (lf 3506477) (lf 7748371176069194350600) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 286739) (lf 3162419) (lf 6936723444023752441864) (lf 286739)) (node (lf 778255) (lf 1080966176089964602) (lf 778255) (lf 778255)) (node (lf 1564855) (lf 837769590141796392) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 1004384090159480844) (lf 7852597349) (lf 7852597349))) (node (node (lf 83572078723204) (lf 3514795) (lf 8560036924712169029644) (lf 83572078723204)) (node (lf 127005875364007) (lf 1008885487810969616) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 1116992771199516716) (lf 44535388921925) (lf 44535388921925)) (node (lf 16108044492) (lf 860285396368900132) (lf 16108044492) (lf 16108044492))) (node (node (lf 9731956877) (lf 107212584615960) (lf 7231889378995314442276) (lf 9731956877)) (node (lf 133602945179827) (lf 1116976278525018136) (lf 133602945179827) (lf 133602945179827)) (node (lf 14698569875) (lf 9150422830154240180278) (lf 14698569875) (lf 14698569875)) (node (lf 16712130803) (lf 1004411580500721714) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330320810210796666888) (lf 131952334995496) (lf 7305793462074738245692) (lf 10330320810210796666888)) (node (lf 4362510377) (lf 85770228826140) (lf 4362510377) (lf 4362510377)) (node (lf 53332555817037) (lf 981897976786665550) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067569) (lf 1098989372571549770) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3522881) (lf 7231925392399170682888) (lf 1089541)) (node (lf 8191210140627507527822) (lf 13087244352) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15369609413) (lf 131948912050216) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 909804096918732812) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3309941) (lf 8560172032700990390284) (lf 13624500363)) (node (lf 7046766601) (lf 927820693310537744) (lf 7046766601) (lf 7046766601)) (node (lf 14832738507) (lf 1008919572671741996) (lf 14832738507) (lf 14832738507)) (node (lf 16040911023) (lf 990896932388569124) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 1116999920173121560) (lf 8117450188125295378468) (lf 14161191059)) (node (lf 4094074917) (lf 819738703387082776) (lf 4094074917) (lf 4094074917)) (node (lf 1613973) (lf 1008908577555349562) (lf 1613973) (lf 1613973)) (node (lf 16712130793) (lf 990896933999181884) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550643867) (lf 119857706909740) (lf 891820483728162884) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 837755300919853084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853197) (lf 1080983765658763354) (lf 14832853197) (lf 14832853197)) (node (lf 3285391) (lf 1004423677276291154) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 9002893888271801679880) (lf 11074117765)) (node (lf 15100813457) (lf 1117010368419266646) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 1008926169741606952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642281) (lf 860277698713649172) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112709673787525) (lf 3383707) (lf 7305712375291212873748) (lf 112709673787525)) (node (lf 24741897609229) (lf 8265123208911926280208) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998018190) (lf 8043600166933097791534) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 105014501179430) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876947) (lf 927848736091652124) (lf 882796791798988838) (lf 10268876947)) (node (lf 103915996881045) (lf 8265069170114444247064) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798001593970114710) (lf 963883575726948416) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 945863686705791044) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 1116988376039227438) (lf 945864778902536262) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 8265105201110486532124) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 1004384089891045384) (lf 1827023) (lf 1827023)) (node (lf 3178773) (lf 6124949611188743929864) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208351879) (lf 3473751) (lf 9002956938666584981512) (lf 11208351879)) (node (lf 88255274414894044026257412) (lf 6715299469142098378768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 50032947060747) (lf 819754091852234796) (lf 50032947060747) (lf 50032947060747)) (node (lf 8255266859) (lf 1004413777510744084) (lf 8255266859) (lf 8255266859))) (node (node (lf 9731956871) (lf 837759150552727568) (lf 8560181044298291658772) (lf 9731956871)) (node (lf 16174669969) (lf 963853888912687128) (lf 16174669969) (lf 16174669969)) (node (lf 53331750395921) (lf 8043699249423435006004) (lf 53331750395921) (lf 53331750395921)) (node (lf 112434676557187077582389300) (lf 891817740988891178) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5838659603) (lf 98966985670696) (lf 8560181056392919564330) (lf 5838659603)) (node (lf 135801968418967) (lf 85766202261532) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608357357895706) (lf 9150548943038434689100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 1004418178912763974) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730837) (lf 100066497396790) (lf 121508719730837) (lf 121508719730837)) (node (lf 33538661785629) (lf 136347495268392) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 74773166686216) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 7748299118475156291592) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3211577) (lf 8117315064743311228936) (lf 1204357)) (node (lf 1319055) (lf 113260637044800) (lf 1319055) (lf 1319055)) (node (lf 565315) (lf 1008906378532012072) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1004393985764278284) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885787659) (lf 3309923) (lf 765688907835981836) (lf 2885787659)) (node (lf 1035923583015338118) (lf 819734300642869264) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1080966172666970156) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211051) (lf 882810541331480612) (lf 7584211051) (lf 7584211051))) (node (node (lf 10805715085) (lf 819744752580083736) (lf 6936777502612443775012) (lf 10805715085)) (node (lf 8929043885775664726162) (lf 810731500105793560) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2007251) (lf 1080963973643763766) (lf 2007251) (lf 2007251)) (node (lf 16577880279) (lf 990896933328093234) (lf 16577880279) (lf 16577880279))) (node (node (lf 88520954912905) (lf 10939760680) (lf 9002893916859104002108) (lf 88520954912905)) (node (lf 8120606761) (lf 810733699129049116) (lf 8120606761) (lf 8120606761)) (node (lf 51133398229021) (lf 9150666037728258162766) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034785) (lf 115455096930384) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 9002812823478508863496) (lf 4630585349)) (node (lf 6509830173) (lf 1008918479804039244) (lf 6509830173) (lf 6509830173)) (node (lf 1630279) (lf 963882476215304232) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 122604942393356) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957888523) (lf 3449251) (lf 8117477196528920117260) (lf 24740957888523)) (node (lf 58827831894059) (lf 7600977371862391160848) (lf 58827831894059) (lf 58827831894059)) (node (lf 14832738445) (lf 117656066375724) (lf 14832738445) (lf 14832738445)) (node (lf 1657386792662138960) (lf 1098983323445657636) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14161240211) (lf 89620667007004) (lf 8560181053094384680996) (lf 14161240211)) (node (lf 7852171301) (lf 1008889885857677336) (lf 7852171301) (lf 7852171301)) (node (lf 16443285653) (lf 8265060181606887161914) (lf 16443285653) (lf 16443285653)) (node (lf 1153058410315284712) (lf 1098983325056270396) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550627467) (lf 10939760684) (lf 8117477227315245695044) (lf 12550627467)) (node (lf 103916399583387) (lf 1080949679992602652) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 105012756471820) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 1098993765584724050) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 3440975) (lf 8117459179931387346952) (lf 13221798021)) (node (lf 352291) (lf 1117012567442522202) (lf 352291) (lf 352291)) (node (lf 7047094343) (lf 1080987063388209192) (lf 7047094343) (lf 7047094343)) (node (lf 136905372803303) (lf 860280997248581652) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7526974222789667537028) (lf 3506559) (lf 7231970434992514236436) (lf 7526974222789667537028)) (node (lf 1351112876580175884) (lf 702645109048705048) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 62127843434573) (lf 8265105211006091182126) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577896691) (lf 1004418176765280294) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339658901) (lf 981891931620196380) (lf 945847186716491814) (lf 99516339658901)) (node (lf 846776247694688404) (lf 963853891463200792) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16711950551) (lf 1008926169741606976) (lf 16711950551) (lf 16711950551)) (node (lf 14020102025499227422780) (lf 990899676537126980) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 103914386186389) (lf 837768497676632116) (lf 8560235114981610897478) (lf 103914386186389)) (node (lf 68723839311931) (lf 1008892086760243228) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695200) (lf 1004393985495842824) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326229) (lf 630578719991365640) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13356032135) (lf 3473755) (lf 6051198665889813790732) (lf 13356032135)) (node (lf 125355399856260) (lf 7895891089861657165840) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233316286277107722) (lf 927840484519739436) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925323) (lf 945837291984273428) (lf 1925323) (lf 1925323))) (node (node (lf 13892706443) (lf 927831143100301328) (lf 1098959680724140052) (lf 13892706443)) (node (lf 16107552912) (lf 83571205537816) (lf 16107552912) (lf 16107552912)) (node (lf 7583965201) (lf 8855364995867386429492) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250566708) (lf 122606955659306) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10268893319) (lf 107214597963816) (lf 8117414167024857743410) (lf 10268893319)) (node (lf 1107989974220062870) (lf 1008892084880736284) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510733373595) (lf 981896877275037772) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105535) (lf 1044957722384859206) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615939732) (lf 981884785264377910) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399665309) (lf 1008901980485435432) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876163) (lf 1004418174752014344) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 6125057697579801018376) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 7231889363602151653384) (lf 1204359)) (node (lf 1269903) (lf 119859854393408) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 1008908577555300392) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1004400582834143244) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3375473) (lf 7231970430594467725324) (lf 9597722763)) (node (lf 22542605918217) (lf 7527082309176361648144) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132727140365) (lf 123151745286188) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 1004411579561197604) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 918841536568459288) (lf 9002812838871671652388) (lf 1812111379)) (node (lf 4094074931) (lf 810731504132325400) (lf 4094074931) (lf 4094074931)) (node (lf 14832787605) (lf 9150503894947532996662) (lf 14832787605) (lf 14832787605)) (node (lf 16577650871) (lf 1099000916571226162) (lf 16577650871) (lf 16577650871))) (node (node (lf 720660063086346376) (lf 98960543219756) (lf 8560199080687033729084) (lf 720660063086346376)) (node (lf 8120705049) (lf 9150395794262824747036) (lf 8120705049) (lf 8120705049)) (node (lf 68725987057693) (lf 9150566962934502342742) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657838145) (lf 127556167467088) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 7748479262460251439112) (lf 2483200005)) (node (lf 4362346513) (lf 1008919577168183374) (lf 4362346513) (lf 4362346513)) (node (lf 47834057990151) (lf 1117004865827602472) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 990896930777956364) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 3219847) (lf 1098955282677628940) (lf 42334217805837)) (node (lf 102816082649227) (lf 7896134284241535614992) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 1117015860944044076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194345) (lf 860285396503117862) (lf 16175194345) (lf 16175194345))) (node (node (lf 83417800140907063963435012) (lf 878300893853155356) (lf 1098968476817162276) (lf 83417800140907063963435012)) (node (lf 64325524299797) (lf 7600977376260437671960) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104422856248672326) (lf 1008908579434659898) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8255135803) (lf 1004411581708681284) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286173) (lf 95668450885678) (lf 1098986069003206724) (lf 1286173)) (node (lf 138001260109995) (lf 8265060165114212745244) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826911) (lf 107764958093380) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 1098999268176199772) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 8117477194329896861704) (lf 4764803079)) (node (lf 1400995) (lf 1117015865977405536) (lf 1400995) (lf 1400995)) (node (lf 5436383241) (lf 131949717749800) (lf 5436383241) (lf 5436383241)) (node (lf 131957033582820) (lf 860290892853379092) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 918820095555379332) (lf 734172510832263184) (lf 9002857866071852417044) (lf 918820095555379332)) (node (lf 11142328850567594819598) (lf 9150287705672744402968) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436465169) (lf 819754096549871668) (lf 5436465169) (lf 5436465169)) (node (lf 16577880275) (lf 1044957720237375526) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147957909) (lf 1116999920441557020) (lf 7231970447087142141994) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 8855446045267516456984) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1843353) (lf 123153624596544) (lf 1843353) (lf 1843353)) (node (lf 1056879) (lf 1044957722250641476) (lf 1056879) (lf 1056879))) (node (node (lf 121508719730843) (lf 1080962877555081268) (lf 990907372917112912) (lf 121508719730843)) (node (lf 68723570860077) (lf 100059182366760) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101304993) (lf 882810539452432392) (lf 15101304993) (lf 15101304993)) (node (lf 3473693) (lf 9002641686692668473352) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2751602697) (lf 3277149) (lf 6125057699778824273932) (lf 2751602697)) (node (lf 30239724216359) (lf 8264843985735028801552) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410282221707) (lf 1116991671687872556) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250187) (lf 1044916484390510612) (lf 16846250187) (lf 16846250187))) (node (node (lf 7600842263877932630150) (lf 1008895936393117712) (lf 6272640672762163413028) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 837753097467297816) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026216531) (lf 8265123228703135580212) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114405) (lf 1044928579018416170) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642899) (lf 13086752808) (lf 9002893911361545863218) (lf 14429642899)) (node (lf 3691421721) (lf 810733698323677212) (lf 3691421721) (lf 3691421721)) (node (lf 138003407855771) (lf 9150666036628746534988) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056383) (lf 111057050402890) (lf 2056383) (lf 2056383))) (node (node (lf 270363) (lf 1116999922186387510) (lf 270363) (lf 270363)) (node (lf 12685099164) (lf 918833285130780712) (lf 12685099164) (lf 12685099164)) (node (lf 1892547) (lf 1044909887320743944) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 7305649318299359805448) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 7748398197666958622728) (lf 1335435)) (node (lf 1564823) (lf 131954482479168) (lf 1564823) (lf 1564823)) (node (lf 1613893) (lf 113254932676648) (lf 1613893) (lf 1613893)) (node (lf 1876133) (lf 1004410478438940684) (lf 1876133) (lf 1876133))) (node (node (lf 11476787339) (lf 3506545) (lf 9002857861673805905932) (lf 11476787339)) (node (lf 57727112241161) (lf 9150395787665754980368) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249052438445024641036) (lf 927853678659469356) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175194287) (lf 90166329475108) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570453523) (lf 981891931351760920) (lf 8560136017098110894116) (lf 5570453523)) (node (lf 33538661834789) (lf 8043600154838469885976) (lf 33538661834789) (lf 33538661834789)) (node (lf 1810629) (lf 8265123229802647207990) (lf 1810629) (lf 1810629)) (node (lf 8658034805) (lf 1004411581171810364) (lf 8658034805) (lf 8658034805))) (node (node (lf 6107127819) (lf 10939269164) (lf 1098981670956695612) (lf 6107127819)) (node (lf 11511308763640348606488) (lf 837755296893321244) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 12839492372788972978204) (lf 1008923972597448790) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 141303889133792) (lf 134148203995216) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 10000343173) (lf 3260747) (lf 882780299124572168) (lf 10000343173)) (node (lf 10805813393) (lf 981902377450422358) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575865442498) (lf 1117005965339246632) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503777959) (lf 1044957718492545036) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 3473789) (lf 738671708118220820) (lf 86321394720907)) (node (lf 1053937981793255562) (lf 9150512881256066826256) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717199) (lf 6862999539014284247086) (lf 131405532717199) (lf 131405532717199)) (node (lf 2105585) (lf 1004410480183771174) (lf 2105585) (lf 2105585))) (node (node (lf 10182836931262867980292) (lf 89620667170844) (lf 8560054953404329705510) (lf 10182836931262867980292)) (node (lf 134702859460787) (lf 8855355973274968883224) (lf 134702859460787) (lf 134702859460787)) (node (lf 16577650899) (lf 1008918473160097856) (lf 16577650899) (lf 16577650899)) (node (lf 16846250171) (lf 107757508788287) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237020685) (lf 927848737299611694) (lf 9003002007648207601732) (lf 51129237020685)) (node (lf 9224227824150620029098) (lf 8265069172313467502620) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 134153237332063) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 1099005860212703327) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3293523) (lf 1044909887320621064) (lf 9597689991)) (node (lf 88253503491431971867082756) (lf 136352529088632) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477237857751433224) (lf 837765192095219756) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 1925227) (lf 1004410478975811604) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 783715955024183312) (lf 8560172037099036901396) (lf 5301739535)) (node (lf 11745419407) (lf 819738698689347608) (lf 11745419407) (lf 11745419407)) (node (lf 6510223437) (lf 1116991671687970868) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 860290894329774122) (lf 16309182643) (lf 16309182643))) (node (node (lf 6641530511650192507012) (lf 13086588968) (lf 9002857878166480322602) (lf 6641530511650192507012)) (node (lf 7986405415) (lf 1116976278794076184) (lf 7986405415) (lf 7986405415)) (node (lf 1794139) (lf 8855365009061525962828) (lf 1794139) (lf 1794139)) (node (lf 1007711) (lf 1004413780866187334) (lf 1007711) (lf 1007711))) (node (node (lf 103914654638221) (lf 1116991671687995444) (lf 1099005860212703312) (lf 103914654638221)) (node (lf 68723839311925) (lf 113254932512808) (lf 68723839311925) (lf 68723839311925)) (node (lf 827459) (lf 891787499385962504) (lf 827459) (lf 827459)) (node (lf 3408159) (lf 7231790284410349322248) (lf 3408159) (lf 3408159)))) (node (node (node (lf 84122371432581) (lf 3408225) (lf 738667310071709708) (lf 84122371432581)) (node (lf 88859811120685952419553314) (lf 819734300642836496) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8634004080183119200394) (lf 927841584031383596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175112397) (lf 1099000914557960212) (lf 16175112397) (lf 16175112397))) (node (node (lf 10035389081661512728588) (lf 878287699444989976) (lf 747687703466000420) (lf 10035389081661512728588)) (node (lf 92487031319406406334308386) (lf 963853888912719896) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12470512451469747699730) (lf 1008905280899776564) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2023543) (lf 860290894866645042) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 119857706909736) (lf 1098976173398556722) (lf 7896026202252887867526)) (node (lf 8120705079) (lf 981870486713892892) (lf 8120705079) (lf 8120705079)) (node (lf 9224371956933029675162) (lf 9150548944137946316878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 990902975072010314) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 107214866481210) (lf 221207) (lf 221207)) (node (lf 516155) (lf 1008905279020367912) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 1098953083654496264) (lf 1925283) (lf 1925283)) (node (lf 3359023) (lf 8117306057544056471560) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p30992 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4942917c40f245d49161ff9244a43b094c90e52578836495a91fc417247d487e20b921e85cb1024172426d84a609b2264c5c709910aee12b82ba857f095c15f42bd84ae0af2216c417085915ee2e1857a8907106c241447b883611ea261c5c7098513062e384c0898f171c263436b880e0daa1b7c40706dd0dc62038370878b10141e243bf880a0efa1dec40507790a4612a8290851b0954146429384aa0a4a160c25705810c2e12c830a861f09641874509883a1422145c2550515111620c84448a8f17142a34369880e0da21b6c40706d90c4e12c8312861b0964186431184b20c42161c2570585111e20c844688871064221443f883210fa220c419088111fe20d847e8903106c24052cf8d3a47c22c1c5c30b0515fe2e1857e8afb170c2be45818b8616022ecc5c10bb103c620c80f0a59b187c924528184ae4a02931c62324c509c6129827083eb09640fa483b880e20ea965c30124ce04fa964c8810fa322bc3e8428f8c7e0a3a3efc7df041121a64438868a58f1bac41988a6a58b16b467e52c385b6027c15f52c18f9a229a95fc63d0c6a1cba078c06f0c7e111a076c0f101da009295ec0130bde09ba95dc5f70036496295cc4070e1a05c41b652b78b721e5c2e7525b89ca496a95ac25300824a642f4826ea567094c31a87f700160a42958c22d079a066c0e252af8362039411352ad8c2619623edc8290fb54a4e11d9292a557090c0cb45d38b72174a954c6350cb14a9e34d86990c054a96203817106d122b645788aca5474a8c9528ae106fe2b7a952c397070a3022951c39907060e5458c4903a546240c1cb8976a5470e641ca8912a4e318d432a4d1185b20af2648c62524e12c966888b24974b32445d88ba507962e12950c98d14460e4c49352938b721e5c2e7924d23d932469498c9b079a324294fc04524350f0620283c0a53b082c10a81969a2334441c9837d1825344661483811a214a6e1098221032d2c965928aed06f62cca94cc06305214a5e31e86390f010c061288300a52b08f40cb529387aa0f8469552918c3e09ba3d9c87b0f654a3e4bd891907262842946c03f0326021a945c36f02e205e4043528984aa18d4146528781ba0b5a1e1c40507854a160d381f0a50319ec05382c084e7094c311834304e51a9e94092828563093c04782b08d471a9c3518602a507093c04782b4a35f125c24a848b235d4a063fa87b4a3d347a4940928319a60e5c66a528386fa0e1466f5281a3d22c54586837f161d1eae20986690f5649fe1278095056949e61299278906721ec41942718c4a013c138527da44204f23e6c87b0f9909ae023826a90bb183c125885d10ae225445a87eb1146099493dc3990dd549e60238272a4ef186c37e5275881e12640df922f247a49ce41a87cf90361f3a938c04f04dd49be2f985f50e8549b62f585ed0e8547ce31f91f2898b170407584c4a4d71a5420180dd05a9102e3c483fd04760f8c20552698b721e4c27885d0a4c7094c1a69262a4cf201c3e352658832171c2e28446900f22d44035263809609c2930c0eb0225497e0988508851f095403782e1051d11f604e847ca4bb17140bb80250346089a92dc4f109b22aba3ffc8c70ffd1f5610882230225035e45e87d481a7034c00680d6a4b309541475257813a11fa8f9c25523e5495610080fea4a706742b352138b8e03d49095251813a1202927c66f0d0949364128885910e2212925c6192493011c1375247808a048401252458e6e06841d25243880a1cfc34c8780a483170c20287410f0148fe026842c83eb1b7c098830e83e707cc10581f4a47b0c9408c813ea4770e4c1c08d08a473182c1325237854a098a91ac1b7027d10962078424a467060409e523183be042c066483b8e2e05f41b6418f907622d44154189831e0624113522f8c1a00e4212522d8d761adc3c0522b823604fa914c60f0672099a913c22f0412173c3ee88c710f9489620a86c702361402911c13f24431fac3e5c8950f95487e024842ca43b1864136521b81360332045c25304ae3fc2044c08b0016022290cc727242f1cb43c0521581360b6415f412382be0074090810f019904860918121044d484e35484c4a423171c35484c8a3cf09641a291e6a41f05c40cb520d8b8e1312905c7650d6623144638896a413228c903c8b51075481631191fca40700bc01490a2908f227442347f5916a1fd2449c173044d2036406839e8f4f1e9c42e47a38f46224a41bc7a3106d480641e88ab10b51fde30c826e8fe71fcc45b88088f5711b43d587f6a3ff22dc3f9484184a609aa3d5c7ab108109be129826e8fe322d43f851fd84a609ca081c10323f7220c3e0c89d0f811a2e11f80c503d905de0bb817b00491a1e34585eb0d0d47e60bc8175004947de0b7816d004947d605a849ca3e701bc14851f18b8611cc26251ef9026231c45c51ed87fa102a3d7c8830f5e226c35851eba3d60e2c1b98387182547ae8f58d1106ea30a28f5c379071e30228f4d1e923d60e441bc8b18a3d747a46888377166547a61c5837307122c928f3c1250daa0c3a8b8c20f042e07c2131c24b04c5443e8f3910f22420c648b851e786560c5c1939116a21f0c74197910ea3cb13ac26a8d5ca3c7137c27184cb157547861c4838b124d41be8f091e3005200b483751e3a3c23f640198fc2a3c300ac01880371f89) (ReplayFast.packedGroup 6 0x4e0644b86b0a6231e5c988537f8e1e1e029bec463096f1a5c25b537b8e760f0436cc6d90f014de634b82d4a6ef012c8fe5311a622102a9bac7a30fcd4abe45085850b124abc0f8537383360f340e3532b87ca4caa9b8c0dd01fd4dbe3bc82e4a6db012c0cb536b8b2e1e242e8536983364d9e39a83a6a6cb1e742ec53638ce20af2449c5c511254d863c5935fa3da1d3c452881ea6bb05340a18024a6b74b3c23980f301de15f42838024a6b3219429d532583524c929abc23b26094d56065815b03d94c0e3ca9302a6a7080498653518fde20d29a7c21d032d4d3639b84630acd4d2e8fc836ea693038c25c53478e82160a9a2c43126871c140b5853aa68305c41b6533f81be12e422986b2a67b0374986d1ed261a03fa981d31525ee1ac297dc7db11854bbe0d08737074d1f5e3eb80fe91434bec67e83c71a061e2466f823b2626340c97d8cfd11424cf46759303153e136c67892ef0b1233e496780f505d14c0e99e8ceb1a064bec67e92ef0b124c0c67c52ef878e4bec977533d99be340c97d8cfd078e164c949533b88e633e299cc17106dd4cde0319258a6670afc1e25255a4aa071a995c78b23d94bee450879d07f6090497cc5af0bb133d60d48580914322843cf92fa99ab1a4c25b48a1a6564bec3b587690f06340460183c719be0fec999864911422a7c11b86b523d92286120864901921abc44f88a110a6209c98781fb04660dec58a8cd50aa205c41b78cf525f233c407584c724c2019499ac63f08894cce99583fb0b62090497d876b1a0213542778cf1153e03ac26380c924c2019494681ed034e0fca998c21702254c869908b9719be4c54412881b09aa33c4262846108e633e4997c19d0b224cb63998566a6574bec3cf8c031a02337c1e3932b0c921abc4508827261e08cc2ab8b14a6573404994c4e119d54c962398580a64313bc54f52fb8d0e34041e38d030f0e0fec9908cfd19be08ec8f6882311364c9498285850b1233e40d492faa64f08f40a881eca5f7340c3c383f30e821ac42c0869325f54c962758d00a64711cc90952e9a5d21ac2990c2410b62176298fc247263b16b42ec531b88e64c660d987410b0149d63999274a62f230444285ce8d6b208c44d86af8d6a1d5c3575315845a4c3a989d30b2623209444285d2a61f1e548f6530d8f862092167d1ed059e1fee3fd8822a6171e5c8f65309a4260bb2983c7a10f8e04f2982c79723da49342e8530389d6134c6808cf1260303ac96752ff8c2a196297ec89b0d654bee2398cf0a5f31a4c21884b8a5ef209c45052f5848e1762969c04125a54ba697485d2a5e74a4c67e51c388c610c48e15253a4a61742978d28b01094bbe67e929319bd4bb639a874ea5d71744974c885113d4b9e34b82d6a5cb18d494c52e38c6619623e2c1010f8a1aca3ebc7c10fad4b863d388308acb1ccc2b252df8d560bca96ec4af01a54b6e452887ea5b303240f652d78e661d3a90ac69d259e485490652d580964b4e30c91fca5a3187c13652af835233e2950c09f014e4832081c23909ce02d408185d0a517017c0308226a50f1e2493ac5cf24a721fc452874e8fc31ea43f0523d8c26195291cc209112148c607f86b10f8b1f1445052298d3a131a913c0150101030e0618024a42b33e423088ab8e6622aa688c0df02012c96020884092071e24468c5970b9d233e0b288cc8247011409148cd8b72489a465c40725152176197885c918f170c95747ab812a1eaa45ec903254122ee12a8d10916f100c94348b5a5462c92457c03924e922ae2dd9252913b00dc9144887849648e243dc03d246121c601c923c9053095c90a42fd84a20bf212fc24b04bd0b5620182d4856b093c15a42b3849e0aca238c41308e117462dc85d085070934141427f849a09fa140c24d050109f6126827c85af100c16b446d882611b2132c24b04c90986125826084cf092c133430384a20c0a17fc25105fd13fe20a84fe8877104421d44fb882a13ea27ec41509f9159e2dd8566896f16fc25b47dd90521f72413c829104d1f1641487c48413221c10447d9910e1f62424c8871091214e44388529037221c43847c3910e1f0a004c81b00111fbe40d87ee8f7b206c3de47a990f61ea243cc87b10f11eee43d87ba90bf21ec42f489b913a226a428c89d10a1200e44e88028ff722743fd4865915e219241cc8af1071229645e88ba90db22f44364845917a211240ac8bd10291fe645e87f8911b231c44647ad918e1eb2435c8c710d5218e46388629097231c4254813918e204a44ac895114921de44a8876902322544084875915621d241ec8ab10791ede45587b690ab22dc42a480f916e203a445c8b511151e8645a87a090af22d442b4765919a1d92464c8d10ec9231646487649123233c3b2488f91961d92446c8c50ec9179e44685e69117222c2f347e39122179a3f0c88f0bcd08263f082088fbb1f8c10447ad8fba0822004c7ad00111ea63d480088f4b1e9400447a18f4200221d2c3ff07490e9e1ff83a68acb16ec2b245378b7a14da29cc5bd0a7114ee2de853a897316fc25c51e589c24792235c41308d511be209846e88d3104c2344501882a14022e7c5b90b9d172e2dc85ca8b9b16e42e652c384ae4b0a95bc23b256d4a6612a929884d7094c1355269847249a293fc66924fd11f620d847ca4bf1b7c92f52518836)) (q (ReplayFast.packedGroup 6 0x4f349ea855927a54f569ea837b07022c3a9eacadd06fa2fd29e9d3cd02b60dfc1c18bf4a79f3b6402591fd0c323b549e793d18e42056a9e7c76f0efa1cba9e6d3c91d6e4f3418c8e80a79b4f2475b93cd063a3b629e6d3c91d6e498c18d8e4aa797010490253c9880a101c186830b1a0617b436a800f1c9647f476c83391d014f1e2038409278b018c14553c387fe1cd4446530d846e4c3255bd3c309da134c55b53c39586135c6bd46d98dba1b629e0c03704bd4efe059822b038d4ef63ce92f4a7771c0439153b98d2a13bc35944b781c612da433c0c9047e07c23abc0df10ce218c428887d09721d5c9d353b783661d042bf4d018f1234029dac0e501ce00929d9c1a503464ec603f807d00494ebe0cd873507494eb638a8370a7571e242c485d0a753161c23184cd23a54dc611c84db26e14e9e11c84ed0ba54da61f682ab26d14e962cb81c6a7471b841ab53a189b22bf29cfc50f0a8d491e04d8257248d4e062759380978313ac2698bc0a73b08bc2cb8cf8a7372dfc659858b170d2dfe2c4859716fd4e660be8546a72f162456c53958e6633e2640c16302ca3202095c12f0256089a9c9c15d03d54e460f89285034a0b029c7c1a707de07aa9c6c78b0e6616349af5385880a069c1134b5f96be16245a951718b664d548b88024a703134c6c752f3857e1a84979537b8d5203d426352ef87960aac977537386824dda9b2c3a723da205440f535981364cf633882bea61708ec985465d911a4e0232dc65b0bd21972994c0df0456136c990d36b23f603fa988c14702aa0092982c03d01994abe95781ad06154bee02a8282a55f07d418686dd0afd494e4288882a2e3068c0a581ec9a0704941854d018b9e4b6c3a64cfd8a1214c267cc78924a533c628187710afd05b620e841b0af9030e2d9821502de05b49939355018533ae00b815e99bf11cc5cb484fa6b2213a63bc1ad044d2e5e3b3876b0b022c5610b920c953f4bec0e348a1808a033224fc2f506d9056e5cb8d03162a127c63b8cdb19fa337c11d930b104a22140ad8ceb0b264ada0adca9f02b633c40758b150d3a4834230849f18ee336c67e88a119be08ec9858825103608fc06492cf03e24abc67c81992659056e24f815b18ee2c5466d84d319f92a7e54f8b1502b6127c63b8cdb09da33f266dc24126c92c566808b15153e056c8b88cf101d6127c11f8c7719b633f42ec876b098e22842708ceb019249840f992f980ca4a328b8c4d502b531de63b8b97972e340a63bcd0319be127c2c2878b18ee33f411d935f0e6616a467c4c778b5e127a5cbccdf07c631da4f0c40526f51e0e01f928b0049127e0ad89e1093e1e0c67e82470bb21e746809329172e337c3c18cfd02b6127c4f082470bb2340c1f2879d1a021dac99047838f06340a66dc4eb02b527762cb9292893f16145cb8cdf045a228468183e50f164cac41287d922e233ac4ee8d01093e02ac9c593730332067466d8cf90e820f0c97c85a119f94be604d89e102b6133467882e7020e1a7415f92f38cf6483290ac63b0889127e5cb8cdf045a4cac412884907ca27840ad88a109be132c67e8cf10d3a13142308c77016e127c22a86bd213927768b88ceb172e337c1168d030f160f942c2815b09ca33f49af873313b945c65cb8cdf1a060f942c285ad25e5278654f8cdf172e228468183e513c245c467580b30b32034c84d5171953e27843c18cfd172e337c116932b104a206c0ad8b151a021e742ec820f25f248548b852f982b6164467c92cf22e3135c6784b1589de056a4f0c78319fa2e5c66f822d265620943ec83e50b0a16b467580b3038e06744eec5a119f11e0e5cb8cdf0d5f08b49958825110a165c95b415b93c21abc0ad80c9021a337c63b88a11a060f8c3c1415b93c21abc11f8d0325f233f40ad89dd1a01056e68192f919fa337c4f086af047e228435586870b62056c0f9917104662c5408952f999be31dc962c23b262149560648686998706a42d281f0962b064c58a4c038c4609b2357cb971a061abc6758d0313c2228463b80b707da426408687838d0e1af481a919d180609ac152911a8d5f330c5cb89e1114231dc1f6919b0b2e33f497a87830f3a337c680822d23da208c44d93850d5d330e5cb8cc3045e4b12661cb9719864dac9624cc39112209c9958cde93c3278463b8a9f1a06337c11b878b07c64954055933d261a330c06f8cf124264be467e8241260a17643ce933b89521a1a982cd0319be2a7c11b8c7707c61e2c92a80ab261a037c678933d1986484c97c8cfd08c247b4412884913c216142d891f519d54be698285930b124cec675525598ee340c66f83e3153e08dc4f088a12622426467e80b5048233ac2d8815b0bb21e7468049e19a0631dc54f8b970162495466f49df848227763ce92f893b709042d8936482b709043c588a113c227744ef89db0b6207cc0f89285033206a40d181a519b633e41e7873523da426440e881f1046204c452889b248a0e9c0ad85270a22023c012874b0d6246248cc80530c1a1b243478691006a047c3f0538ba3da071c3ec8824a6e3037c07f5255953e08ac99588250fb21f0c1f2937101fe495466180df0b3216446788ceb264633e29c4c46124254976062925ca6cf066c9b353878346069401253858c92300a9b3c3d926cd4e0e113836305c91f1632480770f89) (ReplayFast.packedGroup 6 0x3baa6f2c03b069a0a6444387ed10661f347a08fad022a04fc2128459036e121422a8de49e831fb441987cd069a18ac2028407023604fc2128459036e121422a8f4106263796007801d019e04346f24f418d861b547a04f6b880a101c18a833906660c3436a83f31e5d3d06207834d049a1f943f68857111620cc2808669084a157c7c384851b993b662548dcc9d6b386c75a8dd71da310249f44eb588b63d026eec56108dd0d366ee8eb5095a0d349e387d51e653aee70d82c71dc13ad6768834d1d6a3b6403994131d753b66768834d1d6a4f9476c834c9da30d349e38ed11bea3b441a68eb51ed611447cb543188120baaa09ced128260d32740c11b027937761a68e811bb950be01d802f1b9150b608d8fad880a101ca0683130daa3eb2a15c11902363a1ca068ea2a853157436394278e361baa76ac08f01223b8476a8f38a84b0cbc13254238a161602a10c157032d507e1c2839718f950762f986889e6710241744ebb9e66114c6eb4ddd869a3aec6ee5419880a101c0928312a82f19bc92b54158ede1df49fbc6fb0e5d4f569ea8bf09bbb4fdc6ee9413889a3ad422c8f6a9bbb3ad4a0a94131bb950569e38df4a827112c9fbceb51e664fdc7a954058bf61bf29bad3750c994fb620284071eb24fb478153f788a63b629f2c44b08b237729f1c09b05854a2604780ba9db34f1c6eb4ddda78e377276ac405081219ec05382c29d770d3475d8409080e17a41464ed19d020d32766c00b08593aee75d834c9d8f19a42364ebb880e102475d842c9d8316fc07182089d7b046419093e29d77002c1454eb78f521fb275ac40708120a4e31f806f05253a0620384092511392e01b832d030a4f8a6e6c66f24a10d361a68e4b1b9a149c75e4e0d810600540674dcd9d8e0d34725844908ae3b0497c8dcc999702443f687bb0179331629e8cbd80ca1112295c0950cd211ba1a6cecd19963b4470687eb112a32f418a834d1d0200dc3f687cd027a14ac6628eb51db133166628cbd062a3adc9f24eb599961484768452b869a3a046658ed10c22183c75e852b1db13836706834d1d0200dc65e831504ce18143088ebd282e12aca044e0d869a3a0420293f727ea3aec75a82c71c1a07a41fb4ccb869a3a0401b824b197a0c5420494131db2183ca02889d04ca4fd475a82c705d20bac70686bd021a332c76a5405869a3a047668037197a0c54a0287eca8273b341a68e81006e32f418a94151b9a504c75e94170fda1f340c2813ca82f37341a68e81006e32f418a941728320a849e0541b8d7a196aa0cc34d1d02182c76a93f51d6a0b1c70684ad0d7a1a1aa0bc34d1d0232f418a9416a82750546e6834d1d0200dc65e83150c22504c3f6941785420992a0ac34d1d0200dc65e83150812149475e861128261fb413393f51d6a0b1c174810d1c19504e1a68e811d9a00dc65e8315280b1f34a02527da4fa099aa02d405027d50460f4840507ed503e0db83f69a570f646454ccb854a3732662cccb069a3a04a018ed505462f6a585c407081233141c28b0a9997500c76a8cbd080a1dbc3be840927ee4fd475d8eb5281e392c1a58ed90e5e1c8469582ab1995503e1a68e8127ea3ad41638e0d08124fa4a018ed5069a3a046e682a50266087c108819727f150160db840503820fdc75d4eb78d92501475b4ecd823604647668eb7281b1014203940b82621b7c1895409808610b2a03c617243d501620284070d861b1c18981311d99500e20493d2a803097c9ffc7e901754fee256842ca7ef0d3474082c527ed4fce311826e869b4b341a653e9821a0ba29f3c40508124fa21a6ccbd080a1dbc3be8409069a0d2476c93fb27ce4fcc76a872f0e4234ac66582ab1d6a0af415d85eb27fb003413753f3a7ce383465e834d068e392c01883491db20cec75b8315043e084464887f71d7a01043068dcd032e4fcc9fcc18515c14f9e7068cbd069a0d1c725803106923b6419d8eb7062a4fe49f353fb9c1a32f41a683471c9600c419d8eb706923b6418a93f927ce4fcc5ed53f9997a0d2476c860d27f10d367068cbd080a084410c8ebb27fa4fec1a68e4b03d606f45bd8b7d079e2e1a9fdce0d1d764ff41088219080e4fec72581eb037a2de45be837b16c14fee76c8e0d27fa32f43b7877d00961fdc76a872f0e4210145d293fb029e2c1a9fec2c927ed4fee2038c9b06fa321a9fccc911d794fde75a93f5880a10249b153e78d9204649f3837f06fa4fc29f9c6c902324fcc180880b100e1f34451927b02794fce1c0838327e304f496086eaa7df078c1f853ed8daa0c32902c04b24091fa63db87e8a7d710141f953e981360aea9f1c13d2442221a9eec037027a48841324b178a4a1cba589c63308892c465898b110b122c5a9e6d3d704c94f2644a86ea997b4f3475b93c919794f6e13393d78dd64f3e44a87eaa79b4f3c7408319197b101c20493cd197a10146688c6705564d8c75a53cf98064f8c75b82711d7a4f6c9e684071db24f3c72593d700724f7466986c927cf0c0440588070f9a228c09e93e5872e1baa9f1c405080e4f86186830b0bda4f7e00791fca7bb4f241928eb6a79f3b6420284071a064f3c18e8eb6a7b74f7476c860f0c1a4f6a9eed3dd0c0a09b29eece810c22149475e53db9d0209c475e53d98d921baa9ebc405080e045408c830b1d6d4f4e35e82eaa79b))) (q (q (ReplayFast.packedGroup 6 0x143c2908f471e9a1b34180880b10be37942b08cbf1e711fce30786c904ca0c0440387e484ff2c4c3f282650bba176c18087f304fd2c4e3f88807162537f699587ad103937d6116938a9bd70c8c1908e7a9bcb047c36685009b9b3b0444842fb8746384408c840f080e10241ec83cd1a26333417d827b869a0934202840904f533061a6824d080a102417d83cd198209ee13d82790fc61e8432f808d0585341e16293f51c21341616293e71db932fe30d84a917e719bc3444b8b869a102413282991bea0ba2585c3cf18d50c360c1830d1d1d14b61d18cbf19a209dc5f9451d87ca324a18bc405080e334466983cd17150c36743834d06ba38243bb8219061a17743068eaf27ce3a1418b8d0716163414723851d1d4614b408f8dfd1d4e15fc1808dcd10163a6442f8dc98ac21402682c119007204f4933830096174f9c742834d06ba10142038181072e2c2c68282ab18f90c5e18d83171c8d341e9f38e85080a341c1d18e8b07e60fdc1a581b71c8e046401c92ca9a0f10142038cd10df6341a186ce87061a38247238dc9062f101418a831727de3a2a6e4ce471b92047c2888ea29b93391c7048e9d1bca37242948eae9b930d341ae86c90602202c403885f1066228c2128dc90926121c2808ea71d323a8c2b48ed89bcb50bc734819301113726376858d0a463a9a186ce87069a0d74704811900720c6c1868ea31bca372409e87c7100e0c04364850f1d5d372670481851b9200f470680651d2a112474e4de59cd23a72589c27f0bbf178c180430d863600e408c834d06ba1b34180880b10be20cc28084250abe121474e84871b9a3a620c1c405080e060c2ef8b131d1e382418683151bca3abc1a286d5067e391c1898deb001e007471d8e9d019a39a608684571b9138ee30d8e470072084410c81b703de04fc25787cb106210943448e9d0cde121c74c4e0d830206140418dc89bcb060c5898e091bca4f9c7424de583062c4c74785df1c120c346f28405080e0c4c08a940d1d461b1c6fe8183281a2c4c75186c70bbe382418683151d1e3794a0c8e47080a101c189800f022a007401c8e3b1db2157c28088610f9e383271dce991c7620c491784871d3938ee01c87cb1c1b04fc0db80d49bcb3794a068ea30d8e17ec7c38e851f1a37f624284af09523a9c74c80950cd21584280920108dd3796a068ea30d8e0c54000942b1c8e0cf47458f9d1062225437687471d4e12bc7c6430da81a10142038d03061a1b546f2840507e207a42984de59d5e391c10882191d160cdc7c684af1d4e07bc3a381c117312c4e6e28b13259a39026e2c405080e1b541a1830c96272e949668b12974b101420383411a052c4e2028b1306760fca589c211043238640f586e1080a1dbc3be94031c761cbc3908ba48bbf060c2ef86070c1a3d4c747924b1c35177e0c1940d080a101c6e2860916261b54189830d06860d1408a8ea30bbe391a589ceaf1c82492c7de45df807218242ee85df069a093420284070daa0c4c1868017062a0cfc1a18e8b1d5638249f38e851bca1f1c42b84ff0a0214cc2af8ed91d3202543d0805d16263a526f2c13f038214847534dc585ea3a3c9f683431eb1060e17a834d030618443078e1b27da3d6418a833f068a4f9c78c8e5b1dc20a5401b8deb058a4f043f687cd027e07042908f4c8307060c7994c7b801e007406846c5802a034213ec03d1c19060e63d827d030637147014183869a0a5407c8c7b007609f46f2832d04ca1fb43f587cd0f66225403d8e6903060d3401d80f9052a0cb413287ed0f6601ec41987cd0d8a10926f5c11528591b16242832d00760434a068405080e37ac6fe811b0daa04fc18981b7001e007406a4183a81a1014203810d1bd6046c363922b027a1bac3768183070a0e5c36283d91a091b16370940d05ea10142038385072e34140cd85310b0a071c3e98813074a4ebc36286ec9cd30d3401d8295065a09943f687eb112a1f34a0684071c7638c408d813d030239a472086c725461baa734c181080e1cac45a4dc5821a371422b8e689beb0d3414b8409021a0bac35e8df498f709f470d8e5b1e6603e417a8c7b006e0d3414a82650fda1ecc03d810d1bad01ee02a818500f531ee18a833927d909f66f2940d069a101420391e72832340c36185fb062a0cf475a8f531c363d1c7ac8f191f0e105414a8ee1058a09843f287ed0fd61ecc44a8ed11bae00b413e84090d7a0bba13ec34d00aa1fc4202840701f201ec13e8f6b06fa0e5c63d83cf0dcd3dae1a6824d080a101c63e8c8b055f09ec157888a84fb0d34204827d06fa318275ac407080a340c18a834d00763ad445487ef052a099275ac407080a340c19e831528321b0c8f38eb51c82386437687470a4638da75aceb51ed61c6c203819311693e7621284851f1b17b42fd86889f0f101420493e29ed7503420391e7007610146818315283217ec361834d0eee086414a82650fda20cc21286eb090a148c2bf8fb724a212347c34eb5880e1014681831528321b0c8f38eb50dd637f422b8f9c9d6b101c2028d03080e055c9514de5869a101420382991d6a00ec6f291e72832340c3618315110e1fac44a84551e823e726f2ceb51bca11547344de59d6a00ec1a68299281a3dac44387eb112a379422a8f8d1f2f1b1c7a0c7210dd537966f284551c5537966f293e708aa) (ReplayFast.packedGroup 6 0x2cbc590837f0df62d625a7c589166a2c9c1bf86fb16bd2d367da8b118b82170c5884b019f6a17042e18315169a2d3c7568327065a0c647968e791e26078c36a81251c7e0c441d48ef9058e2c0c580858916112d3e7da8b4d062a188c6cc831524092d3618a85c10b86157c5a68ead0c4649e471f81bf26ee39e25a6c32d0a5239e218fc5c10b8a170c18f8b4b169a2f147da8589169d3666109821b1cf207b493c8e46978b0c7c3b685c10b8a1dec2908ab78e5e157218fcbc50a3e3d5c55b81511cf200e428585211f563f04363811b06620c7c27f4ab7978a17042e185b5178a12ac7ab8d991f362adc7cd82250b8a084c2e3811300fa11042248f6e9cc7038c9bc4d99895e2f162e085c50b863ed45e28d931b322f1c2c88d9e9c8f0cb47564d99978a086c9938e630b8a170c2e08d930b8e35ec6b2847d1c8d2f167da85c50436170c5e293271cc635a42c385931b3135a62e285c31ac616246b44e638192398a5e2cbc51f692f2671d853084e701041394bc5978a17142e18d990b162f225e2c5c50b8616242cb8bc49cd349cc09c4e639f362ade2e085c70b8a2ada72bc4871f35394e6bd84d51b3535f627584d31af9393e97e88229c8f118c7c24127824e1422720c5c50b86045408d81191c6a385c36f85089c77107492f4e3780c64a32718c0412521389619c82649c1f38940788e0e9c2b187c9bb4e118c3e0d1c9bb4e098b86171c701c66f08f537ee03284409a0b1a1c341866f0961320e3c4875295a7166427480b304561e1c1f29353271521763a081b307851f8e3c5873326bd179e03793348abf2b4c9cb8ad4887304643648325027a499c181442b84164cc21d2c79b25e903861d082c0809b01741404009801210a4215868880130384021804f009a009c32f866f0012046c7ec8fe3074a1f949038ddd0a3e3fa21d2c60f07490026070866f0d8e010c027804d004e002c0048fd91fc6092c307809108721f941d2c32f074910e62f9865f082a215c44587a109fe14cc21c8d04874b099c16386711fb502be18083850dd500260708009074a183c02780430abe197c363841510c21f8c27f8433001617cc2998445067219bc0218027209211bc6414009804e0e943078339009e010c2af865f0d8e10543e787ef245604f444e8265037e02bc004885d0bce225493d485d8be621726f5c2d924b121763638043004e002c42e84ff0a6610e42228c838a3e413a1d2c04f008619bc32f86c71ff2320c42d883d074a377604884911bb9320e021804f0a0215841d2455f8496093c3388ff0874b147c7ff40e18086382482c804f2006092c0268fed023637ec6ff84290856009c008800f001a105c20a866f0902157c70887f510ae14046f284fd0bca1774361902f1716180c81d8cc11bd64094047928305661e841d080e11c0605a4188906d062a320c3f687cd027e06ec0dc820910320e92708c043009e400c0268fed0236009c19687c7027e06fc7084e09808601347f680271c1211bc708c51f20d511be048811b037e12442b0813f0f8e481c42b846f1c1b179428043a58d961b341d24e09808601347f6804f065a400a701c6350c66404c02e90529bd70b1c8128ccd8ce23332683c63308852e2e1658b8a9a0b11147f04cd1866a0b2c1334ccd87520b02660c6710d1132fe16c933c9907182c196826697170ccc0de922304cd2c4e337847e90e317cc92c485f8cf61202296c7990f010c7e43083178f9e04f2186c71727310bf601d826685f700cc0168fcc84ff4b84212427b861a060c42f803b0c2209fc18b827b1c2a380c70c8d070642046413387e50fda1fbc40387cd027e070417d8e37060614543668e3084f714b413d831f0642395a13dc52d0c2200ec13d8e57171604643f287ed10ae1f34419813f084a143c2908f2305fa3c9a13dc03b0c222e2c3f687cd0fca1fd43f7852d04f64f9c72782c5074649fc65f427b900e103c2048119027e0704290850f1f461b34181830107460f641e68ef304f63332296c6110076394c77f833317161fb43e68e090382148478743178c2200ec202840706ae2c4c43883171dfe341478a8b8b0fda1fac3e688950a5a334466983cf19ad14b677f8e530a5a3304785922b0d8e320a660ceff1ca633040e0850b1e1d33067298211043205041be8b8f0a1607ba296c40518d10c5e308803b081e10142968e7b1e5e04645c587e50fda1fbc3e6813f062e33641f28cdc862f06dc18b83a319823bea296c34d080a101c2048deb1cae4f9c2968e4e9bd71b24308803b069a04645c587e5100e0d7418048719626184401d8e151c0638646838e410232099c36487e50fda1fac40387cd112a0c0c4388c8387b21bb213fc85f061a060c13f835527d509fe308803b080a37ac13f831507e509fe308803b19061fb4419842504fe5044739848d197f32fc731427f8076320c3f687cd27ce101413f940f1c1304fc08d850f1e15320e308803b171509fe08c861100760d343f287ed100e1f34419813f084a0d7414a827f06010bf62c78de484ff1b3408c834d04fe0bf43bb8219080e143c290857f1f463bc42c782ab190537ae1a68e151c060464190835d052a09943f2880706021b342878e30962737ac72983391e29217e1868183069a3c0c70d8e5b06ba0d34204885f052e4fa46eb485f806e0c8408c87f31eb2)) (q (ReplayFast.packedGroup 6 0x1c08e874508b2378a3a2c7b5023a3a64457800700a6112c7af411d9d321ed445780070eda17042e2877b023a11647008193156d04762f287b51d3222bc24c8035000e18242128831112a0474372c721065e1baa08ec5e50f6a3a644578499006a001c30484251056215c2b08501023a13ec0b38115240e0244235883110ee225441a87bd0156084c10d85b71d5a00fc0c9889d0dca1bac3a2831502be06dc0f880b90b3a136c06f82390ba621f43d68e111b6522760c985c10b8a2272756c7b51d3222bc24c8035000e1824212882b10ae379422c8dd31ce6372a457c0071e7a3d7439088ae9d4f17142e3862b0c52361675f80f11e6d22be7ae85111e9615843b6877b0e5e17042e285c30b8e36146cb855d0862055c0a38f3702b622bc18e8f049d47018c0434e9d8b8a171c76d80f11ee5049e2e285c3024d3a6600385271ea211547ca4e799be6014c7b44e738c3e4dca734c5c50b8e18ac3148e579da603c47b44b7f8ce21a0a443c79325d11ed605580070426086c2948e751cce07b42488091110e1ed45bf85191cbe182401a8b4f105620d43de80bd0386395c72c4b7f9cea02ac109821b03da39c42b085c10b8632c45bf8cb28f6b024424883150f6a215c7348e490c1600cc72887ed0f7620cc05e84250386397c72c8519067e39c46f28e549cd31ed442b83431caa37942878e708f6b0c5404884910f6a1f947288e49069239640e180bd006a149472f4e518c1600cc13348878a52001c73487e51ca239cc18a83491c9200cc15188869ce702ac109821b03da0fec728c61b1ca139a630d8e691ca3396416482cb1ca2392413686710c361dd410d834307824ff41604e6990ae186c0558213043607b47338e751cae0d2419f8e491caa0b1c7288cc1096214647388de58ac2379272bc857240e0fe42878e710ac237746f286691caa0ea47284e478c460d248fe4e3f874649fa6fcc6d5024a0d141884ce78cde120a003ce3f1eae339c00385291cf206146fc8e5700ca391a72bc5c51c7e3d5c2e384411c8f3dbc2248f9a9c7f14946734b4d8d8e2d349154bbd8b86171c25a85611779339e003818117231db42e085c50ef62ada5adc4a71c112d5602c87a0963f0604580c5c1163d02be08c80ae92971bac44ec71b0ab911be032926480a717142e38dfa800f014c00385251ead001e02980071c7e2d6c7c2850f0a5214847d58e791f6a046c01c848d0ac211bc21285dd0c221404756886104d61f3c18a813c88df014c2878fab16b63e142908fb50ac214a473c803902362c042ac882b106a215c3e78501027a1b0c18a927680a7014c7da851f1eae2d6c7c28e5708dd144e2f4941c88df014c7da80071c7e12bc2e085c31cd20c7e0db85b480a7001c71f831f00a63d5c30e921e80a70c7c2c28b5b1f0a2c042e085c3083e1234029815702a211bc6748b910b16339a237c5131f810c7e2c28fc1000e38fc5808485095a3d5c306805302ae09ac756803b084a20c444a85131602055c0a88b5b1f0a17042e1831f1e262d7c7d586c70ac21bb45c9859719ed0c7e36486ed0e8e0fec79640539eae3f042e285c31cf214c401c922f083a497c41a8f130f9e0464192813c800f001c029850f1f55014e29085250a523ed45ad8f850ac22c04055821b264e3d5c01a809108260c7c2e285c30b8e39e40df811b12962ef409c87c708621e847b780530881001e003846f1f69145e24784248a270cbc1958e4688df148c7e085c50b8639e4018846f113a107492f85130a2e3c4c7ab8119062e48ba44ecfc11cf211bc0188fab0236147c7ab922f106a1f3c09e831506724b4475647b9823639ca237cb5b1f0a122c7cd40079f822d6c7c2809109222d542378e991cf206fc05e87b90f7a1eec3e588350fda04e4003889c9d333a645aac031006a2d5473c446f9f8211bc74cc5271d3214447d54e999f823d5c3068b4f1056215c9038b5b1f0a12440488b01063e1b1c2b0846b0a02379408a8f1302ae22bc2188f6e915f08842e2877b0b8e03c421f836f0bea0c3a237c58501562d6c7c285c50426086c2e18e7903da22bc7ab841719223ab416583391e5a11bc7d5925f1e2610e41d083f6915f06fc5ad8f85092222bc9178f13106a2d7c3e78fab023604e274ac0f905d122765ad8f85092200c40df922f028222747ab831504e23ab217ec42526a20bf2743c5fb0a110c5e18b88349d0b170c2e380a70cf6120a73dc6d50621391e7968e111d592d6e70484a31f363d5c2248b5b1edd2c0658085231cf214847e0850b1f56046c28f8f570072391c242922f106a1f3c739c3310279145e2e285c324be145c78983251cf1391e58085c10b8616d40db8e471cd3148c28f850b0a4239e47ab8fab1f8200e4917811b1cd1391e2e18b010b8216d40db85c50a46147c28585211cf23d5c7d58fc100723824306811b0d8e04e47c287cd091e229c71f81e91e5a157419b94269b33084c10d8e1504d607b25e2c62324f12d7e2e285c31c752d6e2e285c30b8e10fc22085f3002a120a5aac5271ead2d3e24c8424969b4b043764b018b821db43bd8b01165b1cbc58fc5c50ab92c067da85c10b862c042afc55f163e2d442cb8b54963f162c2c88b5a96032c045a68fb50426086c58f815d03dd2c7e110877b0b860cfc1b68b4f163e2cb41bf86fb16a52d3e2e085c3169e) (q (ReplayFast.packedGroup 6 0x176e2e285c7113909ce3218273031e176c2888e688bb7190c139811d1c1e0204796802d0c16092c2ed84150f6a3a7436387bd1d8622bc44587e5065e3d5a457c65f1b4e3c9c7af47bd84e6190c08e8e0f01023cb422c87450c3a12b43de47b584e633fa3a2c5c50b8e3612139c12701023cb41528e4a824f046c08c88af1cd21b7c3a2408180a63d8c0298ec300c602043148e0e8103049c321811d026602ac02980811e3e09cc2f985e90426086c34483fb0b6607b2093c053024e3b0c0408f1f0f6a3a5c03182730be617a4110877b067e0db4151828b05b23ba4163868305ce3b4453d47b586924f2a040c05304e617a40408e0f0f6a0bd474b47b584e617d4321860b0f6902060298ec300c6049c13985f50be617a4321803d2492043474b80810c1606047618f09105200dc45783331dd20b1493e47b58f6a22bc5c5c037171522be2e285c3022a046c2848e68894b078c450412784e617dc74e846f00a6049a237c5c50b861b1c3648e6924be1d12093c46f1d2e092c7618e9d0c0e09cc2fa85f30bb6190c25288af023a063c70781271b4e39a47af841511163c9e33488291dd122be2378e971d3a181c01b83390e420a8c9e646e58672099432586ea894b228c30386e488df09cc2f482f5808209ba139c64308de3b0c03182f50e8a2d7c73484a51d2e3a0c02082731d3a0cc439088af19223cda457c6c70236182401c86eb114e021c3e69232894b190c252832d065e22bc0c744a585ea1d14151860b04962d7c734841508de176c3b6877b0c863cbc7748f391e6e3dac70784a51ebe19a4793818f0a5e3a7439787210d8e056c445833d0fca3c7c16282609ed711bc79c8f3705ea1d14151860b16be39a401982650fd622542928f971d393ce6151860b08de00ec13287ed10663ce47078517169e3d7c5ad8f689e7300ec305846f0b86171c212848508fa3ce2797c2f50e8a0a8c305846f1d86018c12a86431e5e04740c78e0f007e049404d8025082e3cdc01d82650fda20cc2128e851e733d7c2438f629e5f11bc7938db31e6d3c9e17a874516be39a42378f270a4a1b1c74e4f27882e0a8c305803704ca1fac44a87e504962d7c73484151d8609542ed888b0cbe187430186d51e710bd62378ec300c608843bd82f506da0a42070c80704a2222c181865f01c13a9e62784d3187918a601e810d0109176e321862b0c52176c797818e915f14a474e45db8c5618a47538f2d0bb60c5419688af27960cc474e47458b8a171c3a24ea79e4e11647534f278c5218ac7b585db0c860cbc1988f269ed7149474e4f57854a0992799d3cf04c93c9e74188ae9e4700dc09e47459e0e03c475c45db8c5618a47918b5f0bb63cb43a2802b1cd2046c7ab4e698b8a171c76780f11ecd1d163a28cff8c863c223a2c62b0c521db43bd86431d3a1cbc390815b0e8a063c0ab8f268e8b1db43bd86430e5e176c2e085c502664a6c2ae45db8eda17042e2877b0c863dbc55b8f6f1e463dac3a285251d4e2d7c31480531ece3ccc08d862b0c52014c76180630b8217142ae86fb0a4239a42ed813f037e383c01e80868bb7176c2f187c70f96215c4188501084a161c2c68cfe9edf3c8c5af862900a63d9c7b587451e66046c3158181027a1f344538f6f1d3a14946d98ea69edf176c2f18f409e673ccc01b88ae9ed7064c7934f338c863a0c01c8c911d4d3c8e31586290c4e08843bd836d1e661d147918ec31ed600ac94c8de09ed718ac3148f231d8608843bd836d0c4e4a6479987450c5218ac7918f0702323cb47abc1850c5218ac2ed85e308b204f475387cd0a4a229c79ccf411d393c8e3138f229e6718ac3148f2f8c4e3c9c0c98f2d1e46116c7b14f2d8b8a171c6f080f11b9d3c9e294864317213c8e2e285c7087d383e2e285c71c1d3c5625785b4915f17142e388ae9e27026c15f4f0f8ce220a2785c10d01013c26294818e9dff187402493fa9b4f170c2e3809d090512962e185c7094a11f25e8cda717a13bee02393f29d07047473992cd1c0d04762e185c7023a1ed43378483001a3bc470484a31d053be616481c301793bce75084551d253bc69488e488fb71f6c4644edd86de340a6d3cda70b1636aa3dac007023a3a1470484a30f6a0b1c6d98ee48f6b047470484a3000e36cc7a285c3023a171c3378483011a38242518033000e182c72f8edd0f761fb413187b50532376c71b8ebe9dbb121401980bb1da317042e384d709da329a762c12502bd3b0608f83029d6b014c74b4eaf8c56015414f82808f6b182c91b411d823a148c3da4ead8ce20b0274cc35d1d7d3a0e0038db31d2639ce02592909b67116422584551ec6014c6f448af8c5618a444ece8301e23a5a3dac11d000e1ed428f844b1cbd1ed608e8e610f6a397c30e84ab0f7b17142e38ecd08811ed63da8006823b04740c747b59cc2014c22c8dc68e8b17142e3862b0c5239340788e60831f001c736844f1cc2014c22d8dc6823b149c74c87b5000e1444457840f0c1200d424c811d031e3df47c586c7084a20ac3a2888b0496094474d8e731e111d162e285c70c5618a476280f11ebd063e24c8035000e1824048818f08b21d120c7c499006a37740c784248e8b001c30485111bde014c2128f671056481c23684b51f21047674c87b5115e001c288811d08b237bc029844b1ecd047674c87b5115e) (ReplayFast.packedGroup 6 0x13d49db547fa8fe137c2698d38a8ff35242658d3ea8fb286c50684cd142151ee2d793bca8f34da4a3bd1ef25d923362c5819d1199486e023921aa8bf16a4a2f543f92260e144f4525389a610c492985d28c5f18bc32b5253a4a64d22427c0e309a6213a7decfbd287d51d60a28196a8e708e426d85d2a8e308342ec4b7b8712056a1e4c3c916ee0f3463443c987ba0f245bd546f86da0dac0bc925882bf01140af546d8cd61a0aa35c25504b20daaa34c62f0ca5519e33586848d431a9435052c9a592061aa32c37d1911518e2d892f4a8c30fac5be545f8a0a473aa2ec1b307ed241648289070c05516e183836ca8b30324a2bc1a903d9515604f82bea8a7038c427c16b08621c14427544fa89e157264fcc9f194e132c6504c9f89be134c64f54518236369a8d5c50d0a8d2e061f28b809f7b3ef48e0844f2355513e281830ca89b0ea415e544b8f1e174a98bc305107544ee8b5845922c144560be8370990708a43c28597262e320a85ec16b0a713eb67d690bd222a44ea7dbcfb7226e42fc1929112a89342d439090b6a88f3f3c85a8459214544561928339222951162249128909f213c25c54439f8244d2a20c4d5194d50fe7de91b69f833f04892543d82ca50e2a1dc21506e150e621887010a7543063c985caa17b3eb48604fb59f6a42f2a1bc205097150d67fd912508b244d2a19c03b084950be26a8d48a85b140c2ae4f2d8be217bc796443b8c5a10eaa15c17d06dd509e01d8264a83b135c677541389da1e3c11c85d323f603f2026c62d009950368b09165089a40729f2c12d27c921b6436881e9f5716cc99347e980664a243f48262953f067454f92d683970ea41aa41c9839207dc0e547db8b721f6c7d5540387520fda898c55d0a16151a888c399166130465758c2706fa304285ed131217a0c9488853af81324eba9fec0610a8d4fee0d983c4a7e701bc92c4d539a96134c6a94ac9957a2b242668ab2a7333fec9cc912487f306cc0d483f8a7d301b42a18444a7cb0eac18853e3801a005404353cf8e06058c91c53b1846a174a9d7c1d301994e2e022938aa74b02640e980d4849309241135227801a489a9ccc44d22554e5e1d782c0a72b10c429d41e983d2034a9c5c1e302be00740664d0782561422649c15706b1322e0328d0687a70f4c1ef83c919250f4e64583d319394df604d80d0a6f3329464683cf19294dce11f81eaa6d70194221535f98ae0f8c613535598560fb45b35353827e001405e534d82323ba299fcbe916c20f945ed482389de208a7a0c6071e813be60478ef880f70a6c03d47f386461fca99ac58927291d5e26b87569d7b00dc75e4fab845e4e92061c20d01853e767d58f9c9f2f04b47cb491d845e24727abc60b1ead4cc60869304913b00dc44e532b8c361a0a28bc0350a2d2d3e01a8b4ea64b038c9be52fd83424d32974c5b326a93dbe38b8f6ea5c30f8498a42fb80760bea965c3d9275d4b06116932a99870904661527d845e4daa93dc5ab264949e602087f6a4cf04cc741522981d648a276bc2f51dad4996932926714120f344ac5267879e0f9449d526593fa28941ec893ea247113c22a9122a4bf096412b923787e60fec919c1a707890bf630882fca447185439592a8a40b18bc31887809bd718d46f551e38b52478a8f3c5a519b5478e28191cf835215fa8e5d1cb09da135c6c051cb958e134c55c5003865a0cc480151a9a352116c227904ca353473c2289064a19701b422050c9842a08340f650c7a18e432426b84ef1b1143268638abb09aa2b22863c4ed09d6134c55e50518c6e110a81ec069044d40ee8f1903b1562135c6ae503b89da134c5575025a04a13b427584df156540968128ac909c22ac2812c4ef09c635c2809c23f01ce089a7d1d013204a3eac2298fa2a04b404c7ce903f089e4112809d0251f56404c7d150259f3a40f2809cfab08b6469a7e6d13508a244ba7d1cfa323693eae22b8faa9f83112c22a912a9f7b3ef4225844923bd3ef68e8845523993ede7db8321067245fa7dbd0ef064643227dacfb506460c848744fb5a18e0ce48bc4fad9f5a461419c90ca9f5b0c8c19090f49f57116422691ca9f47116c22891a89f3b3e7482f844b20953e7622a844920a13e6e14a834c9f2f086c10c8f878db20c427c2c5c701d6089a7b7c50f273124762c585ce9237246c48e86029b3b16e42de8d9c90471a4c06f882510461f0c429889b267e0402350c6a10c05337e2d1847319be3dae2ec820b041e16043b9920c9e7302942b7848085fb00ec17e4c7781360b02463c243118e4ec42e18c769e5f08fc06492609e5b47dc0cb41c5845e0712793c23909b64eaa785c03706722d32774c6c906013b4619c83251d112d0e2c48b429b93046c6e44e9d823604647864e698b8a170c36985089c971b5437e4da7806e488c13240819b4e14940408e0f889e3d12706c1e3253d369e22580809b0b382c0df8ea899ff188c1a4826c915f0b641d493370be60af244ec32d04c91ef62fd86828f6b00f40318f0a8e8b0b6415d446f8ac238346ee42f58102113c765427389463822093c62305e9020604086071d3a1824292874481030204796864304e6176c74181850f6a09cc2ed82710f6a105c3de8e9d08de190c13985db1d06049c0408f2d00560c5409e87cd114e3d023dec5250f6b1d1404084591e59))))) (q (q (q (ReplayFast.packedGroup 6 0x109430286111d62010432c8553010d21cea868e7d2a2237fc22d84511f7e3dc43198873001601242228e430a7a03ec7d784fd0c2e16fc2dc885910aa13cc355854b0ca55446a868e7d008621caa87c1bf0b3913f62dd85bd023613f2439c5bf0b7616e430e8eff085a390c25584a31f723e240df80910b3a11ac9038872aa1b5434a88950f1bfd471e0f191c6aa23112497c8f70aa1f115ca86c5271eb51b363668300a5431a74950933c8277038c09d550b808254260318084aa0f101c386878090bf029c42f53db80de4f6a328c6510c9e180aa82c70b0e5d540e53e807515b94f6e31f844294cb01e403b8a648db7183c9ed46d78db61b5c3c055018672369aa7fc635052147be8f783a6a9fb1b443678780a9f708ac1f680b1038d53e611b94f787c647b2973c0e325cd53d638487070c0553ce3388c76a9e3087426354ef86922f12a76c43f1a5253ae31d8780a9d3481432941a5829a050c20480ed044e06949ae4c018c8a30029b7c25505c922669b7837080d301a42204823846e47b225bc2370f2a208c8f6413b8d2e12dc09d82d690a71a4c3c686450d66226444f886510a504de910813690a7214ca1b53658bfa17bc3414c6982a207ba585c5e90be61a0a402cc69161631e2400c06501090b5611583ed01622a7a0fdc66d0d0505061e582ab0f2a1a540a082d503f608049b2414190021ffc40a881d074e07dc987413b90a62012040c081000d00060a080010275533e31986569d6f3adc12f4b2187260dec5904d4f9aae16446a754c59b4236ac2c88bcca8bf090c0a793b303d53c2e3078f0a80f700ac03d545b8e22516a9a4c69726913d5e0168f56a8571ce4a2f53fd8e2e50aa9f9c63f27e51f1627787c4a70710249c1535b82da4d6a6a1c06527f9345e354869d05d532561c98c949a13533c68b8d091a85345e1bd83951a2d34261c18d0896835314a748b411a8553a61ca839916514b2611a92c8a9cf454414a913496830e4c5a054df801e005c04351e5a9be4794a6b84d31abd53960088019010d41460329050a9c7447c84e82c722b9538694084b0a9bf4794a6b8d70a9bb138462754dba116442c164907ea9b3112422a9192a9af479426f84cb1b1120be2cd8875105d535624690aca9970b1c8ac5077a0ee0b2487b508b85960b148418299212141ee83d82c50596422a002c1bf027e001405c51c7813a12a406a51a9a35247648e3845320b544061ca8b58a183091c9304d23a9960dec1ca8d228f5f1e4c3d790c0a01f403c88082a5052e454a31cc639051934366868381165d343e687838116614bae3c992eb0d61534e30c86569f8f3f5414e8fc695c72b8c60e837d181553465ed8be706fe2f5aa67cc37183a0dfc6054d2797b62b6c1cb8be697432e8469354cd8486044a883d107261d532e6aa83831a1952ee6128c0f06fe3142753cea709aa4bde2758c3aa20f4bdca5d4ec7812a3b1a83dd107059241ea841c2cb058a420a7e4c2c51f91403e8078fff053241a2a64d081052e421a802d0051f8a3fc61648ff0a00b44e41639004a2733f1c14c8fd4853f420414f9076a20344e414f9100a98f47dc95554c595c630dc1cb8c1ca9870e541c18c7c9fdf530ca629001053a3fbaa62c2a3052a4042a61c2a705360a8488150238c724962170c63905c24962802d02305324012a60c6c70dd9401ea6090391fe60a6480354c1a982447c14f90f8a9830a5c1529144a97f184c32b54bd861a1572a5cc4d5187552765f1929317b5526e6279293184d402ea4d900b1ff5526e14d82a121fd402e14a900aa927135461654018c9619246bb5315a1be115c7f551aba3560a7c15290f6a357443414b913ea27744ec80b902308aa407289dd13b08b652e2727ce4f207240c422a90349c9f19d422d8459231119d68c6845723390b8e17186749747023c163940095ab2b545d14d5b8f2a393c98a4c8fa35615725d1cd5b29252e0e6478b8307962e8aa1fc011003e0352a17d43f2935354e6a984eb285d1fa630587e8a87f52741cb943ea9771e5435841878466061a690cd2106fa2d5aa5cc45722c552de0ae8358921f0e5c1bf890ea96b08ec989c797262552ce3ca86ad25ee4c3a647c3e1079a323aa58c0c1018e47e23f4c2c70fd14e06106821d022534de380853695ab356c119822d15a92e8669b83cf07ca2e8269bcd37079a2f3a6d4d3811b5213546c5549ba936249aa57c215043a02a48fb54ad89a62a62a55c05d050523463c288d0a8ef16f43809238a6cf51dc9b34cf58b4a33d2a54c4d11b110cce19990ee975716245d554a7914a1d229ccd399065e46dc8e6844d20c152960a792948877017421d54a3807a020aa50c011003e033a760c6c91d81527e0f8852303d55276a1f837f1221526e511837d13ed526627584d5168d349e5d68d2707b2355aa11d4230b0504d609a8b9aa92f1b5418751e181d6130a6adc23b045e08d45674d298c6e10fa5d7cd5b175e0f646944d519766162c6a8490da92e47840ad83971219525e4e88a230722244aa4aca1109962832a49cb2f04522eb2a48c5990b2235aaa47c099012e089a07bc00b001a03da542ca8709a62a12185c12d07560c2aa46c069088550de3808431286e14eaa45c3f7069d522627a85388ceb19d415f54878146089aa3ad1f728ea0092a42c33b0789520e0e680d4a903) (ReplayFast.packedGroup 6 0x21cc2ae851f1eaa1ee425044f38c664fa411382430aba53d490b44a188ae1af46fb447f812e1dbc250851f197a11fc6db44a18b6e18cc31d8dbd0f0111ee2f98479087d092605085bb0b7a138c560866f0b7a16ec2df8d790b72364c04b810b24a21204860801d281232f497c85f50c6614242798f548143025c08585bb0b6e16e433782490ca636e4250847b09020034050842d1eaa36dc2a784c71b5a175c6b584e3158e08fc2da454f8b7616dc2dc876b0ee61a74a74854f1ad613846d044a18942194c04b8f550492042c2df85bb0b72193c2a48d811b4213bc56380eb0c5d193e32984a1049219bc20d8549012e3d5408585bf0b7616e45258d811c3a1a746e086330c9e15346ff4dc18b7216ec52586031b6e16ec2db85b9188e19642a9872d16a21b6441d83811a3d36e632982490cde025c0858217014a120424184a11eaa18bc34e84c7087a36c62a586588c5f533c31784c68ca7142c124866f1b72194c0528483042e08540858daf098e10f46d84db98b7209242eb85bb041e16fc6c0820d0a1636bc263843d0cde042c6d8c5230a9619642794daf8ef212ec2a346538a16194a6d6c543097a089a329c873049219bc253865290ab019477146538b7616e492884810142194c71984950a9235aa329c60d1c861e9c4188653092a00d421246538b6e36bc11385430892388a279c09710e63ea473b8e430f4e20c49178485092a494471e42498a92092223fc4571b59092623f8873021619bc70985a70ade15b420d85bf0b6e16e4291854d0a9616a43298e4310b221546dc86ab1b8237646d88ddf145a13cc70e82489bbf36c42db84951c0a48b42a08e1d245252826eccdc10cde384c439810b0b4e11fc2a6854b0ca6390c3d388311b7216a491784950892115c97192291c4609f46ef4dc190e6194c72187a7106216a4291847f012e19bc70985a70b6e36f473b922f092a112422b8e3d1eda37dc2a18f5a9b73042c34046538b52152c2a6847f1c2615bc2b685690cde025c0858fa91bb236e432994690c6637fa6dcc41b1bb236e42db8dc1049303e41244dd98a8211247b242498d3a09246ff4dc19b721aec6ec447f8216025c3378e130b4e15b420d85b708fe495c6e0801f092a38f46d78e269c27169c2b6866f0836025c08585bf0b6e16e42a4851f1eaa36dc7098a371b82387491694d68493150c25e82489c2715b42a4851f1b6e025c7aa866f0836042c2db85b91c2628b4713c681245a3876318870f0c05384e337810b09c61a042b685490a3e36dc04b8f550a961534337841b02161a746ec876925c637fea7891309bb31a742db85b9240a1e0438785410c0648a447b4dc18b7e16e42a48d5c907b0b649f94097907a370443985bb0b7a16e46ff84a908aa113c22d8f351bb2106401e80651c263d2429e8cc51bf617e431b920d01d6025c04180250aae141c6c94e1388b637642278e5d1e6937fe6e0883d1bfe12c4242887308aa387479d8189107e1e9c721850b1e9137fe22a88731b8220f470e844f1e6a37fc22d8dd89bff129c7a78db7090a16ec2dc8dff1e92390c42d88750b3a06fc7b84dff80ca16ec2db85bd0b7214f46628dfb0bea11cc25e8d930a1204ac2ab800f1bfd20f66e08485095a12ac25188730b7616e4293850d107a216c7218e331f4a3dec7378189037e20fc43b859c907b16fc2dd85bd0b7220f47328e2708d63e0c0468e13267a3ab490993191b0215246bc4e6590ea20f42dd85b903123dfca878e649f5f19bc3014f89855632b27c2c6b90f013e0e2df85bb012a19a423844c58d3a1312159c08f0565370622a844f0216116c6e08f351bb221cc72e8f490a26331272ec6c71c86215c45192f91cba37b61988f409b8310b490f94091b8200246f6410b8c3a042a6f6c50d1bd93a4603280869003010c4004e7d897a52326dfc2a32849218602291c68dcb027402280d089f712a4234c09d01a106262df85bb1cf9042e43985f10bde17ac30285e90b7616dc2de861308d2115c22a84491bee36f47b6936b27d2019465e853d1f521b1c27d87a710621ee437280eb021610949178027006a39dc71e81891b7d042e6de8485092a124c2438e3d1f663e0c085856f24a11ee62de86c70b7613ec43087cf0302064c73b80390f711b96a5180831c7a009c24a842488d3184c7aa844f1e6a116c6ec84690bd232f429e8f490a9a181470e80651dc63a4401986c70b7616f427d886110ae1fbc45186e51ee34be472e4ee38082021a234c5e9197a15349b580651b6e17c42f78469294603ac05f823f24b911a62f48cbd0a7a3d249b593e91b6e16dc7b885bd0d8e16ec27d885b107a17ac2df848509523cec9098f1308d219a47714f71821a00f4067827d032a523a085c10b1f093d6e01e9251097a02742b782270216033a721c6c70b7616f427d41898132523c0c4810b294537fe12380829b7f0094085812090e721cca8b8f5b08aa3eba439c8732a2e3d6a439c873090a36fc2db845708aa112424a8493090e37fc7df8f711c863ee47c48633197a19bc76c85410ada48b434055178c3a21cc242921f0a3e390c24b8fb8aa2b1874a045513812e027490655118d56543607c82f29f5f184c7df4eb18546227273ec09108d521cea868e7d10e63d6c01c845708aa11246ff8fbf1ee218cc0328cbd0a7a3ebc27e87a71062)) (q (ReplayFast.packedGroup 6 0x80c6bd93db0a9a152c5a38d8b070a4ff468c40978b72080c2df85bd1af615342dc82030b7e16f46bd8097168e09146c58f6f070a3462122c5b9040616fc2de854b1af5088e461874a8407025c101872908f60924122876b0ece1da42dc850f0a42088c9db857f239e106c23c8215042e186c23f854d0f72180c12a825914aa28641b8890e88ff16e423d8ba10b7a2f1c37b8d9e88f7092466f82030f3a025c2d086ad172d092623f82490a92155c23d42498b72092223fc20308fe16ec2de85b91b261e6c6cb447f8a92080c04b85bb0b721ca46d142458406025c36a824508fe1e6c2a487690b7616f46cb85bd0b76353423d837f2682347223fc5b9048a09262dd8203012e16f46c98729097d091604b86d304061dac3b3822308e611fc9db91cf0bda193c04b86f50b7a16e41228d9f1aca2f1c679859907d60fd47944245812e1bc437a85b90a9a149412283f517423c6c2498f28848b2cf467483911ae5088e26085d72419080e23f8203048a025c2dd85b90446292c12484a1087a13cc39c44a18b7616e412282230406025c7b78d1f09421bd43788cf706f2368a250c2450406088c2dd85b9094209245258a4d012e1a84263821d01d62b1c2718d6b08ea180c389939e8943025c31086150ad1092612285b90b76088c5258a4d0406025c32982490942130436986a08493091411185bb0b72080c04b824909e71bc425fc54d1b4613cc5a84249848a088c32985b90b76292c52686a10b72088c12285bb040610f45258a4d012e48340758ac709c613bc6b58da10c361412111c2030446140c1244223840609142398573042e12fc67882228ae711cc23c8203012e1ee42b986d10c8e1d7e2f886888c8f1ce404b4573840616dc281857f042a08646d787810a82131a101c2450b7a16e46cf8203048a16e42de85730c8e366a356c4790c361a02323c5bb0b7216f46c9864708e613846b246478b7616e42de8d930d5a025a2b9c203048a16e42de8a43148a16ec6c980970c3615cc5e3942b03521d7c43986470be6025c45fc61b0d1121ce2dd85b90b7a364c107823f259e2b0c2718d648ebf18bc30184790b01191e974935a8ae7080c12285b90b7a15cc32386f7a81e16f42dc85bb1b26025c79485991aca11cc356c50f0491191e2dc85bd012e09142dd8d930d3a06dc356861b0406290c5229319263611e42898602840709142dc85bd0b76364c2d48d9f178e080c2b9c3ed1959080e04b82450b7216f42dd8d930b52191c5e385a71aca367c2c286e10ebe080c3ac874d11821f649df8ac301d615ca356c5bd0b722f1c6cf85bb1b2616dc37a86cf29fa33cc92083eb07ea36d2323c2450b7a16e42dd8d930b4e35946cf80970b0a1b843af87591b3613a43a48ac3117e03ac44d88731882191c6ce86f7249d191e3b187590c8e1ab2122c24508ff148404b42458a92176412285bb0b7a29bc23f8d4c94df176412292f50b7a337c53784e31a762ce42aa83971acd29be2de8aa914de15541cb8ac488f716ec2de847b1a9928b60d987410781230e461882723d915ce34e920d0c36129c5f9422381d6088c10e85b70f0215cc20c843d012e16e4516861b0c5d15ce2a38573098128b651684e311ed21ce90686530d3a519a3dcc6a5087a131a2b4c56908aa113c79a47398836186c7d746538c36025a327c79d249d06b60d680248baf085c25e85828a5b08fc93045058cfa180a262c66f0901128626084c30ef208742a342498af615f43b98b148217032425840a183664d1a04bc2490b7616e404b80a10a9a152c29640a18492025c2df85b9014215342a58b470942362a050c10b0142092404b85b9098a4834260821701d6106429e864f0afa23dc2d384e31459131608580a1012e1dcc34e85030af6169ca3340978b7a16e412480a10b7e35ec9098ccf0b76364c04b810b098a483426080eb01de03cc561844509c617cc3198d650b4e4c6469a82c31f123bda262c5bd0b72290c2df8d7b0b76364c52287730d3a1a846cd850509c215ec2d38d64849315542a480a1049216842dd85bd098a16b46b144c58b7a16ec2df8d7909c2138c6ca84c5158109262a482490142175c5cb8f6a8baf15242df85bd0bad193e260920d0a7a10f410b85830c5f1ce439e86028adf1a7490640a18142042c5f940a18b7a16e42df80a108e615bc6bd85550b7a16fc2dc8d7b0baf351c6bf85570b6b0e5c5a2456f8a9215bc05084730b7e16e42a58d8a8adf02842a485b908e616fc2a68b4709430e6461d40a1814209242a484a08ad33db42248f548a9f18345a744a18b7616e425080a104921534296cb510b7216ec6d184f38732311a25dc0eb098d1286050854b049316ec2de85b91b2635341248d950f3a1764122847f96960e5c2aa8d96849316f42dd85b91b2635341248d970aae11ee1cb8b4a849316ec2dc85bd1b260e942778ac0814316ec2de85b90142092423d85ad1b2511ee2df85bd0b72168c2398d7a849302842df85bb0b7a092423d85a11ac635e427084e31b2a48a4560447b8b7e16f42dc8d651af613842718d9b24522b0a124c0a10b7616f42dc82491aca16846b142498142106c04b810b0b7e16dc2de85b9049215a42b6856f08f616846bd8a43097a12ec2718ac308fe13cc7d484a109c2366a250c5bd0b72290c08585b7094253d429644a1812e) (ReplayFast.packedGroup 6 0x75c0da4a6f894e483252ac3d926cd0fe61fc83b324dd290e1b789978c761c5c65e4917879e4bb248ac63b0e1632f2487c4d319f523461c48377181119ae335866d0f010e461c88bf491870f8453c487397062eba438c5eb2809057e0f1815e906712a4a0b40bb812202ea414ca8106fe29fa3fbc4a7249d1fce075856e8fbf532c88d47b98706334a3dbc23928951eb638b91148cf71cfc1e240a7814e19ec15f47a98f9a00023d2c0ad0f411dbea408538838f066c1ec81c68ebf164454f47458bea17b432c46f78b8a4dfa378c6d906251bb6363811b27e11b961d583128db7183c66846d385b221c441446cd842a0f02356c78b033a16446fa46558e220dba329c78725d9193e25486e48c8f0aec04f94868c87245c48a80248c4b047c36642618c1609822dbc11f0fe516d68c69189089e461a2b9c495091e3dd22b4c5ff0ebd14be67384b08a33146465283cf191914661f183cb1a6114161ca911089432d741c98d5888ff17cc2f58654868b17e42f8865485f317f42f78680855f095c9b742798e1a0db212fd38703d5013e02786250859060e2508e8f080e1464157825f03063b5401982f91cb609e478193ed067215cc6334279869a101c190834504f2319a17cc4a11d1e060c0198ed5055e097c28c834d080a101c6818f03068a09e418c8c6684f3093417c82f704ee09e44cb8eb6868b101c2048c5b05ee31720c1c2af04be146425084051c36060c13d93e71e063b841d193ef1e310abe28c84a10eee1dbc1088219080e1024282852f1e32386c13d81e327ce15a477082ab171211fca088f4d0b021764663858b1991097e20385b504be3c0c1ae834c84bf0c5428c84a11d1e0d341268405080e1024a0581831e8e00cc20a85b71cb60cf4a0c83451e321b0c2fd8f59052a0af4307825f1dc21f943f588950c86191c1578c608c8f0f3c1bf86e68c870c542038c7d079a0f3c5bc86e7029e507c57a45b7880e0c542b985b597ae1284747834d081216d22b9c4a11d1e0d3420485730b6b0a6417586bd1ea515ce203840528163d1c20a84a11d1e0d340c180331daa046c126840904be1f943d0827917a5146628c834d080a10242b48c5f04ee2f622b4c34d0a5e060c1ae8f028a5f128474780ab27ea3aea28cc407080a1284747834d052a301a282c4a11d1e0b1429744a189423c0c1a6835d0a3210142038505180e2f5c155852fa7ea3b8228cc34d080e10242508f0306ba2fac282c34d05360a746eb92791ea512861a68405080e502c0c18dc5174a3d1c76a8f591cb6105408d8031066212847188dd68943093402a8185260d11fe70d886104f511ee39592fe886f1a5ca29430380961fda127ce310225016629780591ea10386127808f0f41016602c8c911d51016618185730b8e14146f980e100b212846458f6904e63e547c085c10b8e12d435e8ca709d632a202cc5191ea201641398f8080b314647a880590c1e14947dd40599c7214146f985191ea2014c7b484370a4a01647dd44378a4e39d202cc47f01c200cc13187eb112a1fb43e687e510ae1fd40488411049636ec2e085b70b8e11ec19c87a917164f7409f86ed0db6016c02c8f2b045206e43d687df10fa205446883850fe63c449658b5f24fe3e9c77a84ff075210dc69945199c7200cc070861104c61fb441985171f02146421245058a0a3e042b482731ea114162828fbb0c1e38e42da84a1052e3b4c31a86430ad23d42321c6170c431af432b45b58122104c310803301c2092c13185690fca1fb47a887a10f7611ec73a811d0c2e16d405d8485247d141628286218b8a171c02a80571cad141671c85050a323e042458f948a33121470445059c7218847c08e851dea023c2b48f510a323e9c20a85048c4338e420980910ad23d44282c62108f61412310c03301c2092c3d287b7017616d607d8f9481c303842b9c52f1ea115a62e285c708b2113400382451ed114be2e38f951b66112422b80071ed2322c6f945058a5e39d2070c52501c23bd416383031c7113ce01e810d2a110c0e7ca84f30b8a171c22484571ed237ec6f940e19f763a147c085690a0a038471c80910ce20ce401b847b08fe183c12582210ef60c0c3f28265052a3b4c45d82d9197e0ea400a836d05150c0e7428f810826201c3d0830311763b4c02e80551cf10c0e1d083a906063c42070cfbb0a0a0ce423d85691d0a3e04209847f0c1e026c2b98f110c42201c07083030c4e16d41d087451da5188604d8339006e183c3e387e504ca190c31088291da5190e3078339006e1f9413287c70ae6026c110877b0be6188476982d906da0a32310c03708f60a5c6f99235266115ce04d8339006e3a147c0841308fe183c1258b5f07523e9c16082bb0cbe17cc16c8ed30b6a222c3e387e5245609940db82970ae516d62e285c70c5a10fc7b445058ad239d43388505000e184c35e86850b6a3a1429384b08baf183c79994c08b6b026c0f184ad26623e547a884571be51416321811d0a0a38e22b9d3311be515a679582cb1c7219c425f80070a0b36cc279ceff1ea112fe30986bd0d0511ee08d811908f51286151800688ff1b24363847b9e222d7c7d344798c3a493a124c597045e3402101c1a9048216940f74097812e080c2df85bd0a92155c2aa8d7f0b6a351a122c633087d06b60d881ac812f025c2de85b90b7e))) (q (q (ReplayFast.packedGroup 6 0x1d2637085ef0bfa1d2459c88c10b12293c466891e9183230446492b70215232659c878910fe2294464810b07c60e5c3b28a4e91932ce448f873311921d32466c3970215230659c87890c0217bc2fe85f7120a23044d448c987c6042a124c2491a0208d447f48c5929e230611a8733117b173c455d4a710fd223e1f2810a910f0fb41eb893c8d5b0f9435644c18d1a1302437c5fd090a17bc344485187fa100c03b89c4909b1a4c34a881594722d3c4e247d38b5e251a3d7c2bf07791eae20c841b09851d96399878b0e990ad604882c70cd20ad23a4c5b30d111b3617380848aa3086c3c0427f80761844246827f1bc9145e95284d1117913c6308942689a31c341b544b38fe2071a24ed2071056145a200c1a70779024e0498b54873710041fe839a87b325f4218897a85f30c141b583690ee21b32115c61104c507e634a869314762d3c4e441c78c5a52aa0b5c5850b2e162444341638832106c8f0410b944e05ac50d878902c62504268810b038e2ce450b858904561d240fc88c0845713440b58a1b0216071c0b189411672285c2c48417083a1b84298815102ba244c4e88235065633e20fcc8850b95071e0e381f8821707e40858a1f02d6286c0b18941082e106c5cb8a1109b623ac06485b3096107e60858a1f02d607e45cb947c83f305ac50d8a0d0216287c0b1894103f22ce450b841b172e4ea450841f982d6286c50685930216287c03b89b903f208ac0558b9714224c94231884d108a1272115c16b1436164c3c485cb02d6286c2c9810b143e1e240b1894109a201dc4dc887d10fe212c45293250e9e28441e38b47042e083ca4f41f982c625042d48a16838f058c4bb410b82d6286c0858585038e07e403b89b90d2a1eba085c6ab02d6286c0b189411672285c2c481c7082e106c08582f883f3106420d84d91715071e03b89b90d2a23ac11c84f125d505ae0b18941162a058c4a085af02c6250466d82f882c7134403b89b90806071c0b58a2316a21e1411584b31436058c0fc88c5102a4da44d041f98b7616fc50b8cdf1421058e2598a1b02c608a448981f90aa2284a0fcc16303f21d940b58a230f0a08ac03b89b9080613445a8841d083627fc0508a170b76223c432943882c7134420e841b13fe028450b819d02d6288c3c28b5100ee26e4201822b0b7623242598a1b07b21f740b18a1302ca2de20b1c419083a0c342a889e902c6244a3b2c41d083627fc0508a170b220674268816b14461e145a880771372100c0e3822b0b76224440d932d0eca200c44687d3090a10645088b97143e478447594fb0f5649aa268c41b083a1cd45ae44b3845605ac511878516a201dc4dc8403083610742dc822f0b2e173c43e888511224f0c5ae422b80ee26e420c841b0d1a1a5c2608a1082d70f642aa8a1b0f1208ac50b854b142601dc4dc8403119a05940b5891313d21c3495d933887b301dc4dc8419083603740718b8b11d508ae2a58a130aaa286c2cb8789038e01dc4dc84030832106c20e80a10b4e27fc2bd816d03361dcc10b84c91422038c2ac88cf1225071e17c83d9172e284425981c711d616849de41c7883a106c17c8b97142212cc05089ff00ee26e40718a0d0b3208ac05984d1038d0f6617c841908362d1450d822f0f1228342cc80771372106c20e8a1128fa174443e887f109622949928a1701420f644ff44b3942e28342cc8077137212cc23188ab10de2144a4a9324972f106420d8b44971747845084077a6ca0b9c03b47d7819e1f5c4ad4b898b522ce214fc29f054a53225c1c419083a058c0b289f312a70c34522488791b22ce447a48478cae3e8a3ebca590b1629423e2cfcb1f923f1216ac693110d033e06785910b2e2932067c9530b12253a03bcb4f14221f1403b89ff141a107420d80a1142e118c47584d11706033c856407780ee289a067c0210026034203bc7d705aa286c4758b4f14221f1450684d100ee00840098cdb1282033c059859921651f5e16a8a1b11d61f145068a270fae08ac2d789408faf16145a78a1109a2037c42389410166071e3eb81c6908f16145a78a1109a2040450b846325fa21bc4238b88838f02cc0e34b5188321074381870113d20c3450942d585aa1e2451342d591d62d3c50887c5141a134416a858504722e2c5a885d0971723ac3e28b8314192e2624e8b83816a26823e2c0770f8a286c5c182d591d62d3c50884db05a92d4644187c126e10b5611c8417083a2684513878916a221fc45282d512822ce450b85890e664b5c3a483e90dc227440ae853085ab165c16a4b51a4fa4eac5a84b83969e284447580770f8a286c26d85851342289c16a89778b6625022c1c30506a10b5611c87890ba221fc06b841b083a0fb4a7d82d5273a066450b87310b051f162d685a593b6008420b80130836033425841018b4a2ce203bc977169e284450f869311d6037c513878700ee040450d8b830f8901de03b88ea87b30f649764b8384622de62ab8912969f1aa45a74b5d93fe1ccc0508a168203037c26e823902021f0444192691e4e49f42c28b51942e2ce44a0475788621d5c9a24b4f8832106c07a84c89697085410681ee968f106420d869d09912d1634e84c0967306a40b64b1593b64d92562c0f524212b06182827895531c341b592bf28dd072e0e58358953f08f49c24a79847a515a0dac00f001a) (ReplayFast.packedGroup 6 0x8c08583930142264406a8555130903560b6895e8143037408583890726038c05089b113a6058c20c841b00461eac10e842104ea035440e87ff09820b5a0b1c7950451035641180d513c5028601180210832106c5608305042a087426880a105c61322050c023060a2b0410a8161083a106c0508419061a082411980210bfa28d451e8163128e0fbc3d7416387fa06746fe40e3969e25ea06ec10b07120e4c1be80dd169e038c06f897a81c7042c1be839312de042c1be83930712037407188dd05ce1064011830509a2060420b801302c63a8c7d141638bde17dc32b40e382160e4c1c4896a81bb133407180d9004600842fe84190836037406f89b1137e2b0418284f881c7133406c8023004217f420c841b02c623844718ac1060a038c27cc21509921dcc999416382c6258c071c0e312f50b8e3b982e30789133620c841b1366037407188e523c227b2210c70d06dd10363c485ce87ff4aec4b983050a2d0fd629c81ff0ac90f6648b92db256d07de0fb91ee8623420c83b42d589b20b52124c78f1239033e42b88a32981008e067802313c6297c1c7899081ff03fc2758a5c84532e5c4ec4023819e008c48641f9871a0e640ad4023819e008c08580d587be0f8c4cc40238216033c30085ef0dfa155c00991fd0046106c20e80d501422e2418883f5221e27544ee893681ab18042f780cf0dfa105c20e80d50b0a1f5c0a8853081ab4a4c52b838b13a9033e067855701a905b63c494f9249a51ca07fc4d3172e28f206ac0ff01aa297a080c69724a5035606a899081ff0404067854d0bde17dc3c480ff171207e44c689810b1219640b6822912bd05b620c841b02da092443e85cb09a647844bd424992fa006c009884b10c6058c4bd83d909a650dc9a4869312c61b344c442298f1223749d38889104e53e408541f99712033c2a6815701aa291c52785890f12042c95b887d1106212c44d81f914b608f400d801308320dec4fb920f010a48a451d84d308624d2436689c883f3192427581f90d6503fe07f892d01aa255a07fc88f019e055c2a681010452092407f898101aa293a124c417083a14c42f785fd0b4e1a22114c5970f1208bc2e78881115a106c20e86e10a42340439887330af6290452789810c964eea080c10114ad05b620b84191f4504064c280d5872a042a067c0cf01aa248c4668a5681ab05b406a810126c908262de85bb1481040620c841b172e082412488d911e204042d789db0a9223d4476822911e509263ce8b970832106ca3d93bd263e251c4a185a10a92132c4a791c3129108265cb86010046006c2f780210bfa17dc00984190836082447f89190a9204042d789db1236247c32182298862118c2c691c4841303e45cb801b081a105c009841908361074041854904121f4c4a38a3311a61694080815d00ea28a451a858d20ae418c8278fe92086119c23284f909ee10cc21a803908421f82104c41900ea135c1048431209508262a4841b129204042d789db148228ac231858d20ad05b606a801b082e004c20c841b083a24a452f895b020205742d78a510a621b842a48a4902da29745cb947b13b628f447e8083146210c403a8463209105b6380841908361e343228723116622c4434889b287a28f45a789cd2772478447e40d5819e035452c816d10de28c20b6c5ad07fe16949b240d5819e21bc06a892314ae28bc10488f9118a27140b18a3901c61a5c0b64209849205b44268a53172e28e434b88c5138905b63c282291706214420c841b083a082452685a702da15ec0cc82150ee21cc42a39477148908263c282291706214420c841d0b761ccc0ce8209279e22444f9870112a5092606f80dd102903560db80210026092406a80cd0b5a0ffe9de9364849317bc2fe841708361a242d684b0819f092406785970f1208bc2e78889104e4b0408540ff8b2e1e241179274819f09243c480cf0046006c0108417002610741ff88ff02ba14c42c285b30b52190c48f873301fe246426684630b9621f4425886b264a4cb4485820119aa24943a482e711a91d263c485cb10fe21148fa890681ff2d3c4858403124e17242dc8419083610742ae84df061a172c488887d11061c0c3e0888d0d1a132406c80eb11aa08e407f80b5120d0ffe1ff8749148e106420e830d285d1d262e485330ab90ffe20c841d07fe0c342e4855c87ff0e641c2896e849324a452f85c9083210741c294bd13f5033e0678a5f12520e644c840cf8dc21d2429080cf07fe01dc3b28931083610741f2859704920e5c39887330af6247a3b2c41b083a255c1f2859704921cc4399857b149d0ffe3a48521019e1b842e4841b083a0ffc2bd87d702164adc43f88a51182255c52783e50ec92306460839711fd23061f28765072e247a1ffc5c907fe05b43eb86e10e6209244478930910f106420e897d061a25ba1ffc7730e621dc43c485b90832106c20e8199042a085c2a384c907fe165c47f8957126a25244a382350806059438088c087ff1cc4370824902160f9447f839712ad033e37088870f1217242dc8419083610742cb80cf11fe255c050816d0af608d449e8199042a085c3b887310ee60ffc2648547128e25240b28701118224d4462c39700ed230634b8dcc910f1e2420d841d11820fb444388ff01422312460c41b083a092439887330af6293c4a78c83123d)) (q (ReplayFast.packedGroup 6 0x282420089588c03071406c82530bfe095c4c7860104ee27e41e08a090556441414c84bf22b918064c7860111f6071412985ff04aa095c87c913d058e421408684bf200d180606c82d11d2917f62de85bb147d17de3c588232582235a0e4c25904a607241718133274517be04b8f208b9f1e7498f45cb81b20b4417445a5835216a49934517897614ba0e2c517038a0364168892f05d20364168947b05d5145e28b80d905a2096412a899f135e25744ce89ab0f160f3c985881d0ffe133417485a525ce269491485cb0f5a0dec4cd45cb803217e422245a58ffe036412c801904aa17e413b899b0f5a169473189a5088a48a22d2c25904aa036413b899b135616e416993c30dfe0daa2b2ca090b12280a1abc23d18d10bbe12c825523da4c2c119898305de24820e2c517036e49944d7856504b2094c4cf899d13561e2c96087350336165c412881d103e1f6440988a5038a0d5c9654565935e145c0db926501b20b4412c8253133e26743c592c10e6a209440e881f0fb2204c45292cb099a0ba49de858525620d5e3a68133064a1b841ab89948a2f26bc12c8257077a069c497851707ca267a28bc25904ae0ef40d380dd133e269c497841d8b220f6611687e28783096412a8257077e0ef43b8943a861b24ec05888e685df0dec95289f0855f2404952896c81b3036428b830d055e0bbc2b284db11b50bbe17782e712f213644c342af861a145c06c83d911b60b9c07482af12ba25d44c3868d0ee608ec1e089710796441a1e0c0dd078210744bf83c71256162c9ab43d987b2145c4ba43d98b4a036428b830d2a220e842b280df0b960f6411c93128b970e843cb825504ae1a7c172895d042e083c1e59357261a161405580b1125607c40f6815d07e5169628b80d90b4a0f1c1e089708b4b036428b830d0aca4c2c412888512e203744bf8f27131d15961778978861b145c18689828a2f13342b286bd0a2d159606c84cd05ce0c34177856511ee134c477456581b20bbc276830d09ae28da28bc4f904a60954a7344f984a6095414e82a321fd13362f885ff0d05107612c825724650c3606c8569061a03a4157876b263d106e4cf8a2507ae27f21ecc9ad143a0f2c503430d81b215a418682f28783096412b83bd077e085c3b982ae861b095412b869f0f3a0b94107931c85df03d435482ae81b315a420e89c313960f044e080dd05de0fcc1ec85ab035226dc3c5841b061a47b4412888501b205740f6823f274e237a20ec3d90be217fc20e43c187b2272c2f885ff078216244e1841d93b61a0a1e0c9cb136e106c1e043d99266272c17783f701ba27044db841b0b220f063f1830d936e08cc11d83d91211036605582ef083626dc4e5878b01b224cc1fb822d01ba1d7c4e040d9936e272c3c585f10bfe1a0c25480ab083603244ed88df1386208c41287c326e226f434e920d01b213b498642ef803e004420e82ef019a0c34a1f42ef936e1074499822d0836264c1e082ef11be1af40589099213a133422a89cb212e1e2c3af84ab1382426c2cb89c309ae337c4de44cd93261074499841b0782237c058909909c626ea1e0c41d1266106c4c982530be217fc18689bb0d0a02dc35e907909822582186c30d13860f044e5430d936e1074499822d083617c42ff830d13961a0c3f193bd0b4627021e0c41b136e4c2c40f88a50f2e1074499825904ae165c06a83c10e620efa20ec41b1326094c2f885ff04aa0ba44e584bf0d0615a435c80c913b625844e190070212130420e92cf14de27042c4911c883b17fc20e85f10d0615a44ed89c309a626f2260c2550992421414c909c883b0ba420d825304aa130488d9141021a107481a44c984aa095c163913d05324572260c41b1326094c12b87df0836426225cd4cb2131107614b89608837264c4db83e31395106612c825323464474191916e882f1e1c3a543ff84b2094c1fec15706a90f662ab89c281bb06cc06e43c1936a24cc4e5822d079a1cd49b0430d8b0a0e944e38557072e24220a6c013048605349ae93b5017e044a171c7530eaa1d4216bc4311096218c25c876127290b0e009810d28bd08a629e85e684131dd49c2416d87820ef433c8f1282d70b6417541638e4a1ca43c0410b8bce265c99c41018e12190207fc0430109038e84c919b037e434a06ec25904ae1d041e240d58b2e1d3a050c17d0e2e44c203bc6130d01008e11f949e80431a5c4274013804615640108013004615544914021821608ec0098023004201dc4c8892901fe0e1c1bd931313c627ec1e581711582282a03bc10b0476106420d83e326264a4c27684d302d6165c2c491e1128e2e2451a40218026008c2ac89068037164c1ec401381aa004c050810b04660e4c4c2897309d600844c840138216004c1c98984802708d420c801b06b6004c0c0810b07261e5c4c4888724524a3c08082e712c5006e00d810a80430f3c989401b86fa0e4c4b74013804202842fe80770586006c00981810106105c20c80dd12e623744b1895f00ea0aac80c90170892503206ec07705da4af495d801b0026060404186bd1fdd01de00d80130302020c20c8b4f00ee0df41c9928f110e237426b843100ea412a06ac55500450286085837d072625bc0858389072625ac050810b07260604011830509a20e841ff88dd0bde105c2fb801308320b9c75188468143) (q (ReplayFast.packedGroup 6 0x1e169498c2081e703cc0124783847a08540f580bf018a154a1abc5a903520d5a3b2d3f324264f6a3aac11b0a011d4e06e897481330264a4147518f0e4b5a0a6c7790ed61cba0a1c143029918be31b94ea819716cc0d481f708e6032c2584013802618ba0d6c0130359097e009825e8e9f004c9c3474d802653d20d2c01303491d2e009934a8ca3004c32847498026517a39ac013298d1c8e00994b08dff004ca5746e5802651d2350c0130d411b6e00988c68d9b004c9d946b380264ed2351c01326211a5e00991708ca7004c923460380261a8a061c013018517de00987828be3004c953455b802647e22a9c01323ed05de0098176804b004c01244f98026180a155c4a71c0505062d48a7881bb036416882e9003217dc06e80d905a2050417540dd81aa0f1c1f780dd125e26bc4d3841d133d050606a814107ed08267e690008343096412a84d08117096412a92a48033006406c825304aa17e4045827704120e0c1bd81a11fde440c27c8a21089e154c65e90fc8413172c1298255041204340d08fee84130684329408b8032096412a92a50b9617dc12985f10bf2095c34b82ab21ee022c104910b0cb2195c2ad89f109a627ac914855319790aae06a83c701b20aac4f289f907de037449c89ef083a279a34bc01904b2095495285f701aa036435982ab058e27944fc83ef01ba1a5a359c25504ae0a5415181a1227d1ab62a687188033068400c469793ce24e435689ee833b0364168825904aa17e412b819c81170a6c04545f781b20b4417480d905a217dc0a082ea8bef0fec06a40198032094c12a80110bed0826129825504ae08222fbc0871fdd082687b829d221906761b4946f042a1dc41e24141833a0504a72419b869a0a747554141833a04340cd81410412194a0a0c6b3033a066c0a08209833a0424359823f01aa1a5c36683f3041217da366c25904a6053c39583548d2f06340ce414184b24ae40a08109031a1a5a0a0c23f02120a7406c825304aa095c87b8ed7055605040c69384828305044fe46b3833a066c12c85f104aa17e432c92a5021a04240c686530d2e192c510837b13e91a5e06c825304aa095c003910d22062a7c155827713c9194e12a825705460a5484382c7227d190e35c86bf0aa308642a8419d847e17e40d0819d0856044c930948d0ad23e8c255852703d918060758a6e8bff182c6df45f7a4be0352115c03b0455159e09686e48acb00cc36d44c98c163ac223cc4a308f107a625781e88983025c735441b812e3d0a20cc0971bcd102e04b8f9887b3025c7c943c1812e3b221dfc0971dd90e9e04b8e9e86c3025c716430d812e3dda177c0971f1d0b8e04b8f9e85a7025c7b040ed80260b4406c80ec800b00c400241f78b4e4d6a0e4c033174507168918fc0834317fc25f419d819215a20cdc19b13be26aa0cdc0d5078e066c4cf823b2616209444289af133a103406e8589134d066e4cf83a101aa0f1c9498585047e03544d783f30b12164c4d389a302ba51620ccc0eb2419050612c825506f613444f240d581b20b4417481410b0a03549de84cc81ab06640a080d50c02071406c819d03420aac0cd84cc834324ec2cb8a04833b24fc2cb8a18833718040cc814106c215a406a841b038a03643c582ef103a1ffc4098e63260228049b48944833305042c2841b0c02071406c82530be217fc12b819b05561cd488285690d06276c2e588670192066484483a7097e1324409898312ea2074205419b8ad2036406a81410b0a0b442f885ff0d06276c50285650352219c17441418ad207140d080d5033627f40a0841b0c02094c2ff819d223a0b1c25f909b234212b48cd8455231506762d8819c834303540cd89fd0282106c30085f10bfe095c8ad86830ad2276c0cec5ab140a280c11d87e28337106c0e280d90bfe095c155915b0ad212ac8ab9159097e11548ae414181aa106c30081c501b2050449f893b05561cd43c5891703ee4d820a0c14101aa106c30081c501b206744fe82ab03364da440c881710261f6440188b929f6194c4748a1d03420efa0cec1c501b21804960881d0ffe207c3fc881326d2067445288250fb20b4c20d860105c61b8406a81c504a6447420c82c70392273a169c1410b4e15a20d0c0eb259e15a20cec14101aa106c0e280d90be217fc7318a01059a1a0c2b49301061905060e28601083603540ce80d9127e253449d873305564bbc0d081411032205c40989551036200c40e85671cc617dc23087f31289067606a841b0c02071406c819d142a280c3c59478833b035420d8601038a0364399819d05a627f415593691032205c40987d91036200c45c94fb0ace194c4748461143a1fcc1dfce63141d0b4e20d83d90c01035620d860104b2095c06e83bd0782069c16980d513de107449c43618982165c1b040d585a6180412c8257077a082c1df87670e62069c06e841b01aa4d84116837b125503563c585850bb20bbc40f88a501aa13064a6858912a103563a780d506c3164452542d38782279c260825904ae0ef40d3943f015624fc30080dd142a16441e089e7041606641df87670e62106c06c840304aa12bc2ec916f22b6450c50c836105a61e243ed44c18836071406c82530bfe095425f897504ee130487c441b8c02071412c825707c60fb420d8401127d18060e2825904ae289430083cb07c2) (ReplayFast.packedGroup 6 0x5499e408d809a09742c285c30b8e064c9f1852e80bb380471b8eda80af1134057404d815e1614026853116be015c141831700ba0c54969832080bb0c5c01c82210ef62d7c1b692e504ba121402e8f171db60d7404684250c2249e4759408d823217142e1882b106a201c3e78301027a1b0c0c094df0a110176110877b16be0db4972841104ba12142e285c30c1a48bc4188895012a3ae402e808d022a14242fa86c30bda1bac38d8658811b097424280951d72093491788350f9e20ac01c87a1027e02340db81bf2662385a04ad22f1056201c08c8094862f08843bd8b5f06da4b9412e84851cfe3954726860d063a0d7418b943324f2392218bc6c90b8a170c4158831100e225477486eb022a1c6c3a285088507015c2c2804d0a6202bc0178283089a371a156c5971b010a0e5af828306620c6c78b428396be0a0c08c844d1ba50a0e156828304ba12143e3882b027a48bc0c28e00855b09742428dd31e2e061418b4283900e09742428251012b1b2404a934c84a3113470040958c1a48bc18b8831070a4f2202bc2210ef61614026853116be0db405784110b86171c72f8f5d1e0a0cc412881190c2a0a0c6ed8057030a10e409e83a10f8e1e840468ce71e7a024404a8e1f29e63b92141c119066202bc9728ebf0c5a01741ae8ee9101247fc14182951c623a4a026c04d055a185672f803700623a4c9258e1e855b00d401c803b1c0e492c724402f855a00e40178dc6855b397c0158dda809b185402688d91d25013630a8e5f0a1e3d2c08d872b015e10442e085c504960cb42ae81811e46488c3e387cb1d7e1fc43f5805d052a01349e087a105a20ab4046933d1dc91856057825d090a236446d88df11ae1844a1988c5106a1f3c39586150a1e08842e085c50ef61574954874503020dbc46e88e19e46045474e833f061d235e395850f0b8217147528e49023615740c0813d0f9620c422488d691bf23643958615062a237c724831b1c963a2246fc32d062a1cac30a83191c96395246dc8db11be0cb41938e5891bf39241948e8c91b71cac2e085c50aba143c0c092230892235c41a87cf0fde236c30882651096237614a8e4c90973c8c000811b1095236e7528e811c91235e12e8485084a1844750486384ba16142e185c729de218a057c8c711ae3a5c057852911b31cac2e085c50aba49e494d40af918e235c74b8f3704ba12142c28f730c1a23642988e6116be48bc1988f07105620c408c86c9100e2254057831691b3183430c88c704ba12142888f6711b2236c2128831112a3844a6087471e3d236e463802f24f2378246cc31526ed235e4638f3704ba1214308803b084a20d43f788d7113a2314730832f0a523dca46bc8c70b0a08842e2877b0b860a541508ec31bc2488c972806306da4a345e448d58c220cb446247bd8bda1ef2469c6350cad233e74384828bb7176c6e5844d1d2523266f088c91e8a11346f448cd8b122db2464c44908a2376a463c5c50b8e091244dc6c70d92226c75248c5a8664d4427848c19b66001a45cc339006e390413293dd0fd6060444a850d0b821714a148e3491372d7c74448638a5e0034723485d8c461b549ef830e909b182401c8424862f48bc01c83168eeb13c43089351286512366c28e4888fb1834963943285ef19c425f425d88fa1704246825d16be34fc3ba8b3d0ab235cc11085c10ef60bda3bac5c104421dec1be836d1a29097623e85c1091a097467485850442084c10d877b10ba05740f781ed1a7e213419f86fb1ae60bde1b6837f1a29097618a848d08fa161412e861b113621746cc87750b82218c17b8d148eeb1dd410d88b399820f12431c2210ef60db217bc5c1194234bc17b88631d11226e42e85c30b8a38ec2e38e03062a1704246847d1ad632842c28d9910c63a6c2b08ea484bb123423e85c10b86171c701885d18660c542e085c3091a11f46b58ca10b0a09746cc8e9b0ac23a945af8511064511f623e848d0b8621bc44d8393112111f623e885c91630434362c03d0d8a021244dcd3d0b123512448cc390b1230c2446c015010911f64468181091a161411085c10426086c2e185c702a24c9c0cb847d007a014c08680d126fa40ec0468e6d1ef23bbc7b1866911220c540008d690f8e481c218846c9123224419683311d422f147d048918b8a171c672843119c5223e1ca8b68911b12342e1858b1a7a22342ac8d6c911b170c1ca8c30910f156432d449f893e4912437cb43167521a62ac8bb890c70974619485d891a17042e1885d1aea35ac2c88bb690bb21445dd8589176921462c585971add213e7d883391d490c8e1908e7f1c920c8c72a43219da23c5c1908eb2909b3bfc29846858bf617b4342484b83823c92246ce09109a12242468f451c1221342488489109521364268f3d09263de2426cf791dfe125c714484b9dfe38ba423c00b0d89206636386c91e961c165af8f0483373e6c0cd4311862244f484282c721f107de38290bc819706a40fb84290195205e35f8f848df319f433f84f88de71be437984f882bf04940af481586620614376480386260c3c19f885c8ff32e542c88cf68fc302c499047df888a3e8a3edc4e70b264d5a3ecc0dd055f096412a82ae81af035ca7d47d781ba25723c6c5ab03521e323e9c6130d051f0e036903c8f5f17dc0f647ab8e9e07b23c6c23f25b1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182c151832d09921fb43e68001037e0c5c77f88b8819f015c02682210eda17042e282130ef60ab417e9267019e376c0cb8525156d033e02680cf0102001c15682fd1d060c8c0df8525053a1dec110827506de00c409c87c70fe2014c1418f3704563c12191c0cf0a4a033c17e8623055a492470f40cf809a0bf47419267055a001c2c282210ef632442988f5d16be0cc41b68f050d9237b44518807019d0c5e77f8e448607113c00340cfa69a0d7406742fd855a01340038e930a4a3acc77f889b1c1604740df8ded06621ea445342ad80ae013400382ad00723a0c17e42ad809a001c02b82ad05fb372c02982f588963a5a156c04d000e182412e8485084a20d43e7841f00ae1614110877b24ce3a0c15682f5010214c417e8b5f1ba60db495a42ad809a3a0c93380070c1209742428425106a1f3c20f85850eda17042e2877b04ea0ab439785310aba2d7c94d805305fa112c78342ad8ef608841b7804d1d06001c304825d090a109441a87cf027206fc0e08283055a0bf608c831b02790ab678094ef1c2d0a0e3bd822106de0d0c42e41398272000408a811902360c5473494971e1908ae1ae81c6819f4ad417a4057809a015c0c785c1017217142ae81570a4e3a0c29480070456033c197827388b23a4a067c04d00ae063c2938529019e001a115c04d000e056c39080cf88b23d7205cc04d0eda1dec046c5290e5d015e109822100e604cc0cb804d000e16142e0821b0b86015c04686fb08b214942af8b1103da07bc19694ef1d250236109822100e6065c58040579722013612e858504421704109821b0b8601342938057032e12b40f6808d017206142af40b9811a161410d804d0a4e084c12e84ad03da128c05c8057118e37846f18dc3045637a2046c58504360134293821304ba12b40f684a30172231c7308e67011a39b40678272845706fc5de40b9809a149c2868e7100ae37bc0c282130442065c12e8585044a086c25681ed1c6a044c7c881bf01f6298202bc04d0a1a015c14192791d49015e12e804d0852109c156850d0a4e149446380b91ee639847b38ec3066200dc02b82950bad02e6115803704b609740268429084e0ab428685270a4a12142c285c10426086c2e384ad09460a0c0f6884f1f623b3c71a8f7d1f22183c14a81bf012212d41328bbf0fda13b43dd80b8845701342868527045639c2156c06325521564043428380ae013412e84a3019e0a0c7188e9a8507015c067828304ba013425682250b82084c2e185c70ac2472c139824f1d690a0e7188ea084e715842c2821b009a149c109825d095a07b411285c10b86171c5de91cb049e1232115c057019e0974026852708523bc2067c25d009a128c25685270a4a231c24280cf1cc239fc7038e6d1cce0cbc30784b50ac20244a60920908d5033e2c2821b009a149c109825d095a07b42518525118e033c0df8f0b1ee63e2c5de8fa0819f391471486c70c1e0ce40678dc880af013477f8057009a149c12e8429118e1614109821b03da08ac13992911d2e12345de8ea084e749e474d422b84e6013202bc0571dfe013202bc057015f1564a0d408d809a149c463825d0b82170c2e38e610946399c7368561096a0ab45de405da40e215c237405784ba01342c2821b0a4e084c0f6825b0a4a10a43bf822504421deca6f8ea306de015c02e835506b20c4c1d482e527a5017602685270a4a17042e18251061e0c8a02bc25d009a109c2fa8620809b17042e2804d0a52144402b8f4b1eba1b1c1158193007e157438d805d25a63a4c307832f0dd6228c40382831d8a02bc3a38f1d03c60232057c04d0456064c01f805d00ae14447a585291eba4b4c749832f0d8e17042e2855d0e36183c37588a3100e0a0c76281b7114e21e412e84850b86171c2cf85611e7a4f8c673405d8b82013411581930b8a157438d852900ae3d742888f4b0d8e02bc12e85c30b8e0c5402e8e930c1e1bac45188a9100e1fbc141833d1e3a1d1c2b28e1f09523d1479e8561096a361a141c2210ef60db478292e51d321892115c04d0a52015c7ae85111e961b1c2e085c31bb608ac141831502ba0174749802d0c1e0a8417e82650e8e1fac2af8f1d112a0cf43758f05070a16da141c04d0a52015c7ae8283065e0c0a141c0571bb601342948f5d0a223d2c14182fd06074b5474942fd805a0a842eb42838456015c6ed804d0a523d742888f4b0d8e17042e287471e3a3844749802d0c1e0a8413287eb112a252a115c0571bb601342948f5d0a223d2c2e085c302a2055c1158e93005a0cbc15085d704a31fe42cb8589172508ae026815725a90176181804c80af017402b80af08923a8202bd27900ba0134294805706063aca02bc05d009a015c13a83030bb5015e0578057089a373a02bc05d015e015c2268dca80af015c0268511015e1864115874726ee18341a0844d1bde374ca60835d1146201c312422b809a02bc1158347089a3752115c61926ee013202bc05d009a0c5402b92d51b9501760268529015e09742428611286620d43f7805d118a08ac18a832f06320c9c78b8f3104a208843bd819302be39141638efd075222bc76e405d84ba12140268529052a0a8402e832f05fa0a0c18b843983260c860868088862f14a402e825d090a14446f78dcf0d8e18d423e871b25590a0e0468dcf1b860b1c6e88deb05b2) (ReplayFast.packedGroup 6 0x1fe611f81a703d91f3e3498d5a8f871bec1fd47af95ea2bc457e843715fd1ea65488a8f06fe2a523c0c3fb28060d523abc4eb0ead1dfe01887cd0f764d4a3bdc12902fd1db61968331226d1d5e2698d1a8e8b183c01b8e248e5719c4a2640bb806602ea382c6c727ad1b66a568a9a8c2f0ce486940af8d7a02bc36c81110c2e50c409146c189aa134c6d5463189aa2efa310c62109aa243a310ccef09d633b230bc6170d8218c431046c18c2e1c1436086570be612fa382c21905fa12fa241c677090515de2bb85508de315e424146d98d7a1b62376ccaf1956319465c802119111bae5fd8bf917e22ffc3ab8a7c8db3221c044405d823606fc018805d0f8e04fa36bc4770af902be02180af010d1b0e0d781ab004919ae54284d709da30ea2a2c5452429194e05284808c8f184c3fb462f8706319a316c3e119c1185635981128bef083c9a745db880e05c404045c7847e063a2e2c14502a603b22e1c24301d202022e0c5c109d6135454384bb187517066278a8909a612ec61e459f8a06169c9db44b38c2250ca246c0ed05c911f60358067010111be088808088630c949a64429839a02021bbc69d241a484ca2a434181460202191c7790c760664221431fa3d62fc40ad837f17e9001e00387c2862f001c3174315800e1eba181c007102d058e003816285fb001c33542ad800e2a7a155c00724310a0e003864684ef001c3784273800e3e1a0d2c007034909c6003948e84bb001c36b424f800e53f2113c00729d9089600392f08443001ca83421b800e404a109c007240906e600386d8831f001c9c2415f800e194a095c007025504f600385f68277001c9c14135800e2782091c007251504860039296823b001c9214117800e0482067c007024502e600387808103001c1134059800e1b5c6834057a4264bca026c0070f86110a017c117037204fa003c5c7005e015c026811d1916001c06780b902750136040813d009a01640f28134827b001c02b80cf005e171c0c78c8b02771124730408180ae013402c85231c0d015e0038039019e00bc02b85c50b86171c224813b1bf602047b9860d245e025441a88311e0e1f3c44a8e3b1ece046c363813d0dd61c6c58f413b8b8e17140178dfb019e001c224804d00b2170c24382ab1ebd033e05c813b019e39b209dc13b0c2600bc93c8ea1052a3b2c31a8620819f013402c850b1f22046c017813b24f2033c750413b9182001a067c0070c22015c02680590b82170c4628da7090a0c7a029c2770275001e0af802f00a63cdc0268059044a170410985c71e8a033c79e84b504360884257844f218e001c12786131d26195c31a8ebf052a4bdc61e4251a7fe3942110c21b1e8a171c2e091e4843700bc0298f371e8a1af418140cf809a2d6c02c402f809a0164290804d00b2147c02680590a4600bc110876d0b821714109877b032e1574128872e805f00bc02b804d00b208843b685c10b8a084c3bd802d05420204291851f0a16065c2ae871b0e5e231c067860f279a206436382ac805f00bc6e5804d00b2147c7498273000e231c2268e96805f020402680590eda1dec12e851f0a16148c01782710e5e1864463821b05360a0c18a8eda85070bf41418e5e85fb0a6c3bd876d0e5e186438d82fd1d7e0c5695f862085fb183440a82ad889a3d9a10dc0810ef61db4138872f118e1c6c156804d00b2148c28f802f0a16086c02b85c50b8e2b9c57280cf086239847b38f370c1a1bb217aca71072a29a2156c04d00b2148c28f825d030a3a0c72f88c705071134730425d81021db43bd825d0e5e09c610d8b0084bb013402c851f04a3231c464422b8676487210dc04d00b2148c94d415f809a147c02c4139801633aa09ac5c10b863c52067ce011eba11347b9405780ae033c18a921c822b002c92c40cf80ae3a0c1988007062a02041388f5d164a11647004057809a0164040852300ad02e6026852300b10206026852100b1015e02b8eb30662392202bc32d065e39fa026c04d01722c7c02b404d80ae06042e0804d0ef61db45968057009a063c0c2800701020a7429280cf06ee045409a80530272383c79b4139809a001c12e84850c12231417a4135809a001c12e84851bb6372c30488c4822b015c067804d01020d74292877b044209d41b78007031e06142e285c7022a376c6e983430daa0c3c00b844b0882378208ac057030217042e2855d0082188c37d91fc819f1494026800701020a7402b818f030a033c08a8e931bb6182c44e80530fca12cc79b4115819e0454026800701020a7402b818f030a09742428609109a23144158dcb0fe2014c0e38e96822b14940268007031e0cb477940cf8a4a1dec110804d010209d41b7818f00ae1614109821b10c607bc06783890269033e2c282130436149443181ef0ef60884026808104ea0dbc02b81810b8217142e1855d0df6094466b4057809a015c784877b0442013402b808104ea0dbc00380cf0532182c44e832d27ba1fb408a87cd1cd23a7442586d511c1015e0268007019e182c12e84850b0a04e4151805702660cb475e8531118a1c1202bc0cf00ae01340c7811d04560c541978327063238047228f171e62064c0af422b809a001c06782a302721dec3b6872f0c16097424285c10b8623147ae872102b6055c0ae8ad716a6162c5ac4139809a149c0c78007019e)) (q (ReplayFast.packedGroup 6 0x48a4701924107ee0fcc0a785a90f550a0e2a6801e828b0b9c00f807d051601fc084810d02220a0c37f89770a7e020401293eb0306051413d857301021df440a4283a7ea0a0a00fc1110d7e1ae417382bd04aa4f1c9f99337245217a42f9863d024222e41b1801e83f307e42418387071e2cca241c68b02b50d9e8b182c7214d0d8e9f194df09061bc409e878d24820fda00fc2e7057a4cdc2f493c70d7e048445c825500c60a2c084810d02221ae400f8655008600fc25881b501020d8c47b42bd86ce19f433f82bd094e4ef445a896b0b020dbc0be855c857b1c3c47894e5057923c60218e90857b0d9c38784ab277a010c35c86bd0a1a15740438d4311e20af2387c96b0e1d23de2d9852106aa0fea387c10d0d7e0444084836709621fcc38780650b660fdc20287150766221a387c367021a12c435f86bd0b660fdc387931f0ab91c3e33f86bf0d7223c437c870f023923c63898640857b1c3c37c401f8cfe19f40068015003a007c29f93f512560af449980b90b0223dc47887130df1195620380250ab61954040496b8ea6006448083971315248e14e82a321f51a2e1cc8395161d19563a781ab07ed14fe054874f035e0fda1b3d5150caa00fc45a84070212044435f86b912460d9c181836f11720eb410a83f724da16a43454367880e06e41b3853f0101248e9f188b527fa0b9c99e836b06d215743b8821528f6248a490c51326d61fcc33784810d1217b430d896b0626159c2028921248125ae1aa892d07e51956a728111010e018445a840712d61954091853f06d1267684982c722a914fe9f283ab067a0cfc1fb81d728f614fa4cdc9770bb526664bb8862932b0fec2b481528f7347ac3dc409d808e094c1a381970e6a265404e87f2932f2dcc5b2837f16cd25e60f1897907f526560368173088d264e12992ab02a638524c8c3f707f6263e18283c4931b10ac089804d0be64b0a4c4c51f277926161f182ce930302842ae497d83a60eac1fb497b867e392a4bcc33d124525ae751896a92ef01f436689738d860fda08ac26d108217a408a496f88b63fda465c44f08a2400240ac8cb1a11028e15f80a310c64f8a015c02b102925ae9f1874a9293251c4a48b9f07ae2eca4b1c40709f216040dc946e92c34404597495f8df6231a231c3050df62aa2029c46300a5257614f913892b7314ca5a8c2a8043302c6198c2d17da00846174887800e221c0404959918e5414113495795ba2b841c58aec92ab0a3414585e91d991ee618f815b072a1ee24a9cc1518560dfc62c495184ee0d524a7cfef03360484146494d86760db21ddc3bb0aa1054e12181532555252e142802492930f2c1f18ba68a33146469283d71a89251e1f083ed07aa34b24a2c3e307c22f0a316c3ed0c590f9e1ed83e707d22eca45cc66d0d111db645c876d065e43ba328c1b90ca1250e2c0836c928316049a0493f82a2055c1fd493d87ee52141fd492b81464e5a482c0751515087e12789048423084410f81968ebf262c495898f12fe1e3c117875e9277184c4744939926e0fea372c0c701821cd20a9c1530dc902660228098926f0c141fb493581ca1a5a39dcbd10b2e16245e5411d880a02e408e873a8a8f1df4202821f0a8e1444a05850f06a90a0e0c68863075e0a0a499d33d11de4fd4072808092631c848db41b5876615c40da492f8b2e2eaa33ccc8f226212c2243c487215d0af633c82bc925b1d049fd492985fa1d0a0e2c1c528865114897453f8a7e1572438c61b10e21a0a493c24f24ed23c600a88f0924b20ec2f342bd87620af2491c3c507ed24862a284bd0101247e0038444923711f414541ed847e07b248cc5810171245e3b883ad06d9244e379872e91f309ac90d924907de23e2488ca6306fa29fa486cc2b15de2434110890f86fa3052486cc2b15de0e5c62c490b82420a42484c66d0e771cec27c46f78dee1c4c27c453f8a7e14c2483c61d1981241612e853091ff41d47e1845920e11c5618b84428e231c4486f8feb089a439a388c71108b2112c7f047119fbe114c86c45818e2a1c4427c4013802606b42c048fda4b623f233bc677017123f62738ac891f74b249d8479b8f36176247cc5eb18ed23de04086f702fd23d638c80b891e719c427c48f1803a05fa477c3af01463ab2068c0d111de40cc224903091df114422b918691db150438c48eb87da2cd22e2c20f043a17140cb454580da1512474c2fd0d05239e9fe855c91cb08f40f548e191c24262471c721231d16d62da94d9233a112c8c8417782ee432a46fc3ed1735237646e903911be40d246ec8dd232611448ce48dd91be2372470d19b232a434c02e919891bf113c22d90328e9b1d3439741918316064404048dd88a6464215dc09b02da0aea46dc70d0e5d230e30f8b7e9183230c460484f909e427246cc275069a06e41b282fd09f1235e148874f0ab60202464c217041e07ba463c7710ece1cba462d435118a3fd422d9128918b115422b900083c307840ea808091870f8c46148c194ea0fb455648b98eda42fa457d35507c20f8c5ba48a982fe0202453c11b2a01226e11e88928c2f185c8cf40d1a32240d422691888093012425680d0910f150c2204879a236116c7f94863831a0654040485d86624482427c721213d21360dc84f890971d3c0404819824a009240bc10f020e0202353c6a72511) (ReplayFast.packedGroup 6 0x48fc21686890faa10ac9b9800b0cde0bf4364c8af06462372356c6bd00420b9c00c86970d7a00841738513051a3fbc00c87d51c9e3e8c32988af254208fc4c64697a6b2194e72788c5058a44ea2b6c43f1f4515a646282cb12b9124e1dc812d0625122e1e583e11719022e2a68dfa8043124ca8a807f00fa0084084810d0d7a0b9c00c80d50a26122499b808b0fe64dac24584978ce2028a045c66f0116218a249c493080e0b9c9f1933d2a2a008408686bd0032144c99b84968a7f1d04a1144c5836206bc3a14493892622d224bc4970212044458984c5245232f49f48541010215e4181449380320b9c9e2810d27c64cf4a8a80210d7a03542898f8d0926125e3f9936b0915124e35f86bd16261ce491489150e5d122e0e285b5211622ba244c40527ea25241a7ce8b1c320b1c76f408b835a194a010c10d0222006406a808b069e008408681110032527c1738513266e1afc35c8215034e3e5c21bc36911690d3e0ae801901aa04343a493e329be3e34289802102224dcc0f9938f03520d3c26287f326d651ec4c0434f86260d3a1d9c56d0e85097e245919680430434088801900420354045c07d00fe064c12f402180320b9c289810d27c64cf4a8a8f8d0d7e1ae435e80d50116186c39c80210d11022e3978915038a16d416282ff0596423c227908c80431fcc336936b02c60b9c99e86bd0306022c71084491c550066010855900310c26372819da7024aaa010c6bd00420c241d98255033a3fbc480897506fa25b21d9c309004219fc33e80190f321af43a6830f0f850d9e61583811a250c3e064823f0faa4e042158113043624d2184c0210cfe19f400c87990d7a53949f1874d0df6026217fc36705fe112485582c722cd02661fd83f3019208fc0d3840502461a5a010c0211dfe008435e80190f320b9c9ac80990a26043c184811d1f450c26055861b0e4a22e418186431265047639795050efa1d4c2224099821a008600c8559023a1874344866f0fe600643cc80990d7222e4110890705ce3e3435e83c70faa10ac05c870b129e10b491f800f0aaa082c37d83550626508c1f78ad5121a008421b84df0b264a4c99a8c2284170c3c91b411d81321af47d18309047e0fdc35c85130ad200643cc86bd04161c2ca82861b0239082e35e809900320c24106823f07f60fdc560851305ce0a347f7824704160f1c29f87c3118e0f1419e913b118a0b1c47f834b0766137c57143b3a96a4fe47e7434b95d230941be8c0e8613026428987d508564984026809912590bfe8b582c721690a0e24b84890926428204cc6bd00321e6404c87711172186c3974139a1460b1c8b0409980321e649f194df02221ae4110809906064faca8a86bd00321e64173933d0e5e0d2c13d89210115026600c879905ce4f8c99e8f8d0d720884088810929be1df438581730ace48dc37d86bd00321e6417393e3267a3e3435c822102220424a6f877d0e1605cc2b39237122a48a458995150a264cdc38d83550aaa4a340e78139038a02647de4173824622a204cc52302ba0cf428883f70af60e8404c817309be51fc590843682e70cbc307899d0d924f64451880705fe3b041ae914e8133008414a82a32476454c4378b3c8117060c0e282c71dce11247754019813219fc33e8309003205cc064822701161602113c3fb07ee007e18293408033026433f867d0612007c1e38173015612a406480c1018e12bc3f983f7277a101498c82830d5a085c1d9864303560b9c35c86bf00321bdc012822700e218f414646ad81920fdc20288168507154c00cc0190ebe260a0b9c3090486007c089893f0bed054e0268fa281330c240b985690486007c0a98099003e0c242b4817302a605c4203881682a705c4121811301ca039c0a981432529054e0a983fa82e73e342898309048623dc0558eff02e603ac3f992290d3a218476c86bf04f60a0c2bc8893123d0a0e47680b882e723dc0b987770d5a074c14146ad8a260c24121804d003e1af477f8fa282e73e34289830902e61ab4321417391ee3bfc055817327ea24ce4bc827a82e723dc7c685130612205c0b98719060523de28983090486007c3ea842b24c2013447b801f125b1af47d148f78486044c07380e508564e0447389948133026490748e78a3e4c9a21bcc0f17de310461d84cb086d20568b482c722651d4e0058145000d1c3e1918fa286c718fc7d14309803e22d41b1867f0cfa101c0ce85810caa0c244a18303075a49bc1fb83f3067a1e320cec25504b206741b483f701924e02184c4f90caa0c244a146558e464e02184d45b06120fca1b1c363277a147c00f88b50d7a19547d1468ba4b2002c0a2847c86c70d8c30e88b9116a101c18187170ab91956289856905ce4fcc9fe853f0ae6111c07587f30d1608fc29680bf018a1952345c3fb07ee0c1449683691db24e022b9c407001605e40a28369043624e229fd2a1267a005422344838a26101c7f79259001600540358145267a086c1fd83f7122e263a1b1c2e7116a007c35e8fa327e6239a15ec59916dd0a0e1d983f6828b4e94215401f8222042400f807f028a176c0458976828b05143a9801912da0dfc4c54145828a007c03f8977021a0a0c2028fab07ed0a0e00f807f12ee042443141458ad2007ca8a807f00fa043408886bf0d72051433785130d1217b41418cbd0e32))) (q (q (ReplayFast.packedGroup 6 0x543eb82e7013a09a45ed8be7044e09440a9839702e62b6a128cbdb0fae094432a8fa327e60e5c1b48adb067a0c22113c01b002a09a45f3809d05ce089ca8a831f15b6090c191c17128410c7e00d801504d20c465f382ff872e2f6a113cbdb04a23e8c9f9839727fa15cc56d844502e2529431d822684a32f6c3eb8111021209441cb8ada84db4fcc5214153802a1f5c17381110212010c1288ea311e2054a134c26d003600543eb826902e60472136c09d00360054134811d05ce090c0b88197068e120a134c09d003600543eb811102120474128c07f133505de019825082a71ae435f867d0cfe258c2c08640823b047464d8393160d04761ca839915f1027600d80150fae027408e8153116a05ce0ab830882a7006c04e811d19220b9c00a89551fde26240b9411d802a1f5c0868109008604744bb8863080a239c1fb411d9922545402180150fae23c404380610b9e157464784270a8e1da43b887790cfa1bda04ec01b002a1f5c1738153116a534404e8309068e14b204ec01b116a155c0a982e7002a05cc08e8243028a02747d141459fde066c145891b0016051204ec243068e4aac9c092490bd202720b9cbe317ba52742c98be882a7006c08e8015026a38c40cd94d0826b063403f8109022200543eb89770101047600d88b480431d3c4b9401b8d7a155400a87d70f32048400d895f0441006e2a580150fae1e6400d867d0cfe1bec3a6401b8df6156400a8021118e0b9c289828d00360fdc0298fef259a4a4419d8269085622ca029cbdb15b60df45eb401b85ce00543cc8513051a08fc1f7811d24521bb400d8fef19223e8a00dcbe317b62f745ec8789003500863cc872f0efa00543eb8109004201fc4cc4021802a1f5c3cc81210e5e0424718813507ee00849148c9f05ce1bb408880730efa1ebca6f8c8102e606cc1d5805306aa1e2409988fa826b1df41f781350d9a218a09ac77d29be05744a841218d321a6c379814c82030d3409040539942318c5f18c85194e014c65840a38ff20fca013d3e91f45008603285130889005600a8e31259a4e042159291001a0b9c99e86bf0d7a187c136804b0016094c01083c726e625241de83c306860c1433689930e9a22d2010c6bd002a38c46488e4f002a38c4966938105ce187c13692910016008492c828b0c7a2532010c021002a4a440058e31259a4e04006861f04da264c19d843680430054948800b1c62187c67f86bf0d7a3244129874d0e5e19bc3874019a36646bc852401580320b9c35e8021002a12b49ac810d0ca5005601086bd00320054013842b01463e8c255886707ce14942938359069d02a62298ffa8147009c215801500421af4173801927e6028c25588671fde22ba051c2e727e6009c3ea80150d7a006432992a1131a08fc2b488ae804f0054010867d0d7e1af417380190222042405484a309561fcc1dc80a30086035408088af004e12240d64027a9b6422c09a844f004d04d683e82c92211040629381f281530084084867d05ce02a4051d3f5014502a600a86bd20f602a40e282cb05fe0b1422a908e815304240888015004219f435c86bd05ce006403293f3020222bc0bb84a70c020c8c0548643251a4dca080d4db21161154013d10d0592420200ac0210cfa1afc35c86bd05ce006406a8153004e128c3f9810108564e04188936328aa04d408986f904860a7c99e801511ba1c542208697275a16aa188d4e310f21b2422d84b882030084013801902a619f435f82e701aa04440848043035a028c08041ad80c64cdc9e28ea30bea04842ed84c5035a00940d587428203006401080270d7a538c06a86bf0cfa054c2518111021219fc02186b90622040403e86ff0102149494685710ab20d6414e831f1f2e250a080c01901aa1afc010867d02a6009c25187f30cfe0ee402186b90d7a021c03081010b020dc4320884c820300640a980270d7a0354010867d09461fcc33f83b90d7222d408086bf0d7213e412786bd0e990ee604588f0804f006435e80271c9d087e1238112804f006435e85b5021200640a980210cfa121435f86b90d7a0b9c06a86ab00ca4fcc98f83b9096211dc053862d29c60c443158609251a087c37c831724de15c4006802700fe14bc212843d105a15743d1871b053a19322b8c0870d86218a1dcd3f300ca042408881530c02169c9b58dfb0e2a49bc2b8817d0f5a0ee40404571a6d637ec032810902220354443857100fe16ae2a588b488ef006401084b100ca042408881530cfa1afc98084770e2a1bc4443417781aa07c40f9803f0e9d02a69b585f501aa16ac3a181a7031e02a49b9803f02ed1b267e586ad858e405234bc3b726c518b684b9119058e455a2b8c5f5098a15c401281ab24dd0d3e31683e7171e0f8c5cc4153a7ea0d3a010c1531dfe008214fd3f311b9008617381530c3a10b4006933d001600842158019247e4dcc35684070d7e1af4289868924b219bc17e829f0d910f561ea8b8e8a5b1d7c7f7415380421af417380190d2e008421585130d5a101c35e87530e9222bc11f852d02a51dde18283bc8ea7008435e82e70ea61d7e9f98fa28ea7144c01086bd05ce006414f92a1267a00542218fa28e93008435e80191c9d111ea898446857b164c15e429fa00e40148d582c9053d1ab635e802105ce144c1468fef0d7e0064356861d1dfe) (ReplayFast.packedGroup 6 0xdec586469787260e0466941998d42066233bc4d91639194627593568acf159c3e943878f320bca046c651070e0232175c40905d30bac17446419ac22cdc1cb8d388ad715ac2ba84b08c2f129c79c45c38d3e00542e5867d086e16041438640866b06fc3bf4333866a0cca274c61722350a0e27494a88033006414186770b85097e12f909c85d70054175468b90be484a33bc49929a919ce26f94dc83bf134c65441d38696304426c852c825b077c0e98080825304a40964657802a1a1a1b9cadf06e62b8232ac1a90b5207b21c6c38d11a119466358af307262f52321c3e5296918c60ad864b180118b6a008c350c8a30da1c3c38d070e2be21bac38d070e0dd458c45eb96562cc426c8b2e8b5719cc33b44dd8b5613722e8cc3509d630ca2e7d4991692134c5ab45c7a92630d22e1d0a3092246b22d5d25b1566136c6af43919bf632f4352819883f307e44ab8391072e2dea1c8c39118510886110890a8b4f13842658c3c8ae71d749b04571880e24622b4d19b216606f4875450587260dec59342c385860b9a029cafb192a2f7200dc01b00a51286582839317c9124e2508aeb0926309a250c5050941159e2f985eb0cad006e00d8c7d07022be22a3c359126e0d5226ecab11aba13746b8452d95ca30341be8c1e8a3b2f043188bcc86470c8c57144c58a421bd424bc7390961124e1cb8c548917187425194088823148425843e78b020d32192c5c90e75025619280948127104404941a5847a06921e4c48b079104d61f3813489170f6c2454031802a51b2017c031005d12262ca8850890f16343a844838daa200a23bc4d510a5118e1178902836306c436b44418812170a21ec171294910de13a86f887f31b742494275802a172a080c27502010fce00a82e887d751744c843dd8be219021e6c3991555047608e8d26877b0d542b3835886ff00344464323a4760c8a1b8c37f06e10ee64a1825506d10a0e00c91d32166123c8d94019850600621c7c79904b21adc328437f92c20e4c1cc8d5486e33094628839715d10d36a35874a825b04b4040432396520dec58d431f81aa1aca184c7990e5d0bfe5d8838317350b9e1b38b348587243c577429f8f1222ac2e84019803246bc2434289a0ba46cc22c91da84db0f7c5f44251960632dc1cb8c96844f1bdc05c421b98f209b4635421987a6201209ac13528c232720d3c251192d05b61c783111935053e1138af8828706a410c409987f6171c1f9401b87260dec57a4015802a02645f48143002a02645ed82e700360f1c1ef83e5079e2f545b08bd9047e069c182816d2725050e04c801500362f6c0a18be904860f1c3eb83df07ca0f3c5ea8b6117b2053c20281a70f060bfa0a1c01500a6026600a801b01320a7c14482c318d60f1c3eb8c9d07a60fac2028b7d034e054c12181710bb6086c40b810902862392161c015053e327400a829f0512026400d824305860c8c0a942c3878e1f5c084807d00fe0b0c04e8d2b16f90a7e144801b002a0c241ca829e86130a241848311870e0e540ad430985120264121801b078e00543eb82c3029e483c0a942ff902e4e3a14fcb8507ca32ea146c3cd0a390a262ac809884db0f945bb40998d7a005404c8af904da0e6464d426d8f32005404c8af907020e3463e8c6b04d31c349fb409981321e6400d82e7002a0e4c1c3837b04d22bcc2318af484d32c241e78af684a32e0465c4249889e414a113cb0907ca2b3210cc2190aa2069c49441ad847e0324089419b90ce032421541738cde18742518688826b0f7c1ee8b868037005409a81ad02e62b6c00d855717c5006e00d8015026a2f6c9858797296a209426f84d3110a2f745ef80eb1e5e4b3c5b0891d17c1006e35e8015026a066c0848bdb00361f5c17381ad17ce1e441c5837f17aa2f5c161840702e209b45b086db0b6a08b45f091ed104a2214124898917c506b62ac819b802a04d456d81ad17ce1af40cd41ad802a04d417f419b802a04d45ed8adb04661f5c3cc838906fa2f545eb81210e1a08845f4872f0e621e2c3708222826b1af409a86bd04a201fc0848111044e006c00a87d705ce054c203817104da16d4648819b266e17cc35f81ac84a3005408e82278d7a04d43cc801b05ce38c40cd93f3266e1c2458b85b48417082c88f82a12071082e15182a71fe5066e0cd90f9053a447a0cdc2a3052a451209ac01b026905160059290826b01ac00d82e7053d01ae8038c911c9d006e0358015026a2f9c00d8bd5002a0e2c5ed41358ab2005400d806b17aa02365ed838915b501ae35e801b002a1f5c04681350416066c7f7814500d60c240b883fb07e6050c07382ac828b082c7f7819b048600543eb82e7028a1a2c907828902860fea105c24304d621049c0936c826b023400d801500fe01f408487d7013a0fca035c2e7051601ac1fd83f3034e086a04cc0150239023600a811d0d7a1e6400d92d103360264121813504161c34046920e8133006c968879905ce02647f793f304161c3439785251f45082e9688fef03361e64173894f05160a34463806b07f2086c3e1409980364b440cd93e329be082c04c87990e1a1cbc00a87d71f1a0bf430d851309f1082e08482e70416026600a87d70131082e968819b092e3e341f9820b0e7e22fc4634173802a0c420a9d4c319360dec643409d880a15c200dc6bd0036)) (q (ReplayFast.packedGroup 6 0x163e2c88597188d16065f08be30b122fa22bfd21305d115c64978d508ad3161c65944dd87c64d82244c2eb11d1083e17582fd041d04e609c91248347068c298426984d22ffa15ec2bd16ea165462943d3853a44d217fcb211a190a86150905f05463fea150c2a7054244d20d0c1a109b909d624482fe819709d406541ef83de0f4a29fc78b29ed14b612c88188a0b095c47944f98b9600544eb44e98b9600544c344df84aa235a26ec70d1225133e12c88d88987348ca5d44b98f7a07ec3cf88f488c71a3c348888a87d3427c8af82c722410f6e7f88ff287a331e45bb859718e507be1ed83d107d234b2071c0e30ad1068e0f781a30352142220ac5b103e50fbe471918c816702cc5ee43d58d161aa2195c32b07de12e21e4c3c919b20f546354405816231b21f7c2cb058a423a195d07f22160b2488d432987de0ca442e90ba86530cac19490c2878724241e143ef865a0c9c19790d687c324c48da4383872a0e0c55042ffa9220bfa1efc45323910ede90684c30d4a11121d8c1a511c103fe03180fe86e70dcc277941c86e72a6426a8a9c8683476487691db216a01748ea41c394da0e5c55340e38386038a19bc4e10996138c55e429b8c6e32f2141c29b0506115422b906c8667436c87684591fc90c1e2a48cfc829707640a542ff9aea163c6d241c38382070c83942b998b231442cb8b7281e314f407840f389ba23f40794283a08e116c8e040f385062aec2678ac881df03bc079429ba3be46dc22c906083bb184ca6741d183ba07440404285881e10548d84273806a41fa113d37b23e61aa2107c31709f106962748333226e0cdc85f416d82a24a5205bc285016d030e0b68340816f05c40d29294804f2fd4a5a8bfe8037009c2ac801a804f006c05b8151003602dc35e92950186144c01340b9836614fa05bc6bd01721ae4107801b002a155c17482731fde0edc11386f7088e02dca2342738c3e4b4434486710535089e1db88af04e60dca0c8ca830dee13b461940b98d7a006c33f867d1f460ae41fd83f7080a00542e582f50d7e1ae4174829b11de0b6c1d883a903220c0c11380b9062e1b3c222814506a90ae635e80150b96006c33f867d05ea393c18382b902a60f7c05882ff072a0dec5ce42b9802a1af42e5801b0cfe19f417a8e4f060e083ca2384ed0aae069e15c81a687bf22bc0a943b7983a30cc61c8a8316d213b4321437396c22fa42cc8b6117d22f6c5f183e526ad0ae615c8d5707da2eb215cc3e307c22f3a136c2390fc1083e00a80d3095219fc00d86bf0aae1ae435e86f10156172c136820f0ade0fcc2f882e5115e0aa415c82cd0ffa22144a9899708c652ea136c2eb002a034c254826d253a17dc0cb88930ade432c7d1436f868e0fea1a0cbdb17ce0e2c5ea43238cde185a061c23d002a172c061430791821ea217ac5812671027e04f834085371714172427389be138c54940c382a2030c0cb426d831609c4450411d824a09ca00dc01b0aaa04720bac1750e2a2b3a0bac3e111d500ae39086070055047635e801502ea0a6c136811d168202d427194468537006c00a85cb090a19fc45a81f90de60c1c14d4175803600540ba879d002a172c33f867d095e176410686d6853722d420381f90f3a00542e584850cfa1bcc2b8858103720c143a1836f0b4651c2136c2f50d4105d64ef80d280371bd435e826d0e1a13443cc872f003610840ba8e7b041a087410a84070d720c0c1db813b05d109b600d837284d330941ef8c5282431bbc5ea826d17b503d639787070e1210da00dc6bd0dea1e6413486bd0dea505437a86bd0f3203d437f872f0e121c1ca8283c7002a172c09084370586006c174832307de0a6c1a586f90fb6139c2828c2085370a6c05a870f07261cea282c3c7069652d460480150df208e43c485d3110221949a1842f0696164c37c82390f12174c43f884500360ba429691f508c22b121f7c0d318f60fbc0f1827706aa23e428240f58dfe005437a87990d7a172c0909505118e1cbc3838709086e0ba47d18959088a484c07a800b2502217c9488a2d03660f34376857e8e771be41c08aa08dbb2c24a328c9c8a5b006c1a586f90f1202d429642238f16088a296c52d0dba1be238cc78911791c561f18ad88e1f29a41bd8a668d871b0c5b480b115051bfe37d86f48df3244454042b9a6b20ae4a7946f789c6137c54346f58aba4ff445a46f3802a172c5a088b50cfa1a62378d2cd1fdd1bbe3778c2b07b630122f8cbe314f62f7c5b0932917d102de05a80b714ee52d453a4307860e17c228cc51926f1052e0a581cd000e0092377c3e907c62fd2376c5110a1e0d640fa4505808e123215cc2b90ae216041db836a888f2f6ca5a8be2879b148c290835886eb165c46642f585ea0e4c1e6437386ea0dcc9ea42e7a3e60a1c0be84470ab5054e0a994d085870b9c28282c28dd30ba410fc0e9043d1b269ed86c88dbb4dc48fd9472862320a4545416d862205b463546db96064e8458246d7916a16041b746c9a7fa10fc865863b06dd1b0e05b80b514e51ade24286868d531aa407ac0f505c91a865318a8b072e2a0214dcfc7054e0a6c843469b85b20ba205cc0b9062e1c6234cc58106d51a5e17482f301d20b92176d37b05d90c4e09483128bbb1bbc2ee86e8871b186493840cf820e033a1b9c38d06e50dd61ba8697161e) (q (ReplayFast.packedGroup 6 0x8453e84e30472076c2e6888110ca1c0429d8433086a040c08d81b7030200043e4880f0f8e21fc42288890b7225a44b284f701b60964371840281b7108c3d080db033e0e6c3ee410b836e060408180010f961fac3e38bf7004229f4271855717fe08e40ed85cd110221940a8823d0216059c28784272371059e0c1854d17f615640ad81b7030200043e587eb0f8e1fc40a8823d0042259c29891bf09ea1d140fb8d37224e2fc40e391492a1602dc0b7410b8a9a2fec2ac815b0e02008453e84e30472173444088ad10ca25a44b2842309e2042c0b3853082171e3c5fd86e12776112c9a18bf1241e042c9e5912c82072fdc0108a7d09c6155c5ff823903b6173444088ad10ca05442ac854d0206056c5fd86e10a4214943c793bb21ba112c22c90e526863fa40858bf082070c2c5fb802114fa138c2ab8bff0ab2056c3db888110ca15345fd87010f1e076c108807302062f52108c151047a05b49078211253a058429d842f0e22196c1c8801a86172fdc0108a7d09c6155c5ff855902b61edc440883903b6054411e841f0a3e43cc390845f21e201cca03830a884f05445fb81db084e148429290dc884f1b8412c44039116119424d43ff89ee15345fd4259836e060400087c702362fdc0108a7d03b608e460282590d961c6212cc8570a021ccc38c416789ea14e429b820502ce05a422687a52825076e2c98c0482c7186c45c8162824b049412c80210c2a076c76243f19922006a1edc063008602121e8c7470bb90ebe0e0800083c745fc0f19185075e116c81743af83c646148bf83d108aa45dc021844f22f2020c0c990cd075e445c1968eff2a2a147c84a850d0946460c8c0805d22f5020e032808287a3078c8c2917f07a2113c8bc43d187b60f448bb43db83c6461422a917e87a300848bf81e3230a116c478902e83c7078c35e81dc83c745e40f1917722f245fc0578451205d078e224917e819f078c067938a810b0214010808687931864a6743c3895e195a1d7ce31075d0ede0f582c0875f40bc648917708ae45fa1d5d22100010e56084846e844b00f49d7837f10f608921c8c47d29fd0d3e9ed801a84c700cc6658262868b00e43068b4c863f07d49db92ae81ef0b7c07b42d780420bca160cb7d16c20e545c282c116c20e4c5be40df81be344416b87be80f3192403c905e8583156456642bf802a159a157c3550a8e1dea156c0a50a5d09ee01080150b9e354c1be8757004200542e7837d0be23482137c26f16de314c62085030b1d09be13785970b1631142818c4c84df2dac5ba850306e9098e019826281db095c2a982c1057e03b415642498cca158c3aa920108e105fe2a1817e801f003c00b808483e31f141ed82cb0d59062e1148530819f0084067415989d62e820a4c23f03e205240ac818a81cb0394814917d08b245ca121c695220d086e63a84d518dd04d65858b7f026907ae11f842b03d5079e0f3845b0491079e8e8845120d9074683091df08a647320bfc06d02fd071622990a88357008400a86da834b34ac64e4197865e1dd20c5c1e7063e07420b8c317088905be907929d1235055e33985d0820b0294082855082ab0a540e2414784aa01bc012413581aa0f0a082c5790901039e03f8c7307a24a4c635407d8656038c0d28b76804301f4086802102a2195403e82eb021200842a681810aae15640c68863055a1b3406c80dd0bfa25fc4c187d9080613a44b8898b0f261c0c27586950c8a1cdc905407d8ab200842e980bf018a090c0a8854d04de00540cb873502de17e41a287de804301f40868559002a196c30b80210486039c0a381550d66176c137815502ae05c417481ab02ae0272073c0210486483a04ec07f1c9d008603e810d004101fe09a807e8043008406a807d002a039c0ab809c804300840ab80e78ab21ee2072c0e5205a115481340e588b6115c8ba402184de01f405580e51c6209ec03e81050042218a072c5590aae08442a6807d002a0abc347809d8dca1a1a03ec18b01aa01f410e80e501ce1a8c08492aa80ff0d3c10d407d802a533403f818b01aa064c137929100fa0d643438b0b098901f6a66807f2522062c06a807d013a064c2ac85570a9a00543dc810b05d24dec1c8887106510e4632d86210c620f248ce42af8c3612e20c5c18b055e04240cec2eb10c5062e0ce82af031611021bcc33127a10d0614a914a855f10ac010c07f00fa0ba416880d9004106be2f382e50d5234a2097c12f055d06ae1f883af035606bc1d5894b11310abe0528575119d09be13782af017e032406281510486487c0868f2c855f090c137830b00fe01f40a885250302147c2ac87ab07fe0374157898b06f2259a185c1510c86147c864426f8d16043434595150d16109c185807f04dd0c2e28685270d1606342ac854d0a3e155c03f807d0a4a090c08482eb01020c2c1ac83ff00410c2e0848015015e01f41c884a3076e0c2c318862106810c2e084818d04860bac040807f00fa0ca418580dd013a0fc2185c3290eda005407c85c10ef20b8499c830b1f6a113c7d6439189460e42345ceff0d151a3e06a83ff07f51a2e12193810c87149c0cb463785d6020230bc0d905a20ba2096c2eb0259181e9db928105821cf42bd45f189aa34622e9c2430b8b044c07482e88b4712aca8a444188820ba22cac015161512e6a368b0b0971) (ReplayFast.packedGroup 6 0x19486841f784ba0d0486941ed84ba435422d90d283531beca5b4059842e06a402c41e785ca1aa482841df802a008457541d1a6f60ba20e5d0a3037a46220d9c333262a0ccc22d8344836300c434b406580ca02120c3c5a70b8d05e605f81cd0ab6205a0afc2eb02bd020e021808280a30054028417583b20bac214416984aa0b9a0a7c5250989052e022814a827b19fc2e1410b82ea053a059c30f0212021c8f8877324f502b612385a10f3502a636182c1016629ea053c1e703a10276104809d119625ba04ec0a92255020602882f280e31364685405180420ba402894df02224f8c04e8b7f0c3a2c2c33884bf11861024053817900e202043c08531198a16d2040c257027a4be449585b480e33ab412b83c700fe061c1a883b50279014604e80a700420ba40408ad50d0e19c425f88c305b205e415480ad00a2403c0388187021606c40b48ad525261e546298b6f0fc62954623859f182d06c63c28c40830f0f1c1ac807e8217008456a810b02d305a46158c2504224c8c611410ba5261e549878c5316de2ba441087e314aa4d840b28865188e305c3ad876e80e32f949af949a80a302b404e82e916fe1874585868711860b640748257030e0adc085932326324edc41980512702167c2838025087e01c2085c2e916fe187404e8687030e0adc05680a701022c2c3de82dd01d210240bc810b0a6209bc2998509002e04ac087852f088a131a085c2e90ce212fc46182d91fdd02b604e80810d0e19c425f88c305d20b6405381b3015a042c28881b10c0d042e7f78581115e256c1ba858f16dd02b60d9809d014e0084174808115aa2dfc30e86870ce212fc46182d90552061c15b85110c0e042c76c81f70abe02ac90981cb1fde160405682cd0ff64c3a0e5c1a70ae24e6c26c8944821702743438b7f0c3a0ba40c382b70366029c010808115aa12143028671097e230c16c81790c0e07dc0e581df08b611547fa904720820bec14c8581115e40c41d4810b204d077e22d84552011072e0e5914b08ae40420e5c24d03964114800906d20ca3f5420784b30d8e20ac41a84630fde1594a5985711a9e3fbc5b741cb88ae44a48e091bb05f60a5c2c088af231a0ea40859174836702745bf861d0ce212fc14481b3237a115c83441b388b61154821409d85d2148c0bc80a711861a1c5858b7f0c3a0b7430081b30ce212fc3c0852306b202720d9c671097e00849f1936b1d5a148c0e5817c81031a1c2d6868716fe18745858671097e230c17482dd01d210240538179030e0adc040821f0952484c2a4856c81030e94123802104ae0434a6f8549197a12ec29781b30102048c09e82af03f1061ea7994e082fb0fec0bdc07f0b69029e33880a702f61a1c49585b3047e03a40648113081203240f6823f02464a320bdc23f0ce21a1c06485b32721029e9ac868716fe16cc053861d096105e630d8b7e8143420488682c929c5021e0bc854b010e05e400a91e5004205ec203817d0e2e1b24050944f004204341ca82ad0cf105ee01088b4810f05e40218021010e05e40bd802111e2152c647417b82f21c4c9b580150e1636a43bc80210b9e03e41cc85c0810f05ec043417984f6005401085cf1aa60e5c6d483890c420e4c0ef851d073605946fd80f900e60e4496088210fa2061c099817900c60b842e04179804210840bc8ee30df6151a0efc021002a173c6a98233002a0e6c01085cf23ca059403983930722077c29f83e310421f440c381330f1a0f2c27584d3252616246c143cb802a52e462741df83be510400a8cb483bf005427581de873735f472943918d8236442758d8c86d7205485943459fd611547ef4341a19e115486a4325868244a2185c30b226a1824892430b8c1618448da42d5807a043427d427d8c32234a11ac23505aa438211ac25d04fa008411a8fed21de43d422788f121d109f611a827d1fd908d611a90f484fb09f487742d5a1de115412e90f484fb200412e90f5089e43a212ec6bd0acd096601e8468846b116c87741c59f9e071485a409d895616cc1fd809c83c3528c13e805f00c2078210ccab514d60e5c55242118e66162494342058db2135c2768cec835f20ec26793fc80d3179c3548069035d07fe33f83dd086d07de19294c483df4c5c2f3836a83cb17a492c41dba4e211fc34c419f83ca4b7209fc2f305d21a7c1724039807204fc9398424830707bc0c18ce118f20f2c66e418384320f5c1f18cd882df05bc629858d186505be2c3889082db1cb4393893a82d3008400a80ad15c1059e8ce8721233d049619e812482c30bac12e410b86ba16da081c0e3058103f619d8b2481b7008400a85ea815b309c6128c1f046a0b52000c0010aae2ffa000cc0500022fdc0108a7d09c608e40ed85cd10fa21ac440886502a215640ad854d17f61c041fa8bfd0b5229e477f810a800300042ac815a80032fdc0ed810301fa046c0db818100021f1c42b80ad07fe13fa056cbf7004229f40ed810301fa25a44b280ad01b503f60db818100021f1c42b802114fa08e45fe92250eaa0d5c36583c71a023012056c16903fe08143c7811b036e060400087c709c608e42e688830f8221f44358881115a058421187a1015a119c07e932d08b20d149dd41618a6a05842e6888110721174039816c81b706dc0c0810300021f1c42b80db244a096206dcc0517ee))))) (q (q (q (ReplayFast.packedGroup 6 0xaee71882ed05b6168c77f85270a1a1494245832906b20dcc15d42ed85b602bc2d18eff0a4e143429295150916187402180d5002a19f471886bf01fe0ca41ac82bb01ea08142ab922707ce47a216dc48b0afd0aee03288e1065a446a045c087218d020e0458082822f035494f809b039a0764296802505760b6c08b42dda33a0a8c88d427b8e0a1d12020c04100c602120e4c6350d7a52fa04fc27b2586027c75682dd077618da0bbc177039245720acc15910e508967db835502b508663258ca28427089410986588147028c0f941c394ca540a079c0f3002a0bb410885570aaa086427184cb03862afa10cc21909ae1902176c0f3002205cc5a241f79f8a3f447eb80371f8503ce00882ef03ee0bb407942ef83ee0044108847923c107de28f80110aae15540fb92f50ed612ec17f82ef09aa19020fbc01105da0cdc0fb82ee85ff13842658d8f16920e5c6a5423da0ba0f7c8ed416f82de30c411e8c4c841f43ac8eb905d23b600ac8ee417188a6114487640118c3a10b40058011117205c435f868682e305c42a082890d0a083a177c5570aaa350459f83971aed0b8e3438b0b0f7a125a169c8af267d0ab62c9856885330c441c1829885571fc440385df25f50a961d683b285332a2c555837b1545088611090031fb109fe028832a84ef18fc03782ac828f011408b814684632bbc1cb8c2a83ab0bfc1a540df83aa031405f855b055501d60b2823100ea037a12bcba9111e21a45688ba907262da206fc4d701bd08f62c98c46806f00dc3a287ed0f9a1f9442b83390bae48942c8922a8247489c01e94a3275e21ec0914221865a095a103c09b2609005e1b2863d0522005c13b41fda26a46d48be91db23b209fc8ea418985a203643014137823604da01ac035247103b601a865c818708f404f80ec811b02342ac80c282eb231c1104155aa2a055204bc6bd00921e64392827b012e05d43cc861b002a1c9413d8689086e15640448363003505d602487250da20a2204bc61b095a1a22024ceff0f321af407a86bd002a211c35c8799118e0884458801a806b025c02480350c6611ea04bc40b012e00d41d38175098213243f2885709fa07f204bc0350c46492404b404985a600d40fe81890836012427e82068093112c42c8837009200d41e092230815025e04b820782ea130204bc035012e07f628782ee812f00d429081fd09fa216c43a841f06c216ec2dc80972a1e0f620fec0350a4a106a0c4c525006905d6294803480c3018402f8174809316fc2de843a806b062401a804905c60d84186841b0c1a07f20c4c03500920b8c1b0830d0312147c1ec41898b7616e42488207031100d602482e306c200d40b9841a806b0a94205866f05320f6425386890c3e0e9c01a83150fd617fa18ac7a71c86142c1774299806a16ec2dc854f09320a6441a88310e8e1fbc43b85ef0b3a06fc2608e110bfe0e9a152c66f097d0a662dd85b90a9e12644174207907e1e9c43b8e430b3a0bbc0df851b098107f6247849d0311025e1b083d90932106a024c04905c6025c2dd85b90d0e121425484af095a0efc186841b07b23e0c41f920710ee20ac2cd922f09661d1c26083a71c2217ba04bceff012e4b341d3409788361af42058049077e0b8c01d809703d20c347c188430fde17fa0f4c0151db212a48f380d2812f1ae402483bf002a16fc2dd85bd0b72025c55d8a9315862b1c16285ef03d2140ca8984a50a61025e02483bf05d21af420580ab012e081c3ac85b903fa4c3416282a317c507f62df85b9184a3524152921305aa1062024c2e300a2026c02481fd0d560a620fec2e30156014418a81fd01360124338841b2586015c16a84a9083201dc22c840a83fb025c3b185bf03fa081c3ac85b9157648c46c44315a6b2014405580970ec616fc2dd81fd040e1d6418b86870952484c18a8ab92462360a18bc6ab00a2026c024829988361af4787860d08160f04966862b074e00ec14c8266862b53cc3a08051263233d496e41b1802a014430f81b085d7008400a8d0f004200541c9837b1645099e39093750bfd05560aa82ea826f00dc09b826686271a4c26a93028537512414d8721226e0b1c666916c853744d41638ccd22d5079e0ce83230add055620f8e3105360424028829508aa11240aa81e705d10a6e044841f1c620a5422a844902aa15346fd8cbd053617a42f9863b0afe12f40ce81050d7e493a0aac15522990bae4918324852b0bac14a82a322a10bae1e990fe80b30bac02c417985d605e2181c2eb062505b6175816c83c30bac0f040cf85d6033a04fc2eb013d058e175816282930bac0a4417185d605c20a5c2eb02950476175811c82530bac09442fd85d616aa110c2eb04410bee175838e85cf0bac49342e585d6242a166c2eb12350ade175889a855f0bac23e42ad85d6137a155c2eb102d0136175804c800f0bac003429785d60c5a146c2eb06290a26175830284f70bac17e427785d609da138c2eb04e1093e175824e84270bac10941b985d606e2095c2eb0255048e1758122822f0bac08b403f807e3a8a137c15b18ea31bc23b8c7084af0cbc11a424d92920b040d2c28d0349089617582aa8423479400a903a84130bac11e884a83ef13bc26a8aae8073046418d803883db0bac11241db804200540ed88b480cb07b47ee825d03ee434c02190d5089e) (ReplayFast.packedGroup 6 0x14c411484bb0a5e1e342b583eb02760f14139405f85e6009c2ea805e80fb009c17980510d2e1dac02fd31f0d0d009e179805105d238c4013805f052a1aa4043405f85e604340108e31003e00fc02f876d0d0e01f458592990b66151c1fd827f01cd01f634382f300be00847518043021a018c170803f27c60ba400f84b1018614c404f801f118e008401f810d00a238c41438cc50976339c3c6854707d601f2061c0210aba14c4a16853d0a2d017e0108ea30086044403182e1007e042402882e9003e074404391f3045201a43b2883b0cde04ec29886011e71009e17980510042007c02f80631d4600fc1708043004e0744043815704521804298402785e6008400f805100be3a8c021810d0222018c170803f27c604241748e310eda027c34380c30242009a061c35906aa151c09d878d03ae14bc0c584ba813f2c2c94c405f85e6008434b814d0aba02c49fe92a2809f0c7419890b88003032c01081ff0322000201cc2350636078a00fc01f0aae1494a7280890642005429082e2803f149400f861b007213342908b7f05c60434314805f027d00e600a80390d7a007c30d8525024e1484362868902820554336867100320644287817106d62f7201cc01501121ae42ac801506fe003c01c85cb0cfa186c00f82f5031a06540c981270a1e1afc17380150b961afc0cd84a9094e0fcc0278ce70c0e29e49db84832915013e113937b0c76027a01cc525007218a42084039802a0dfc007818d003e1494005805f0cfa005429084b1019a030c09f401f8072007c2ab82028073186c03182030402156493b401f84aa1494279801f0a421afc171401f8072080c010837f00c60214279861b0402488c12a85250a4215340a782e30962179c2f9863d0202007c07b852e8073080c01084f3024e018c30d8201022e064c91182550a4a1b84290851305de058c99b829111721ce40d784cf0a1e01a42bd8019057607f4027830b04320a8c1b58139222642fc13a8038803f11cc9bd8743003e0a2a100c2550bea0804148423985d204f445a42038a421ed429282390962080c34342398c3619bc3418203802a0222100c5fb0daa2502000c76d00020d641fe83c70536111a0a0c01502aa02245f9861b0ab2005412c866f06fe12040448193028207fe00a80b1015251240c8c6f7032103de2e587710af207fc07b819c8337093c39c414b997a179c00d40d3880a2a5a065c0cb0aae3142058cc2918b202c41f18be6816330a40658c5100ea155c576823318b202c462a81cf1852032c62880750472155c576823318aa1e548f6881f114a316406980b1131616140cd8c37090e441c625868d0d2654346618203187e2a2c05f814b0975066e0658c5100ea034c32d950d151603240cd841501164be42da41cf8ae6441a069c3c7185201d462a87950196314411c855715da08cc8f6881d102616bc1208c59131617642a487672a1a310c5458201186e0c3c06480d327c6537c0e7828c8403032c628855715da0594614807518aa1e5411991ed103e229441088650162121c8838c4b0ec252248e740d38196314412085af0bb21da42ab8aed01921e343fc90c918960df460d849f182502c603a8c550196314427784e109aa2a2c61b8c3f0042337c0758239035a518c2d894df0ed6131c90692f911e211d499587bd060d01d60658c5100ea2dcc62c89db186e30a400a8a8b046e2f9c1f1938d23ce312a03acbe7185200540db807501a630dc54580b1019631442ab8aed09c602244828fce80eb01d4065c0cb1851035e136927d0402035c43f40cb8196172415c82f116e5032e62c82ff18aa0054545830909b630fc2738c37185208ec5f3853f104a032c4428c4b0b121032184cc2906122f9a17fc6ab05e630a45f382ff06134b1462c42ff802a13ac62a407598a2155c2a48aed188600544ed8b73151601d461f8cdf18960c4462c42f198a20c2462c423998b230a45b98c55061a0bc40108aed05fe0f941898c3f0472138461b8cdf0622312a189c4d50f9d0c461f2841c85e3315461483e515164b0425b8ad3104a30fc61b881b19be312c997938905e10c365b98c2918b2314415c830987ca4a4a17fcc5518b230a45b983e505fe314415c865085ff30a462c8c5507ca08cc17f862d09c216642b9930285ff30a462c8c5507ca0bfc1898c3e85ff30a41198cdf1896164439984dd17cd0a7e1f6822f0b2e4bac3ae939c84731ad496042078e1a1bec18441898a4a0d620b8cc33187205bc2cb91cf04ad045e0c4902281e7084425d902481c7038c0f9832b0581013e5418c33187205bc61882390e660a7a004c61d2812013c34386bd01e60a8490f842d247e0044292851f0a1a029c04e81c5041e46a401b8009013705c4871401d803a026c2464061807a081c7068061022d0bbe289850484e72c2c126936b0b69071e8a381c7234d047649284d081df1dc448b836d067a047201dc0ef007600cc85140ef84e64492052c0ef004a029490640f58f3203d2176c07f07f6022a0e8c4bb010d04b6254933b0a26005406981d11cfa4fa409641d183a220ca16dc7250e521222052c0a50c6d0aee8128b45207509be9f98639098d0286a7180a1058a0b2c848408b85da0b6c057850d0a4e14942d1848b1dfe38c415d805104de022c1d8426f80ca15542a4832906b209bca71837907d1)) (q (ReplayFast.packedGroup 6 0xab4128403580564494162810d064e09748da82a304c21f943fa82d5235a38fc8b9927f074237e486d804b036e0c2c25780470069012e16092dd038246ca023d0db005644941968137030204ec08681e0808346c40db9450806f060409d810d024500d628a91b0805700dc02d804b22e6011c01080f9006e33fc8db802b228e0d74218880b10121ecc8ff807b207e49e442a91b5053a071a015c04b0056011c01a8041270201541c6827925650156023802b00824e0481f803719fe012c8da83e1054e02c4229827923e6469a025c047005600dc07e833b2702012c08a82df0131012e01b833b243a46d4015804701fa012c86d8059207e480c9c080f92146451c02a807b0f6210840fa93e1050a46c41d4811b01c24582025c04b0249016e70890da80b300dc19d8379018646da023c03505e500ae01a82f304d6041c087810d207e492c8da803729de46dc010805921b600ac8d8812b07c20a9c09d8453234e0cc40238253067645cc08c80cd228e01bc92481e5051e010c05280f080b30d1c0674037806e4b348514037806e39cc86d40379c6240fc0559189006a04cc0e5803722c20b2402c82f2806f187c5bf8035a59a428c01a825d024e33fc6019263236a40fc00d91890686436c153869b037a45cc8b083a305922f6420082c0806b1af435c86bf252238c48da83e1001640fc00d82a702ea02c2017c49309d60dc200fc01524a9000e0008002800b15fc0414003801212ac25184ad090a0504293822120de050c00f860f04ca1fb4001802f20360b1c002402fa0de183c13287ed0f761f94903802f006a0b1c810805d0a1a407a01ac263017606fc82e902109ae3b1a017cfe91fb619a46ee850d1fcd001682b83351fc5000e3388009095a149c837822102860504001801f0c1e09943f387a30fd622543f687bb0f9a12ac2518485005e4f6c2868037006a416c7f39063201a12fc00290650e4218ac277864c806b1b1c25f803500ba052201acf4120d100be338805109460ddc984401f801212ac251801e800700242938221028212ac2518003003f41ac11a905900ba14348334003801212b4293906f0442050c30782650fca481c0a084ab0946121428680370122000c7f48fe71fca3f842b080d280070244209860f04ca1fb43e687e5240e1fc4125802f000637c4827905d20c612d408d922b04f6007c23687a1012606ec38e871f0cc2016c01a40038c1e06fc02e8da70efe045c82d904d00060b2c16384b5206e407c39582d105b2042201bd0571fc600dc82a41499e823faa0a1c0090a4e08840a084ab09463fe47ec8fff00ba14347fe41418a4e002425684ab1fa614340fb413f966a2be414f8ace827740fc0c290da825f14a486d41179b4e229c08c902a822346d48a38eaf207d03663438b7f01b10426048846d08d617842b082812019041685f907321da1fa48624103806e42c2080c1f30205036632984ad01b20caa07fc0871c9d03de0c8801502ad039e35e80b681b307c422d80a080cf0a2c033826e81af056c3178bd481a712d423540cd86ba0aac40640cb94fa2ffc2738bf68167165c06b407585e6309c03a8555019501d603a8b71189e1abc62b40758d0e315c11f80c90b6601d41e383cf250a306203ac0750162155462784e9252652d42c4815701663122065c0750161030e311897a816f00047d140b58542234c805409f82ae43040c340898c3e07ec49e4087849a1ddc03f40858c664ab2027cc9905ae128201cc039065e013a03ec0850b26021c03e8485011205bc179809f016a1bec3cc80b703aa1af446d40b7812e169205ac07d013e1214044816f010a164c043837109861694362843c813f161403e8087010a164c044848502de30943c58bff04d2027c3ad8731239e478c27a80b5071602c205acc41184a2a1c2ac882315d220840b288650a71027e04480850b2609a4043859317fe2a1c612878b046e088c5f180b5065e0b3a044c08705e6277c03e4085810a021c03e848502de2a3462984e725be315c0448aef18560e5c35e8389058602c41038c0481130d5c1e3895a810f005435b407d857a01f415e8599010b15540588557046101f65b38557159615541cb80b080eb00540ef8397184d01b6960886d265d018e1608be917c608bc2c2840d1112209c9608bda80bf251c0d2401d85fa0412006c00d0039016603983b6808701b40b4403f860a07ba00fc6cb049100660a49372802f095405b400f83f222d41828368800309740078027002a02240c6819306fe1afc35c82e91c62007c2ab8559002e0064521813d0d8a05540004019804e005404485590aae003c0c9837f1c62007c0a9829909861ee4276835906aa0a540f6829b00e9005e16880d90bf617b40dc82f507fa1ee2007c027002a022417482df001e079c9ed819d00c6021435c86bf003e05d41bf84f301fe06340ca81931c62155c00b929905ca17d431e81b5077a050c0bd4017a7b60ba416f8017031e075c2d98359042200040c182dc802f151c0be400f804e005404482e905be067435c80630d7e007c0ba84f301fe06540c9800f1c6214c4114937b02c217642a680590a1204bc05c85770ad6006400b821104ae0ff4112876d01a65122013c2e9003e0bcc0108051021a044408493e3004e01f40318ea3007e0b84021805f0bb21a1c58587672532) (ReplayFast.packedGroup 6 0x8f40e2809d0a4a029c3078267000643b40c2832d037e0eac3a2401b81ce005e35f86b9002e4f6c000801b001219f429384ab09461434364801d07e200140dc8437052e0fe42be8743075a062200ec01d25a2005c01e8613008d00f60008017002a0d3c004850d0956149c9ed86c9000a3fbc02a831f0cd61db402c820e803b005c29293db00361ae435f8dfb0a960b9a00bc0010d3a016c35f805d0c7e179c8f98765107a4fa42a081af02e60a2433f801d002e03bc00380fe802f179c31f86bf23e606bc30f867f107606e42a08289002a172c3b2819b02e619bc037925900b64fa401e818b054a0d6419480170081017600d8009094615fa02dc6130d76084c042866d05f604748f9801b07e2149c00240178cde1a2430f820b00fe005c0fc40418cde1a2430f8015016201041ac812117ee059c1f78495019607a44274041800e193c05482d3109d0016020852506aa001435e8055801203d42ab81f8800b010435e8041001219f4292835500721aac27c80150c3a107c07a8005040a00ac001807300b629f40e18c050dd6035c5ff80b3253a17dc02a405b907625042ae4055856e2d8a002c009094619f400a852506aa00e430e8b45242615bc10e83b9052600142fb8fef0386000a020c4790a4a0d5401c861d099a1a1c3de8b7f095612b402a81990ace010405180e305da036410d4059980a2ffc2c48bfc80ab1a1c25684ab0c3a2dfc0fd852506aa00e402a923706e6038a02ac479261100e629285270071012e9bd80668093184c05a40478c6636c4122404181460fea01dc16b1fdd001e97c803b047e0ba42e280e9000d00f6143869f070e09e40ba861b099d00ee179815d0a4e4be40a8801b0bce152c0fc400783b20734003863702be150c03440338a4e004a015c02b0066004a01bd16b054e407201ad035054e4672019cc91005b402c0e482a08057004c0578c9107b60a52009c001002645843388051005622ec00d82f2805700b40099161006600ac3f287f105d20b4416c8110805700b48da802b224a0a8c009916100a20c2c44e82651eae436c01d8061207d00ce009916100564494193831923120ea48b9402d80260bdc8b0401380261af458592ad00261af40b64013805644948da82a300661c6c01a91b7065e00b486d84c90fd6204401b8013236a00ac892802d21b613243f58895054600cc38d830b006a46dc197827b236207d49ec91728027004c8da802b224a00b486d84c90fd6204401a91b7065e00cc38d82a3006f0d6c1cf80010275004e0159125236a0a8c019871b061600d48db832f005a436c13d91b106aa1b7c09884c90fd622543f287f500264624154940b074200dca828509017237b409685e5214604e4941403780661e645858037253246d40159125005a436c15180330e360c2c01a91b7065e09ec8d8903f08a608a48d34037806600d40a682a90d2d00b628891b1006a00b40159125236a46dc19785ff0fd622543638f40805b00ac892802d007610e481f40358a52004c8c4803522e60cfc8da802b224a436c19682a306160fec2878040806b46d4015912521b613243f387a30fd620443f288070fea0cb4019871b05460c2c00991890552046401a8301073e0e742f285e3006e08cc32690a30272090c1594035a1b646d4015912509921f9c3d1861b00661c6c151830b06ba451c16d82550d561ae435f864d049e02dc31387390ec900ce0159125236a0a8c058802b224a004c8c480330c3625ec8b98319236a143c8d8811f0a52436c26487e50fda201c3e68625070a3c8a019c02b224a46d415183e10161004e015912500260b1401990a3006a1af43438b0b095e46cc91e802b078e449419391b70e8e31e40d48c93049a160c36e40358066428c00991b70056449419382c5078e0f8401a84850d0e00540248cbb02b61d1c1ac819f236500d60159125064e46d415182c504c21fac44a801307c200cc85191b7006a12bc1e891b2806b1a1c0248ca2806700ac8928013236e183c19382c51e7e00cc04785650fca1fb43f587e70fea1eec44a88110f46011c941927f056217842f286630cce00d48da83e105461b9c32687870e8e03b4358889f112e21243ff849b017a4a241f288b706be0e7201ac02b224a0b1400991b70aca1f943fa804724fe46b4941865f006a1fb43dd803300ee191c01e4047874200d40159125002646dc2b287ed0f76023c01982c50d0e121402f80bc806b00ac8928013236e15943f387a30fd622543f287f50c1e0c9c16286ab0d7a1afc8da83e1054602dc32685e10c4e178c941814b0dce54141e78c9a802700ac8928327058a0f1c154825d0c3646d418582a304c21f943f387f50f46004c85180352506178402386ab0d721afc326824f0e361bf429483cd01c5011e0159125058a004c8518035064e09748da82a304c21f943fa92830cbe0ad48d6803b0fda1eec30d86810fee00f62428ef9236500d6009802b07420e8c8b98df9078e0aa429080e28027004c01a8529027500d60159125058a0c9c12e91b50546098429091b30fda1f34097802b224a0c9c1d7401380564494193825d236a0a8c16282610fca481c3fa83c7021a00f416a91ad1c7e49fc8b983a11bf2436c0258035236623245a58013090a14ac2b0850f2361004e30d83c701aa1a1c2898847012e336c00982090a32))) (q (q (ReplayFast.packedGroup 5 0x10c138400b8016006c00b80010a4614a482e807d003d002e00880130036005c00a8027089a148c294800b003e01f40ee91da803f007c00d80010022004c00a8775065e159c141400b803e006c0058011002600048e4939900fa1dd2013c01108b2004a00fc00b04ba44d40088013000211647fd401b8002002c013401780020044009800b002a009c343825d090a000446288d50365002e00a8687002e0044009801b0016000405b84850b2a00c49f4801f01d600cc015802e8017002c00080788067000403f80991c9d00c6008801b016e16540a28442805f0b4c727402b800200aa00fc001047e0324797842b0099006e00a8b0b29a5005e00880130002008400a801705d203a432b8485035a042c00f801b0792034200fc0010042042c727836f07f60cec00f402b86760dbc00fc34901ca06cc04a82828037000400b924b270208ac30c921d078e094c005802105d20fdc0ed821f15820754a5a813e802f000412e82a100422bbc000825d0542008400b8acb15b60044009800b0f0e0fb400d80ab15c208b49709303039e261440f875d0b3222940cb84168037008456d800b053e2ba412380010b89005e000823f003e1712008c25d1922004477f8527083e00ac000842b26e609fc08086e900c500460008c910a4e107c01580211dfe005c00d8011005e061456d809d058e01448b5845322c900be00b841f0056000482f802f00fa147c82e402f80023fec07c80308023005c20f802b000203e40088485005e061482f8ffb00631fa4028901c805f0f1c0108ae100020084a5a86e915d1006e20f802b01f2006c008848500a2041200dc001003500a600a802e801f03ac010883d00ae4a0400788b503f2151401f400b802a01d40058001004f005402482a080170054027807500a2187c7189291259a00c434b842b0b8a002c00b827d047e2c2c01b868305220b2433689910069002600180271dfe0024013919d002a11e412f4009804e002477f909c8013009c0048c91004f19d481c8015004d000e00182f28013022c105911f207200a405580030012128c8cb919d01220bcc07d805122ba02840bb86690d4e0cb41978039074201946fc91a4805b000c040401d855e1b4a00bc001002e107c12e9446802f428c29290a3002e324483f4017a16e428c29390730056428c28f850d020642ca002c0030c3e3412001c0170d7a02dc00e85270d7a149435f86b9192200140dc80f5002e0ba409e8003002a0a6411c84ed0aae130a00ec6bd0012005c05b40038002000a00dcf9d0066026c7f24003802e1aac35f86b900363bfc64880090a3e149c002802d20de06e421b86bd0c4e) (ReplayFast.packedGroup 4 0x741fd800980120a9c009401d80520034015800f00fe0f1c0008949158208541069381003a021a007c02103aa47cc025800f003d00ae0068018805300047f7800500d6008403f810b049a0e4c1c082f906ce237c63e40258002005401d401180160054753400f87260dec00580210cee0baa006c247000217149668247000217142aa800d002a196c00785250a92179c05b400f8cae155400a865b020e00340608025001e004429380b6804b155401081f8801f031c0068255048e0d541ac8129004a25f4157400d8052091c00080150b8a00b40158d1705d212ec34b800d07aa02b4007402d8042031c0608555263e22d43b4834c805700540c3800a8053000400a8fef0aaa196a009c25d00523fcc30f8003192240c49248012805309740168e4f202a002412d8003041603e477f8fcb0fd212140058001002a027a013c2110015007e01081d5001600540e980db05d60e04038401b990a136463f400580364b3464880048037006c00a861f03f6014400083c3085624f200dc0150d0e0004129830e8033002c0108028802706c400085c5047e004c21580150d360222009c01305d1005e000842b27024dcc00c8e1480270004215800b002a03a410f8113047e004c0ac80150c3e04d2009c001083e393a008d3f301d20a3c0878045028e)) (q (ReplayFast.packedGroup 3 0x31405f8277001d001e004823f001a000400380130096005c0d68026802f085c07482cc8027001c00480011fde00140078107002d003e006800b000200540d680271a2e03ca003c009047e000401091f31fde001c00281eb04d63bec083924906a617b4094830302fe063a004c00d00160054014800f009e00248f9804b03560e0400d400980560054006800f009e00a412a800b000200840468013001209340d38ac109ca4e043918052802700ac00782e9011a00a4143800507ee00945608305042a264433d87670341003e0068019005200340078029000200740048255002a004c1fb8ac127021c8c34340138002) (q (ReplayFast.packedGroup 2 0x2c0ab9323188e01b46294007802a001403a84eb001500060008005001a03ac0084001800a0004006800b035a03da002c001001208fc003800f1fde4ff406e80051922004c08980c502f2037c9248efb0bda068a009c217020e008a007c009047e0034000800f01d617140648026801f002411f80010226) (ReplayFast.packedGroup 0 0x60afc0068007000a0044612800116de0ba49098461002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30992 : (runProg 6 (evenMask 217) (s30992,get4 s30992 0) p30992).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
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
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h28 h36 h84 h86 h88 h96 h104 h106 h108 h118 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30992 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,Z6761,(R u1 Z5 1)⟩,⟨(R u15 Z732 15),Z4482,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5232 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z6028,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3760,Z6914,(R Z188 u84 84)⟩,⟨Z940,(R (R Z4773 u84 84) u96 96),Z940,Z940⟩,⟨Z1922,(R Z5346 u86 86),Z1922,Z1922⟩,⟨(R (R u118 Z2800 118) u126 126),Z6170,(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4054 u84 84),Z7184,(R Z378 u24 24)⟩,⟨Z1259,(R Z4947 u86 86),Z1259,Z1259⟩,⟨(R Z2108 u42 42),Z5584,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3024 63),Z6408,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z565,(R Z4236 u84 84),Z7622,Z565⟩,⟨(R u28 Z1402 28),(R Z5084 u86 86),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2345,Z5828,Z2345,Z2345⟩,⟨(R u127 Z3263 127),Z6616,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,Z6789,(R u65 Z30 65)⟩,⟨(R u79 Z753 79),(R Z4546 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1724 36),(R (R Z5262 u84 84) u96 96),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u113 Z2575 113),Z6066,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3832,Z6993,(R u65 Z233 65)⟩,⟨(R u28 Z984 28),(R Z4827 u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1955,(R Z5386 u86 86),Z1955,Z1955⟩,⟨(R u127 Z2846 127),(R Z6208 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4106,Z7247,(R u65 Z434 65)⟩,⟨Z1296,Z4987,Z1296,Z1296⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5647,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u28 Z3086 28),(R Z6507 u104 104),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4272 u86 86) u96 96),Z7727,(R u15 Z634 15)⟩,⟨Z1447,Z5134,Z1447,Z1447⟩,⟨(R u106 Z2375 106),Z5863,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3317,(R Z6652 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3668,Z6842,(R u65 Z64 65)⟩,⟨(R u79 Z788 79),Z4676,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),(R Z5299 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2645,Z6098,Z2645,Z2645⟩⟩,⟨⟨Z277,Z3878,Z7050,Z277⟩,⟨(R Z1074 u86 86),Z4889,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2024 u104 104),(R Z5420 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u88 Z2903 88),Z6258,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4148 u96 96),(R Z7346 u104 104),(R Z485 u42 42)⟩,⟨Z1322,Z5027,Z1322,Z1322⟩,⟨(R u108 Z2223 108),(R Z5722 u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3166 127),(R Z6542 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z690,Z4350,Z7767,Z690⟩,⟨Z1496,Z5169,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5955,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3395,Z6708,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3706,(R Z6868 u104 104),(R u65 Z116 65)⟩,⟨Z886,Z4733,Z886,Z886⟩,⟨Z1871,(R (R Z5316 u86 86) u96 96),Z1871,Z1871⟩,⟨(R u49 Z2712 49),Z6136,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3992,Z7136,(R u15 Z317 15)⟩,⟨(R u88 Z1162 88),(R (R Z4926 u84 84) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u36 Z2042 36),(R (R Z5541 u96 96) u126 126),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2965,Z6310,Z2965,Z2965⟩⟩,⟨⟨Z512,(R Z4194 u84 84),(R Z7446 u104 104),Z512⟩,⟨Z1356,(R (R Z5057 u84 84) u86 86),Z1356,Z1356⟩,⟨Z2300,Z5794,Z2300,Z2300⟩,⟨(R u63 Z3241 63),(R Z6575 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z712,Z4416,Z712,Z712⟩,⟨Z1514,(R (R Z5203 u84 84) u86 86),Z1514,Z1514⟩,⟨(R u49 Z2514 49),Z5996,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3465,Z6739,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3555,Z6769,(R u1 Z18 1)⟩,⟨(R u15 Z741 15),(R Z4510 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5236 u84 84) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z6034,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3764,Z6935,(R (R Z192 u84 84) u100 100)⟩,⟨Z963,(R Z4781 u84 84),Z963,Z963⟩,⟨Z1926,(R (R Z5351 u86 86) u126 126),Z1926,Z1926⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),Z6184,(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u88 Z385 88),Z4062,Z7193,(R u88 Z385 88)⟩,⟨Z1274,(R (R Z4951 u86 86) u126 126),Z1274,Z1274⟩,⟨Z2135,(R Z5599 u96 96),Z2135,Z2135⟩,⟨(R u127 Z3049 127),Z6420,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z593,(R Z4244 u84 84),(R Z7690 u104 104),Z593⟩,⟨(R u28 Z1406 28),Z5089,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2351,Z5832,Z2351,Z2351⟩,⟨(R u63 Z3267 63),Z6627,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R Z6811 u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z4592,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z1756 106),(R (R Z5266 u84 84) u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2597 49),Z6072,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z244,Z3849,(R Z7002 u104 104),Z244⟩,⟨Z1023,(R Z4853 u96 96),Z1023,Z1023⟩,⟨(R u118 Z1960 118),(R Z5394 u86 86),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u127 Z2852 127),Z6220,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4120 u126 126),Z7254,(R u65 Z446 65)⟩,⟨(R u28 Z1300 28),(R Z5003 u96 96),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5660 u96 96),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3109 108),Z6519,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4296 u86 86),Z7738,(R u79 Z648 79)⟩,⟨Z1478,(R Z5139 u96 96),Z1478,Z1478⟩,⟨(R u106 Z2381 106),Z5869,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3325,Z6663,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,Z6848,(R u65 Z68 65)⟩,⟨(R Z810 u96 96),(R Z4692 u126 126),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u36 Z1819 36),(R Z5304 u84 84),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u36 Z2666 36),Z6104,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨Z288,Z3882,(R Z7100 u104 104),Z288⟩,⟨Z1084,Z4898,Z1084,Z1084⟩,⟨Z2029,Z5439,Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R Z6267 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z491,Z4168,Z7358,Z491⟩,⟨Z1332,Z5033,Z1332,Z1332⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5728 u96 96),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3198 u54 54),Z6547,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z696,Z4364,(R Z7778 u104 104),Z696⟩,⟨Z1501,(R Z5182 u126 126),Z1501,Z1501⟩,⟨Z2454,Z5962,Z2454,Z2454⟩,⟨Z3413,Z6716,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,Z6878,(R u65 Z127 65)⟩,⟨Z910,(R Z4740 u96 96),Z910,Z910⟩,⟨Z1892,(R Z5328 u86 86),Z1892,Z1892⟩,⟨(R u49 Z2719 49),(R Z6142 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4006 u96 96),Z7144,(R u79 Z334 79)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4933 u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2046,Z5555,Z2046,Z2046⟩,⟨(R Z2988 u42 42),Z6316,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4199 u84 84),(R Z7470 u104 104),(R u15 Z530 15)⟩,⟨(R Z1388 u92 92),(R Z5064 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2326,(R Z5806 u126 126),Z2326,Z2326⟩,⟨(R u127 Z3249 127),Z6588,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z717,(R Z4428 u96 96),Z717,Z717⟩,⟨Z1518,(R (R (R Z5207 u84 84) u86 86) u126 126),Z1518,Z1518⟩,⟨(R u113 Z2525 113),(R Z6004 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3491,Z6744,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z6776,(R u65 Z22 65)⟩,⟨(R u79 Z745 79),(R Z4524 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5244 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z6042,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,Z6943,(R u1 Z201 1)⟩,⟨(R Z967 u84 84),(R (R Z4788 u86 86) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1933,(R Z5361 u86 86),Z1933,Z1933⟩,⟨(R u63 Z2811 63),Z6195,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4072,Z7218,(R u88 Z396 88)⟩,⟨Z1286,Z4974,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5606 u96 96),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3057 127),Z6436,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z604 108),(R (R Z4252 u84 84) u126 126),(R Z7698 u104 104),(R u108 Z604 108)⟩,⟨(R u28 Z1410 28),Z5106,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2358,(R Z5836 u126 126),Z2358,Z2358⟩,⟨(R u63 Z3271 63),(R Z6632 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3637,Z6829,(R u1 Z40 1)⟩,⟨(R u15 Z763 15),(R Z4620 u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1770 36),(R Z5280 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2622 113),Z6078,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z261,Z3862,(R Z7016 u104 104),Z261⟩,⟨Z1044,Z4872,Z1044,Z1044⟩,⟨(R Z1972 u104 104),(R Z5408 u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2883 u24 24) u54 54),Z6231,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4128 u86 86),Z7264,(R u65 Z452 65)⟩,⟨(R u28 Z1304 28),(R Z5009 u96 96),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u106 Z2187 106),(R Z5679 u126 126),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3124,Z6532,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z4316,(R Z7748 u104 104),(R u79 Z659 79)⟩,⟨Z1482,(R Z5146 u96 96),Z1482,Z1482⟩,⟨Z2389,Z5883,Z2389,Z2389⟩,⟨Z3351,Z6672,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z87,Z3684,Z6853,Z87⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4708 u126 126),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u36 Z1825 36),(R Z5308 u84 84),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2684,Z6112,Z2684,Z2684⟩⟩,⟨⟨(R Z296 u86 86),Z3886,Z7119,(R Z296 u86 86)⟩,⟨Z1129,Z4912,Z1129,Z1129⟩,⟨Z2034,Z5509,Z2034,Z2034⟩,⟨(R u113 Z2943 113),Z6278,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u106 Z498 106),Z4174,(R Z7380 u104 104),(R u106 Z498 106)⟩,⟨(R Z1336 u92 92),Z5047,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u108 Z2275 108),(R (R Z5746 u96 96) u126 126),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3202 u54 54),Z6556,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z704,(R Z4380 u96 96),Z7795,Z704⟩,⟨Z1505,(R Z5191 u126 126),Z1505,Z1505⟩,⟨Z2478,Z5972,Z2478,Z2478⟩,⟨Z3434,Z6725,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3739,Z6891,Z139⟩,⟨(R Z914 u84 84),Z4749,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1897,(R Z5334 u86 86),Z1897,Z1897⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6148,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z343 79),Z4020,Z7167,(R u79 Z343 79)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4937 u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2050,Z5564,Z2050,Z2050⟩,⟨(R u106 Z2994 106),Z6326,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4206 u84 84),Z7587,(R u79 Z544 79)⟩,⟨Z1393,(R Z5070 u84 84),Z1393,Z1393⟩,⟨Z2331,Z5811,Z2331,Z2331⟩,⟨(R u127 Z3253 127),Z6599,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z721,Z4454,Z721,Z721⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5222 u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2529 113),Z6013,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,Z6749,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,Z6784,(R u65 Z26 65)⟩,⟨(R u79 Z749 79),(R Z4538 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5255 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2571 113),Z6058,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R Z6985 u104 104),(R u65 Z225 65)⟩,⟨Z974,Z4818,Z974,Z974⟩,⟨Z1942,(R (R Z5370 u86 86) u96 96),Z1942,Z1942⟩,⟨(R u127 Z2834 127),Z6202,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4092,Z7238,(R u1 Z414 1)⟩,⟨(R u28 Z1290 28),(R Z4980 u96 96),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u106 Z2170 106),Z5628,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3068,Z6494,Z3068,Z3068⟩⟩,⟨⟨Z618,(R Z4260 u86 86),(R Z7712 u104 104),Z618⟩,⟨(R u28 Z1414 28),(R Z5114 u126 126),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2368,(R Z5856 u126 126),Z2368,Z2368⟩,⟨(R u127 Z3295 127),(R Z6643 u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3654,Z6836,(R u1 Z44 1)⟩,⟨(R u15 Z767 15),Z4636,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1785,(R (R Z5284 u84 84) u126 126),Z1785,Z1785⟩,⟨(R u113 Z2633 113),Z6088,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z269,Z3873,Z7040,Z269⟩,⟨Z1064,Z4878,Z1064,Z1064⟩,⟨Z2002,(R (R Z5414 u86 86) u126 126),Z2002,Z2002⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6244,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R Z481 u42 42),Z4138,Z7287,(R Z481 u42 42)⟩,⟨Z1308,Z5023,Z1308,Z1308⟩,⟨(R Z2212 u44 44),(R Z5717 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3162 127),Z6538,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z676,(R Z4328 u96 96),Z7755,Z676⟩,⟨Z1492,Z5163,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5931,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3376,Z6699,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,Z6862,(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4720 u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1834 36),(R (R Z5312 u84 84) u126 126),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6128,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z300,Z3980,Z7128,Z300⟩,⟨(R u88 Z1156 88),(R Z4920 u126 126),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2038,(R Z5521 u96 96),Z2038,Z2038⟩,⟨(R u113 Z2953 113),Z6290,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z502,(R Z4186 u126 126),(R Z7437 u104 104),Z502⟩,⟨(R Z1340 u92 92),Z5052,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5750 u96 96),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u63 Z3235 63),Z6566,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z708,Z4412,(R Z7820 u104 104),Z708⟩,⟨Z1510,(R (R Z5196 u84 84) u86 86),Z1510,Z1510⟩,⟨(R Z2504 u104 104),Z5991,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3456,Z6731,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3747,Z6906,(R u36 Z161 36)⟩,⟨Z934,(R Z4767 u126 126),Z934,Z934⟩,⟨Z1911,(R (R Z5339 u86 86) u126 126),Z1911,Z1911⟩,⟨(R u113 Z2744 113),Z6160,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z353,Z4036,Z7177,Z353⟩,⟨Z1247,(R (R Z4941 u86 86) u96 96),Z1247,Z1247⟩,⟨Z2096,Z5579,Z2096,Z2096⟩,⟨Z3006,Z6340,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z555 79),(R Z4222 u84 84),Z7604,(R u79 Z555 79)⟩,⟨(R u28 Z1398 28),(R Z5075 u86 86),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2341,Z5823,Z2341,Z2341⟩,⟨(R u127 Z3257 127),(R Z6604 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4466 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1551 u86 86) u126 126),(R Z5227 u84 84),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u113 Z2533 113),Z6020,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3528,Z6756,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3540,Z6763,(R u1 Z9 1)⟩,⟨(R u15 Z734 15),Z4494,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5233 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z6030,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3761,Z6917,(R Z189 u100 100)⟩,⟨Z941,(R Z4775 u84 84),Z941,Z941⟩,⟨Z1923,(R Z5347 u86 86),Z1923,Z1923⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),Z6172,(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4056 u84 84),Z7185,(R Z379 u24 24)⟩,⟨Z1260,(R Z4948 u86 86),Z1260,Z1260⟩,⟨(R u106 Z2110 106),(R Z5586 u126 126),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3025 63),Z6410,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u28 Z577 28),(R Z4238 u84 84),Z7629,(R u28 Z577 28)⟩,⟨(R u28 Z1403 28),(R Z5085 u86 86),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2347,Z5829,Z2347,Z2347⟩,⟨Z3264,Z6619,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,Z6790,(R u65 Z32 65)⟩,⟨(R u79 Z754 79),(R Z4548 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1725 36),(R (R Z5263 u84 84) u96 96),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u113 Z2576 113),Z6067,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3842,(R Z6994 u104 104),(R u65 Z237 65)⟩,⟨(R u28 Z985 28),Z4836,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u118 Z1956 118),(R Z5388 u86 86),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z2847 127),Z6210,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4108,Z7248,(R u65 Z437 65)⟩,⟨Z1297,Z4988,Z1297,Z1297⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5648,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z3092 u44 44),Z6510,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4278 u86 86),Z7729,(R u79 Z645 79)⟩,⟨Z1452,Z5135,Z1452,Z1452⟩,⟨Z2376,Z5864,Z2376,Z2376⟩,⟨Z3320,Z6658,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,Z6844,(R u65 Z65 65)⟩,⟨(R u79 Z789 79),Z4678,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1814 u100 100),(R Z5301 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2647,Z6099,Z2647,Z2647⟩⟩,⟨⟨Z282,Z3879,Z7052,Z282⟩,⟨Z1075,Z4890,Z1075,Z1075⟩,⟨(R Z2025 u104 104),Z5429,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,Z6260,Z2912,Z2912⟩⟩,⟨⟨Z486,Z4156,Z7349,Z486⟩,⟨Z1323,(R Z5028 u126 126),Z1323,Z1323⟩,⟨(R u108 Z2224 108),(R Z5723 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3175 u126 126),(R Z6543 u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z691,Z4354,(R Z7769 u104 104),Z691⟩,⟨Z1497,(R Z5171 u126 126),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5956,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,Z6713,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,Z6870,(R u65 Z117 65)⟩,⟨Z887,(R Z4734 u84 84),Z887,Z887⟩,⟨Z1873,(R Z5323 u86 86),Z1873,Z1873⟩,⟨(R u49 Z2713 49),Z6138,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3996,(R Z7138 u104 104),(R u15 Z320 15)⟩,⟨Z1168,(R Z4928 u84 84),Z1168,Z1168⟩,⟨(R u36 Z2043 36),Z5551,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2976,Z6311,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z518 15),(R Z4196 u84 84),Z7450,(R u15 Z518 15)⟩,⟨Z1381,(R Z5059 u84 84),Z1381,Z1381⟩,⟨Z2312,Z5802,Z2312,Z2312⟩,⟨(R u63 Z3244 63),(R Z6576 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z714,(R Z4420 u126 126),Z714,Z714⟩,⟨Z1515,(R (R Z5204 u84 84) u86 86),Z1515,Z1515⟩,⟨(R u49 Z2515 49),Z6000,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3467,Z6740,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3560,(R Z6772 u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z742 79),(R Z4512 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R Z5238 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2545 49),Z6036,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3765,Z6936,(R (R Z193 u84 84) u100 100)⟩,⟨(R Z964 u84 84),(R Z4782 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,(R (R Z5352 u86 86) u96 96),Z1928,Z1928⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),Z6190,(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨Z390,Z4064,(R Z7195 u104 104),Z390⟩,⟨Z1282,(R Z4955 u96 96),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5600 u96 96),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3050 127),Z6426,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4246 u84 84),Z7693,(R u108 Z595 108)⟩,⟨(R u28 Z1407 28),Z5102,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2352,Z5833,Z2352,Z2352⟩,⟨(R u63 Z3268 63),Z6628,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,Z6812,(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4600,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z1758 106),(R (R (R Z5267 u84 84) u96 96) u126 126),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2598 49),(R Z6074 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z247,Z3854,Z7006,Z247⟩,⟨Z1025,(R Z4857 u96 96),Z1025,Z1025⟩,⟨(R u118 Z1967 118),(R (R Z5396 u86 86) u126 126),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2859,Z6222,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),(R Z4122 u84 84),(R Z7258 u104 104),(R u65 Z447 65)⟩,⟨(R u28 Z1301 28),(R Z5004 u96 96),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R u106 Z2179 106),(R Z5661 u96 96),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u108 Z3111 108),Z6520,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4298 u86 86),Z7740,(R u79 Z656 79)⟩,⟨Z1479,(R Z5143 u96 96),Z1479,Z1479⟩,⟨Z2383,(R Z5870 u126 126),Z2383,Z2383⟩,⟨Z3326,Z6664,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,(R Z6849 u104 104),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4694,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1821 36),(R Z5305 u84 84),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u36 Z2667 36),Z6106,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨Z291,Z3883,Z7104,Z291⟩,⟨Z1093,(R Z4904 u84 84),Z1093,Z1093⟩,⟨(R u36 Z2031 36),(R Z5462 u96 96),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u49 Z2929 49),(R Z6268 u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u106 Z492 106),Z4169,Z7359,(R u106 Z492 106)⟩,⟨Z1333,Z5042,Z1333,Z1333⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5729 u96 96),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R Z3199 u54 54),Z6548,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z697,(R Z4366 u126 126),(R Z7779 u104 104),Z697⟩,⟨Z1502,Z5184,Z1502,Z1502⟩,⟨(R Z2475 u44 44),Z5964,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3417,Z6720,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,Z6880,(R u65 Z128 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4742,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1893,(R (R Z5329 u86 86) u96 96),Z1893,Z1893⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6143 u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4008 u96 96),(R Z7154 u104 104),(R u79 Z335 79)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4934 u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u36 Z2047 36),Z5557,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2989 u42 42),(R Z6322 u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4200 u84 84),(R Z7471 u104 104),(R u15 Z531 15)⟩,⟨(R Z1389 u92 92),(R Z5067 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2328,Z5807,Z2328,Z2328⟩,⟨(R u127 Z3250 127),Z6590,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z718,Z4438,Z718,Z718⟩,⟨Z1519,(R Z5209 u84 84),Z1519,Z1519⟩,⟨(R u113 Z2526 113),Z6006,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3493,Z6745,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z6778,(R u65 Z23 65)⟩,⟨(R u79 Z746 79),(R Z4532 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5245 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6043,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u1 Z207 1),Z3794,(R Z6964 u104 104),(R u1 Z207 1)⟩,⟨Z969,(R Z4795 u86 86),Z969,Z969⟩,⟨Z1935,(R (R Z5362 u86 86) u126 126),Z1935,Z1935⟩,⟨(R u63 Z2814 63),Z6196,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4080 u96 96),(R Z7220 u104 104),(R Z401 u104 104)⟩,⟨Z1287,Z4975,Z1287,Z1287⟩,⟨(R u106 Z2167 106),(R (R Z5607 u96 96) u126 126),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3061 127),Z6440,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4254 u86 86),Z7702,(R u108 Z606 108)⟩,⟨(R u28 Z1411 28),Z5110,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2362,Z5853,Z2362,Z2362⟩,⟨(R u63 Z3272 63),(R Z6639 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,Z6830,(R u1 Z41 1)⟩,⟨(R u15 Z764 15),Z4628,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z1773 36),(R Z5281 u84 84),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2623 113),Z6079,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z262,Z3863,(R Z7018 u104 104),Z262⟩,⟨Z1046,Z4873,Z1046,Z1046⟩,⟨Z1977,(R (R Z5411 u86 86) u126 126),Z1977,Z1977⟩,⟨(R Z2884 u24 24),Z6232,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z459,Z4130,(R Z7274 u104 104),Z459⟩,⟨Z1305,(R Z5010 u96 96),Z1305,Z1305⟩,⟨Z2189,Z5683,Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z6534,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4320,(R Z7750 u104 104),(R u79 Z660 79)⟩,⟨Z1483,(R (R Z5147 u96 96) u126 126),Z1483,Z1483⟩,⟨(R u106 Z2392 106),Z5886,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3357,Z6691,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3686,Z6855,Z88⟩,⟨(R u113 (R u65 Z847 65) 113),Z4712,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1828 36),(R (R Z5309 u84 84) u126 126),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2694 u100 100),Z6118,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z297 u86 86),Z3942,(R Z7121 u104 104),(R Z297 u86 86)⟩,⟨Z1142,Z4916,Z1142,Z1142⟩,⟨(R u36 Z2035 36),(R Z5510 u96 96),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2946 113),Z6280,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z499,Z4176,Z7392,Z499⟩,⟨(R Z1337 u92 92),Z5049,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 Z2278 108),(R Z5747 u96 96),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3203 u54 54),Z6558,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z705,Z4392,(R Z7799 u104 104),Z705⟩,⟨Z1507,(R (R Z5193 u84 84) u86 86),Z1507,Z1507⟩,⟨(R Z2479 u44 44),Z5980,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3451,Z6727,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3742,(R Z6894 u104 104),Z141⟩,⟨(R Z915 u86 86),(R Z4751 u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1899,(R Z5336 u86 86),Z1899,Z1899⟩,⟨(R u113 Z2738 113),Z6154,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4028,Z7169,(R u79 Z344 79)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z4938 u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2054,Z5573,Z2054,Z2054⟩,⟨Z2995,Z6334,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z545 79),(R Z4208 u84 84),(R Z7590 u104 104),(R u79 Z545 79)⟩,⟨(R u28 Z1395 28),(R Z5071 u84 84),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2338,Z5812,Z2338,Z2338⟩,⟨(R u127 Z3254 127),Z6600,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z722,Z4456,Z722,Z722⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5223 u84 84),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R u113 Z2530 113),Z6016,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,Z6753,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z6785,(R u65 Z27 65)⟩,⟨(R u79 Z750 79),(R Z4540 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5256 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6062,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,Z6988,(R u65 Z226 65)⟩,⟨(R u28 Z978 28),Z4822,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1945 u54 54),(R (R Z5371 u86 86) u96 96),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u127 Z2837 127),Z6204,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4098,(R Z7241 u104 104),(R u1 Z415 1)⟩,⟨(R u28 Z1291 28),Z4982,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u106 Z2171 106),Z5629,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3071,Z6495,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),(R Z4262 u86 86),(R Z7714 u104 104),(R u15 Z621 15)⟩,⟨(R u28 Z1415 28),(R Z5116 u96 96),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R Z2369 u42 42),Z5857,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3296 127),(R Z6644 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,Z6838,(R u1 Z45 1)⟩,⟨(R u15 Z768 15),Z4644,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1791,(R Z5288 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2634 113),Z6090,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z270,Z3874,Z7042,Z270⟩,⟨(R Z1070 u86 86),Z4879,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2015,(R (R Z5417 u86 86) u126 126),Z2015,Z2015⟩,⟨(R u118 Z2896 118),Z6250,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R Z482 u42 42),Z4142,Z7291,(R Z482 u42 42)⟩,⟨Z1319,Z5024,Z1319,Z1319⟩,⟨(R Z2214 u44 44),(R Z5719 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3163 127),Z6539,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z682,Z4334,Z7756,Z682⟩,⟨Z1493,(R Z5164 u126 126),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5938,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,Z6700,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3701,(R Z6863 u104 104),(R u1 Z103 1)⟩,⟨Z864,Z4724,Z864,Z864⟩,⟨(R u36 Z1837 36),(R Z5313 u86 86),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6130,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3982 u84 84),(R Z7130 u104 104),(R u15 Z302 15)⟩,⟨(R u88 Z1158 88),(R (R Z4921 u84 84) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2039,Z5530,Z2039,Z2039⟩,⟨(R u113 Z2955 113),Z6292,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4188 u126 126),Z7440,(R u106 Z503 106)⟩,⟨Z1341,(R Z5053 u126 126),Z1341,Z1341⟩,⟨(R u108 Z2287 108),(R (R Z5751 u96 96) u126 126),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3237 63),Z6567,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z709,Z4413,(R Z7827 u104 104),Z709⟩,⟨Z1511,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1511,Z1511⟩,⟨(R u49 Z2509 49),Z5992,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3458,Z6733,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z162,Z3756,Z6907,Z162⟩,⟨Z935,(R (R Z4768 u84 84) u86 86),Z935,Z935⟩,⟨Z1918,(R Z5340 u86 86),Z1918,Z1918⟩,⟨(R u113 Z2745 113),Z6166,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z366,(R Z4046 u126 126),Z7178,Z366⟩,⟨Z1248,(R Z4943 u86 86),Z1248,Z1248⟩,⟨(R Z2104 u42 42),Z5581,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3007 106),Z6346,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4224 u84 84),Z7611,(R u79 Z556 79)⟩,⟨(R u28 Z1399 28),(R Z5076 u86 86),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2342,Z5824,Z2342,Z2342⟩,⟨(R u127 Z3258 127),Z6607,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4468 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),(R Z5229 u84 84),(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R u113 Z2534 113),Z6025,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3531,(R Z6757 u104 104),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3542,Z6764,(R u1 Z12 1)⟩,⟨(R u15 Z735 15),Z4498,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5234 u84 84) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z6031,Z2541,Z2541⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3762,Z6921,(R (R Z190 u84 84) u100 100)⟩,⟨Z960,(R Z4776 u84 84),Z960,Z960⟩,⟨Z1924,(R Z5348 u86 86),Z1924,Z1924⟩,⟨(R u118 (R Z2802 u86 86) 118),Z6174,(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨Z380,(R Z4058 u86 86),Z7191,Z380⟩,⟨Z1262,(R Z4949 u86 86),Z1262,Z1262⟩,⟨(R u106 Z2115 106),(R Z5587 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3037 63),Z6412,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4240 u84 84),Z7631,(R u28 Z579 28)⟩,⟨(R u28 Z1404 28),(R Z5086 u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2348,Z5830,Z2348,Z2348⟩,⟨(R u63 Z3265 63),Z6620,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,Z6792,(R u65 Z34 65)⟩,⟨(R u79 Z755 79),(R (R Z4550 u96 96) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1737 u42 42),(R (R Z5264 u84 84) u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2577 113),Z6068,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3847,Z6997,(R u65 Z238 65)⟩,⟨Z986,(R Z4850 u96 96),Z986,Z986⟩,⟨Z1957,(R (R Z5389 u86 86) u126 126),Z1957,Z1957⟩,⟨(R u127 Z2849 127),Z6212,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4112,(R Z7250 u104 104),(R u65 Z440 65)⟩,⟨Z1298,Z4989,Z1298,Z1298⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5654 u96 96),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u108 Z3100 108),Z6512,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4282 u86 86),Z7731,(R u79 Z646 79)⟩,⟨Z1470,Z5136,Z1470,Z1470⟩,⟨Z2378,(R Z5865 u126 126),Z2378,Z2378⟩,⟨Z3321,Z6659,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,Z6845,(R u65 Z66 65)⟩,⟨(R u79 Z791 79),Z4680,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1815 u100 100),(R (R Z5302 u84 84) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u36 Z2664 36),Z6100,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z284,Z3880,(R Z7075 u104 104),Z284⟩,⟨Z1081,Z4892,Z1081,Z1081⟩,⟨(R Z2027 u104 104),(R Z5432 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2917 49),Z6264,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z488,Z4158,Z7350,Z488⟩,⟨Z1324,Z5030,Z1324,Z1324⟩,⟨Z2235,(R (R Z5724 u96 96) u126 126),Z2235,Z2235⟩,⟨Z3189,(R Z6544 u104 104),Z3189,Z3189⟩⟩,⟨⟨Z694,Z4356,Z7772,Z694⟩,⟨Z1499,Z5178,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5958,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3399,Z6714,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z6871,(R u65 Z118 65)⟩,⟨Z888,Z4737,Z888,Z888⟩,⟨Z1879,(R (R Z5326 u86 86) u126 126),Z1879,Z1879⟩,⟨(R u49 Z2717 49),Z6139,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4000,Z7141,(R u79 Z328 79)⟩,⟨Z1181,(R Z4929 u84 84),Z1181,Z1181⟩,⟨Z2044,Z5553,Z2044,Z2044⟩,⟨(R Z2986 u42 42),Z6312,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4197 u84 84),(R Z7454 u104 104),(R u15 Z519 15)⟩,⟨Z1382,(R Z5060 u84 84),Z1382,Z1382⟩,⟨Z2318,Z5803,Z2318,Z2318⟩,⟨(R u63 Z3247 63),Z6579,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z715,Z4422,Z715,Z715⟩,⟨Z1516,(R (R Z5205 u84 84) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2518 49),(R Z6002 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3488,(R Z6741 u104 104),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,Z6773,(R u65 Z20 65)⟩,⟨(R u79 Z743 79),(R Z4520 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,(R Z5239 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2549 49),Z6038,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z194,Z3771,Z6937,Z194⟩,⟨(R Z965 u84 84),(R (R Z4783 u84 84) u126 126),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1929,(R Z5354 u86 86),Z1929,Z1929⟩,⟨Z2806,Z6192,Z2806,Z2806⟩⟩,⟨⟨(R u88 Z391 88),Z4068,Z7199,(R u88 Z391 88)⟩,⟨Z1283,Z4966,Z1283,Z1283⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5604 u96 96),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3051 127),Z6428,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4248 u84 84),Z7694,(R u108 Z600 108)⟩,⟨(R u28 Z1408 28),Z5103,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2356,(R Z5834 u126 126),Z2356,Z2356⟩,⟨(R u63 Z3269 63),(R Z6630 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z6815,(R u1 Z38 1)⟩,⟨(R u15 Z761 15),Z4606,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1761 u100 100),(R Z5277 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6075 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z251,Z3860,(R Z7009 u104 104),Z251⟩,⟨Z1026,(R (R Z4858 u96 96) u126 126),Z1026,Z1026⟩,⟨(R u118 Z1969 118),(R Z5404 u86 86),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6224,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4124 u84 84),Z7261,(R u65 Z449 65)⟩,⟨(R u28 Z1302 28),(R Z5007 u96 96),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u106 Z2181 106),(R (R Z5662 u96 96) u126 126),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u108 Z3114 108),Z6524,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4302 u86 86),(R Z7741 u104 104),(R u79 Z657 79)⟩,⟨Z1480,(R Z5144 u96 96),Z1480,Z1480⟩,⟨(R u106 Z2385 106),Z5875,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3327,Z6670,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,Z6850,(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4696,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1822 36),(R (R Z5306 u84 84) u126 126),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2669,Z6108,Z2669,Z2669⟩⟩,⟨⟨(R Z294 u86 86),Z3884,Z7106,(R Z294 u86 86)⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z4905 u86 86),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2032,(R (R Z5463 u96 96) u126 126),Z2032,Z2032⟩,⟨(R u49 Z2932 49),Z6270,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z496,Z4170,Z7367,Z496⟩,⟨Z1334,Z5043,Z1334,Z1334⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5738 u96 96),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3200,Z6554,Z3200,Z3200⟩⟩,⟨⟨Z702,(R Z4368 u126 126),(R Z7781 u104 104),Z702⟩,⟨Z1503,Z5187,Z1503,Z1503⟩,⟨(R Z2476 u44 44),Z5966,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3418,Z6721,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,Z6882,(R u65 Z129 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4743,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1894,(R Z5331 u86 86),Z1894,Z1894⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6144 u104 104),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z4016,(R Z7155 u104 104),(R u79 Z340 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4935 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u36 Z2048 36),Z5562,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2990 u42 42),(R Z6323 u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4202 u84 84),(R Z7473 u104 104),(R u79 Z539 79)⟩,⟨(R Z1390 u92 92),(R Z5068 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2329,Z5809,Z2329,Z2329⟩,⟨(R u127 Z3251 127),Z6591,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z719,Z4440,Z719,Z719⟩,⟨Z1520,(R Z5213 u84 84),Z1520,Z1520⟩,⟨(R u113 Z2527 113),Z6007,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3495,Z6747,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z6782,(R u65 Z24 65)⟩,⟨(R u79 Z747 79),(R Z4534 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5246 u84 84) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z6050,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,Z6970,(R u1 Z213 1)⟩,⟨(R u28 Z972 28),(R Z4797 u86 86),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1937,(R (R Z5364 u86 86) u96 96),Z1937,Z1937⟩,⟨(R u63 Z2815 63),Z6198,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z406,Z4086,Z7224,Z406⟩,⟨Z1288,Z4977,Z1288,Z1288⟩,⟨(R u106 Z2168 106),Z5621,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3062 127),Z6446,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4258 u86 86),(R Z7705 u104 104),(R u108 Z609 108)⟩,⟨(R u28 Z1412 28),Z5111,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2363,Z5854,Z2363,Z2363⟩,⟨(R u63 Z3273 63),(R Z6640 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R Z6832 u104 104),(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z4632,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1774 36),(R Z5282 u84 84),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2624 113),Z6080,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z263,Z3866,(R Z7019 u104 104),Z263⟩,⟨Z1048,Z4874,Z1048,Z1048⟩,⟨Z1978,(R Z5412 u86 86),Z1978,Z1978⟩,⟨(R (R Z2885 u24 24) u54 54),Z6234,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z471,Z4132,(R Z7275 u104 104),Z471⟩,⟨Z1306,(R (R Z5011 u96 96) u126 126),Z1306,Z1306⟩,⟨Z2204,Z5694,Z2204,Z2204⟩,⟨(R u63 Z3128 63),Z6535,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,Z4322,(R Z7751 u104 104),Z669⟩,⟨Z1490,Z5160,Z1490,Z1490⟩,⟨(R Z2398 u126 126),Z5911,(R Z2398 u126 126),(R Z2398 u126 126)⟩,⟨Z3372,Z6692,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,Z6857,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4714,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1830 36),(R Z5310 u84 84),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2695 u84 84),Z6120,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z298 u86 86),Z3976,Z7125,(R Z298 u86 86)⟩,⟨(R Z1153 u24 24),Z4917,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u36 Z2036 36),Z5519,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2947 113),Z6282,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 Z500 106),Z4178,(R Z7416 u104 104),(R u106 Z500 106)⟩,⟨(R Z1338 u92 92),(R Z5050 u126 126),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5748 u96 96),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u63 Z3232 63),Z6559,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z706,Z4408,(R Z7800 u104 104),Z706⟩,⟨Z1508,(R (R Z5194 u84 84) u86 86),Z1508,Z1508⟩,⟨(R u108 Z2492 108),Z5988,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3452,Z6728,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3745,Z6898,(R u36 Z159 36)⟩,⟨Z917,(R Z4757 u96 96),Z917,Z917⟩,⟨Z1900,(R Z5337 u86 86),Z1900,Z1900⟩,⟨(R u113 Z2739 113),Z6156,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4032,Z7171,(R u79 Z346 79)⟩,⟨Z1235,(R Z4939 u86 86),Z1235,Z1235⟩,⟨Z2083,Z5575,Z2083,Z2083⟩,⟨(R u106 Z3001 106),Z6336,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4210 u84 84) u96 96),Z7594,(R u79 Z550 79)⟩,⟨(R u28 Z1396 28),(R (R Z5072 u84 84) u126 126),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2339,(R Z5813 u126 126),Z2339,Z2339⟩,⟨(R u127 Z3255 127),(R Z6602 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z723,Z4462,Z723,Z723⟩,⟨(R (R Z1549 u96 96) u126 126),(R (R Z5224 u84 84) u96 96),(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩,⟨(R u113 Z2531 113),Z6018,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3517,Z6754,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R Z6786 u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z751 79),(R Z4542 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5259 u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6063,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,Z6989,(R u65 Z227 65)⟩,⟨(R u28 Z979 28),Z4823,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1948 u54 54),(R (R (R Z5372 u86 86) u96 96) u126 126),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u127 Z2840 127),(R Z6206 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4100,Z7244,(R u1 Z424 1)⟩,⟨(R u28 Z1292 28),Z4983,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u106 Z2172 106),Z5638,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u28 Z3075 28),Z6496,(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4266 u86 86),(R Z7715 u104 104),(R u15 Z622 15)⟩,⟨(R u28 Z1416 28),Z5125,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R Z2370 u42 42),Z5858,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3298 127),(R Z6650 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,Z6839,(R u65 Z62 65)⟩,⟨(R u79 Z785 79),(R Z4648 u126 126),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1808,(R Z5289 u84 84),Z1808,Z1808⟩,⟨(R u113 Z2635 113),Z6091,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z272,Z3875,Z7044,Z272⟩,⟨(R Z1071 u86 86),Z4880,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2016,Z5418,Z2016,Z2016⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6254,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R Z483 u42 42),Z4144,Z7296,(R Z483 u42 42)⟩,⟨Z1320,Z5025,Z1320,Z1320⟩,⟨(R u108 Z2217 108),(R Z5720 u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3164 127),Z6540,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z688,Z4338,Z7763,Z688⟩,⟨Z1494,Z5167,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5943,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,Z6706,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R Z6865 u104 104),(R u1 Z104 1)⟩,⟨Z875,(R Z4728 u126 126),Z875,Z875⟩,⟨(R (R u36 Z1840 36) u44 44),(R Z5314 u86 86),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6131,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3984 u84 84),Z7133,(R u15 Z308 15)⟩,⟨(R u88 Z1159 88),(R Z4923 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2040,(R Z5531 u126 126),Z2040,Z2040⟩,⟨(R u113 Z2956 113),Z6298,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4190 u84 84) u86 86),Z7441,(R u106 Z504 106)⟩,⟨(R u28 Z1343 28),Z5054,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5792,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3238 63),Z6568,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z710,Z4414,(R Z7829 u104 104),Z710⟩,⟨Z1512,(R (R Z5199 u84 84) u86 86),Z1512,Z1512⟩,⟨(R u49 Z2511 49),Z5994,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3460,Z6737,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z172,Z3758,Z6908,Z172⟩,⟨Z938,(R Z4770 u84 84),Z938,Z938⟩,⟨Z1919,(R (R Z5341 u86 86) u96 96),Z1919,Z1919⟩,⟨(R u118 Z2782 118),Z6167,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z375,(R Z4048 u126 126),Z7179,Z375⟩,⟨Z1256,(R Z4944 u86 86),Z1256,Z1256⟩,⟨(R Z2105 u42 42),Z5582,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3013 u126 126),Z6348,(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4232 u84 84),(R Z7615 u104 104),(R u79 Z557 79)⟩,⟨(R u28 Z1400 28),(R (R Z5077 u86 86) u96 96),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2343,Z5825,Z2343,Z2343⟩,⟨(R u127 Z3259 127),Z6608,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4470 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5230 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z6026,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3533,Z6758,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3553,Z6768,(R u1 Z15 1)⟩,⟨(R u15 Z739 15),Z4502,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5235 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6032,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3763,Z6929,(R (R Z191 u84 84) u100 100)⟩,⟨Z961,(R Z4780 u84 84),Z961,Z961⟩,⟨Z1925,(R Z5350 u86 86),Z1925,Z1925⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),Z6182,(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4060 u86 86),Z7192,(R u88 Z382 88)⟩,⟨Z1265,(R Z4950 u86 86),Z1265,Z1265⟩,⟨(R u106 Z2116 106),Z5596,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3045 127),Z6416,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4242 u84 84),Z7688,(R Z587 u44 44)⟩,⟨(R u28 Z1405 28),(R (R Z5087 u86 86) u126 126),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2350,(R Z5831 u126 126),Z2350,Z2350⟩,⟨(R u63 Z3266 63),Z6626,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z6808,Z35⟩,⟨(R u79 Z757 79),(R (R Z4552 u96 96) u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z1755 106),(R (R Z5265 u84 84) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2594,Z6071,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z239 65),Z3848,Z6998,(R u65 Z239 65)⟩,⟨(R u28 Z990 28),(R Z4851 u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u118 Z1958 118),(R Z5393 u86 86),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u127 Z2850 127),Z6218,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4116,Z7253,(R u65 Z441 65)⟩,⟨(R u28 Z1299 28),(R Z4990 u126 126),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5659 u96 96),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u108 Z3105 108),Z6518,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4294 u86 86),(R Z7734 u104 104),(R u79 Z647 79)⟩,⟨Z1471,(R Z5137 u126 126),Z1471,Z1471⟩,⟨(R u106 Z2379 106),(R Z5867 u126 126),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3324,Z6660,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,Z6847,(R u65 Z67 65)⟩,⟨(R u79 Z793 79),Z4688,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1817,(R Z5303 u84 84),Z1817,Z1817⟩,⟨Z2665,Z6102,Z2665,Z2665⟩⟩,⟨⟨Z286,Z3881,Z7098,Z286⟩,⟨Z1082,Z4894,Z1082,Z1082⟩,⟨(R Z2028 u104 104),Z5438,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6266 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u106 Z489 106),Z4160,(R Z7355 u104 104),(R u106 Z489 106)⟩,⟨Z1331,Z5032,Z1331,Z1331⟩,⟨Z2241,(R Z5726 u96 96),Z2241,Z2241⟩,⟨Z3196,Z6546,Z3196,Z3196⟩⟩,⟨⟨Z695,Z4362,(R Z7776 u104 104),Z695⟩,⟨Z1500,Z5179,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5960,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3412,Z6715,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,Z6873,(R u65 Z126 65)⟩,⟨Z889,Z4738,Z889,Z889⟩,⟨Z1880,(R Z5327 u86 86),Z1880,Z1880⟩,⟨(R u49 Z2718 49),Z6140,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4002,Z7142,(R u79 Z331 79)⟩,⟨(R u88 Z1218 88),(R Z4931 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2045,Z5554,Z2045,Z2045⟩,⟨Z2987,Z6314,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z525 15),(R Z4198 u84 84),Z7458,(R u15 Z525 15)⟩,⟨Z1383,(R (R Z5062 u84 84) u96 96),Z1383,Z1383⟩,⟨Z2319,Z5805,Z2319,Z2319⟩,⟨(R u127 Z3248 127),Z6580,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z716,(R Z4426 u96 96),Z716,Z716⟩,⟨Z1517,(R (R Z5206 u84 84) u86 86),Z1517,Z1517⟩,⟨(R u49 Z2524 49),(R Z6003 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z6742,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3582,Z6775,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R Z4522 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5243 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),Z6040,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R Z6939 u104 104),(R u1 Z200 1)⟩,⟨(R Z966 u84 84),(R Z4786 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R Z5360 u86 86),Z1931,Z1931⟩,⟨(R u63 Z2808 63),Z6194,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4070,Z7216,(R u88 Z393 88)⟩,⟨Z1285,(R Z4968 u96 96),Z1285,Z1285⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5605 u96 96),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3056 127),Z6434,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z602,(R (R Z4250 u84 84) u126 126),Z7696,Z602⟩,⟨(R u28 Z1409 28),(R Z5104 u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2357,Z5835,Z2357,Z2357⟩,⟨(R u63 Z3270 63),(R Z6631 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,Z6817,(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z4608,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1765,(R Z5279 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2621 113),(R Z6076 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z255,Z3861,Z7012,Z255⟩,⟨Z1038,Z4868,Z1038,Z1038⟩,⟨(R u118 Z1970 118),(R (R Z5407 u86 86) u126 126),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2882 u24 24) u54 54),Z6230,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4126 u86 86),Z7262,(R u65 Z450 65)⟩,⟨(R u28 Z1303 28),(R Z5008 u96 96),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u106 Z2182 106),Z5676,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3119 u92 92),Z6530,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4310 u86 86) u126 126),Z7744,(R u79 Z658 79)⟩,⟨Z1481,(R Z5145 u96 96),Z1481,Z1481⟩,⟨(R u106 Z2387 106),Z5879,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3335,Z6671,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3683,Z6852,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4704,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1824 36),(R Z5307 u84 84),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2678,Z6110,Z2678,Z2678⟩⟩,⟨⟨Z295,Z3885,Z7118,Z295⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z4910 u96 96),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2033,Z5495,Z2033,Z2033⟩,⟨(R u113 Z2940 113),Z6272,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z497,Z4172,(R Z7377 u104 104),Z497⟩,⟨(R Z1335 u92 92),(R Z5046 u126 126),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨(R u108 Z2274 108),(R Z5743 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3201 u54 54),Z6555,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z703,Z4374,Z7784,Z703⟩,⟨Z1504,(R Z5189 u126 126),Z1504,Z1504⟩,⟨(R Z2477 u44 44),Z5968,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3420,(R Z6724 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3738,Z6884,(R u65 Z130 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4745,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1896,(R Z5332 u86 86),Z1896,Z1896⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6147,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4018,(R Z7157 u104 104),(R u79 Z341 79)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4936 u84 84) u126 126),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u36 Z2049 36),Z5563,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2991 u42 42),(R Z6324 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4204 u84 84),Z7584,(R u79 Z543 79)⟩,⟨(R Z1392 u92 92),(R Z5069 u84 84),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2330,(R Z5810 u126 126),Z2330,Z2330⟩,⟨(R u127 Z3252 127),Z6592,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z720,Z4450,Z720,Z720⟩,⟨Z1532,(R Z5218 u84 84),Z1532,Z1532⟩,⟨(R u113 Z2528 113),Z6008,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3496,Z6748,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,Z6783,(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R Z4536 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5254 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z6052,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,Z6982,(R u65 Z221 65)⟩,⟨Z973,Z4817,Z973,Z973⟩,⟨Z1939,(R (R Z5369 u86 86) u96 96),Z1939,Z1939⟩,⟨(R u63 Z2826 63),Z6200,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4088,Z7226,(R u1 Z411 1)⟩,⟨(R u28 Z1289 28),(R Z4978 u126 126),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u106 Z2169 106),Z5623,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3063 127),Z6448,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4259 u86 86),Z7709,(R Z612 u92 92)⟩,⟨(R u28 Z1413 28),Z5113,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2364,Z5855,Z2364,Z2364⟩,⟨(R u63 Z3274 63),(R Z6642 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,Z6833,(R u1 Z43 1)⟩,⟨(R u15 Z766 15),Z4634,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1783,(R Z5283 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2632 113),Z6086,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z267,Z3868,(R Z7021 u104 104),Z267⟩,⟨Z1063,Z4877,Z1063,Z1063⟩,⟨Z2001,(R Z5413 u86 86),Z2001,Z2001⟩,⟨(R u118 Z2886 118),Z6242,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z480,Z4136,(R Z7277 u104 104),Z480⟩,⟨Z1307,Z5021,Z1307,Z1307⟩,⟨(R Z2210 u44 44),(R Z5704 u126 126),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3140 63),Z6536,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z671,(R Z4326 u96 96),(R Z7753 u104 104),Z671⟩,⟨Z1491,Z5161,Z1491,Z1491⟩,⟨Z2401,Z5915,Z2401,Z2401⟩,⟨Z3375,Z6698,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,Z6859,(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4716,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1831 36),(R (R Z5311 u84 84) u126 126),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6126,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R Z299 u86 86),Z3978,Z7127,(R Z299 u86 86)⟩,⟨(R Z1154 u24 24),Z4919,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u36 Z2037 36),(R Z5520 u126 126),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2952 113),Z6284,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u106 Z501 106),Z4184,Z7434,(R u106 Z501 106)⟩,⟨Z1339,Z5051,Z1339,Z1339⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5749 u96 96) u126 126),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u63 Z3234 63),Z6560,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z707,Z4410,(R Z7819 u104 104),Z707⟩,⟨Z1509,(R (R Z5195 u84 84) u86 86),Z1509,Z1509⟩,⟨(R u108 Z2493 108),Z5990,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3455,Z6730,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3746,Z6901,(R u36 Z160 36)⟩,⟨Z922,Z4764,Z922,Z922⟩,⟨Z1906,(R Z5338 u86 86),Z1906,Z1906⟩,⟨(R u113 Z2743 113),Z6159,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z349,Z4034,Z7173,Z349⟩,⟨Z1236,(R Z4940 u86 86),Z1236,Z1236⟩,⟨Z2095,Z5577,Z2095,Z2095⟩,⟨(R u106 Z3005 106),Z6339,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4212 u84 84) u96 96),Z7596,(R u79 Z551 79)⟩,⟨(R u28 Z1397 28),(R Z5074 u86 86),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2340,Z5814,Z2340,Z2340⟩,⟨(R u127 Z3256 127),(R Z6603 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4464,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1550 u86 86) u96 96) u126 126),(R Z5226 u84 84),(R (R (R Z1550 u86 86) u96 96) u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126)⟩,⟨(R u113 Z2532 113),Z6019,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3524,Z6755,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,Z6787,(R u65 Z29 65)⟩,⟨(R u79 Z752 79),(R Z4544 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1712,(R (R Z5260 u84 84) u96 96),Z1712,Z1712⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6064,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,Z6991,(R u65 Z232 65)⟩,⟨Z980,Z4824,Z980,Z980⟩,⟨(R Z1949 u54 54),(R Z5382 u86 86),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u127 Z2841 127),(R Z6207 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4104,Z7245,(R u1 Z426 1)⟩,⟨Z1293,Z4986,Z1293,Z1293⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5643,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u28 Z3084 28),Z6500,(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4270 u86 86) u96 96),(R Z7717 u104 104),(R u15 Z633 15)⟩,⟨(R u28 Z1418 28),(R Z5127 u96 96),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R Z2373 u42 42),(R Z5859 u126 126),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z6651 u104 104),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,(R Z6841 u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z786 79),Z4674,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1812 u100 100),(R Z5290 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2636 113),Z6092,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z275,Z3877,(R Z7046 u104 104),Z275⟩,⟨(R Z1072 u86 86),Z4881,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2019,Z5419,Z2019,Z2019⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6256,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4146 u96 96),Z7304,(R Z484 u42 42)⟩,⟨Z1321,Z5026,Z1321,Z1321⟩,⟨(R u108 Z2218 108),(R Z5721 u96 96),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3165 127),(R Z6541 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z689,Z4340,Z7765,Z689⟩,⟨Z1495,Z5168,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5951,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3392,Z6707,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3704,(R Z6866 u104 104),(R u65 Z115 65)⟩,⟨Z885,(R Z4732 u126 126),Z885,Z885⟩,⟨(R (R u36 Z1844 36) u44 44),(R Z5315 u86 86),(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨Z2700,Z6132,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3990,Z7134,(R u15 Z309 15)⟩,⟨(R u88 Z1161 88),(R Z4924 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u36 Z2041 36),(R Z5540 u96 96),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u113 Z2958 113),Z6306,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z506,(R (R Z4192 u84 84) u86 86),Z7443,Z506⟩,⟨(R u28 Z1350 28),(R Z5056 u126 126),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2295,Z5793,Z2295,Z2295⟩,⟨(R u63 Z3239 63),Z6572,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z711,Z4415,(R Z7831 u104 104),Z711⟩,⟨Z1513,(R (R Z5200 u84 84) u86 86),Z1513,Z1513⟩,⟨(R u49 Z2512 49),Z5995,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3462,Z6738,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z178,Z3759,(R Z6910 u104 104),Z178⟩,⟨Z939,(R Z4771 u84 84),Z939,Z939⟩,⟨Z1920,(R Z5344 u86 86),Z1920,Z1920⟩,⟨(R u118 Z2791 118),Z6168,(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨(R Z377 u24 24),Z4052,(R Z7181 u104 104),(R Z377 u24 24)⟩,⟨Z1257,(R Z4946 u86 86),Z1257,Z1257⟩,⟨(R Z2107 u42 42),(R Z5583 u126 126),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3018,Z6406,Z3018,Z3018⟩⟩,⟨⟨Z562,(R Z4234 u84 84),(R Z7617 u104 104),Z562⟩,⟨(R u28 Z1401 28),(R Z5083 u86 86),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2344,Z5826,Z2344,Z2344⟩,⟨(R u127 Z3260 127),Z6615,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4472 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5231 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z6027,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3536,Z6760,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30992 ok30992)
