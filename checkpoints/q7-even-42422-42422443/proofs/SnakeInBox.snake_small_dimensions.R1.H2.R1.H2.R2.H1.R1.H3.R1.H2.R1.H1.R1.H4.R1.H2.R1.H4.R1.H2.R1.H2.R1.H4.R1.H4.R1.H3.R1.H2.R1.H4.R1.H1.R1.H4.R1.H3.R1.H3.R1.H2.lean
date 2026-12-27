import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s26062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 990885382684344362) (lf 57349)) (node (lf 30239724199943) (lf 8264825971336519286800) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241689613) (lf 8043708256622689763380) (lf 6241689613) (lf 6241689613)) (node (lf 8255332403) (lf 134153237332024) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624500363) (lf 1116999919636250640) (lf 1062957271447568452) (lf 13624500363)) (node (lf 8929061901273753084066) (lf 702645107706527768) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443482309) (lf 1135030259721961536) (lf 16443482309) (lf 16443482309)) (node (lf 17249018101) (lf 129749620686943) (lf 17249018101) (lf 17249018101))) (node (node (lf 86321931657349) (lf 117658683621420) (lf 86321931657349) (lf 86321931657349)) (node (lf 33539064487979) (lf 900805692213264412) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853149) (lf 105012756152332) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 8707709956493916209164) (lf 1958079) (lf 1958079))) (node (node (lf 103914654638221) (lf 109964249595968) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 1080966172666970156) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 111063492804644) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 1098959680724336660) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1062942977796407338) (lf 1597579)) (node (lf 837765199679471754) (lf 1116971880478507024) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092016033906830) (lf 1008906378532094006) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389300) (lf 1004413780731969604) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5301739535) (lf 927848735823216664) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286613) (lf 783709902341521432) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804116066455) (lf 9150566955237920948296) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 765688905285795852) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 927837191689322542) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 9150404801462079504412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 76972794044428) (lf 1843297) (lf 1843297)) (node (lf 17249018081) (lf 8707854071681992327180) (lf 17249018081) (lf 17249018081))) (node (node (lf 778273) (lf 981894680869027912) (lf 778273) (lf 778273)) (node (lf 98530627489893313900199942) (lf 1080977167783411756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726091) (lf 105014769303590) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 1062947375842476068) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3539327) (lf 1062952873400696888) (lf 1105927)) (node (lf 11068532865973856059428) (lf 9150404794865009737744) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 925713) (lf 1008908577555349562) (lf 925713) (lf 925713)) (node (lf 16980549861) (lf 1004413780866187334) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956877) (lf 878301993364799516) (lf 9731956877) (lf 9731956877)) (node (lf 134153036538034) (lf 7379535382582227583000) (lf 134153036538034) (lf 134153036538034)) (node (lf 16711753881) (lf 9298239990318203011150) (lf 16711753881) (lf 16711753881)) (node (lf 141304224653533) (lf 76972793577484) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10805780629) (lf 981883685752750132) (lf 10805780629) (lf 10805780629)) (node (lf 35738221912093) (lf 8855364982673246896156) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876131) (lf 846758098034458644) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 6936777493816350752788) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 1117005970372755534) (lf 1237135) (lf 1237135)) (node (lf 13490512069) (lf 1008901980485582894) (lf 13490512069) (lf 13490512069)) (node (lf 1135039063399416036) (lf 860285396771553322) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260743) (lf 990899676335603748) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1646737) (lf 837759150552727568) (lf 1099008059235991608) (lf 1646737)) (node (lf 1974417) (lf 9298059812248247402512) (lf 1974417) (lf 1974417)) (node (lf 14698569875) (lf 927851479636181056) (lf 14698569875) (lf 14698569875)) (node (lf 16577880247) (lf 1004423677276291154) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 1116999920441557020) (lf 12013756563) (lf 12013756563)) (node (lf 135252682399922) (lf 9298059816646293913624) (lf 135252682399922) (lf 135252682399922)) (node (lf 9224371956382669815962) (lf 105012756471820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 7748434228663000907788) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 1135007172595253302) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 900818886352863276) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 1062930883168428052) (lf 7852630117) (lf 7852630117)) (node (lf 3195173) (lf 8707709960891962720276) (lf 3195173) (lf 3195173))) (node (node (lf 15100813469) (lf 1080987068958376032) (lf 15100813469) (lf 15100813469)) (node (lf 761931) (lf 9297978767246163886132) (lf 761931) (lf 761931)) (node (lf 16040911023) (lf 882803389875388466) (lf 16040911023) (lf 16040911023)) (node (lf 3490135) (lf 882798990016725030) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 7231970447087142141994) (lf 77978150488493595035746308)) (node (lf 10847144912192639614982) (lf 6862891436130552741904) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214727) (lf 8855401024664405458996) (lf 5302214727) (lf 5302214727)) (node (lf 16443662547) (lf 945860937725395004) (lf 16443662547) (lf 16443662547))) (node (node (lf 3020038157) (lf 89620398571544) (lf 8707854103567829532742) (lf 3020038157)) (node (lf 1482805) (lf 8264843990133075312664) (lf 1482805) (lf 1482805)) (node (lf 1098999269451923604) (lf 8043708267617806041160) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8389615675) (lf 1099008064269221996) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876933) (lf 123156241842220) (lf 10268876933) (lf 10268876933)) (node (lf 94905178124558541550665770) (lf 1116978477548273692) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218653) (lf 882782499154460684) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 8117450174931155845132) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506572181645) (lf 119859854393408) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 123151745286188) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 115455096930340) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309875) (lf 93462246801444) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1089541) (lf 3187075) (lf 9002857882564526833714) (lf 1089541)) (node (lf 8633913991695749628042) (lf 9150368766067990708240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 647185) (lf 8265042165009354391606) (lf 647185) (lf 647185)) (node (lf 139104933028083) (lf 990899682979577924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956875) (lf 1008913529116033048) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864341) (lf 810731500105793560) (lf 64325255864341) (lf 64325255864341)) (node (lf 2040023) (lf 9298167929425630068808) (lf 2040023) (lf 2040023)) (node (lf 114852675792889672658419804) (lf 891789696731217932) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429905047) (lf 1008913530592428078) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026805) (lf 9150422815860589019164) (lf 35738222026805) (lf 35738222026805)) (node (lf 17248821409) (lf 1062972117002059788) (lf 17248821409) (lf 17248821409)) (node (lf 3187075) (lf 765693303332306964) (lf 3187075) (lf 3187075))) (node (node (lf 516119) (lf 1080973872671359048) (lf 516119) (lf 516119)) (node (lf 113812943986823) (lf 1008926169741606956) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250187) (lf 105015977410598) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 108856349229092) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1237127) (lf 109964249595939) (lf 990899676335603768) (lf 1237127)) (node (lf 25841409253391) (lf 900799095143661584) (lf 25841409253391) (lf 25841409253391)) (node (lf 7584096273) (lf 7896107285733515526202) (lf 7584096273) (lf 7584096273)) (node (lf 9298276040563618513076) (lf 1062972120894373958) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10805715085) (lf 107212853215260) (lf 10805715085) (lf 10805715085)) (node (lf 134153036538004) (lf 900803493190172696) (lf 134153036538004) (lf 134153036538004)) (node (lf 67626072694811) (lf 9298140915524447191126) (lf 67626072694811) (lf 67626072694811)) (node (lf 139104664395965) (lf 765688906225369100) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3959660571) (lf 1080962877555081268) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810925) (lf 8855419025868775440412) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892515) (lf 1004410478975811604) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 846758097833099284) (lf 3424537) (lf 3424537))) (node (node (lf 2214830105) (lf 1008923975214694486) (lf 2214830105) (lf 2214830105)) (node (lf 6107553867) (lf 8265042160611307880494) (lf 6107553867) (lf 6107553867)) (node (lf 138554371817700) (lf 846770194809847850) (lf 138554371817700) (lf 138554371817700)) (node (lf 3195211) (lf 108858631045156) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2885787659) (lf 900827137522073616) (lf 882808888037507132) (lf 2885787659)) (node (lf 32439284424723) (lf 9150512881256066826256) (lf 32439284424723) (lf 32439284424723)) (node (lf 2007251) (lf 1080973869248479296) (lf 2007251) (lf 2007251)) (node (lf 2039929) (lf 1062972121699680338) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 98966985670700) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772813337) (lf 9150512885654113337368) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555816989) (lf 107764958093380) (lf 53332555816989) (lf 53332555816989)) (node (lf 974911) (lf 882782497342423052) (lf 974911) (lf 974911))) (node (node (lf 33537050976269) (lf 927843788759089210) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 837769590141796396) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 1099000914557960212) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 882786897804951572) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 1135030264486920288) (lf 1335331) (lf 1335331)) (node (lf 7315480645) (lf 900818886352961588) (lf 7315480645) (lf 7315480645)) (node (lf 7584211049) (lf 1004423675128807474) (lf 7584211049) (lf 7584211049)) (node (lf 3318163) (lf 107756703383590) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 882798992432857130) (lf 1335429)) (node (lf 58827026571307) (lf 7895909104260166680592) (lf 58827026571307) (lf 58827026571307)) (node (lf 43435743043599) (lf 9150593965840568942644) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 105015977771068) (lf 16846315731) (lf 16846315731))) (node (node (lf 702640716170477700) (lf 878300893584719896) (lf 1062960569982451786) (lf 702640716170477700)) (node (lf 64325255864371) (lf 819738698689380376) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248672278) (lf 9298086864632337252424) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 6272559594774731063308) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147990677) (lf 136350381572140) (lf 12147990677) (lf 12147990677)) (node (lf 103916399648923) (lf 6862999529118679597084) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 909804096918732812) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 891789699013197836) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117288054694580748428) (lf 131954482479168) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940559313576148996) (lf 927851479636181036) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196222757368004680) (lf 12818645028) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424567) (lf 945849385739436068) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 9003001997752602951730) (lf 2483200005)) (node (lf 33538124898317) (lf 7600869285471334072336) (lf 33538124898317) (lf 33538124898317)) (node (lf 7584096335) (lf 8265069186607118663734) (lf 7584096335) (lf 7584096335)) (node (lf 139104664576181) (lf 107759119622212) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222795) (lf 1134996726496591896) (lf 11745222795) (lf 11745222795)) (node (lf 64324987297813) (lf 9150395792063801491480) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843401) (lf 8043744299713359953998) (lf 1843401) (lf 1843401)) (node (lf 114852565098911132447113276) (lf 76972793561100) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31338296188949) (lf 1135002774548742190) (lf 31338296188949) (lf 31338296188949)) (node (lf 33539064504365) (lf 1080949679992602652) (lf 33539064504365) (lf 33539064504365)) (node (lf 942181) (lf 81370236092436) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 882786895388770324) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 1135017070347386952) (lf 1319067) (lf 1319067)) (node (lf 8486430125394151096454) (lf 1117024657037197356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 111063492804646) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 134148203675684) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1187975) (lf 734172510832263184) (lf 990900775847247928) (lf 1187975)) (node (lf 11142328850567594819598) (lf 1080943082922835984) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 8265069188806141919290) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147479) (lf 111057654505546) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 927848736091652124) (lf 5570207763) (lf 5570207763)) (node (lf 31339772698647) (lf 1116976278525181976) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139083) (lf 9150666042126304673878) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445872513900345000124) (lf 7453250294686092181516) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6107389979) (lf 100066497396790) (lf 6107389979) (lf 6107389979)) (node (lf 139100906021045) (lf 9150666010240467468316) (lf 139100906021045) (lf 139100906021045)) (node (lf 1990851) (lf 945860935041040404) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 1062930883168108564) (lf 3490077) (lf 3490077))) (node (node (lf 2214797329) (lf 1135024766928781398) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 8855446057362144362542) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 945860936517435434) (lf 7584210991) (lf 7584210991)) (node (lf 3162451) (lf 1062964968028782628) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9597722763) (lf 963877532305375248) (lf 8707773033276978577468) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 8855401004873196158992) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443400389) (lf 1080977167783411776) (lf 16443400389) (lf 16443400389)) (node (lf 70926621024313) (lf 120953259155548) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10182836931262867980292) (lf 100060054863916) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279136281) (lf 8265123213309972791320) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389402717) (lf 666609717040283660) (lf 8389402717) (lf 8389402717)) (node (lf 2105591) (lf 990868890009927692) (lf 2105591) (lf 2105591))) (node (node (lf 85835946946058649289785356) (lf 1008908582051905594) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 70922862534689) (lf 981884780365135916) (lf 70922862534689) (lf 70922862534689)) (node (lf 16443547845) (lf 12818251812) (lf 16443547845) (lf 16443547845)) (node (lf 3162411) (lf 9002902902068126203924) (lf 3162411) (lf 3162411))) (node (node (lf 417827) (lf 1135043458626453624) (lf 417827) (lf 417827)) (node (lf 7315480589) (lf 1116991671687970868) (lf 7315480589) (lf 7315480589)) (node (lf 17248952557) (lf 105015977410616) (lf 17248952557) (lf 17248952557)) (node (lf 3490145) (lf 1098987168514752550) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335431) (lf 3342709) (lf 8117477213021594533930) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 900799095143497744) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770998051014) (lf 8264979114614571089974) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 891820484734795844) (lf 2007157) (lf 2007157))) (node (node (lf 85771370446980) (lf 89620398735384) (lf 9003074078436385194076) (lf 85771370446980)) (node (lf 29140480991253) (lf 1008889885857513496) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650887) (lf 9150548940839411433544) (lf 16577650887) (lf 16577650887)) (node (lf 16846315707) (lf 8117234002149041668108) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691192343) (lf 810743601377476654) (lf 3691192343) (lf 3691192343)) (node (lf 102816351084699) (lf 819740898383806492) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 990896930777956364) (lf 1843423) (lf 1843423)) (node (lf 17249050873) (lf 8707773006888699510796) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615890572) (lf 138546787147840) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 47834058006599) (lf 1080973869248479276) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 129757338239012) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 1098971775351734308) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1220741) (lf 3383707) (lf 882808885621522488) (lf 1220741)) (node (lf 59927477723173) (lf 9150395787665754980368) (lf 59927477723173) (lf 59927477723173)) (node (lf 925769) (lf 9150593966940080570422) (lf 925769) (lf 925769)) (node (lf 139104933028021) (lf 1062972120760156228) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13892968591) (lf 783715955829489692) (lf 13892968591) (lf 13892968591)) (node (lf 134702859460787) (lf 8264961083723387158552) (lf 134702859460787) (lf 134702859460787)) (node (lf 1646745) (lf 8855446074954330406990) (lf 1646745) (lf 1646745)) (node (lf 139105067180253) (lf 76969572352012) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1261038684137005078) (lf 107214463828020) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 68723570860061) (lf 8043681221830785957916) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 1004396185324437524) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 1098959680723795988) (lf 3440913) (lf 3440913))) (node (node (lf 1269911) (lf 1008919577168183374) (lf 1269911) (lf 1269911)) (node (lf 4899528773) (lf 819750793988456494) (lf 4899528773) (lf 4899528773)) (node (lf 7584194605) (lf 12818645030) (lf 7584194605) (lf 7584194605)) (node (lf 3293509) (lf 1062952873400696868) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1253509) (lf 783715955024183312) (lf 120953259130936) (lf 1253509)) (node (lf 1071961176664260750) (lf 8043681215233716191248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102158438020456222074355730) (lf 8855446063959214129210) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 1098989372571549770) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 1008913529384468508) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 8043681219631762702360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 9298167939321234718810) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 9002776796880513089548) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 981891933365026870) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198964) (lf 95661806960684) (lf 138551150198964) (lf 138551150198964)) (node (lf 7315726437) (lf 1004423673115541524) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 7453331363877431509012) (lf 3473695) (lf 3473695))) (node (node (lf 6509830161) (lf 1117012567442522202) (lf 6509830161) (lf 6509830161)) (node (lf 1053955576127045770) (lf 7379517383576880857140) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 1098983323848310826) (lf 16175194319) (lf 16175194319)) (node (lf 3342675) (lf 1099008059235991588) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11476787339) (lf 1008913528579162128) (lf 8117477227315245695044) (lf 11476787339)) (node (lf 100617462112403) (lf 9150566924451595370512) (lf 100617462112403) (lf 100617462112403)) (node (lf 1810581) (lf 1080981565829988416) (lf 1810581) (lf 1810581)) (node (lf 13872496543863466164280) (lf 1098999268176199772) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268876947) (lf 109962102112300) (lf 10268876947) (lf 10268876947)) (node (lf 66524816023577) (lf 810733698323677212) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101305051) (lf 860280996711710732) (lf 15101305051) (lf 15101305051)) (node (lf 2056431) (lf 7231970430594467725324) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186389) (lf 1116999922454822970) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705601568) (lf 1135007169977434156) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 107758515421220) (lf 7047274567) (lf 7047274567)) (node (lf 3457325) (lf 8117513229723985657876) (lf 3457325) (lf 3457325))) (node (node (lf 10773348927599370608674) (lf 684626312492679184) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 893021) (lf 8265042163909842763828) (lf 893021) (lf 893021)) (node (lf 7852679251) (lf 115461539381304) (lf 7852679251) (lf 7852679251)) (node (lf 3260771) (lf 8117369126630537445418) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 93465468141610) (lf 155653)) (node (lf 56628540203047) (lf 8855121781696298680336) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315431437) (lf 8265069185507607035956) (lf 7315431437) (lf 7315431437)) (node (lf 7718199347) (lf 134155384815672) (lf 7718199347) (lf 7718199347))) (node (node (lf 1155085) (lf 1134996725959720976) (lf 1098986069003403332) (lf 1155085)) (node (lf 8929043885775664726162) (lf 6715317487938654404632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832672917) (lf 1117024657037197376) (lf 14832672917) (lf 14832672917)) (node (lf 140754200477940) (lf 129757338239080) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 99516339658901) (lf 117660831105068) (lf 99516339658901) (lf 99516339658901)) (node (lf 32439015923739) (lf 963856087935975452) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 860290892316508172) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 9002857861673805905932) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682637) (lf 113260637044800) (lf 121506840682637) (lf 121506840682637)) (node (lf 614467) (lf 1116994970222805036) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 111057050353700) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 9003074038853966594068) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335443) (lf 3473785) (lf 846774590507515954) (lf 1335443)) (node (lf 1053944579064422562) (lf 1134986279256424464) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 647241) (lf 1080963973643763766) (lf 647241) (lf 647241)) (node (lf 13724918087124272316468) (lf 945863686705791044) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3154239499) (lf 963859940656201752) (lf 3154239499) (lf 3154239499)) (node (lf 64325524332597) (lf 7379481339386699038744) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798001593970114710) (lf 9298140907827865796680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 76969572335628) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 963865988708352046) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 7379535384781250838556) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695200) (lf 122604942589964) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952545) (lf 9003001976861882023948) (lf 17248952545) (lf 17248952545))) (node (node (lf 221207) (lf 981894683016511560) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 1008923970718318636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 93464864047142) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 1098976173398310948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617434119) (lf 89619861889040) (lf 1098981670956531768) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 837748699823554576) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7584096329) (lf 1080966172667019322) (lf 7584096329) (lf 7584096329)) (node (lf 139104664461493) (lf 990900776048754758) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1187983) (lf 837759151358033948) (lf 1187983) (lf 1187983)) (node (lf 1098981675319574676) (lf 8043618169236979400728) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117015867253129368) (lf 8265123247394833252438) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 141304224653501) (lf 1062926485121449996) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1253525) (lf 981891933230809140) (lf 1253525) (lf 1253525)) (node (lf 68723839311917) (lf 8043744272225569259548) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925351) (lf 860290892853379092) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 8117369114535909539860) (lf 3293461) (lf 3293461))) (node (node (lf 1564815) (lf 1135020366734786638) (lf 1564815) (lf 1564815)) (node (lf 13490512069) (lf 1116988373153087534) (lf 13490512069) (lf 13490512069)) (node (lf 1135039063399416036) (lf 801734198536060970) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293511) (lf 107759119400996) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1646745) (lf 89619861864464) (lf 7305793462074738245692) (lf 1646745)) (node (lf 16107552912) (lf 7896134284241535614992) (lf 16107552912) (lf 16107552912)) (node (lf 8929206034056095482002) (lf 963880277192015936) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 115461539561554) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161436819) (lf 1134996726765027356) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974220161174) (lf 7896134288639582126104) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810525) (lf 12818571300) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 801717706465624076) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 1135014320695902262) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 1008905279020367916) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 1062972117538930708) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 9002857866071852417044) (lf 3260709) (lf 3260709))) (node (node (lf 15100813465) (lf 1117015863829921888) (lf 15100813465) (lf 15100813465)) (node (lf 893003) (lf 837768491032854580) (lf 893003) (lf 893003)) (node (lf 16040714415) (lf 1004410480989077554) (lf 16040714415) (lf 16040714415)) (node (lf 3539287) (lf 1062942977795899430) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 8117414162626811232298) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 702640711002193936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 8265123228703135580212) (lf 7449731143) (lf 7449731143)) (node (lf 16443662515) (lf 990896933999181884) (lf 16443662515) (lf 16443662515))) (node (node (lf 3020136461) (lf 107212584615960) (lf 9003074066341757288518) (lf 3020136461)) (node (lf 33538930286643) (lf 8855139800492854706200) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 8265069196502723313736) (lf 1761367) (lf 1761367)) (node (lf 8255332411) (lf 1099008059235991647) (lf 8255332411) (lf 8255332411))) (node (node (lf 12147957909) (lf 123158389325868) (lf 12147957909) (lf 12147957909)) (node (lf 94905178124558541550665754) (lf 6715398554930970476572) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353181) (lf 1004410478438940684) (lf 16980353181) (lf 16980353181)) (node (lf 8658067521) (lf 882782499758440460) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730837) (lf 123156241842240) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 131948912050220) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 120959097602084) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326259) (lf 846770192460890148) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 9002893911361545863218) (lf 1409392645)) (node (lf 33538124898341) (lf 6715425569931664982032) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510207049) (lf 8855337975369133785142) (lf 6510207049) (lf 6510207049)) (node (lf 16712114419) (lf 990899676537126980) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731956871) (lf 1080953530968047640) (lf 9731956871) (lf 9731956871)) (node (lf 33538661720085) (lf 7379508360984463310872) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761433) (lf 9150666034429723279432) (lf 1761433) (lf 1761433)) (node (lf 114852675792889672658419772) (lf 909804095509135372) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7896026202252887867526) (lf 1080959579020197934) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 35738222026797) (lf 9297996768450533867548) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564941984) (lf 1098983321835044876) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 801722100888141844) (lf 3219847) (lf 3219847))) (node (node (lf 778263) (lf 1080973874818842696) (lf 778263) (lf 778263)) (node (lf 127008023109831) (lf 1080987063388209196) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 107764957872166) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 120952453529636) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1630343) (lf 117660831105059) (lf 107759119401016) (lf 1630343)) (node (lf 61026049810471) (lf 927820693310537744) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716473472877395984) (lf 8265042167208377647162) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 2023543) (lf 945866978798223434) (lf 2023543) (lf 2023543))) (node (node (lf 1319057) (lf 900809546141335580) (lf 1319057) (lf 1319057)) (node (lf 1499191) (lf 927825091357048856) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 8855446079352376918102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104127525053) (lf 6936741460621285212172) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107144219) (lf 1135006073083625524) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 9298140883638609985564) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990891) (lf 909832138022010900) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 882786895388934164) (lf 3490073) (lf 3490073))) (node (node (lf 2214830097) (lf 1008923977362178134) (lf 2214830097) (lf 2214830097)) (node (lf 7181393995) (lf 9150485876150976970798) (lf 7181393995) (lf 7181393995)) (node (lf 138554573168868) (lf 882810541734133802) (lf 138554573168868) (lf 138554573168868)) (node (lf 3178833) (lf 1062958370958917668) (lf 3178833) (lf 3178833)))) (node (node (node (lf 5033271307) (lf 927831143100301328) (lf 8707746011679214305340) (lf 5033271307)) (node (lf 63225878470707) (lf 9298086833846011674640) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728661) (lf 1117002666804314176) (lf 1728661) (lf 1728661)) (node (lf 66528440393833) (lf 1098993770618060882) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 83417800140907063963435012) (lf 98960543219756) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 8043744270026546003992) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369947) (lf 12818645087) (lf 8389369947) (lf 8389369947)) (node (lf 909407) (lf 891789696731381772) (lf 909407) (lf 909407))) (node (node (lf 51129237020685) (lf 963872585778118714) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 100059853537324) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 12818104356) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 8707745989688981749780) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 1117024662070427760) (lf 303139) (lf 303139)) (node (lf 5033730061) (lf 927840484519837748) (lf 5033730061) (lf 5033730061)) (node (lf 7584194665) (lf 1062954527366152242) (lf 7584194665) (lf 7584194665)) (node (lf 3375457) (lf 108856349229094) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3178869) (lf 8707746001783609655338) (lf 1597573)) (node (lf 58827831877675) (lf 9297861653864642740240) (lf 58827831877675) (lf 58827831877675)) (node (lf 131405532717255) (lf 9298167918430513791028) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315699) (lf 103361073111100) (lf 16846315699) (lf 16846315699))) (node (node (lf 702640716170477700) (lf 819744752580083736) (lf 8707854110164899299410) (lf 702640716170477700)) (node (lf 33538661834789) (lf 837753097467297816) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248573974) (lf 8043744296414825070664) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 666609714423037964) (lf 16980599003) (lf 16980599003))) (node (node (lf 6641530511650192507012) (lf 136352529055788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 138001394393267) (lf 810733699129049116) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 1004413776973873164) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 8707754992490189996044) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414157133615939732) (lf 136350381572160) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15369576645) (lf 963880277192015916) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860044872) (lf 6980100132) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506487) (lf 990885382684229668) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630683653) (lf 3506557) (lf 1062947375842918450) (lf 4630683653)) (node (lf 59927477723179) (lf 7896017190651223769104) (lf 59927477723179) (lf 59927477723179)) (node (lf 6510206993) (lf 9150512902146787754038) (lf 6510206993) (lf 6510206993)) (node (lf 16443662517) (lf 122608700686404) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892706443) (lf 1135014318682636312) (lf 13892706443) (lf 13892706443)) (node (lf 93091568025198314593337364) (lf 819738699360550936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2040033) (lf 8265105228598277226574) (lf 2040033) (lf 2040033)) (node (lf 114852675792886373586534460) (lf 1062926485121433612) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1261025489527685140) (lf 1135014320159031342) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 68723570860085) (lf 1116978477548437532) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 122605478903828) (lf 876647) (lf 876647)) (node (lf 3457291) (lf 81370840072212) (lf 3457291) (lf 3457291))) (node (node (lf 1319063) (lf 963883583041880142) (lf 1319063) (lf 1319063)) (node (lf 8486466154191170060422) (lf 1135039055815114796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68726792478765) (lf 115461539381286) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178821) (lf 882808885621522468) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1253511) (lf 878287698908119056) (lf 108858631045176) (lf 1253511)) (node (lf 11745452175) (lf 1116971880478670864) (lf 11745452175) (lf 11745452175)) (node (lf 12470404365078690807826) (lf 8043744288718243676218) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147447) (lf 122609103339594) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422740499) (lf 963877533110681628) (lf 3422740499) (lf 3422740499)) (node (lf 30239992635415) (lf 1134990677303099416) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 9298239994716249522262) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513899808129212) (lf 8117333081340843999244) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537361555) (lf 107214598045750) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 9298239962830412316700) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 945837291984273428) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 1098959680723943444) (lf 3522845) (lf 3522845))) (node (node (lf 4362346521) (lf 1008926174237950042) (lf 4362346521) (lf 4362346521)) (node (lf 120410416439435) (lf 9150593962542034059310) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 990896932791222314) (lf 7449731119) (lf 7449731119)) (node (lf 3195219) (lf 1062970465587003428) (lf 3195219) (lf 3195219)))) (node (node (node (lf 10403029131) (lf 981874338628845584) (lf 1062952873401057340) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 9150548910053085855760) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443400341) (lf 1117005965339246656) (lf 16443400341) (lf 16443400341)) (node (lf 13872528070710259515496) (lf 122610311299164) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182836931263069331460) (lf 107214597963820) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35737953542169) (lf 8855446045267516456984) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321693) (lf 105012755988492) (lf 6510321693) (lf 6510321693)) (node (lf 2105583) (lf 76972793724940) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280084) (lf 1008913531397734458) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 1008906378532012076) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 134156258156740) (lf 14965735460) (lf 134156258156740) (lf 134156258156740)) (node (lf 3195179) (lf 8117477200926966628372) (lf 3195179) (lf 3195179))) (node (node (lf 1400995) (lf 684626311150501904) (lf 1400995) (lf 1400995)) (node (lf 761925) (lf 1135006070465888308) (lf 761925) (lf 761925)) (node (lf 140753663541484) (lf 107764957872184) (lf 140753663541484) (lf 140753663541484)) (node (lf 3514795) (lf 1099008059235991590) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 8707773023381373927466) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 927820693310373904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 999912930287337614) (lf 9150422830154240180278) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867123) (lf 1004411581708681284) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 85771571798148) (lf 107212584779800) (lf 1099008059235991656) (lf 85771571798148)) (node (lf 64324987412517) (lf 1080947480969183256) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430036119) (lf 9298122893429356281928) (lf 14430036119) (lf 14430036119)) (node (lf 16846250203) (lf 8707529812508821061644) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838675991) (lf 837765199141748782) (lf 5838675991) (lf 5838675991)) (node (lf 138001260109995) (lf 7379517370382741323804) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 990868890211549196) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 8117513225325939146764) (lf 17249050865) (lf 17249050865))) (node (node (lf 270363) (lf 138551552344128) (lf 270363) (lf 270363)) (node (lf 56630687899719) (lf 1117002666804314156) (lf 56630687899719) (lf 56630687899719)) (node (lf 7181262891) (lf 134153237332004) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 97860293378084) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3408255) (lf 909830483788398648) (lf 1613957)) (node (lf 59926403915789) (lf 819734301314039824) (lf 59926403915789) (lf 59926403915789)) (node (lf 598033) (lf 9150666024534118629430) (lf 598033) (lf 598033)) (node (lf 16712114405) (lf 1098986074036666436) (lf 16712114405) (lf 16712114405))) (node (node (lf 7600842263877932630150) (lf 878297595318222876) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322573461) (lf 8855256894083166552088) (lf 134702322573461) (lf 134702322573461)) (node (lf 2039961) (lf 9150593980134220103758) (lf 2039961) (lf 2039961)) (node (lf 139105067180221) (lf 846753699786440716) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1261038684137005076) (lf 927840490224205876) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 35738221977645) (lf 8265042150715703230492) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925349) (lf 860285395295158292) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 8117333085738890510356) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 1008919579315667022) (lf 1269903) (lf 1269903)) (node (lf 57729259987013) (lf 8043600166933097791534) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389500973) (lf 129755190755366) (lf 8389500973) (lf 8389500973)) (node (lf 3342661) (lf 1098981670956531748) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1646725) (lf 810737552788455440) (lf 1062970465587003448) (lf 1646725)) (node (lf 1433745) (lf 8265042144118633463824) (lf 1433745) (lf 1433745)) (node (lf 14698602707) (lf 9150593969139103825978) (lf 14698602707) (lf 14698602707)) (node (lf 16712130775) (lf 1098989367538212938) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 1080953531236483100) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 8265042148516679974936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 9298239996915272777818) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 801717703244398604) (lf 1056887) (lf 1056887))) (node (node (lf 12550627475) (lf 1008913531129298998) (lf 12550627475) (lf 12550627475)) (node (lf 1135011022429913244) (lf 819754091852234796) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7852597349) (lf 105013293416468) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 7748479269057321205780) (lf 3490079) (lf 3490079))) (node (node (lf 6510092321) (lf 1135026963804553306) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173196812426) (lf 8264961099116549947444) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 105015306289202) (lf 16040943823) (lf 16040943823)) (node (lf 3359063) (lf 801734195516096550) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13624270987) (lf 1080953530431176720) (lf 909834883848290372) (lf 13624270987)) (node (lf 133602945179827) (lf 8855446040869469945872) (lf 133602945179827) (lf 133602945179827)) (node (lf 2007237) (lf 1008926169741606976) (lf 2007237) (lf 2007237)) (node (lf 13872528070710259417144) (lf 1098999263142862940) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 99516339626131) (lf 109964249595948) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511056563710617616408) (lf 819740897712635932) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 139103322218715) (lf 765688908842614796) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056383) (lf 7453331359479384997900) (lf 2056383) (lf 2056383))) (node (node (lf 103914386186381) (lf 1135009371618508858) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806492703664705568800) (lf 102258876825644) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274535) (lf 122608700391460) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 8707854076080038838292) (lf 3359023) (lf 3359023))) (node (node (lf 10773348923200854310916) (lf 7379382255796850196496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 761869) (lf 9150485879449511854132) (lf 761869) (lf 761869)) (node (lf 7852679219) (lf 120959097602104) (lf 7852679219) (lf 7852679219)) (node (lf 3309923) (lf 9002812842170206535722) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 1062942977796014122) (lf 286725)) (node (lf 10847144912193109418018) (lf 9150269686876188377104) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7315628045) (lf 8855364995867386429492) (lf 7315628045) (lf 7315628045)) (node (lf 16577896691) (lf 882810542942093372) (lf 16577896691) (lf 16577896691))) (node (node (lf 24740957921293) (lf 1135014318145765392) (lf 9003074065242245660740) (lf 24740957921293)) (node (lf 8929061900174174208146) (lf 702645109048705048) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443482261) (lf 1135043453861691456) (lf 16443482261) (lf 16443482261)) (node (lf 2056315) (lf 134153237332072) (lf 2056315) (lf 2056315))) (node (node (lf 10537345173) (lf 119857706909740) (lf 10537345173) (lf 10537345173)) (node (lf 67623924949035) (lf 1008892084880769052) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980386013) (lf 846753702135431180) (lf 16980386013) (lf 16980386013)) (node (lf 2105473) (lf 7305793435686459179020) (lf 2105473) (lf 2105473))) (node (node (lf 121508719763613) (lf 113262784528448) (lf 121508719763613) (lf 121508719763613)) (node (lf 680003) (lf 1135009369000722476) (lf 680003) (lf 680003)) (node (lf 135255904018630) (lf 122609103093796) (lf 135255904018630) (lf 135255904018630)) (node (lf 3195187) (lf 93461307244580) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597587) (lf 3506553) (lf 1062947375842525234) (lf 1597587)) (node (lf 1053937981793255562) (lf 7600842263873569800208) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 794703) (lf 1116992771199598646) (lf 794703) (lf 794703)) (node (lf 13724936101522781798452) (lf 945863680263340100) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3154239495) (lf 963877532842246168) (lf 3154239495) (lf 3154239495)) (node (lf 31339638464533) (lf 8264925054926368129048) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843415) (lf 8855446071655795523656) (lf 1843415) (lf 1843415)) (node (lf 68727329366077) (lf 846753699786424332) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12282159239) (lf 981891932828155950) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 8264979100320919928860) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248821469) (lf 1062954524816015372) (lf 17248821469) (lf 17248821469)) (node (lf 1157563659344281824) (lf 1062926485121990668) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 221199) (lf 1008916278633300040) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 1080981565829988396) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943819) (lf 105015306240038) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 103358120001572) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 95668450910254) (lf 891820483057057848) (lf 4765048839)) (node (lf 11068532865973856010252) (lf 9150422809263519252496) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6510157841) (lf 1116994970222854202) (lf 6510157841) (lf 6510157841)) (node (lf 16980549813) (lf 1004423676470984774) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805715085) (lf 878304192388087836) (lf 10805715085) (lf 10805715085)) (node (lf 134152566751380) (lf 8264979098121896673304) (lf 134152566751380) (lf 134152566751380)) (node (lf 1794139) (lf 8855419057754612645974) (lf 1794139) (lf 1794139)) (node (lf 139104664527069) (lf 1098955282677284876) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319065) (lf 1008905283517022260) (lf 1319065) (lf 1319065)) (node (lf 68723839311901) (lf 8265105201110486532124) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990887) (lf 882810540257738772) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 8707664924895688933396) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140627507527822) (lf 1135020368882270286) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1646791) (lf 1135002771931004974) (lf 1646791) (lf 1646791)) (node (lf 131957302051044) (lf 105014769418282) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342663) (lf 1062957271447273508) (lf 3342663) (lf 3342663)))) (node (node (node (lf 900803498022584452) (lf 107212047908880) (lf 7453367414664683094076) (lf 900803498022584452)) (node (lf 1466419) (lf 8265069165716397735952) (lf 1466419) (lf 1466419)) (node (lf 1810643) (lf 981894675969933376) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 115455701016658) (lf 16577781943) (lf 16577781943))) (node (node (lf 7748434236364146507923) (lf 1135014318951071772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135252682399894) (lf 8265069170114444247064) (lf 135252682399894) (lf 135252682399894)) (node (lf 6510321755) (lf 12818571302) (lf 6510321755) (lf 6510321755)) (node (lf 1007711) (lf 9002812825677532119052) (lf 1007711) (lf 1007711))) (node (node (lf 1286173) (lf 102265520652346) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 1080962874132037676) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 1098983322371915796) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 7305793440084505690132) (lf 3309861) (lf 3309861))) (node (node (lf 15100813457) (lf 1117015865977405536) (lf 15100813457) (lf 15100813457)) (node (lf 614413) (lf 8264979113515059462196) (lf 614413) (lf 614413)) (node (lf 8855513644349823500462) (lf 945860937054306354) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359067) (lf 1098976173398310950) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 8707709972986590625834) (lf 1138821)) (node (lf 1400875) (lf 7379400270195359711248) (lf 1400875) (lf 1400875)) (node (lf 5302181903) (lf 9298140896832749518900) (lf 5302181903) (lf 5302181903)) (node (lf 16577880275) (lf 990895278490615868) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321394720907) (lf 783715955561054232) (lf 990902975675990090) (lf 86321394720907)) (node (lf 31339638579237) (lf 9150287705672744402968) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003847) (lf 8855365006862502707272) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255135803) (lf 1099008066416705644) (lf 8255135803) (lf 8255135803))) (node (node (lf 99516339626117) (lf 131952334995500) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124558541550600218) (lf 8264925057125391384604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520860) (lf 891789698409218060) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034801) (lf 8707745985290935238668) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730829) (lf 123158389325888) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 136347495432236) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 120952655151140) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424565) (lf 882798990016725028) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 9002902918560800620594) (lf 2483134469)) (node (lf 24741897609229) (lf 810727102059282448) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583948873) (lf 9150485880549023481910) (lf 7583948873) (lf 7583948873)) (node (lf 136905641320629) (lf 1004423676336767044) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745239183) (lf 1116982327987077144) (lf 11745239183) (lf 11745239183)) (node (lf 64325524299813) (lf 8264952076524132401176) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101255881) (lf 9298239987019668127816) (lf 15101255881) (lf 15101255881)) (node (lf 114852675792889672658288700) (lf 945832893064970252) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 1116988376039227438) (lf 1253401) (lf 1253401)) (node (lf 35738222026781) (lf 900805692213428252) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 1098955282677751820) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 81367618846740) (lf 3285391) (lf 3285391))) (node (node (lf 778255) (lf 1117002671837872200) (lf 778255) (lf 778255)) (node (lf 8486466157489772093634) (lf 1117015860944044076) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 108864469516326) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 6979780644) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 734170311808974864) (lf 1062957271447273528) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 963849490866372624) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1728595) (lf 9150485882748046737466) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 990902975072010314) (lf 8121147507) (lf 8121147507))) (node (node (lf 1204243) (lf 900827138327379996) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 1008889885857677336) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 9150593984532266614870) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445872513900345131228) (lf 7231889365801174908940) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3959644179) (lf 1135014320561684532) (lf 3959644179) (lf 3959644179)) (node (lf 68723570745373) (lf 8855446047466539712540) (lf 68723570745373) (lf 68723570745373)) (node (lf 1925315) (lf 909808494965243924) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 909808493555810324) (lf 3375389) (lf 3375389))) (node (node (lf 4362346525) (lf 1080981571400237142) (lf 4362346525) (lf 4362346525)) (node (lf 58829979607051) (lf 8265069182209072152622) (lf 58829979607051) (lf 58829979607051)) (node (lf 1957999) (lf 882798991828877354) (lf 1957999) (lf 1957999)) (node (lf 3211601) (lf 990902974870536228) (lf 3211601) (lf 3211601)))) (node (node (node (lf 5033517067) (lf 927848735286345744) (lf 891816087292264508) (lf 5033517067)) (node (lf 92484965266054652776169490) (lf 8043744265628499492880) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14832787653) (lf 1135017065582231616) (lf 14832787653) (lf 14832787653)) (node (lf 66528440295481) (lf 1098993765584724050) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182836931263069331474) (lf 107214463729708) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35737953558553) (lf 8265105198911463276568) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869853) (lf 129755190755423) (lf 6241869853) (lf 6241869853)) (node (lf 115457138689183988937637950) (lf 909804095509299212) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569877) (lf 981886984287633466) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564855) (lf 900819985864507436) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 105014769303588) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 9002893894868871446548) (lf 3309863) (lf 3309863))) (node (node (lf 319523) (lf 1135039060579942512) (lf 319523) (lf 319523)) (node (lf 7315628107) (lf 1008905279020466228) (lf 7315628107) (lf 7315628107)) (node (lf 13577380161132323242088) (lf 1062972119552196658) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408225) (lf 1062957271447273510) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 891806191687614506) (lf 1138823)) (node (lf 32438747488267) (lf 810727101253910544) (lf 32438747488267) (lf 32438747488267)) (node (lf 113813078204559) (lf 9150666023434607001652) (lf 113813078204559) (lf 113813078204559)) (node (lf 16309182643) (lf 1098983325056270396) (lf 16309182643) (lf 16309182643))) (node (node (lf 79174300680324) (lf 878301993096364056) (lf 9003074072938827055186) (lf 79174300680324)) (node (lf 33538661834773) (lf 83567179038744) (lf 33538661834773) (lf 33538661834773)) (node (lf 14430134471) (lf 8265105225299742343240) (lf 14430134471) (lf 14430134471)) (node (lf 16980598971) (lf 6936642381429482881036) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 138549404860460) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 7379508363183486566428) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 945860934504169484) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 8117477196528920117260) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615939724) (lf 136352529055808) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1026930679425286276) (lf 981894675969933356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860028488) (lf 129755190755364) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522871) (lf 93465468026916) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630814725) (lf 3539325) (lf 1098976173398753330) (lf 4630814725)) (node (lf 59926403964941) (lf 8264952072126085890064) (lf 59926403964941) (lf 59926403964941)) (node (lf 7583948817) (lf 8043744286519220420662) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028069) (lf 1062957277017636932) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 89620667007004) (lf 11745222791) (lf 11745222791)) (node (lf 93091568025198314593222676) (lf 7379517368183718068248) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1843353) (lf 8855401038958056620110) (lf 1843353) (lf 1843353)) (node (lf 139105067245805) (lf 1098955282677268492) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10330428900450345598996) (lf 837768497676632116) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33539064438813) (lf 7600959364060951412764) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 105013292875796) (lf 942183) (lf 942183)) (node (lf 3375377) (lf 1062930883167944724) (lf 3375377) (lf 3375377))) (node (node (lf 1319055) (lf 981897979403911246) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 810743594733699118) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533805) (lf 120959097602086) (lf 8389533805) (lf 8389533805)) (node (lf 3195205) (lf 990895278289027108) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646727) (lf 89619861700624) (lf 990902974870536248) (lf 1646727)) (node (lf 16040452267) (lf 1134986279256588304) (lf 16040452267) (lf 16040452267)) (node (lf 12470512451469747699730) (lf 8265105217603160948794) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 1062960569982378058) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 981891931620196380) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 7600959361861928157208) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 8855446081551400173658) (lf 138003407855819) (lf 138003407855819)) (node (lf 9335178535360133824700) (lf 765688909446594572) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537361547) (lf 900819991971561526) (lf 10537361547) (lf 10537361547)) (node (lf 139100905971869) (lf 810743593928343596) (lf 139100905971869) (lf 139100905971869)) (node (lf 8929278100447367282850) (lf 990896931314827284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 7231970434992514236436) (lf 3359007) (lf 3359007))) (node (node (lf 6509830169) (lf 1008926176385433690) (lf 6509830169) (lf 6509830169)) (node (lf 1053962173398212802) (lf 6863008549512073887796) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 1004423674591936554) (lf 16175194347) (lf 16175194347)) (node (lf 3277139) (lf 129749620686884) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11476770955) (lf 981891930814890000) (lf 9003074060844199149628) (lf 11476770955)) (node (lf 92487031319406406267060242) (lf 9298122862643030704144) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1810629) (lf 981902372551442496) (lf 1810629) (lf 1810629)) (node (lf 113643749955258445950943288) (lf 1062970465587028060) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 86321931657363) (lf 102265520603180) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524816023605) (lf 9150593950447406153752) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057693) (lf 76972189581324) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 1062926485121597452) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280076) (lf 1080966176089964602) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 1080963973643681836) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 105015977410596) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 8707773011286746021908) (lf 3375405) (lf 3375405))) (node (node (lf 1466531) (lf 6641512492847125954576) (lf 1466531) (lf 1466531)) (node (lf 892997) (lf 7600959377255090946100) (lf 892997) (lf 892997)) (node (lf 1990771) (lf 107758515421240) (lf 1990771) (lf 1990771)) (node (lf 3539297) (lf 801734195918815274) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 8707854088174666743850) (lf 1204363)) (node (lf 129205167055019) (lf 1008885487811002384) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998050958) (lf 900819985864589366) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867109) (lf 909834889686761540) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1171471) (lf 900809545872900120) (lf 1171471) (lf 1171471)) (node (lf 64324987412501) (lf 1116976278525018136) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650839) (lf 8265123239698251857992) (lf 16577650839) (lf 16577650839)) (node (lf 16846250171) (lf 9002677717688710758412) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282175639) (lf 95668450885678) (lf 12282175639) (lf 12282175639)) (node (lf 7010609527555859234970) (lf 8264961085922410414108) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827031) (lf 1004423672578670604) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 8707809035685718540300) (lf 17249050849) (lf 17249050849))) (node (node (lf 270359) (lf 927851487487967304) (lf 270359) (lf 270359)) (node (lf 47833655336967) (lf 1135017065582231596) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040960235) (lf 134148203995172) (lf 16040960235) (lf 16040960235)) (node (lf 3440955) (lf 846774590507466788) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 945859281344233528) (lf 10000375941)) (node (lf 59927477723149) (lf 7379517363785671557136) (lf 59927477723149) (lf 59927477723149)) (node (lf 925793) (lf 900822184887844922) (lf 925793) (lf 925793)) (node (lf 136905641205941) (lf 1098986069003329604) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187857) (lf 810737553593761820) (lf 1187857) (lf 1187857)) (node (lf 134702859460757) (lf 9150404799263056248856) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711950537) (lf 9298167932724164952142) (lf 16711950537) (lf 16711950537)) (node (lf 141304224719085) (lf 882782497342275596) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10268893333) (lf 927848737702264884) (lf 10268893333) (lf 10268893333)) (node (lf 35738221977629) (lf 8855337961075482624028) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990885) (lf 105013293023252) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 8707628896098669903892) (lf 3490065) (lf 3490065))) (node (node (lf 1564827) (lf 1080977171206242382) (lf 1564827) (lf 1564827)) (node (lf 7047028807) (lf 8264961095818015064110) (lf 7047028807) (lf 7047028807)) (node (lf 139104396091627) (lf 129757338239014) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162439) (lf 891820483057057828) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1253521) (lf 878300893047848976) (lf 129749620686904) (lf 1253521)) (node (lf 1974447) (lf 8855337954478412857360) (lf 1974447) (lf 1974447)) (node (lf 14430134419) (lf 9298167921729048674362) (lf 14430134419) (lf 14430134419)) (node (lf 16712130743) (lf 990907379560972370) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 1080971123422527516) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418967) (lf 8855337958876459368472) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675162) (lf 9150666047623862812768) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 6936777489418304241676) (lf 1056879) (lf 1056879))) (node (node (lf 14698111123) (lf 1116992774085738550) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198940) (lf 837768490630152236) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258181) (lf 81370840555540) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 8117414150532183326740) (lf 3522847) (lf 3522847))) (node (node (lf 10805813401) (lf 1135026965952036954) (lf 10805813401) (lf 10805813401)) (node (lf 8634058124478159274122) (lf 8855256909476329340980) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 860290894866645042) (lf 16040943791) (lf 16040943791)) (node (lf 3408215) (lf 93462246801446) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11476885643) (lf 1080971122617221136) (lf 8707773037675025088580) (lf 11476885643)) (node (lf 102816485367955) (lf 9150593946049359642640) (lf 102816485367955) (lf 102816485367955)) (node (lf 1613973) (lf 1080987063388209216) (lf 1613973) (lf 1613973)) (node (lf 13872528070710125199416) (lf 1099000919389798492) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10537312403) (lf 113260637044780) (lf 10537312403) (lf 10537312403)) (node (lf 11511308765289750364184) (lf 837755296490553372) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 123709890977949) (lf 860285394758287372) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 8117414146134136815628) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 1135014320964337722) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 900822184887795756) (lf 1597507) (lf 1597507)) (node (lf 7986798631) (lf 108864469516324) (lf 7986798631) (lf 7986798631)) (node (lf 3408175) (lf 9003001981259928535060) (lf 3408175) (lf 3408175))) (node (node (lf 10773348927598900822020) (lf 7600743184681767469072) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 892941) (lf 9298059832039456702516) (lf 892941) (lf 892941)) (node (lf 7986896979) (lf 122610311200824) (lf 7986896979) (lf 7986896979)) (node (lf 3342691) (lf 846770192461004842) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 155655) (lf 3342697) (lf 1098971775351849002) (lf 155655)) (node (lf 10847144907794593103878) (lf 702640709660016656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 8265105214304626065460) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 882808887433527356) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946296333) (lf 878287699444989976) (lf 8117477228414757322822) (lf 1946296333)) (node (lf 8929061901273685835922) (lf 7379400274593406222360) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443285653) (lf 7896134315027861192776) (lf 16443285653) (lf 16443285653)) (node (lf 8389615707) (lf 134148204068959) (lf 8389615707) (lf 8389615707))) (node (node (lf 99516071190661) (lf 119859854393388) (lf 99516071190661) (lf 99516071190661)) (node (lf 94902964506261946789871642) (lf 1080949679992438812) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15101304989) (lf 882810539720867852) (lf 15101304989) (lf 15101304989)) (node (lf 8658067577) (lf 7453367388276404027404) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386137229) (lf 119857706909760) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 109955995140140) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 115461539381284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277107) (lf 129749620146212) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 1098976173398360114) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 8264925050528321617936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 925775) (lf 1135007169977516086) (lf 925775) (lf 925775)) (node (lf 13724936103172250566708) (lf 1004418178778546244) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5301985295) (lf 981891931351760920) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864357) (lf 6715425574329711493144) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761481) (lf 9150593976835685220424) (lf 1761481) (lf 1761481)) (node (lf 68727329235005) (lf 882782497342259212) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429642887) (lf 1008901984982138926) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 8855274910680699322396) (lf 1548349) (lf 1548349)) (node (lf 15101304993) (lf 1062926485121916940) (lf 15101304993) (lf 15101304993)) (node (lf 3162371) (lf 9003074034455920082956) (lf 3162371) (lf 3162371))) (node (node (lf 778267) (lf 1008916280780783688) (lf 778267) (lf 778267)) (node (lf 127007486189767) (lf 1117010363385823276) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943787) (lf 12818251814) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 107756703383588) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1171591) (lf 107214597963811) (lf 909834881834975288) (lf 1171591)) (node (lf 1433647) (lf 9297996761853464100880) (lf 1433647) (lf 1433647)) (node (lf 7583899665) (lf 1135009369000771642) (lf 7583899665) (lf 7583899665)) (node (lf 16443547829) (lf 108858631249990) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187981) (lf 89620667170844) (lf 1187981) (lf 1187981)) (node (lf 1098981675319574676) (lf 9297996766251510611992) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51133398278219) (lf 9150566962934502342742) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527037) (lf 6567806579146423091212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269787) (lf 1008913530995081268) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 8265123215508996046876) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892547) (lf 882786897200971796) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 9002812830075578630164) (lf 3375385) (lf 3375385))) (node (node (lf 1318945) (lf 981902379597906006) (lf 1318945) (lf 1318945)) (node (lf 1646789) (lf 7600959373956556062766) (lf 1646789) (lf 1646789)) (node (lf 138554573168874) (lf 93464864161834) (lf 138554573168874) (lf 138554573168874)) (node (lf 3162443) (lf 1098986069003108388) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1138699) (lf 900809545336029200) (lf 8117450201319434911804) (lf 1138699)) (node (lf 32439284441139) (lf 8855364976076177129488) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728709) (lf 1008916274136809536) (lf 1728709) (lf 1728709)) (node (lf 16577650871) (lf 1062964968028889170) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 95668450738220) (lf 1220629) (lf 1220629)) (node (lf 35737953558581) (lf 8855364980474223640600) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057755) (lf 105015977697340) (lf 68725987057755) (lf 68725987057755)) (node (lf 974943) (lf 846753699786588172) (lf 974943) (lf 974943))) (node (node (lf 18143888187405) (lf 900822190994817082) (lf 18143888187405) (lf 18143888187405)) (node (lf 516151) (lf 1135006070465789996) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 1098959680724262932) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 8117450179329202356244) (lf 3326245) (lf 3326245))) (node (node (lf 1008894837687255184) (lf 1135030262339436640) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 6241738821) (lf 9297996781644673400884) (lf 6241738821) (lf 6241738821)) (node (lf 1974385) (lf 990896933328093234) (lf 1974385) (lf 1974385)) (node (lf 3490139) (lf 103358120001574) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 7305793452179133595690) (lf 1204357)) (node (lf 32438747504683) (lf 7600761199080276983824) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556295) (lf 8855446060660679245876) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880243) (lf 1004423675799896124) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720901) (lf 878297595049787416) (lf 8707854105766852788298) (lf 86321394720901)) (node (lf 31339638579221) (lf 810731499300421656) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 9150512912042392404040) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599027) (lf 666609713080860684) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312389) (lf 131954482479148) (lf 10537312389) (lf 10537312389)) (node (lf 103916399648939) (lf 6715425576528734748700) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 909832137485139980) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 9002893890470824935436) (lf 8658034785) (lf 8658034785))) (node (node (lf 6936696433977169445004) (lf 131952334995520) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 138546787123244) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 122610311200804) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359031) (lf 891806189405683748) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 9002920932959310135346) (lf 4630618117)) (node (lf 59926403964965) (lf 7379508356586416799760) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302198289) (lf 9298059833138968330294) (lf 5302198289) (lf 5302198289)) (node (lf 16980549875) (lf 107764958167108) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892722831) (lf 1116999920173121560) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299797) (lf 8855247886883911794712) (lf 64325524299797) (lf 64325524299797)) (node (lf 16711950551) (lf 9298276015816687157320) (lf 16711950551) (lf 16711950551)) (node (lf 114852675792889672121417788) (lf 990868890009763852) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759301653) (lf 1116999921649516590) (lf 31337759301653) (lf 31337759301653)) (node (lf 68723839311931) (lf 1008892084880932892) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 105013292859412) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 846758097832935444) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 1135017068199903304) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7896134315035445444742) (lf 1135030259721961516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023324234301610) (lf 122608834625574) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522881) (lf 129749620293668) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355901063) (lf 878285499884830736) (lf 1098986069003108408) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 1008885487811166224) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 63228026216531) (lf 9298059835337991585850) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147495) (lf 1004423676739420234) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 927831143905607708) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796951) (lf 1080947480969347096) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733439179) (lf 9298167937122211463254) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131196) (lf 7305676342096147333132) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3959644171) (lf 837769597188259894) (lf 3959644171) (lf 3959644171)) (node (lf 103916399665309) (lf 9298167905236374257692) (lf 103916399665309) (lf 103916399665309)) (node (lf 1925283) (lf 1004413777510744084) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 990873288056438804) (lf 3391773) (lf 3391773))) (node (node (lf 6509830173) (lf 1117010368419266646) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 8265105211006091182126) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 1004410480452206634) (lf 7584211023) (lf 7584211023)) (node (lf 3293521) (lf 1062960569982205988) (lf 3293521) (lf 3293521)))) (node (node (node (lf 80396297311661228071944203) (lf 963859940119330832) (lf 8117477222917199183932) (lf 80396297311661228071944203)) (node (lf 92487031319406406334308386) (lf 8265105194513416765456) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443482323) (lf 1008919572671742016) (lf 16443482323) (lf 16443482323)) (node (lf 66528306077753) (lf 120959097700444) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182836929063844724740) (lf 100066497314860) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524816023607) (lf 8855401009271242670104) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 860268902083624972) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 945832893065134092) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569869) (lf 981891933633462330) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564847) (lf 963870381587218476) (lf 1564847) (lf 1564847)) (node (lf 15906676933) (lf 105015306240036) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 891794097059708948) (lf 3326247) (lf 3326247))) (node (node (lf 352291) (lf 1135043456478969976) (lf 352291) (lf 352291)) (node (lf 6241738765) (lf 1080962874132135988) (lf 6241738765) (lf 6241738765)) (node (lf 16175194349) (lf 1098983324385181746) (lf 16175194349) (lf 16175194349)) (node (lf 3440993) (lf 108858631045158) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 8707755008982864412714) (lf 1204359)) (node (lf 58827831894059) (lf 79169132527632) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717199) (lf 837769590544482358) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224480056519836713138) (lf 891820491177246788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85771571798154) (lf 837759151089598488) (lf 1062970465587101788) (lf 85771571798154)) (node (lf 64325524299827) (lf 900803493190008856) (lf 64325524299827) (lf 64325524299827)) (node (lf 14430134423) (lf 8855401035659521736776) (lf 14430134423) (lf 14430134423)) (node (lf 16846315739) (lf 7231790286609372577804) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910035) (lf 138551552344108) (lf 1677910035) (lf 1677910035)) (node (lf 138001394393259) (lf 8264952078723155656732) (lf 138001394393259) (lf 138001394393259)) (node (lf 778319) (lf 945832893937762316) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 909804097522712588) (lf 8657838145) (lf 8657838145))) (node (node (lf 8117414155484147122316) (lf 138549404860480) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 1008916274136809516) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 129749620613156) (lf 1925227) (lf 1925227)) (node (lf 3277113) (lf 1062942977795899428) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1155205) (lf 3359103) (lf 9003074055346641010738) (lf 1155205)) (node (lf 33538124849165) (lf 8855247882485865283600) (lf 33538124849165) (lf 33538124849165)) (node (lf 794697) (lf 8265123229802647207990) (lf 794697) (lf 794697)) (node (lf 16980582645) (lf 1062957271447494724) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706439) (lf 107212853051420) (lf 13892706439) (lf 13892706439)) (node (lf 103915996995733) (lf 7600878297068635340824) (lf 103915996995733) (lf 103915996995733)) (node (lf 2040009) (lf 8265123242996786741326) (lf 2040009) (lf 2040009)) (node (lf 139105067245757) (lf 765688905285812236) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1261038683667218452) (lf 98966985769012) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723570860077) (lf 7896107269240841109532) (lf 68723570860077) (lf 68723570860077)) (node (lf 106994141370981130044981282) (lf 860280997248581652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 1098959680723779604) (lf 3408145) (lf 3408145))) (node (node (lf 1564833) (lf 981897981551394894) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 8264952088618760306734) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 122610311200806) (lf 68727060930605) (lf 68727060930605)) (node (lf 3260741) (lf 103361072824356) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1187973) (lf 107212047745040) (lf 1062960569982206008) (lf 1187973)) (node (lf 131403384971407) (lf 7600959357463881646096) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512453668770955282) (lf 8265123232001670463546) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130803) (lf 1062972121162809418) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 1008895937198424092) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 7896107267041817853976) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407790235) (lf 9150593986731289870426) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872510601273245884) (lf 8707628891700623392780) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12550643867) (lf 963877534855512118) (lf 12550643867) (lf 12550643867)) (node (lf 103916332548252) (lf 819750793317302316) (lf 103916332548252) (lf 103916332548252)) (node (lf 1876069) (lf 990873288258060308) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 7305757411287486660628) (lf 3408159) (lf 3408159))) (node (node (lf 4362346513) (lf 1080983770423492698) (lf 4362346513) (lf 4362346513)) (node (lf 981897982089117834) (lf 819754092523339828) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 1062972119015325738) (lf 16175194343) (lf 16175194343)) (node (lf 3293523) (lf 134148204068900) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13624254603) (lf 1008895936393117712) (lf 8707755023276515573828) (lf 13624254603)) (node (lf 102816619602099) (lf 8265123208911926280208) (lf 102816619602099) (lf 102816619602099)) (node (lf 2007261) (lf 1008923970718318656) (lf 2007261) (lf 2007261)) (node (lf 13872528070710259515448) (lf 1062972122370768988) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99516071190675) (lf 10939269164) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279119897) (lf 9150666008041444212760) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389369885) (lf 105012756004876) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 1098955282677432332) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 1116994973108994106) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 1116992771199516716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 107764957872164) (lf 7449944167) (lf 7449944167)) (node (lf 3391789) (lf 9002920916466635718676) (lf 3391789) (lf 3391789))) (node (node (lf 10773132750418740527108) (lf 6715299469142098378768) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 565261) (lf 8043681235024925491252) (lf 565261) (lf 565261)) (node (lf 8255348851) (lf 122608700391480) (lf 8255348851) (lf 8255348851)) (node (lf 3162467) (lf 6936777505910978658346) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 9003001993354556440618) (lf 1335435)) (node (lf 129204361715851) (lf 1080943082922672144) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998018190) (lf 927841584031465526) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727597867061) (lf 909834883244310596) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154255887) (lf 900827138058944536) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286629) (lf 1134990677302935576) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 8855419050058031251528) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 76968364376076) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429659287) (lf 900815593925050414) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029098) (lf 8855256896282189807644) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827023) (lf 105012756545548) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 990868890815528972) (lf 17249018097) (lf 17249018097))) (node (node (lf 270351) (lf 963880284506996808) (lf 270351) (lf 270351)) (node (lf 98531217821735768226848834) (lf 1008919572671741996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16846266603) (lf 134155384815652) (lf 16846266603) (lf 16846266603)) (node (lf 3473723) (lf 97863514603556) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 990895278289027128) (lf 13221601413)) (node (lf 11068316684945203691532) (lf 7600878292670588829712) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 794641) (lf 981886979388473402) (lf 794641) (lf 794641)) (node (lf 16712114357) (lf 1099000917779185732) (lf 16712114357) (lf 16712114357))) (node (node (lf 1224996691971784716) (lf 878300893853155356) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 103366241173652) (lf 837753097870065688) (lf 103366241173652) (lf 103366241173652)) (node (lf 16711950489) (lf 9150666037728258162766) (lf 16711950489) (lf 16711950489)) (node (lf 141304224719037) (lf 945832893064986636) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1253527) (lf 963877534721294388) (lf 1253527) (lf 1253527)) (node (lf 68723839311925) (lf 9298059818845317169180) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876163) (lf 122605479067668) (lf 1876163) (lf 1876163)) (node (lf 3178773) (lf 801722101290909716) (lf 3178773) (lf 3178773))) (node (node (lf 1826971) (lf 1080977173353726030) (lf 1826971) (lf 1826971)) (node (lf 7047028805) (lf 900815587818078254) (lf 7047028805) (lf 7047028805)) (node (lf 139104396091621) (lf 134153237332006) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211591) (lf 909834881834975268) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13490135185) (lf 819744752043212816) (lf 134148204068920) (lf 13490135185)) (node (lf 16174669969) (lf 9150485859658302554128) (lf 16174669969) (lf 16174669969)) (node (lf 16309248211) (lf 9298276008120105762874) (lf 16309248211) (lf 16309248211)) (node (lf 16577880279) (lf 990907373118521426) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 1116982328255512604) (lf 12013723795) (lf 12013723795)) (node (lf 104465887019158) (lf 9150485864056349065240) (lf 104465887019158) (lf 104465887019158)) (node (lf 9224371956933029609626) (lf 9298240000213807661152) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 7231925394598193938444) (lf 1056863) (lf 1056863))) (node (node (lf 12550627467) (lf 1116999922186387510) (lf 12550627467) (lf 12550627467)) (node (lf 138551150149788) (lf 98960341893164) (lf 138551150149788) (lf 138551150149788)) (node (lf 7047258149) (lf 1062954525352886292) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 846758100785922068) (lf 3178789) (lf 3178789))) (node (node (lf 10805813393) (lf 1080987066810892384) (lf 10805813393) (lf 10805813393)) (node (lf 614469) (lf 9150404814656219037748) (lf 614469) (lf 614469)) (node (lf 16040911055) (lf 882810542271004722) (lf 16040911055) (lf 16040911055)) (node (lf 3424599) (lf 846770192460890150) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624369291) (lf 1116982327450206224) (lf 8707854102468317904964) (lf 13624369291)) (node (lf 6863008549520194945170) (lf 9150666003643397701648) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2007189) (lf 1117015860944044096) (lf 2007189) (lf 2007189)) (node (lf 16712130805) (lf 129755190755432) (lf 16712130805) (lf 16712130805))) (node (node (lf 12147925139) (lf 113262784528428) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 85766202294300) (lf 1531963) (lf 1531963)) (node (lf 16980353243) (lf 801717705861644300) (lf 16980353243) (lf 16980353243)) (node (lf 2023615) (lf 846753702739410956) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638229) (lf 109962102112320) (lf 103914654638229) (lf 103914654638229)) (node (lf 565315) (lf 1008908577555300396) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 108858027065380) (lf 6912794663) (lf 6912794663)) (node (lf 3457327) (lf 1062930883168501780) (lf 3457327) (lf 3457327))) (node (node (lf 88255274414894044026257412) (lf 7895891089861657165840) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315628101) (lf 7896134304032744914996) (lf 7315628101) (lf 7315628101)) (node (lf 7986896947) (lf 6980100152) (lf 7986896947) (lf 7986896947)) (node (lf 3178857) (lf 882798990016839722) (lf 3178857) (lf 3178857)))))))
set_option maxRecDepth 524288 in
private def p26062 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6be3f981ae8ea31fcc3a847a38fe61f9a39ec7f30e791d2e3f9874a8ecf1e8c3b3478b8f461e2a004c7e900111f3e3f487ce8faf1fa43eb406f901e01ba406c80f10191dfe407877e8ef3203c3bc478d90421e323efc8210fbd2056418882e8f3720c43cd477790621dda3fbc8390fed1cbe41c872e8fcb20e43f247db90721f6a3ccc8390f311e3e41c878e9013202440a479790121e5a3e6c82b0f991d76414875c8e4f20a439347d190521f42376c8410dd91ff641d86ec8ff720fc37647f9907a1bb23fbc8370dd914de3fc85368ebb1fdc29b475b8ffa14da3acc7fb0a6d06be3ad81ae8eab1d640d747338eba06ba397c755035d01be399806e80131cbc00447278e4e0022183c365060d0c2e1b2830a861b0d9418644cb8a26132a248c5150921124e28a849288af0e1422b45238a22148a8a1c1f3228544fe28d913ea27b076c89e513786d644da860c51b218144be0f9912ea2570dac89550fb8e2e43ea88fc59b223d442e1c5910aa21b0e2c886510f8c2a443a87fc38b21fd43de1b290f6a2070e2c88150c9870e4322612c503184909661b782588843147c210422183e60882112c1f30449088e0f98222872b0e1c1ca44d98a3613621eec38b07b90f5e1c583d687ab0e2c1ea441b8a3e106a20cc51f0831107e28f841e85c30db417042e586da0b92192c36b06490c7e1b5831e863b0dac18e422783e6089a13fc1f504fd0a0e0fa828288c70e3423143b387120eca251c51d09450b7e1b682de85c70db4171428783ea0a1a140c1f505010a160fa8284845307cc11443b587120ed21d8c38907610eb61c483ac875f0e241d743d987160f621edc38b07b5138628d84e089bb146c26e44db8a36136a26fc51b09bd42be1c590ae8a571464295512383e6448a86bc36d21ad452e138911501e11d2641087488eaf1d5c0d7514980660e422a2c5450c911f863f987e08f2320843c851478c4645161c887b9102d450e1298079044945063a18816a27f058486040b5816a02c4013439186fe0e4289ec5110e2e148a89dc6930a061b4289cc1cd065a05240b947538f621d4a898c1db226144de34a831ea26b175c2ea8554a2670db408e82de903f208440f512d8de21bdc3664b29a25a2ccc594832b161144c628887170a4643f41bc512f871616b42aa512da25a2e341968b8286430dac190427183e209c2896c33506823112895c695064143ce38d90f2a253027c128457d8afa17fc16a853704121cc43fe432386d60c8a893c36b0d2a0c8a892c1570329448e2d68081044d2fc62ae859097bf17842ee8554843707bc034821a95632ac45ef8f0907d23c825efcab117be0f9c7864bdf87da2ac678c8f1507fe3c1a554c3fb07ee0f9483c4aa795662a9c5548bd705f22f7a554c2ed05e22fc2553cab315622a9c1778aa8a2430fbc1f5907ea23f07bc036821a8f731fa43dc511d81a200c415890d10e8203ba3a1c7e90e851f560f587d510121d8c0fe511b8ada1b1c32447458f461d1220ec519015e107288cc5d106d2027c12751178e160dda88ac73f0f0720a43c151138b7216d45d75111a22215a42b29084a2233f142b08fc6a21f038c23142d986ce0b6287dc36321f5443603b83d6a21705640aa83d6a2131474091802702a60712883c7a50ef720e43bd51058fda1d3e418874e81371a443478554812f025c006809aa20701dc1ec51018296133285fc51f017242fa87fc07707b543f63d687f18fe61fc287dc1db06f543e601e80d9004d43de3468151061543d61b5869d21e7175438141998a360dac34f8702832f065c0d88198a1e30a7406780f0a1df157c0fe50ed8f660e42875c6950e0543a638d86cca1cf1f6c41c8746a1cb063404d46a38d461892871c037018e0252870c1eb055a08ac0ff50df830243760628090a1b70ab486cc6a50c491cb639688150c49435e333812905c51f1e3e388290ebd43560a0813d0389434e06880f0a1a315a415881fea19f073c0d785230eaa20e43f550cd870a17e40688456a19703c43a0c76310121d02864c03f0729431e08d8651218b04e433d90c38e961fcc41250c18d26137285dc38b0b5a02041ec40d981b2035c0e247698af600142c890bb0ed142fe2f1841ca17b147c2f184208daf08cc7c946d58daa1bbc36b50b583ea0aec85a476f8a3e1072398c7310edd1db63b687c38fd21f0a3dec8290f8d1ca639487bc800b0014000857b040d42ee41487fe8ee320a43b850b98e5a1f52400c57907451cae39588008f0f1cb43c347bf8e561efa3b5c76b10561e123b9c82b0ed51cee3b5882b0ee5172e4148768824f203c39d41238246049c01345c78b9614ec2e350b7824a04840134c258d26056426e437986c60de2568c05100ae009a55ec085017d2ace55e8ad105ee0bac5594ad1957a30941748ad0957b0bd417382f3157942d606d860b050542ce0d981b9032942c6858904907d64152858c3ef0802411a857c15502b20f6a855d0ab20ae100c82350ab87e20fac82650a9836a06ec0ca41fb83d607ea853d0a9214e42ac7dd828d205142a685482a305160a7c7d150ad8dea1bbc0ab8320a1570a441538f9ca14f429c854d0a9052e0ab47cd50a99f620a4c81350a79f4a408c14d9042a14b329421f8a5ca14710dc21d842314c9428617982f5115d427e21c843d084e322a84ec1db06ed) (q (ReplayFast.packedGroup 6 0x11f46d552119b4e36fc1b68aa7240a36942fd85690cd24842909c36d154e48146d285fb0ad219a40189211a41e07f2902c36b06da0a0413f91bf0c16033469a8dbf056200c42b481fd0eca1d8c3a1880901de48140968669154e369a907c623241b20243b1520b9b7608ec67b52099b56121c69a52078d8e0d62902c36b06da0a042fa860b0c4636fa901c36b06da0334067827f1b49480619f882aa3ff0d9434487f6a3fb47f48ff8c8b086a296a8ffc4490862295a8feca5d191a10cc65251898c2646228fdca2d087e2fb2357c6890d5d47e601881f6a3ef021c0e58174a3eb1c8c8a751f3a17214da8f8c6510236124a8f7c1630d3e1372877c70921dd02a605480ab004d0906120824ea3db0524344830a8ea713dc3a951eb84ca186416351e98ad60e423a9c3390ea543e603a81f321f1444e8f49113175544160e7814b09d2441429142db85e2046432982daa3d3444c2dd8cdea3cf04a425151e583aa04e28f1c6510ced41e6558883120f2100c8474b4b89e213cc2728b4a892f125c24451e1832a44940aa822697a7055c1a7818e94fb074c19f870b05e60dda522cbd3148a29f25e9c43f17a5477e385868709d630428eec36b02ae07128edc4fd0a55466e05b85d9233547460ab83229e773cec8e88cab086a323a8e8c42f088e32fa79dca7f14d210b452f47798a121de48e887790a12018479d51d98bc602e420f51d78656083c8b751af861a463c1bc515783b6083c195868d02a2455c186918f8f361e9a8b5c075220f168c1124f3b9e76437e66e8439194d3cee21e843719551de6130877898b7441c10c4a7986a6463a514c1db22ad1de63bc91af145229162128a6894531de48d78a5304ba1c6c2ec85f30bb2147c0ed8a2914421c6c2d885bd18b6088c522820f065608fc8ab87ad0f4e1e8c3bb824301060fec1f28f3b21be29e4346916a9e770d5436586bb0d8e28e46e9901f0e060ac414d8f3b1ff2036c3078284a35f10fc3bc50df8a06147c612913b08e6065a62dc69506a6437a3bcc50904ba29f463f877917a710a465d47798a122f4c04f81d7175a1c6c2ec85f30b6216f404487790eea316c34a90df82ae449c8d790df04491dd6107832b0ee91de6193835318b6083c3bac2430eea1de43bd87ab04321b741bc51d5884a10fc21b8a56a3a3474453e843d14fd474e0ab912aa3a310fc2208cdca39f0b9c52051af8376450c1914109861a46bc0ba40f981f2042401351cd806e02428e5c56d0c9147262d58226a38f1a1c35751c5807201928e1c12105bd47060a980fd032146fe06d827ea1df148c87786aca37b118c24451bb88b61bdc26e51b9871a0e2c26d51b7802e044a8dac6ef0de646ce26f91b183761dba8d7c7510f411d4e0a486890ea605d28d6c1bb09bd46ae273913ca35307848af5179a2f2093a8d3c03921b6009a8d2c4f52261468e1a09196a3431ea4127519f83ca451e38e9146a33b09842e3519b8752107a8b1c1e10e46458a8ccc7a30999465e1bc81750ea21eb28bed17d072146560a9815515a144260479108a327054c0aa8026a323046409c518f82ae449a8c6c15301fa064a8c5c6f10dee1b4a32fc65f0e0546263078702a30f174c10c51858b22460e3958760a3031a4c27d86d2a2ff05241968174a2cb0d148b2515f8e4614aa60ac5a3044530461bc86af020320543d340f5820203d40134bfb841e0c32284c71d0a1128e68bf8c1117f630541308a390876457a5fdd17f182212c421c8bfaa2ff10f460a8261087e28e239cc1390e921ce28bec7670f7545ee1bb9179a24204e28bbc69f09c145d622d84e0a2e704741715171807a024a3a9c6af0ea620d28b7c1510d1a0c32894c77b0f3244a410c516d8c5e1b328b5c151099945a608e82e4a2cf046c09c51658e160de28b1c5070a5545860ac84dea2bf12c45fd515d8d0e133288ec80b0ef61e6488e8218a2b7058c34f84dea2b31c541bc51298dc60c32120c73d0f5908fe0ed871706f21e9c3bb823f07fa0902284c509225109161bc82450ef21eaa8abc71706f144168828174a2ab052c0ba515380ee02628a8c6d906f120463d78810a29f0794295514d83ca451e282852aa253078429551218e961eb288ec1a50619445e2838190a20312941d950f3a1721eda265c687099543c63ef8490a1df20543f650ed902a1aba3acc7b90eb1438603c90df81021dba86dc04700920712868c1af0ff5433e2ec841ea13b159c8a34abd8bb217ca420c70909ea148a41fc0e30c2a0a1241ec56721d920ee28890ce8afb07b42be46a38ac21a8a41cc56921b520de0e58abc90630fc489046918d2243ca417c369225120ae1b19116905307ac88e48218a264402400c3811001203e01890d08fe715a487047e983d643ba3f3c03721bd0dee01990f084db07c413641f783d607da127c36306f508661b4824e83df07bc10c43cf87060f3a1cfc381073d0b6e1b382da841307b4104420583da0812103c1ed040d082e0f6820a84a30da4128430986ca0c22126c369049907f60f581fc83f307ac0fc41ff83d607fa13ac1f104e909ce0f8827284df07c413747b186c642721bbc36306ed0dd61b1837486e70d8c1b94455870a11521d0c38107410e8e1c083a288a30e142284459870a1162229c38508a5133628984cc8e671ec439947af8f621eba3cac7b10f29) (ReplayFast.packedGroup 6 0x34401a81fd0eca1d0c3dc80ef01e20e440968165076e36aa742d22d1cc6034401a836b06da3a14927c60b050e493c007801703fa1d943a187b901de0e4409683b700c94996007801d0129498e00a80949b5700dc6d5524f86d60db414482a50502182c700523b8b32031c68f5203819a493a86cc00f003a02622fbc2f105f217dc19c8c168bef1864916826506d60db417882f9182e052424484e302ea1d343cc830b23da17dc31250b5856242d2863c5991c5d42d60fe85f901a21d7c3b287630fa21d0c404845521a603bc311862503921c1c8634e7f8bf2436241cc599107238ba6d2c203042e1d7241cc36d06d646fc1448035107220666d2881890730db41b591bf056e48e485a8e851c2217d414486250d4220e473f8e898a7a152c2e44bf186d60dbc901459986d60db491d80350b3246fc1448bf09cd719bc3114599a4761664677803505b615ec1df83910f6a1cac931858e8b3348ec2cc8e59806a2fc63f487650f722fc22ccd23b006a0b6c2bd922d06d60db41b7828905620aac13f8281019a00742fa854b0c1608a46958dd91cd638542cc81fb045e0d6474486cb091116661bf82db03da1d7c3e8875d08ae16642cd84c51d1233dc72c523b84ca0dac1b6923b051246fc90a82b11a8948ee9168e23070a341c16d857b03da0dac1b6836f247609fc8df8281019a00746a285f50a9600c411487e91b961d7c3e8875d08ae16642cd84c51c6a33dc70e523b9a0e49943f481f90062351491082b72475499668387650ec21d0c3958037245a388c16d857b06d60db4931858f0b1a0edc06383bd1c2e37cc025866f00ca38ec09681430c163514143803101a203ac00e81652399498e2f3926186de031c131525f86d60dbc2d19202a4bb0a243b387e8a4b708ec0fd525986de098a92bcd07045a372a687ccf923aa343a92ac5790b1d494e0c38098a4a330741788c6aa49f03441b5836d245a0a1c3058e6aa49b033c0688d6f245a361a925c06900d6372c8ea8e1ca4930a9c0fe524785e20be45b552458a861722921d2430abe15746bb52439c5e15ac6c852418a86170291fc539247b150c2e2523b9b9608ac702523986d60db491bc0db050d48d608d91e32467430c09a5231819e03ba917c66f1471489e8c1858ca44b00d490ed17d03f948561b5836d1c7648146ef520b85723812901c075045147561b5836f0b5a02041145185a306163a872c74301e136fe3af81fc9b7742e43e04db98abe46143f44db58a2e029c0d749f793ee0bbc4fc4db38ad23a126d8c7d70ec9002600487649a6b47548518c8b0852296a240c6fb037a11c424084dc99ef168487f42db85b634d467b92149b5701946d4c015012533de67b83f31b6936963b381fc99ef36946d582db1a6a0fdc1ef8cf71b62369e01e818922a5369616d84831a6936868be81fe873f15e41cf4d6b899e43fa5dcc4950f27012c1d942db9b662ee43b1880924060a246b580310eca1d0c0778da105b61e4c6df42db85b6480c1448da50c460be46d347938f2648926d0cd6b0f2636d42b585691b5612046df4ce58d9631160c6835c8f2735ac018920305121e4c6df856903fa1e4c6df8da51ad615a46d9803124060a243b287630e8620246724bb99ad600c45dc8d6b0abe36e25dccd6b2406266614481fc8f2735ac0189203051211ec6d5856b0f261d940fe47939ad636cc018920305121d0c078816d07fe36a46dd86c70f250b6e6b59203051236e42af8999177200c46d981ff0eca1d0c6228db51b4236fc07884f705b536866228db51ad636e42af9203051226645dc803103fe1d8c40487650e8636cc6d28ce581e218943508792990b06341b586c906b931166b58db90abe480c1448999177200c40ff87650f7211d46d58bf1877e0e425e1c165244d2ee669a8da7178626641b68143152a0bc45b54aa186da0dbc5dc82f115412f0e5e18d6b24060a244cc8db90abe07e43b0872b242636ac5f883bf170d2f0e5c689999b72480c1b586f50dfe0dbc90e89991b5236846428d35057a369c6df86830cde31141078bc2990b35ac4cc8da1045a33dc1178dbb243a36a46dc855f24060a240188db3006e031c8728db503fa369c3b287630e8620246428dbf0d8e1e4c0784c859ad6157c90182890cde369431149999ad6488490d920a8f2705941b5816d06ba36a216dc74324060a246b580311b6603c407781c903d633941b5836106da0dbc31f8645190a26646238c27178a0b6c0a481190f2606bc05280a30011489623b8db49b4b17ec9128da49b6703440678db31b4a48b61b5836d0c2b038c30a8286a45716842e0522980760e52913c6a106b948961b5836d0bea17e414380e31b6548766b5823904564872911cc8305e2308a910c36b06de482290fcb8d05da2dda90ecdbb1b42486e1b5836f182948660c38356a40b182c14052039ad648146d29203051a369a904c0750441480e90492031b5604b4233847b08fa36cc6df8d3501a215a490bc03101de1d063a081fca4271bd437f921188f61a0a901d209025a15ac01a81fd0eca1d0c9088d35240603ba908c143241147a601a91e8a413369c90892091b721fa43b0872b242611ec6d5521386da2a9c3348bf1077e0db46d6cbd915560bb45f44bf1876e0f145f885791b59482601a8031241148466d38dbf242634d49088035242b))) (q (q (ReplayFast.packedGroup 6 0xdbc06780f102da11dc2348e5d0c0609cc138830106720cb46e9875b17892c3e2b580351a76377415581fd0eca1d0c872816d08ee379a097c36b036e06f41b6812e86f715ac01a836b036e06f41b682c71abe309c1bd8ddd161e37bc0fe87650ec61d0c4048b71025f04bc5ea8bd70326142c1978be096e3377469d8be5176a379486985f916e12ed66ee8d3b176a05b42328de6976b34ec0db81bd01e62ed4589846503252f961b58b5c976b0bb46ed437b8ad600d41bf836b06f6359470a80cf03fa1d7c3b287670e861ee4078839102da39e45da8be3068a2f9c282843717c92ed60b2812f06022ed46ec437b9ada17ec2b5803505b6033c1bd81fd0ebe1e0c13882cd1be10dee06785fb0ad600d41bd81fc984f357c2b5803519fa33bc6818c171a56033c0ff85fb06f71d7c3b287630f061d0c404827306f62dc619c86248d47365403785990d460b146af90c70ec620243b287430ad600d41b5836d1aea0d5c1ac81650d4203c407980cf025a37bc6ed8aa70cd2189a351c56b006a0dac73186a30512309c9038cf88d471a8c6428d551b820f9c6928d4a8d4700d486387650e8648841b58b7121ca05943518356a1cb03c406884691bc9431e2b590b5806a07f25b8c0cf006a0b6c3af87650f061f443a180f11d0a0b345b882709d0b11a423b8df91bf63746276845696e3180c06782db0ed609b437d81bd06da11a423b84dd1cba3744276820f16e1398e16d8cfd19de34040678299059a07f43af878304e2180c2348d149cb30ddc6f5c5f70ced33961b58ce49aeb357c6b6cd751ab5357e6b68d3b056237ba67cccf91abe0a646f54cf99b820a6467c4dc19aaa0ffc6af4d9580de166416d8ddf1a8a36546cdc2cd1be536560188299019e364471d846908ee388c714860304e21e243c387430fae1d8c078845703fa05b426385651c0a38746928e349b2315a42fd81fd04e231163c1875e8ed731143af81fd0a6214b4138876b040931162e587831889361e8b28d818e5e1e926bec1cd232d09ae13582049aeb15ac72c4d6d85360a646b24d258d8e2a8222bc0d508ad343e2b5803503f533e61ff8de6984f0dac0c686c906b5115e30184568ff736d43fd4c1b8602343c67c80cf06fe0db41b7816d06720cb468c83e91a4a1b146138bc504d61d6e16d81ed06d60dbc3ad4bb585b607b41b5836f04d60cb45da875b840608043ad87270b2e019c1144c17845608e467c921b1a490bf616682fc961f08ac9108dc0954315b43d9c5a10b911e2e1978b5e8bef1ebc413406f8b3235dc0378d70890b09cc3c5875a842b074c127420b8e2219dc41387af049d053e388824e825f0dac1b68bd517ae0cb4587406f9ade0b6c1668cf30df606f403785310ac6159c6ca8d9b029e04bc10582151a5e11cc6c3848501aa362c26e827119ee1e246c087d7098e115a10ac0cf006603bc88a82708417497c6b682db059a0dac1b6812d05f22a8460b820f16d5053e147814f1a5d04be92f8d6d06d604bc1808d750d8e0d641ae82bd02ca34bc0678033229504be1b5836d17aa18fc60d406f9ade01bc6798d2f025e053e1b58289051648646ba412f9a5e04bc06a846b1b0d04be6978cf3025e11fc6cd412f85b60b342fd82710f121e0c3eb8813025e0fcc1fa83df08ae362c6ca8d811b0e133c67b412f8c4a13ac23c8d8a80df35bc16d82cd19e6033c019828f0bee361c063806f01de1cfc3c182710bf611a46cd406f851e00cc06782db059a33cc6718131025e00dc0a78bf1078a35f4022806e829f338c020804b1afa01be16d857f06fe07b41b083b907221ecc39485cb0f061c9c1d1820b04da053c204840d042a01bc3aa4c45840a14d413846a38c8a0d722fbc28f019e0b6c166860304e21e243eb8457098a0fd41ef8d9519ee36022ccc36b06da16642fb8d7719e6398c3518d9b0576182c15c8287001e007462280c701213116622856d036e06f40c986c50b92168485a4c4587ea36525f8c12d00c91a8e2cc922d1b0e17e42fb8cf31cc60a246bb8bf1247234bc1b5836d050e003c066801d006642d43518d9519ee131422b87d90e8a3642351c599245a361c2fc85f719e6398c1448d7717e248e4697836b06da0a1c00780cd003a3a1431286a11cfe1a8c62250b587be3602742c033102e1d0c6c8c0f102ca02625f8d22d1b0e17e4144837f0a962fc46b683f51b2a3a1485a862510261f4422b84c521fe36042cd8d909d0b0fd46ca922d249a34bc2a58d870bf20a241bf8e850c4a42d63508e889d0b204c01e8bf11ada1bec0de8d910b36360403b8cf709ba062404c4d9185b607b43ae857b1b2131166ba8c451b15398e916836b06da09fc8df8281001e033400e860b1cc60dac1ab818d0911398e6cd8d871aee34bc01985f51aea0abc7428e631d123652742c6a10c4a205c04c874302ca434a731c03306d60abc3528e7f17ce2fcc40b832d21c920e62e582068bef16646bb855d1b21166613285990ad615a42b28d07242a38ec71a828905720aec92f8e051a8a372c0189203045647e43b2874301e205b423b8e288b3348b41b5836d0b3220e486380352476398c68a8cef01a217dc9278d2a8bef431c41c85992476398c677922d1a2a034401a836b06da0ac42fc81fd216a1d943b18743101203bc07886230c4a07242fb4e63a45a356c7318e850562) (ReplayFast.packedGroup 6 0x4a9607092a4a57b0d14415419d861e0b1209dc03103f504de09d819d026d05ce0d18172a57728ec1758a2ca573056c56852b78e2245ea641cacf05ee320a95ac34f013145ee0e9917aa53f01cc94f52b380760192958c04909454a269448fc507ee3aca957cc7d084a31c2956c16306492e3e5c78fcf1f8a0f9c7e94a7b94ce109453d52ab86ee4aa62fb867aa51b1be4379928ca54f013c24d83b2a54b0c4414252a38e921e4440f82d9026a0a7433b52a18e0e187c33b4da9801636a294fc17b01214a2e01e928a8e771a1c3fb42078e76081a94ec07302f60262942c00d25094a6e5cd82f9170d4a661778a908c7b1bcc37e863d0d054a5e18a8226a52b1ebc1bb529381b60a0a948c18d012d4a3e06c8112a1fb142c04b47b1a27a43f43d8528d8a0a1b32945c187022600740484fc18ca619ea5c7cb8f1f820fb47df4b8f87d20ffc7e64b8582ae0c82199c333067e0ca45c2433396f60ccc5c7528987ea0ff4753528780ea0252942c01500c94a0e06f8282a5030c8c8e8815f013149fe01b8094831f077c0c7527d80960ec28c2c07d044920f61bf883c8c071c2c8c243ef870a0fba1bdc60306f549ee2d283da9cd7156c7354e7f855e39fa6c8c29b1b2149e60e89190914b073c452417589d205d293bc0c72399496e016925a9baf00c46eb4e8d8aba3a32681c36b1a0536d61b48db4a4eb049417251e78cce479a8f6c33923d9476e0f091daa2cb07348b2480f83d6203a3d8c7170f6149ce05790ce984b146c6124fbd877a0efc7de527183ea07cc1ac835f24df055c192526d899e0f6a85ac55d21690bf614682fc85b3194c16c525f89fa46a28fed25f23f949ae0ac84dca4d3013c1d75267837206cc0c8525fa4be499c21784471971499e92f8a65085a29ea92fc445088610ac533524f809a0712926c437087610e453d524598de10bc63340ab83be02ac0e2523b8a3e02bc0e2520783a604d28f3c46923cd229627485229147228c4528554a407176c2aa51f98a5606c40da84df0df21dba8d1c1cf0e2e468a8ccc07f09a60f6a8cbc075044d461e37986f90d9946162758687238e477c419819b233105d60a581cf02e945fe0e6917ea3070bbc1768af4a2f31c3c8f14d2380620ac469150cb8bf609c2746c3bb229139a66af83fd1ced37b606892169bcf00c486581fc9baf0a940fe4dcf881220026dec01d001e02423e1c7c30ec935b68c281fc990b061c8b84273806235b20f8c78303e21d741398597190903be01880ee9b5f37042bd85791b5d358e03a82249a7315bc8644cdf8a36147c8864cdb85e62d4e09a912106ed121666d8b528807044404b43ef81aa180c242421b87de357c10d8cdf1a7211d42018d489a73337c10d84051ab1337e10d847908fa100c2028e2c8437086c6cc4c278bf2188a10dc3ef082245e469c83fd1ac6309c10d8de71cd1309e2bd8dbc8437146c28f81eb0abe123c8c18c270436165c1ea4c27891e460c016855f184d086e1c287710eba086c30185f905fe37b47298e8c99b7336c2748cde9a730fbc24791791a72123c6eb8405080637542418dcea30708ec1168dd6a2f3357c1f74e73846e0ab4739514b81b6044a6a7c4091ba50fbe1f784791a9d447e2d182269d0b076c38b824f21fa44f26a7cd4f07de11d41f58d4887df3a1423e911f08020fba6e0c51d0a3e37021f7c3ef1c41450606d8284a23f393c23e911587d638b2887ce331c8943ae3638e0ea1cb168c2e14e859ab20fbc6a74e738abe00b40ff4e63805a1fa2729c60b01b60aec1424e098d8e15b45f2446f8ad611ba6e9c0450afe0e8a691c5f91ba6434a208c4111ca638246914e538a36147c8868e5307c211d47394e338a3a147c731472d8e5a1eda208ce3308220f7c7294e838a724912731c04b07860eba705c0d1055203ba704c41107ca394a6f3c51d0a36147c1eb83d5003a152c23144118a36147c208910d1a45123e28d851f010216b41ee448d8c160a12208c4111abe3a0a208c4031c6611d42028e72881f123c2468411081e43426f2c43d15cd1d063a080ea9aeb147428d8d749bbb0c3c1ab4dd98c8a1b426e9d1410c49374605391869b830f146a54c5b814e174c62d4d9582021ab26bac38d221d35b615881fc9abf146c28f8d558b420f526a5c04b075d34ee08d871105f245e269bc69f02c60c8a608c70b0d0e3042300c6010d1209ca692c3512255340e38d90ea99f3033c2fd829d01de44541394c8585fe089a622c25d0449309e3af81fa8f13152c113473f8fa21cfa22bc4570fae1e2260dc6fd0be5305e34984d897cb168c2e44be18b4617125ebc55f03f52f162d083d8976b16b41ed4b71a30607ea587c71f0e051d6e33391e68d4700541ec446f806a07fa1bdc0d5052609cc62281fe825f31140fe40f180de16646ca80350ad61a8c1bd812f19fa33bc6818c170532033c0ff875f0eca1d9c3c1874301e205b460d8d1904e611bc3018d14825f2c3c09782930532350a097cb0f0ad600d40978d4303fa033c3af87650fa21d0c078846908ee38246e88e0a825f2c3c2b5803505b607f43af87650fa21d0c3ad812f059a2dc40678e8501e12dc601a856b03fa1d7c3b88b708eb700d42b581fd0eca1d0c3af87710ece2c3c3ad8b71a44234dc1158301223e352c37d81bd08d211dc26e8cf71b811d6e322878306fe)) (q (ReplayFast.packedGroup 6 0x2dfc346917f07e220825e8ccd518b22eac8eb8bd09f6f4cf499c4f019dfe08ec7db4b279e0240341168fb8958b2b14583832b164d2a0e17c8a82a617004400f8098a5c3319c21e8c68a307083c6e84c198886306258dd35516361c441bc5079a30641e417c8ab8a51b04dc946529ba5362a5a4cac1d3039a2a1a4a9c9531329453638a824e92a74d2c17c8952a2570d5437c86f32625437e37986fd165133761aa8111059104de130813700c2453463ecc19087210f46334c1998d210dc63e4b5185f20bbc449413784c204dc1aa859d0b8a190c37c86f325c12d3638a85ec965318e43414b258e2a17b44089158958b0d041968b80954b2a9454c8af123ae2b12586cb25168e2c148eb8b0c963f44dc987912a826f01742ce82610b8a18f48a686fd026e2c6c0308b1d963a437c21e84f316a12c6e9aa8b1b163e4c9c5948a2922b2337258fca8d20f228a41a08fc115392c763d687f1227a437a58dc373049e1c549ab413780c204da545cb1f01162e8a09bd14d04c216742e2856f0c7a1bf458e86cb026e0be41778a8b169904de31e86fd026e2a2e96484c29513412422ec3f71de104de12d82610c864d5458e835115121c4419383790f4a1e643d4881f0e9218f42a0853d261619f422e80ff08d604dc568913f09e64d6c5628aa523ae2bc222ec48908ba0a1c1624a898e220c9c1bc87a90f221d2458d8a8904ca0b1409bc0e7026d2a265438a8b15112c7637c86f30c861b4423c82c88cfb1eb43a887f10f52207c388867d0a464d6c0458b1c979f022c1214a8b88862a2a5a6cab51572110c55d4b1f97462f3c62a820f048519f63888523163a45fc60c8c4b0cfa316258ec711163a2cec33e8b4c96372c7c58d844326b14d6e3888b73172e19f45d5535995124b6458e514d8de645329abcb5106822ec2837c58b0bd92c6e54392d916352c7e54592d9163d419e83383f307c24192833d06f07be419a9aad33d03a607345444b2196420cbc1a28b24964331741968b4e88bb11742614a8d96420bb45465079a30630e24cac995115d2ac619c8a54906313fc3664405956241e44188405080241f29a9c43318c1282e02282089413021c2768efc86732824505833914854d263889348a5eb141497a916d22692826197834514114d3e2148cb8a57717dc8f14c3f8d0e30fa8e7cf4920460a647d24a53a69e2b22502d1cf140a294c17b89f8940b0bcc17a8a04a39f28e451682f913e9290652092bb14a5290652082f505de28aa520d1cf147128ee01b806493ef29044fb82f905e228ea520ca53140a0bb45205351836214aa922d245149d4d3e17b8be8a2db1be4379916ca6674ccc212843713394d361dd925495072a141778a82a697254c1778894a6931c1c6404995932a0bb44af52b982be4ae29a3c71106ed4c2e1c4930aa68b2cbc620833919014d0e3058282a6170e2c9859341815e106a955c7112555488e55d82ef159d30ee61d9222a67f31a465582f915b94cf60ed81cf03aa2a12641cc8317dd4cee2c083aca1430a54813493995b60be4653489b9136428451c82f91121226e49c899505ee226a4c0c9810846261299ccacd03922cba5a9c11b16a52aae17c82f515554cde0898488a66b0bd461652afa55e10f42138c6ea66726ec21189a6a30f19048c3530b8a8e4c2a998c5a507b14cbe039807103894cb601f8090a657169c112532980fa071294ad2950fc543c622690f0a64f09dc96d8d24a64b002c00a8098a64726342128984a6431c1c2788522a63f141c8fa517b85f245ea41dc4e9029620ea98ec38d23de277298dc5a7044548ce919867aa6330124095445f8a02117a951c1190ca64a8a4a9c89b05e2254a0b9c4e3091103a6074833d02e545ee08d8711068a45ea0b9c1c906ee1ea43d687490ea205ca98bc1190ca64bca98ac2f314714c4e32292e092070e341c4875b12052bf657e8af9065a2d7257ec33d06522bf2988c649214d461618f918506414c3e0af8224a61b0be453e861f1bd54c2e2a685e4a61316742e1530782ae0d3c13b8320a51b1914946417382e604d2982c59d0b89480e2ef9202a6072c1c1a28bb2a603004c010809888bf117c935521f82c60d725a9c1d316a519f62c5867c91e70e341c489030eb623ca5a9c0e9067a2d4a316c6f30dfa18b43414fc1a48e487a489c88911161552485c9111226155236dc9091216155233ec2ef1f8119e633e86db0cf144160459104a5ff01e411252fd823645ea184c68906114bee1a182f910554bae40f88150c3e4baa97bd2f709852a3e97d82f905ea2a3a97dca9505ee2d7a6f3c0d11bcd4be623384a2a5ef116c3ad51c7902a471a97ac6412519289e2819160944b28942128a26a5e748cc33b52f1861e088a5e6c43f08522f32977c08716014bb613b90d6a5d71aac3708676a5d3012c20d52e787723f0a61dc2f905da30ea972c1df2475439e8738138a5c713d41a287b0a5c3142c36852df8236124a96ec2771a494b6e0dc82e2a5b3046416c44938732194424952d7902a207296ac4fb09bd4b4e162827d06b94b4606c812a87270e4c967c6470ae54b363298119218942ae8558ef51dd20fa477652cb88b6130a861c139218619da964c12905c94b1e2218a1c907320e43af52c5802e0192961c42f18094b061a986d2a57f111c2168a1a87d7424479283eb2101) (ReplayFast.packedGroup 6 0x6246a680350a2e06840d581ad0a220e443dd87b50e8a1d9c3e68e0b1bae112c39c80be9b43155c01a8db108ca345a6a9c5e70aae00d428b8511017a112c3e687b5072111be1ef86cb1aa6155c01a8db11b42031c68b8d05099e0ab45da8cfb045611ba6d0c0c71a21354e6a990fd1a21354e2ab80351b6214ec6a98d171a0a133c1568bb519f608ac6d04d539ad643fc61280969a9b35346b58d529c170ac4076426f8bf60a6c137473f88a603142ab8d93006a36c41f983f707be1cfa6d8c39121e6367239fc53b1a4239c47288d6b1cc9031629d8539076e1cfc1df83b91c8e49f4953804b0f2612547328dff1b6233ac1fb83f307be34847388e51018a134c87f4dff8a2a17e428984510fb21d1409681431aba37fc0198e0a9b6328ec4ccc3f71a411cfe1db85390a26145471883bd1c32012c3c984951c4a17e4255873f00ca00a401c8d471af20ac42288db10fd11cfe1db8e31077a386472d85390f26125471284ab24fa012c9538557015e1cfc0658d091af200b42fc8ce90a26143c28a84510fb21d9c7368d47007203644cc81129cdb0ac43f4473f8bf233a42a0853f0a26143c28a816503be07148c980290072351c6bc82b108a21cfc8694e5b8a721e4c255927d009633a42a0853f1cb628ec057808d03be442272dc539254e33a428780c7006e024c6d58145265d0316062923a9c7b00dc87f841500ee134c86e81c48ac306240c68d470ac2381a6cec5f91acf144c28a84508fab0ac49be80310fa91ede2fc85130a2a1eda696c077004d1ede3e8845088a7114c1db87b7270238f23dbc453077e3a1a229d3771ace144c28a93831c7a00cc1fb83f307ea0f7c6968e7b1d16396c2d08d6b1cda034422990b90f6e0e442b58d9ca70b098404a5383878e4e069c0856f1d160fe423a8e7aa703432423a8d2d07f639ea9bfc07100ee1dba1cfc5170a2a0e7a9bec5130a2a034422940dd81ba009a9bcc72315794dde9bc9376a6f7061c8a9537987be396c1fb83f31a5a369c73d537788fa38f2870c5d921c2441a9bac6290c6a480a9b9c36d0cba1c0a5dac08117694dc61aa86d4a6df196c341536d8e46176429581b5083d4bbe008801f0129472604492ee862f0c5c8e44f6b9ef63dac1f38f748c2318443068702a6d7181c3028702a577075c38892bb049d4da634a8324a6cf0d0c1bc465983ae0cac1bc46578cb2195c2aa51978b46465a9b2c2630172178c9a590bea1f71c643664db585f243ea264c5d306d2144c3d487ad0f4a1f7c6da87f7099212429b1c1df031e1b2c0c85361803e0f6a9afc71b0d221c0c34990fea6bb34041fb8df2a6b7064404180f0893f127c02783b2a6b30d3c8e853578b061c0a9aac447086a2fd29a5d12304b10ebe02683aea68b075c1bc474180621d025fec58b0cf50dd62fb837491f723ec5f4834317f923ee19d834918d923e647c88fb004d4aa6344819aa48314e4920478b96ba1e2c5b351afa552093a6cac33f0e16365453e50538b520f5273fc50b0da9069637c86ef0be5067e32286d483370cac10787150ba2066c10c819f034a46ba0cdc77d0ef61e6c3d2830d033645626f6c6f90dde17cc13140f38ad637b2076c0f3000603b2004c00903ed2c865909344951b2a3482583b920a5348e2b48d228ac3158473f45638ad6158a5d4c5b117514d263879348a5ab1a4c96a52d985e24b6292dc56524b5117e34b845e944f1a4c51353398cce4b228e9c35323a5103e28b840ea563012c9585313857e1b1c162530f8d961b14164517f87fa0f8c776507da0fa0fd48bf52f9a5f20fd41fe8ee8a5f341341fb8ef4a5c308ec7c452998e1e148a946c3e3208d2c9e5a68b26a2ff0f8c1fe8f069d9b3b3411d82351f193b36766822f1d4d2d368bf8b4c98833f546208f24a0fb4a341f283f720f94a3678683df1e3145fe11e823304723a825a6cb4d1d4a08bc7654b4d84762d32836c3b9077e41b258ec439086e2c72890c13922420dca8bec581082649f289fc6f90dfa128c0dc84dc961b2c3489f4eab87be3aaa6d0c0351b4145162b38033228a189a86fd0df213d44fe59a842716792046408914ca25709dc89b461788ce185a86fcf89046a3a8a84fcfaf1dea08b48024b4d846a08f47c5481190222d3269dc1d31a7541de5628b8a86f70c041bd506ba27e2f12237c46f0ad600d48be505d8ace3f5a810c55f2135158e2b1855d1fa93ee62af85650ad64202321c5f90c4918c6321863122693ede65c89a5087a26a265cc4370872277a62cc42519192ade1778ab6988308b48104c1f9f8a404c115906a983315940fe4bd1a0ee374c7f64bc1857e1b241624ba98ac644425becfff045e3e9a552caa5165a2e1c19a8c3c96833f0454a4109a1be0422591d09f194a2c762118cb89637109c5c84b0d8872108c5a04aa5954a0d041968b7c954b2c041958b22821301740844a8b85e2307a410cfc125322a7233ecef507ca415a09bd2f909850426130825b026e0184946912b0df21bcc33e8fb725c2191436786cd064e0d4427184ff1832042233ec6f90de61bf49aa86450d9e1b34193835109c613fc58d87ad0f4a1e9c3a887a30f321ddc8988b1d0cfa2a945e88b0d259234ec4108a8a96ff417411d8fac951b0efc1de904495072a0c546410998f631045978bc11712052c346808b041e0422410c5b91752)))) (q (q (ReplayFast.packedGroup 6 0x1ec1da83f71a2d0ed61fb85670a1e33c46708033038a36c424d83b91a190dee22983cf0a0211e41da806d01ae0dec2b3850f19d635740198db107ee0ee46908e47093638f21e7c4cf00da39921dac06d01ae0dec881899886f701b423a8e3081af168406b83d106f6129428b851109fe32f42dd8b9e86f701b474040d78b4201b4740837b01ad0e7e2528cb686f7144c28884a5094e10e464e40d788a6145c289850f0a22129466a8cb707ea0ff423a8ce91a1211942538e25193a367421d87d114ee204c939856109321a44286406d88a6144c287851100da17ac1fa80d706f60e7c67483e307fa387c68480c7076a12641e785a90b4a1c0c2928459074a0f4464e8483887629da22cc4a71a690f3e24d8ce90a1e440c87f841509a607140c18096876b387c2d885150a220ed487f84ff09f2333c35292911c0d0ed628b85150a22150c2d283cf07a20ed465984fd1b510f3e28985150a22330c6718cc4873f11d41bdc0d700da02641bd83c107f20ff48648d1a86f701b41fa839e81af01b41fa837b01ae0e7e1fc8e2a81af0e7c1bd806d0132114c1fc83fd01ae00fc68d439f86f601b41de83f91c850dee03683f506f60ef41cf437b80da0fd41bd839f88ea38621bdc06d08a60fd41cf87c12172119423a8d30831316842aa40d7872a0f0423a84671c86189c72f406d80da0264062c3c7245101b606b806d018a114c2ad81891b6200d46cb418987e6399c2328e74818b114c2ad809907ee0fcc1ef8189018a39342ad837b08ca392a1bdcdb1006a360a062c55b0a1e0e2c2d08cf7220617142e485d90e3603140088029007a36c4078935f06f635ac3088d8d0aaa160c2b9437b89fe397a0c4c50f1a22338468d85a10b8a172438d86a10d961ae4682837b03120f3c225c5ef0e050f3e2fa860d0c1e345c67f82971b3a18943eb881686f71c6c670850f0bae1c0c2c1866306f6107c03d84ff07b50dee28b85150a220f5427d8cb283130e2c897855519f6007c0fa926d19ea33fc68b803504560dea062c077270901b606b8e37018a01b46848d79013206241f28e1f0b421f3c2e241898312114a036c099096211642e285c900da0f3c2ec87b5144e120c20c43cf8a2e144c2889103144e32da036c5e70a2e144404b80bd08961f2c3de825f22d637340368e1f006e454a036c5170a2601b42cd83ce88b333a428b85130a1e14442cb85430b3e16742d085a31c3e373403683cf0f921efc3e6839f1c32116404b9325017a112c2f383e10b8e38ac06086c10ede1c0c24c83b488b3120c70f8a2708b1120e28b85130a2a144466183a5196d116628b85110b8e179c22583e1017a38ac9488e0723a211641d28b9f197a0cdc62844598a2a144462a8ba3066e333a0c6c5d9083903166bc8e3701ae0264229818d1c4a11ac6a380c50ebe1ca41cf8e191772120c6fa418d88a611646a3818d1c32189e1cf87c12172367222cc55b0fa9063602584530bf202642898515028600e4032818d08b20334313418d8fb21d9c0c646278072012c0a18065071233a4287800301aa37840fa80a90c4e359c089925d0fb1189e1c481df2326071495382612479035e04c83b7077e48a471b83bf077a02641db92291c32114c2ad80d71c4a11ac5dc8d471bea120c6eb8d7889070aa4337855b0ec61d84404872b08da189c2ba85430ab61a8430d85c10bce163206bc0d71af111b61548e6a81af035c6ce87d90ece012c1db80c51a8e050c032818d8312031c68441898ab6354a06bcd9d0fb21d9c01c8d471af203160188e6c8133026422980c50312035c23a83f907c61ed472641898ade365c2ab847d1ac209cc3af87d11b3a119c73340d78ade035c6cb83fd19e9035e06b856f1a4e0fe423a8d1a81af15bc1fe83fb1cea035c73182b10906358206bc3fd0ade0fec73a875f0fa211b46ce8e66813303142b78e8101320ff46904099818a364c2b78e810a76114c04c816507f20f8c7388e511ad606240c68e651aba384c3528d228133031401f856f1d02026403b83e31ca1031629d84530a2e144406280d70f761edc71b83fd07c6342470f8d6b1c4a36743ec87d30fa21d9c3e688130ac235e46a6844b0b72203c6a3803d22a51ede0628e311af21f1c68483e51c3e2e547038e730ebe1ca41cf8e191aae1edc7124d89878a35fe01c814300c91ede6bc8e311c0e39cc3db875e9aaf133c24a846e972b03147188d790f8e34242ab86cb0b8e354c3e7c5e70a2e144c288875f0eca1ca43e7839f0896386404483c523922e5c92f8b948f8f1f1c70387f3818e4a423e3cd79018e145c289809721c60624033807700ea351c70f8dcd0062166c3f987c7079d354e01692491be9353605e853b1ad638942b080969a6336747124ce38a4a17ca41ec3f91c6d1eee06b8e2b07f60f846848e1f0f6b01dc8714745807a4dea39cc0770129035e22980d70e711cfe1fa8e748e7303141f98d8d0aae00d46d88e5f08d6355c158921c8ae700d4721839f0e5220f2237c5130a2a144464984b1198506b628b85150a22321c2588cb281af0fdc0d6873f08a603142ab8cf508de36c46ce802900661f4c3df839f07be150429f853b0a1e338c6988d7f1b06012c0c480772206009c06b8e3c88df06b42328d88835b114c062857307ee0f7c2ab80351b6214ec23785c70bce354c6d0809702ca) (q (ReplayFast.packedGroup 6 0x69c37b86f90c0e1a4c20f83a5069600442a083950b9216921a5c38b00da15540c485710b49069e0cc850f08b613740dc81bd079e1c0c24c841e83331a6c03685130a1e14542888cc3139627240d38199199e18bc3498641240646cc1e885550696107c1d3858309a6325438183bf090233a21a5c5110a2a1a6c0368199199e144c66181a70d2606ec23484dc83331a6c28a85110332332c35081a70a26330c036844114de02bc1a580d708e2166a1a5c69b0a2214540d381990c4e332c2da834b0d4227244e58513198601b428783d10826117c3488ced0ae24dac2aa46278a221454665844114de02bc2da86a10a26330c0369341083e0f4437c845f0d2239d423884f724d62d1222fc56d0b810d2e28885150bbe10e42208c9514de0e9c1bd4199834e1a6c28885150a26330c0368199168a272c4e485d90c4e117c0ac873f0d420d2a39fc4cf0aaa0f4426f434b8a86172455e4199834e1a6c28885150696066433acbc309ee38320ccc5110a2a01b434d851319861a842ec81650332189c0d389c9139647bc8ad847107a215547418690834f1a6c28885150a26330c27f8501199e2d140d3834b869a2e8a0d3c06d0d36144428a8513198613fc280873f168a333c27186190dca069c36f86ad10661d448fb8a6f015e19d20ccc5150a222d1466785131986143c319860526d6301c0cc834b06b6339a39fc69b0a2a14442898cc30a022d1427f8ccf00da138c30c86e50dbe332c2da86a9106a1ebc28a851122ca31da34dc69b0d4b11dc036469b894a14ac0f1806d0c321b9c28981a103561b7c28a869b18ea2bac25986a5198d1a6e29581e3229e1a6c03686190dce06840d586df0a2a29344ff84b314e61a9617c90c28d3714ac0d8914f03c21a6c043843b00da068436f851508f612c42348691218247bc2d88c9b0ea6312234dc515142212c421d8b368d2f144c28a8c7505f22baa33ac5d90be61dbc2b686c50f65189e2b685f28bef093c2fb8674838702bc0e181c10a1e1c0c34b8389075610541d285110c4e183c26746978946135420c46918d221a5a2d2c50f0d22169438184d10d2f1cfc71545a599d20fd4676459b8ede166c30785d926121692348c3f3107918962ef83ab083d0e861d083bf077a38620c4c38b0ada0622307c06d0ada15c42cd85a59caa0f7c71b459b87c60fd470f415d82ba009a270c1bb082a1382237d3610aa9116620c841b0dfa0704251445393be110443b418d8832106c37c91ac81af136426d86f9236102660b1917680db063406b85170a2a1444237845900da32cc65e845b09fe305a036c18d00da1454288809908a6169204cc4ab0952026406b818d094e116423785112596183c3b7841903760e2426d859b09fe279a307c459031a4b2c06b806d0df2136423a860e88b3063403685130a2a144422c8cc288df063403685130a2211bc3128459895612a45788cd70a22144c22c4625831a11bc25385170a221894645818d163a098485146258132035c0c6846f094e1444312876f083202bc1c4859b0c4f269421d88768c4b026406b846f0d4201b437c85d908b6136472884751c624c241f48e8088df1454288818d08de169628a8511031a035c28b8cb3192a16943b780af087629ba2d2c5150a22145c65985d90b490636258818c8c1b1c74306460f9ca20f7c718418d894a035c30784f90a26145464985150a26145c6588439087633140c68a6c8c1f129428985150c1e324c21c843b198a47d4536460f81ae183c8da91f88c1f12942b9c5170a2a15cc643460d89f64d4496a459b88321dbc24a83ab03761384267c6970d3615520d6c5d90edd035e06b806d1ce206b41f98e30835b06b40368099099e348425390c8899f035c03683fb1ce106b606b806d013206b473883f307f638c48648d20835b144428a81ad08df01b4229c4b9096e2bb466685150a2231dc37381a10dbe11ba0d6c06d0dce068436f8515096206b463184b3096a32642378ad6835b01b40d680d70132114c37381a10a2a10e421d859b0a56453c0f181e1149a27fc50884b314e60be473884cf02da4aaa2cdc6e70a26068428a87210e461c746688cc518f2334c1e884b50b822bbc17c92ab0d4a1a9c73a41ad81ae06b42b9c5150a22145c6598439087632d48fa8a62899f1b9c0d081ab0dbe48ca237c2f9235d0ed62538c9c8743391c1dc8e3086f702bc20f40d780da114c1bd80d7099e0f141db85170a2a391c73283c71c62159c6d88d9d000236ec1d040d786f60edc06b846e86f7035c28b85130a2a0dec1da84f91962324c21c843b198a49cc53643b58a2e14542888cb3192a10e421d8ccb24e629ba1bdc0d7071601b428b85150a220dec26784d1076a13e46598c95082615cc732859b0b4b10e4665459b8a2a14444e480990a1e166c32b8b0e8b3701b422984c308ea37fc718457380da1bd43c984d38a1e160c6758702876b150c1e883ac86f7035c2898515192610e421d8cc504c229b206bc06d0132035c1bd83b507b6003425383951c610ed61bd80d709a60ed42b0c07f07b5116622c850d85f231ea269c51106f6149c28981b50a2e32dc0d98465079e107c24c806d095612a45788cd708b20bc49648c3688b31b9c0d081ab0dbe43121e7c6fd0826128a1dac46508f2114c1bd80d707690e7e28b85130a220e7a1dad0ff07b6) (ReplayFast.packedGroup 6 0x37cc71781671b960c040988e05057a35120b3c36b2246486c70e83f11c6904c63b0872b0ec61e5c181824b02ce0bf42c681310e2a43420b3c711248e1bb43a081670e65105e1c28ddf1b360b6a1dacdcb24360ed471a43858512000c6bb82db03da0dac1b6836f0c2a1664711802d070a105c6a282b724720aec6f98e050bea152c71d82230ad207dc6e5875f0ec6202422d84711b4a2d62238c32f05de188222dc28906da2dac196832f15f6188408192471521105e1b6836b0c2a388c6bb8599051203449218df3082e3f043a0882902d2482c71d441786da0a240778b6b00061bd437f8683057218e4702832f16f103be1b6836b0c2a388c1c28d7705b61664016924b01a207b41b781f70ebe1d94393874304022d646f982ed01dd000e001836b07a22dec6f982ed05de2a4c25d8b8287a30b6c13785991b36377a001c36b06da2da4137859901e2000c6ef426f9aee020c11d9257243638d2001c00306da0dac5b483cf1c0a35dc16d826f05120af41368e3b0f0a36443b98001041215ec717426f86da0dac6bb8bd5025f0a346f9400386da0dac5b483cf1c0a04bc6ef80031be504be066836b06da185413f82b71c4603446a240039aee000c1b5836d019e0a346a28bd5057a38ec2b4812f04dd0f3e6bb8239045638d490d8dca876b0dac89192211c3a0fc4683439f8af6163a1a5cd070e8a03c210dc3f707e63c82103c0c7147507c60e981d7140101ae6c782071c5a443c208855f03e2337c727806b0a32147c1a583b7043610241c1c43d173d0d2e0f882071c5a337c7278d3907c639da10dc1f1040e38b466f8e4f00d636bc2c787ff100e1ca43b381fb000238cc6e78e44840f07c428d851f221a081a0f8cd1d1cd20f94727406b83e238b4035821b1baa08bc1a58e771542081a10dc1f11c5a123c103c3df1c9d07c623d806b80d63754117822d1cee347428d8cf71c9e0f7c71681ef878e34e2035ce7d091e393c10d81f11a3a01ac88a82b1006207bc2b481eb1b7e123c72783830e4e36dc022910e83e339f410d82b103de0e7c2478e4f0706081c2b48075079e37a41e883b503e10f4615880310ad236fa1e7c075056200c42478e4f0706081c2b481eb061e089c2cb83b50eba36fa1dacdaf0821086e10d839e874315a440c86428437356410d8d1d00ea00f4929439f9cfa15a47078237055a08e468e8e7722d6091c6db84111b5e0e7c6fe866f0ed236e21cfc3b7077e34e4716434b845e08ac8758e7683df034406781ee840f17ec2fc81ef9bd235d473041c38d8a1b1c77e41ab8e160bd441587a925d61e9a034c069035614bc296820703dd06ae0fd81ab0ebe14cc3b881ee835720e40fd41a789ea073c87741a18c7618ac2aa40d786de1784381406d8a2a144c28b80d700da0e7c658406d80da068425284b101ae15ca0d0c4f900d9058627d90c082bb05840ae4199806e34b2036c5150a22145c06b8cb300da186437381a103561b7c25584a915ca32ec86182f1267230c2080c6c70b91035e03680d70d020d2c0e181a70de61bbc37886190dca068436f851108f611a423b819923de1374935869107160f440dc81bb0ada1af459083a1095618942aa81f513c6262c4f388d705c62d4427b8100874314441a58b210a2a2d1433a8cce8697070c06b806d0e461c7429291b507a2117c1d041c383860d2c1da84a5096a1a5a1dac5110a26070c1a58515198612ac2868af08697144c28a8511079e330c1da83cf0386035c289851108b6105c66c871b18f60d2c66a4417838611c441387af10361e3c1e780d70dde144c0d081ab0a2231ec20b934688b7070c2388823101a0f3c06b806d0c321bac3728513034206ac36f851108b641bc66a445b8e36336422d8c7a88e301b430c86e70dbe19da22dc6ef10362074413878f102a1ebc3558417a4020c9c1a2832f18162d1c62b90ad260e099416c8c36879f070c06b86eb0a26068428a8723094a31d4662834b0962324c2c58810869701b430c86e703421b7c2f585f68387035c0e185130a2a14446618721198d070e25280d700da144c288868119ad069e06b806d0c32182c0d381c30e421c7425286f10dce144c0d086df0a2a332463a8cc70696396428a851318ea1a5c177917318690d2e2898515064e0d141978b43215a314a080c6ad02024d1a0e1c1a701ae01b434085130a221454661806d0dce06840d586df0956335c30c8af1218618cc17b8c0a834f01b430480d70de61bbc0cc86a523de49ac29e806d0c5e069c391922b0741069e036862f0c66144423d835b1642381c1f98e0c83331064270876e81af1a94036819906960eac0d3869b0a22144c06b89d30dbe1b9c0e18189074311ec348434b8a26144434d80d7033201b430c86e7034206ac36f91e7186e0d2c319862b0956302c66b8af105d6430a1a5c69b0332035c28985110696274c4ea9203083e02bc53b83a1087632721d0c4a703310d2e03685130a2215c41d083b4834f1a6c288851301ae274c4ea819900da183c0d384590832182490141a78d36035c2898511033201b437386df034e070e319862f0c5612ac6058cd919ae2bc49868c7a834f1a6c06b860f0a22144c4e989d52406144406b869b0a2606641d2876f193a02bc24140d78332069c22d80d6834f066434d81a70376105c8dd81c2834f0f440cc806d0c4a))) (q (q (ReplayFast.packedGroup 6 0x1aa42da8095121e49cc21288fe81ab11dc06a8111081e1a2c38486190c02139c4ec88a703aa20a4415c2f9026120a61c4838d246a4c5c4e3875b12b118068988130881f103c22bc3430261103e34586190e12154429f854d070e151c1c58913120e075434384e70a463d9c4198f7281ab18642908289071a11fc2078327057220a43758f791e8603540d3868708ae18020d3c1a721de075444348298e120e241c5838d237213640dc86f70d0a128c17181a711a6230444388e10236194417881d525e5103e384852107120e2c1c688291eb23d5c6a08f5b1eba13d436f8887237213640ea8147037206ec37b86850df2128c21088d3081e2342414c7090c3214841c3838b10521bac7b38f731056221c46a81d50d0e148c419c7ed102a0fa4354482b87163dcc1c38f670e1218640e7834d0a461fb440a83e90d521a1c483482987160e3404c8829065e04c2414c8c510470d140984821868a116a40ec4311365206e22488709033173420c481786c60da435789288b9f173c2e8881193761a94494480f884a2702406c42511411fe628388e08fc710944d947d7a68e1f561a086da8fa71a1c38586ac8f9f463c8f647cd810a35f20dfc1bf0e051f2e32e82e08f93055c18e47c781a21d023e1c9e909d627523e0c6c50b9101a6016806888e309dc17082df0dee11c23dfc18701211ef63b4899c8aff15fc50547bb92c61d6c4e8473f89c613d4273873e8ea700842a6822514f104c63a981310f0b0e241c593408ee713fc3734131a64604c44cd919f0ea71abc13188650ed210a44c241318ea6264409887ba8ea704c44c6877307120e2c21887528ee7112443241318ee623242838773119213f44c484eb03c21a841c4838b0a5646a43798991026210642da9089130a102484747738f7a1a843b981310ed21e123dec6a10ee604c43ddc38907161a4499147b7a1120eec83f4785896226023b9c165070e0e2c3b8d30120f91da61c4838b0d211d4e9a089848dd71b7c37588e48d5f1abc352898504be109c4c8452f8a021a2a292c52f0a491d362e2907c8e8b256c3ad89ca8e7f214c34588748e271cfc4f2871313d51cfe386870f13c11bae37589e88e6723043ad88d28dd713a44ee46e787160e3460b46e5887e10a44dd46df8dbe13bc27a89d48dbf236427388d48d5f097435746d782221222357c8650d4a261421a899089fb13f434546a58bc60e241c580b908411a6e0dc81b303251a5e34b86d71fa51a5e115823920391a462ec84188d1705648dc4681817242f2069c27701a51236246883f01c243020cec19d059119d62b685c48cbf197c15685248cbf197c79b82971e55197e14a82af1f45196e31a82e48c77125424446358b06199c3c94633a1aa0642315c32f0d5d18a62c1865b0f25135626a84888c4f16742cf87028c4b046417891e48c1313a43d846078c0e182417682e917dd158e7dc85631f8a15647e146218c5218d42aa460f981e10fc51b4609955e0b9c567460797ba2aec1798c228bff0ff475e437186e217fc79245f787ea17da2ffc37107ea3c2a2fbc3e320f517d62148c6e8bc3168413c45c1979a28922d2c3f71de5166e1fb8ea28afb15ac91245738236439c8f84571815e06b22aed1c9143114d626883da8a6702042d682248a631344829452f85360ab41588f408a4b149414c82ab205114967b182931e8d145e3288bfc8a1f0bb48c8430186022d72286c2672045138628e865e89bf462414344d3811635f2183c149060d123e0ef8192890730ec57b40dd80720372240c48115e6109c5724481884a3792238c1b90641116e385814b09de35f220bc22100f24ca21e8c5df0f250e161c28f2707ea3c3a1e7c3fb07f23c320fcc55f03f10ed61f283f71f7d0e161fb83fd21090dc61fb83fd21010dbe3e18dd286c316841ed434ba0d20ef48314303a5a2071217ec54f0a82172213cc2711dd20f7c776427187ee0f94823426f9d6608ac76b421b87ea086a134c23d1d45085e4108b40840315ac2af904a83db157482e416787ca42420a6c54f0a821702098c54d0a7e1702097c539076503be0f9825881a71974171404384f20b7a004cecd20263f141168f0c800735dc1b6800301a6010c098924b005a04bc6a280091bbe485415880ef16b5002616d836d053205340048b5a825f35dc098802d2496034c021800305b60dac1b691bf1bbe0534004812f16b500260f6826904ce08044758008829b0db41b78b5504ce2d5a098c0d30086000c1b58d070b3203c49108ddf1b960c0490c8e0481a7000c6bb86fb0dea06dc0de836d06de0f3c1378e051a0e03c40c3922107a2372c117820f1c6a2c2c1a58ce51c52137c2958bbb09d22ef2021c289000635dc67482db06c20db41b783851bbe105c5ab8b6b0086341c078922101ce372c18083030492381415e81871c762bec2b485fb039a07e40b8875f0e9a1e0c39780d304e1010e1448d77005a07dc1c28ddf00061d7c2e58043000e053406980cf01aa35141da8e2306da105c5b588f106de2d5c1c28ddf000635dc67482db06c20c04182824b0492085c70282bd1be638ec2b482090afa15fc70b849516de12443f187df0e660dc43fc40438ebe1e0c6bb802d24960db420b8b6b11e20dbc5ab83851bbe0a2400182db03da33a41b082710e4e432c29885350d1617fc05280431c76) (ReplayFast.packedGroup 6 0x15342a388ed1116242c3fd930c867f0754990413981aa04e4161c131067e0d0c4764139826203542a8853f0c9212d4012838b071a04e404c852f050a0d6c8538947234a22fa09cc5510a7e03543248387071a04e427186eb020a122209cd13113ca251c4ea83cb05ea187c3e992d72541035606a84b501aa04e425c82c30262115c352825d04b647f222bc4b90862098422b834322621cfc22284330f79115e012801b0042004c47c844510ad10c602e82628587035425c89b10272069e1c4838b085611140d389c483531da4468413981aa12e44d3813901aa269c4f0805d088e21e209cc1390ed226ea09cc05d085e21e206ac0d5027206a446c82c30a5e2752161c0d5035227a44f287071152154429f854d0a8e131416189e110561f0c205813108620c9c1bb86db0f4e16ec8e3443182620e2c218857113760f244f485510a7e15342a3838b0db617242dd834320e1113e3b486e4886314fc010854d070e004c1c585c9012a41f2205c1d302610b0e06a81a905850f2e1c4838d0ca2194c3a242c3884e26ec3c2844110f106a609c8389071606a420582c3094a0f2c46e9341084e23421e5c4b10a9a0df41c3838907160e3427e81110a0e122422f843108ae26b4424899f134613ac2da8f6b212e422483f9093211e161c2c48e8d089e0f2c3ac44578b6a0e1c22b908120fe162c27589d888af0e2422b838b09d60f9c4ec858b2121115e84b83bb211110c627e8387071226ac4eb84eb121e16ec3db9096858712c4161440f86c604c2205c38907161da4258840b0862214c434886d09fa141c2528875081e21c2218c4b10ed24c7c46884231199102e258840a881f0e641e484eb210d102e05e82c38036004c03241a98272006c1c38013071a22cc4f888e50222141c2448619096212944d889d1035227b498f8064835319441c4838b0e1a162c33988250fc24b7c4e28447034f4d04442418d8142027c40840d581aa04e60b2853f0a9a0e1c1c585c90ee103560d3870901aa0e1c1c68139110e044424484e30a02229c343880d115e14442a8853f0a9a151c1c4838b0d4a223c1b481a9094e1e14451884f0ca20764291818d0fd506a621b889e8273069c06a8387071a04e447081110912138c28089d90352273c2538437135906a60ea87090a461fac08d81a90dd219544af880f03aa14443528785125e220404f872f02a225e41a78277058506a638485230d0e1fac2888389071610944e086a5125e0da40c6c8190fed04e60ea81a70e1203542908511070e0e241c5838d02721d1c3a487db0fde148c271848902221ccc36f8099237213640c688c503721bdc46891ff0946102c8f888d2827307540d3870901aa0e1c1c4838d081e1d6c41584570222122427185010a461fbc3f5881f0fca04e4326864f0ca2212c21886790c3a06a2218c6510dc2075438485230fda205433586a90b76240a09cc389071a1d6c09c8431109504e638481d50a461fbc40f86770c3a186c33d87eb0fca04e42bb81a9a3ca0df40d1811b022e271c265915d08aa0f2c8f941398e12075429187eb0a2204e40d4811b0e76271a22bc8d30863046c8f2440f92a60754384851106fa0e1c1c4838d0862122427185230fde1fac40f87e50c4a04e44608847022a068c0d4811b022e14044ab895909461a1c8ae84cb0c961fdc1e5840f0cee19ec2bb84550c3a47ca218c0e7022204d408c88c0881f17f430d8676834f22cc4f881d50e1e069c27185230fea1ebc30041a791660d944f881d501aa0e1c1c6848901ce044447281a702671fbc3a4813286cb0e241c6811b02321eea0d3c70f03aa14441c4838b071a22944ee931d237213644be818d028e06e437b868506ca271425184330862274444289ed0236194412f84571265035630c80d5116627c40ea870f034e11dc34589dd081e1394291440f8fde207c415840e834f03544f888b30c32239423b81a70261103e3878389071a103a0d3c70f03aa0e241c682f9034e103e33b91790ca61eea0d3c825104e1fc43d788a506ee4c74196897c81ab186406a8477081e1ab43578823116e0e2c1c6834525c613d40d382f90d0a1a1c26c88a690470e2c1c688e1068a13d40d386850d0e13644ec46ad81aa11dc20787090c3214841c5838d0d5a13643758131267a44f43f787ed0fea207c40a87af104623844ec83450fa5208e41188870e660be433b4823868a4af43e982f9114d1ab629086ad23721bac30c8685034e208c45b47fb8ca2194c479473387120e3432886530e651ab637c86850dee1c24288838907160e340a381b90376128c21086ad09ea221c47088bb11a623440ea83690236194422b46ad87121bdc1c681b909461a1430c81a7026244f41a287ef110e2384469881f05f245e2207c619081e1c24290851107120e2c1c684f50dbe221c4708099237213640ea88c5028e06e40dd86f70d0a1be41b2842109462344469811b0ca2115c45d86af25f60be46f544578ba61fea207c13107160e340ed8343227a43bc3f687f50d0a1a1c40a87af09b21ab445340d581aa186423b84f1081e115c89e813088af1a2c38487ed0fea20543d7845703aa04c4356c34325f61f4c4ec44578d16229c34384570d5918066da8130881f1a2c07387090aa214fc010854d0a8e004c1c48913120e0754343852321de1fb41938815032e)) (q (ReplayFast.packedGroup 6 0x1ac216cc20f0ba244742f641358ca604643a48791103e04d496c867701ce47aa161c321063a16ac6b142b599522cec2778c9c84eb18d48b442158af6157c2c841c383ea07cc34f8324835707340e588628353159c1c840219de60eec775401b8ac6485a009c1a90026070c0d5801b10fa21e43b4842b10d9006e1308785038606ac4f0842b137d004e05e81ab076e008400d8013097601920e1c1ab088e06ac0d48275088621e20d5c1ab00c2085444f84bb004106ae10a81ab113e00840e184bf134d0ace38f868284eb0e241c5842d08864d044dd4215842a031c130853f0a9a0e1c1c5874c842b06ac10a42678e322ca212fc6f90da1085600d801317e106ae25b8020835312cc01041a386c6052c6c3418d8e12148a098d0b11de1045e37b86d081ab052c276834109a502761968378804b074c8a64021804202744408025138203544f28769096227ac22389ac81ab0274010802513822204224876913d50096010809d1102009421989e4813b008406a809d13c903568cf80d4813b00841c4838b2682203a010c021094e0e24010838b071a116401293328043027408b89cd004a008440e838907164d0440d4117804a008404e87690fc5009606a84b50962451c00d801303ca0192010c09d01aa0e241c683cb13961d6c255895b11520bc408b80210e2627842e7802511b204c43a588250cf6162c0c64131895622a40e48389071a1d6c8c8895a804b256c3b989d50a26205c1e58551004a06ac4a3828323a625cc34682670dda1e5496c402188160e2c2b889bb05e204643b989d50a26205c010825f1252029c397814b02a223643a9897280430f2c3d2802112e606a446c81ab128e04c419481a2835304c419693468043154429f854d0a8e008446c87d70261008628583530041045e25588a907120e343ad895b05e204643b989d510f2074408b874724f1063625389a6822f21e40c68513102e1e3c397811705b2054413291d312e5027604e84b50352085443c84b5089e278422384b9134d085621b81a9013a12e40e1c869086611244ce8769135506a604e84b507120e2c25c9341266504e62858488813b02740e1809d01aa12c444f919f0876213a074c71d229d027615980d50ee60e1c1c6811b0272191407488d5039202743a387eb03521224073882b026906a63b984e30a0a4a644ea409d81aa1dcc15980e911aa072409c811b0a2a1e3c3ed809d035226dc352892506d21cbc0a3814912de4b74692895904ca0bc416c41a982361dcc24989a3084a12c44ea409da3e203543b980e9013a0e241c5840d083626da08bc8d9102e21e40a5818d0e5d03a607487490f5220ac0988711042903a608b80d50272046c1598515035204c407486450aa214fc2a683870a8e0e341b182f9240e039c24484e30a0a236443c814b031a1d5c3a787d523ed06a608b80d50272191408d82b30ca2154429f854d070e151c1c5838d105604c438881d3240e039c244850511b21e144dd83c90352097c4f086db2602171404585b91e3106a649484c9049d045e2458521022e04ce03084c2822f04e415980d50352039c099811710a504ce0ea870f023604cc45241a983aa1c3c322811b0a2a0e1c1c6848909c64a643f787df23e209d40d4838907160274206841b087e21b213ac7ef0f221fac4298275056a1cbc050809f11a21a9445d42b5828e05444628d2525ba099496c88c084eb0d8c1b486af117506a6207883a827306a415988bf0ca2046c0e480d504ea251c09c86190262226c38890c284eb0e241c5843f04ea2172159c1a901aa06ac2848947056610fc42e42b38a12251c1c4838b04eb4d04212893c8357142c1c3838d0c8a1b5a0d4c1a90356070e454843f084a213c3c288a0835706ac28480d4835706a406a81ab0dce229c1448025070e004c1c5838d0226221c244827511160d1c98084ed038641f213ac5510a7e15342a3808b122506ae0d480d50aa214fc2a685470a16141427f88871152229c3878913068e44120d4c11b05ee194406a81310e22074c5a981a3034e4682010c71b0042004c34a81570da211fc0cb848f0129069e17b8749103e04d415786768347074c38882f7070e0e341bb8cdb0f521eb4073881f0fe219dc30c848909c6142c282913d11b104e6012838700260e342848505266d045e224843303522372074c1c903a2214a06ac117122e035408b894d13e204e445982f706ca154429f8649070e0e34098871101d2074c19d88e506ee336c3d680e70fe212242718507227a27a20b9cff90536407a09cc117096a12e44f481a71361045e2a8853f01aa192409c813111360d6c08b8a391122074c97d87a90f5a1d243f88173128e068c45f84a522f624fa0d1c387071a141c24484a501ce068c49f4173a27a139c97189430a5e22fa08bc0d5027204c41ad870b11360b0c29f85510c92045c4578a7d0f521eb43a487f101d223840d5852f13ca46ac4ec40e9804a0e1c009838d02ca03a4089817283570e1c1c687f90912129407389cf0347046c90341178e16045c0d183752541068e2a8853f0a9a151c1c4838d0ca2194c451875b1129045e30f870b06fa0e1c1c68a7d03a64c343d487a503561b84326864f0ca61d243c687990b662ea46ca84e30912039c90382b50566068c08b81eb045e14dc186878704e90d6e38585510a7e) (ReplayFast.packedGroup 6 0x25720b0c31d049605842a0854f03e622d49858304863b092c0b0885103ea07cc10191371186017c00f8011116a024410783ee849707d40f98203226e05841c888c682c305840fa81f3040644dc02f801f0022092c42a840b10c20244107808b1d95092e12581f503e6080c89b831d11ee0e440e681f503e6080c89b88f5029215042a782610b8a2434249871522b224143d6868d09da1e8c26683e51af90c76101930b03ea07cc89b85410a9e134c4b28391060b10345934161860a02f41258203003e00440b080910a0a28220b0c31d060a02f4125801f0022058404884c509fa123c47781190a21131610181f503e644dc4a788f5010a3b7475d82cd1dcd123e18e848f0292058402f83050396027c05e836903ea007c008809111de021c76e8ebb1a0a0b34262448f817a007c008809109f9058618e8305039602f412581f503e6080c89b805f003e004486b809102c2136424785151b9225ac107890089b3136427e89010236144625a888889fb072c02f809f03e602145a6877489b3080c0fa81f3226e25ac08d84b5112d0586101871d03ea07cc89b8147029225b434984fb09b20582247c05f013e0da40fa872f035e1e943c093450dba1c4410c87cb091e25da265c3df1df5124e38e9180863b02f418e431f9326128c4a8431d83ea07cc101913712ca017c00f8011012223dc107831e860b0c14196833511ed0c160fa81f3040644dc1c8896485ab44cc44c426b92ca0524463424b863a092c0fa81f3040644dc1c888f684970c74484850d063a242445a81cf03ea07cc101913711ea0524135801f0022215404884cb0496021c76e424b80be092c42a809f0a220da4182849311de0b5438b88f68927144402f836903ea435c48088f70e2e28a425187a509262442265c011003e024442a88b5010e3aea18ec26b03ea07cc101913700be083c4b8831d099610fc43044cb84c207cc2a0854f2616132a18ec1f503e6080c89b805f041e230c1a0896484d709ac484831d04d613f4286c261087a243227ec1f503e6080c89b805f11ee22d442a83910292027c51491290f49132602f824704c50c7613581f503e6080c89b88f484d707d40f98203226e09ac4b88965063a098421e897484d71324135930b09a5136623486d089a707cc19a82610a82153c265c5c5164d1326264832b118d13260f98f8b03ea3fdc1018ffd051a22f432282c084d7007c0088091063a0c7c13543ef83e60dde0448eca863f07cc19a8ecb010a218a18ec011003e02440fa81f3040644dc1c88ecb011609ae46b843f10a109264c588630866260a101c3770406007c0f982fd21c62c9a108c261131d080e101837703ea07cc1a1834d04d61f24463420386ee07d40f9899704060cac1a0897b0f92238a101c37700be265c0fa81f30992083c4bd8163063a0c7c0ab89db028e25844718513039a080c4a582e704921eb41b9420383ea017c1bb84c9041e0844160863f03ea0b0415f897b08e60a2418f8961132e017c0f489ef05de121c8118fa51fce40f481c82030ad60fba264c99703ea07cc7ef8ff71ffa0b344b084a3226627bc17c88b0898b36041b9424980be0da40fa81f305ce408c7f38ffd05a609240d744bf94524d1443b42d78f4a1dec3d68369013e075c41782d7035d0e5e385934522ca21421bec2ed05de22b21bbc1f511ee24541cb837d116a45943d687a70ea2205425f88e9057e0b04073861906ee24140b188f509ee44e225fc8f7122a0e5c1be88b522ca1e9c40a81f5214e12fc30c87cb06ee23bc48284c902c623d21bec4c511ea24541cb88f703ea0df447484bf09921f2c477437d83ea0df2264c2e70a1913160fa81f30f910e5e47b81f503e60e5c1a2831d02ae22d225fc55303ea15041449310894707d43e54397872e23da249c6510fed0c7e0fa81f3063e0c7437b92da891f083c488445b8656215222ccf35051e3e8222bc64526e10b5618282d305aa43421c5c62b18220e2a227d36906ad103e4b8816313a5102e4318861065a21421e5c11103210e960fa81f324dd0e5e19788f487230e4445a832d11e90e46195834111850e360eb914c84d723dc4cb833712c903be042834d08b5017e02f825d04b603bc135438b90e6058c4304389865e4d12135c26b06eb109c220886a84d721ec109c429137903be05c85e301dd017e109892700be24ac21c838c8427017c21e892a80bf0e2c135821300be249a109c21305fa1b2c8fa885908760e32135c01311ce154c2a0854f0a9207cc008805f124e09ac1ca907d001211bc27c821a84d7017c258892680bf0e2448e843f145210dc21288590f52247c49092730fbe017c1cb83a5111a248c8f884b71259084e1e5930b11ce0f2c45c838908160dd442c80850722098c77f855f1d7615ec0fa8edd03e63b2c2f388450a9e07a417e843b163e163c48d87ff0426172c135875c881b09842e243cb8796102e13083910a82153c2e243cb90b20f2c284843f124d0f2e17e839187220e240f988e725de2c9a1c8c39104c224aa1c8c43d0872249c1c6c4b1123d0e2e13092ee8713239c48e832b06860cec48d893106ca24621c3c6930da10df608882be86ef13bc3e942c782220b1a1bac165003e004442c8091010a3a920e1c1f51e7e0a6c796416382c6070a1b2c1f503e60d4489b435b83c2445a186c6b30db2))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc0e18ef682a3017c144839102060d642848433041e0544430443385121324182817301de4bbc0fa81f31d8e3b6414d8ea082e713240118abd02e60e4417e8509087e08fe044890882e70e4426480ef0512040c193805f03ea07cc42a8863060a10cc17e83530a121b2c4308877041e08fc1fd8172860b1bbc38d83048867218c2d9886310aa008c26485d901de0a24081832706e61e943cc843311060d640b1859310e510ce02f824702060d4c43091d710e637b428186cc87230a2408184c906be0d5c2a7801f0046058c0f981f526d206ec2ec81aa8387070c1c843a585623cfa1bac89905ce224a16bc95d05ce264a124c2351fb1070e0778249020607d400f8011045a0a6c1588edb0f7e070a124c1f503e63fd47c4829b200d03be12482d7096612dc07742d78492008c081871f157a1b1c17e42498512008c081855303ea15040f9911b0c921afc1248abd08a610fc21e887a81df03bc4d489df088a21ea124c509228e06c42274213883212f425783b283570f6c3b740ef81de21dc221886681df111c22489a4804706ac1ba8213004606ac8b180ee8047008c0d581f303ea0a24081835f06ae4da40d8914701df10a41d240238356008c214893a8047132402f81ab013e040c00f801101de0d941aa80910046233c4c1896911fa072c042820f0eea007c2a781f307b20f8c7684023835610cc2178023072e09240d5843303ae0b5a1cbc9710962259a011c0230032007c0088909096223e216bc103064e017c16b820f0db21c446e8877d0f362fec0a481a391ae12cc46f40ef8356040c077834f0346017c0d58397130625a447e83890f4a1e648eb89b524be0e9621f89b8872f10a40d540ef835603bc4678433085e235c25888ca81df06ac07781a3938610cc21789e7096226ba077c1ab01de10bc2198103064e0e940b181a30f5a0e5c0d5842f04930924258897e8347072c08183270ea2068c47b8987010a13bc8aa41a38346021441089a10962274a1d2c35d020503be0d5810306ba058c47e88cf1386260c07789b4835706ac4318513110621ac1ba887b074a16ce0ed81d310ee12d442643a590aa218c38582d710c2058c1d288730dde1be42c9c59309c6139c8d488768b27218c3858103064e0de43d38815071616c42f941ab90c6144c441886b02060c9c02f8851035621541ae8163072e21cc3d284ef1042164c608451390d6144c21288768a27040c19384b5228e213425884b3094a071c431886710fe21bc38892df05f24a5216bc103064e017c1078c5b06f1068e081835d02c6017c04f8369120a22d448a88fd11ee144c343814b039645942e9870b03461e9408a87f70c960b5c17288ee8b2b021c41045938ef608d46e8441d837a06dc9ad404f809e493a1e8c3d1078a4d021e8c0af083a0f4420d45918a1a06422c4c285214d161e7dd829d1f39160605b8026881b01dc01f80950ade168420645778dfa1bcc341452d8b2a14b42c945718b024d5a009c0130c41037600980dc8343004c0d0419980260662237c01308dd133e00984ce82bb004c0ae45558026464a2a8c0130cad153600993748a8f004c318453f80264bd229bc013257114be00991948a47004c90140a9802602a207ac01301e903e600980f88a2f004c87c451180262f7a286c013234d13f600991348137004c04d44d9802642da091c0130245134e0098ad0804f004c01344cd8026155216ac1f505aa2542262c71f1579124e117823b1d6d123e74f82351f09116e27491a288173f8c1168ec287df074c890439183e6437a0dfc1bd037d093e0eb824e87131c2c1c4437d864e197a1bbc70d0a2d0ca63498830863b157c9244305a4e2040a0f6c56b03d90b1e2af8dd683e3076c0f8420380ee4cb2021c121008505861a8912a816b004c123805f016904d617c92b68207017c09a831d041e0b1c0818161040607cc284830504c221dc9778376860b10fc02f8135063a083c0f9810302c2080c18292ef1d96218c1fd91572016140c439431d858e058410182610a12242421f8854860b0984163c305121a0b1c21e8908860b040c18281f300be04d4107900b0a82153c2e283f9201904d60fa81f3040644dc09a886102c214240a8c43f12e104d60b081f503e6080c89b82610a120542081c16103ea07cc10191370206142418e8135065609840a8413582060584101850904c204d218ec16104061424484850d02050c16101850b02c1069e057876e82a325d421e8970826b263c21e898a820704d40d3831d06560ca41be851302a2075c02f809f06d207d44748103060a2224488871105f2093c3d681af0232046c47790d712010df609a831d06520cac10184c90e360584482913b0c8a23a218ec1a7058e10fc4c542c7840614240b041a7826a116c431413583ea07cc1019137026a25dc4b288f506760c1449a413583ea07cc1019137026a225c4b28103063904d60b081f503e6080c89b81350e1e14244b84135858e07d40f98203226e218409a81a7129d0b1e0fa81f3040644dc17c8964834f07d40f98203226e435c4b58651023605840d3893512ca4aec30c82c6834f07440fa81f3040644dc0d387a9049e259209ac1f503e6080c89b886103a20bc44b2824f0f524a8c09a8934863b24d419d88f4860b080c0fa86390581040e0b081f502060afa125cb5106fa) (q (ReplayFast.packedGroup 6 0xd361a68c6c8a2f04fc0a281628a2b0aa47dd4513977e2a8c17c8bca8a1b0c7c04a45039d6219bc75a40c98aaa058a060c0c90182058a26fc04725d1135626a8eb30ab23ac226ac55f0aca3c92264ca3d14be0bbc52444bf85d63082257c15d09b9092e125899311320bc44a844a38c2a0b12241cc3b2446120a229cc7305da30ca139c56904e5112e63382ef185110ce2fc920e882f0be456a42d185a20a0a1e5c35907960d720afc15f082e3c4c1169016882f08bc11d8ece88234d4c524415f9d523f2c11a8f8e828313d42738b3881eb057c0ad8026812700f409e8141063e03d4049817703d502ae0559324881f14942c38f2e81eb004418f803d01ea024a204c0b504b10f760dd910b215e176c20f43d58196058a1c1c42707050f362b39148873b05dc0b1438180720e021cdc07d02c50e661cb8b990b6a2e721cbc5b90b7632b2033c3d907ae16a426e404f80ce013a1c8c0670ae10e2e033859081df019c077438180ce4a3a1bfc0670c650dd603386268607019c181437380ce105a1b2c06709bd035e03380d6863f019c997430b80ce1842182c06726d50b5e033937285ab019c86a40ab80ce02aa169c0671a050b46033918884a3019c8ee423f80ce145a109c0670a1907ae03390da838b019c87a40d980ce03620d7c0670e05058e03381c4828f019c0bb928e80d714cc8ad406780d6019c1ef83f50a36147c6cc8d551b0901ae035851f0a3a0edc6a580670772146c1fa83df1c923554720406b85ae019e16881631c42019c1f28d0a80cf019c11f814700d6094406392910591019e0338dc11c36102471081639abe337c71c83fd1a15019e208823f1c7e019c3378df680cf019c109851f17ea12dc51c4067828e01ac1db85190a3a0b5423c8d4908ca389c06884c30cd2370470d82d3047e38fc0b182130a36147c1828d7b07360e641ce81eb0ad200c4600862310261d74393859700ce0f340d742d59b82386c182839905aa084c28f844500ba28c2182cdc11c360b54109851d0a3e10ac5ff42fd884a2b8a16bc2130af90b5610985190a3a147c6018399180d0b4e1bf83811c350b460a3847500d5084e109823f1c0635cc15882511a7d0b3e00591b68427051c035823f08f2084a135c03900c6452a128c14708f201aa11fc14708ee01aa109c2131b3e0aa46994213854a0a9c6b441e9805a07f20edc2e91841072e01c8112835f0f7471041a3877615f20bac2611a6905ce2a5853d0b8905462b785c4828f146c28f814707aa05441f0851f0a36051c1ea8172828f0f840a385a102e70fec1f98d1303de38820b8c00b24c5058e2fc85fb1c4e35d46f14147828e05461fc83e11cad051e28d851f221a0fe41fd8d28824f134426a40ef8be2112a051c1d30e224b32043c0b3016e03e2011c4f109d6302a008c0ef02060c9c02f81510046220c42d836506aa218c430885110aa07340a480110f421eb48a88bfa8023017c04380a3014a008c077885b02060544441835510a20d94430814910aa083c43181cd003e00440488843064e07d40f481f30ea2049c7508ec702e2039c01880cf26261c9c76b875f1831049e01180ef10b60544441810310aa0d540458850810f008c077885b02060544441835510a20d94430814910aa076c02f820f10c607341b481f503e6021c42f81271fb6370c0b9412780be0da40f98127047e06ba093c1f31b460b346e34087804603bc42d810302a2220c1aa885106ca21840a4885503b6218c0e6805f06d207d486b82df10de045428a81ae804705440778023010e252c49b81030032007c2a78549024e1c543888717129228e44a285d90a120d5c109816307b5049e4748103064e07d40f993450f5a1d4409388bd06ae02140b193691282051c0d881750f9a2514271871d0a55049e284843f1289021e02f809f0046040c193801f0022049c1b283550122072c1358087116a230c10781a3268a1e943bd911911b61c6c04487750b622af20d1c10306aa1c4438b81a2810f040c093836506aa007c008809104d6072c02f809f064e154c2a0854f0a920b3c47a8149010e1e043d087ad268a0dcc36c86dd0e220c2c128890b059a128c477408782060d540e580870e7a017c04f80be859f049c1b282cf087610fc1cb42cf80be027c0a481db0e7a20da135c1cb00be027c1b481f503e623dc13588c712ca021410781db19f63b1c75b81af05a6045416f89508397075c0e588c6824f054409381d7132d049e0a88103059e25ec0b1834f11c6245402f809f106e276c4718915010a265c08183270e6e049c3a787ab02ea4d144f38711096627ba167c151122a017c04f820f132e0b3c39a81270ef61eac10c86dd0cb10b3e02f809f011202fa11fc2cf05a63f720edc05f041e040c19387810f42070e10c86e317f505ce0d782d11fe905460a884c90d42008c0b988630e16040c1938877097e13c40ed87a7102a0e2c2dd885482a31a8401192ef02a213240b9c2fd26f1054635082fd02060c9c02f81f3087e242411f898b0b763b5c0eb91df041e103a077c1f501de05440b981c305aa0bd4456913312b9070e16582eb05ad05ce0a884a309760dd20a8c2f705d20bcc18f40ef85121324182817302060c9c02f80ef10aa23dc04f81d706e61eb439e80be81df0a24264830502e60e4408185410a9e05441a992ef0b92) (ReplayFast.packedGroup 6 0x1c1c8b448419f223ab411a8fd0843f087c12c40b98bc61a0405c934a907f061c04b483d8c720b921d6d339075a49a42c182e490772f8498282589073178c05c8258906f0d0c1958ac6906318e417042499d6a09247cc46e7846608e47c446e38dce3eba134c26910621b8c7d746e195ba16dc570426990621b84134483581c20c8a28dc51b1f4920ce06f828490633b9c7d2823b208120be220843d146920ae2918418905308dc79248279e0241ca412cf05045a403a39bc3bd07721cda411c479229d0f3e21e84f11959086e10d83ce903b11049a745f58bea10fc2128a4a8beb17d452743cf879e41fc1fe8f08903717cc55e93309033157c2bd8d6c840b15ec10243d782ba0f5a40bc43d084e300a137cb4d04dd0df61be840e8e970fdc3a54811a0ca0f9477c480f8d7a1ad4330480d976a42fa3fdc437181d1fe60fa855482f706040bd81628d3b1bf434e45458a7215123fac42517411e3e01380df81be1e3a2e7cac50b9e41da3edc7cd0b8d1a0e2eb85848cd71bfc37a86828b8705642e14131a16204c43ed83e71dd9170e280866a86eb15b41ba86b50b851fbe38c86828fdb1bf43799210834306842bb47eb87723dba3f2c2150abe2dc23f1cc0f084a30123f0c2f926291cee39d85328fb742c477447d3806a1f4a3ebc7190b51041e0838b868fab1c64368466186da198239dd1d9217500be017873a8fa700b40188e968453055c11447cd8ada1af41ba85c48f931c443e144858a4212123e1c2f925f9028e17c80a280d308b4034475995fa0cec3ac46d786821b5a0e7c1cf10811f0602d805500c2004401347bf8b7e16f4130801109991ef690f87028b4b169482547bb8af63faa156c2ab055a3d4a3d7c3f507be415a3c8c7af0f211ede03c807d05a91cfe1fd83f31df1063e39f818e8f5f0fcc1fc904c8cef19dc5f647ab85e62b7a3d1ccaf15c20be463646018c020b9c99a445d88ba2a241fd8ee883473eac8249051034641622fed0790bf9076e0ed87a3155a0b9c55c47a385da0bcc5ed47a19b5a0b9c1798ab48f2b30a456d82ed18cd0fa61f490548f23416c1fa90488f1f03840b146a587723fba114c07d0451063e0c78aa90d491e36444891105f223da3c5ca8f153a4c545c6478795322eb417c8b8889c313840d7478586661e2a086c10d15290f5e03f83d6811b023404780268f03130c235875a8d871a5436146d38df21b4a086ca9f065e2a4a07dc0fb021a009a083cb9d068a2c0207bc10701ee009a227c44f06bd1df631c85848eeb461c8b684fc89d305ec060418f95523c22054c103069a1acc47d81df031e094408680a8856b0ad40a08b3f09d2328a3b9c15d09b508c675782311f251dc611b822b1da51da600e807f0a3d0cd619a8b12858709dc161475d9be237141158d708eb30cac1a08b108eaf16fc2de85f10aa216a435a80ee8ea7049c67b4751a0163bf41168fb489b311fc07842e386da1364013816301c20b8a3a7c6290d051d360ae85608e6b142c0cb43b5876a1cd4753474b87be3c5a3a2cf11045a40521f7c11907dd1cfe1fd83e107e63c1a28fc1eb0a3d1cee0198e8e8e6f40441168f0a8cc7198c2c24735876a3aaa22ec3f308b91cce7ff8ee9045a3e9a397c56f24511c9e31b90fa8d17061c345835e8e271bd438085f28e133ff47d2822f2081102e2058f868e0f1bc460d470386ba0d7c13b83248ddb08bc11d8ed48dd70d340ab86b28d170adc345426f964e09bc11882371f2d1ba629d83948dcf401411590408dcb0ee4004467da2fe19f2371c2371de91b8611c823b1dcd1b7e11d904c8dbb2fe48988be88db73ac411a8f948db3427c36c823525c11b66751822f1d911b5e195834316551ace3598c6d066e30f2361c71b0d9d1ace1a1832b189d1ac63588adf156a0bbc56446138c260b0204dc5bd0b7e026c33046b1a4a20bb417c8c2c8d5f01f494b464d860a1932356c01d04411a6603e82268ad7159c2b58ba91fb1192619286990c9113d610e835c89cf01d495a9208890b121427a84e71691195e0e286568d3b1bdc34e461b8c360dca354c51725091a961ef8f148d3b16bc31c468f8d3e4ab2346cfbd25ce3f22313c1810c4d187600a861c8d170c941ae467986aa025a33bc42517d519ce02783b28cd7077c0c846618c7206ba14ecfb11f360a7479646219f5e18847a8465f8e320b5a109c0d90425076e5f681db159919662cf86578d321332270c4e10cc6133225fc4bf18fd195651689f505da28aa2fecc210bfa31fa327c1d513f1193618584888c931a74266463f9e1e19bc7854527830a149c0f3463b87220ec231cc6650cc21332319c2270c63152c143462b82fe07aa311c43d0c45189e932809502560c7a311c43f14f5188614c90248c3f3e9c7d683bb1f510dfe0ee837e8c3b007409544a381ba128a18ac31506ad186e18a81628c231aec36181ae8c0330741758c6a8bfb0bc456645fb80f202ea2e9d3390985173e5988335188516e60c181e10c76130a1a5d06d069516ce2e4868f099916a62a886828b2f022c0448a0c815303ec0544593a0720f7c81d459194860cdc52a45878da21bdc2c2809a8ae342ec83e442ba48a10ac52545538376153e0da81928a4b1bdc3778682869b14941a68b2c8a4b0d0c1a08b3e8a3f04ac0b1451d8ada1f0228dd04305623d2228cc6bd0609))) (q (q (ReplayFast.packedGroup 6 0x86a324c4850c9103565b18c0f17da2c5c06a8c0a84d709ac40b88968c132fe458a8be90c122fda44cd07d0a66002244bcaf90f6e13cc5b147fb88721fea097c12f07292256742843d17dd205e40b8bec8c932e6421e8b96829b49042b7814d21ca19223d8cb970f622e1a242c43708722eaa15ac485056901ae035868e91274c0c5c5463d80ba098456e843d15b50f6e2bd820887230e441d941bf884201fc1ed81be8ad715ac888462da0023eac117905a89af18b431e852287b7135c1ed463380fa037c18c86328f1301f418c87891065224659e843d1675223e115823920250d1e1a38b01067a2e1a1a3c33b068e2cb222dcbf917d22fdc5b0845b1629039623480e4911b0aa4917481786822c5a396c25910724cea2b3c5670e590dd637b86ef06e918c6187863125e115662af855b0ab23f623f1c8170fc51fd613083388ddb08f475846db98821b6c3768c4087070e0c3fa8baa83e31d248b341d983e20762426c1f1109a0744527487b838203942c04869845e3b62426c1f103b22b3240ec22f2011060e04b81830a191df62df85bd0efa026a408cebd045a3f82327c3f707e634620ecc1d90c9d0b4643d82d089b7025c01e881080cf019c26d47b796be3a145b14179945a3a1451a411382f2044a332c0710175054e0a9848881af199406b476d956e2b2a011c0230ed91e86214843f1805004e009855101ad13ae81c83f71dcd008e01184e518190cce1998b4b169e13ac5a3424183ae090405f474b884a28c207cc7b701f10cb6590843f0659114e3a5886881370db404d40ab815605c21a4c34908a5051e0de814686732c7440e433389e60ce2149c7a10525043e08783328757177c1d545a78a02213210fc70b26cd02c6058821e84af169c12b421184220042445c01104c225223a8c01104c222aa39ac01104c226a2054c327015116e60ee85b881371c6c04d41478362051a1f7c2ed07dd19e613086788cb30ab494990a6875319648e8434985f22a2a118c3a910fd05be39a82310ea105b6427816f02da3a4a198c2e503820962087c33b06620d2462340fd821e03f40134835850620d414041538326054c0ac8462909f3d2481f816b1dcd09ae1358347067a2e22135cb0506762cba098c4b1078a09ac01c81310b8e213c12f801101fe21fc311484f88f209aa406c5a3163e3052250c4a102c51c56932809714f20a1a2b0c80d107109ae16481318962183c2b0813104d6429a19ac75917c60cd45af43878e3a13ec1c340d58e2a03522b0c4b10ac11dc6774857d1d451586156860e84af095c97f437d8ac2213c1b04131826212c4307413182620df401e81730b8e4a1c53c9141214d145619d85f486fb12c428a837d0c1d1456098926502e6171c1428a7900b64a1a098c515020a04c239ac7710ea104c6131851502e6171c28d90a92166097c08b82e525262a9c8e982591076448c2b781308a37142c2e345158e6a171a156c2ad0547222c15185151e5d0a8e15182a11e6d0ab628d82ad1f620abc796482f8de220ba445c2a5053e0a9c7b144f78dfa1022276cbef05f22aba19cc4f709d90cb65588339148e0cb450943a7874e177c20c48898ede106c2ef83b288c30074072846107b510b621693552585221e9528190885b28c42168a36910b05ac6f34873a49a21ca043c087083d05fe0bf817903d51fae1df87ea90cf003c96241ed90ce07b47e3855b1f85220e21c84230876299a440cd8b02d634ba43fc581083d1216221848490fb194c08c90c290f70dac13f48798b02066420d487787221e4a276c4ed19b1013603c804d0175153e20f83dd0a9d21d63b7862290e74294220843d14b52076591843d18b1188e311881c90e301ec5e2486f98d232b41a28b3c903b2074532842714f51606059858090db107c059836084bf1bcc12f486b81be0d9208bc6f1022d198e8358d5487570eac3314869a0f60f94785486783da15a42af90828edb008c609457f8eda15fa417c6f70dfa1bfc27045618b421582307c82f0c1d20460be850c8f430a2c14f8d6e8897112c6534757a35212fa300ca41088a0b9a2eacbf9194e0bd463344cb8996204225fc1ad1a690b9e1738a3917da0bbc5ed42e7897e0b9c17a8c38869b18041a6439b80f20e6a1a6c34d1471165e21b843b14390d365ec82ef17d10266347853301310c4618882de834317cc2ea85d70341041e1a681068abb165c2ae466b8eae18dc33542e99b5a1e8456482e918390a4e6b882931bb5189e04b8095002a189a425cbaf19020cac62e46138c26212a42fc4a90c9a46f23d5c85f15561eac51c48659272319a431ca5f05f227ea430ca8316322a141788b3290bf294c635485da6fe34d242dcb97087e286242cc07b07b5215e2e9885488231044633485593ee17f422286b090a7281421f82f690a3285c51082f913e5213e03d81628a33146435a83910f7d0bde42882f7109e2b3217bc2f705e631fa2c8c69506ad0ffe2c8834307fd0a5e14b82af1e7d214651c8bed05f22ab2427c2f515e90ffe52a832b148d0fb64fb843f0bf90fa642783ed07fe0fa2427d04d20b60f9c82b484d88c249aa384c47908ee0b22373cb7d20991b8e37186e70e1120de41b8ad3066e2afa317c62f0c8213321f6d04907da411a425c2c1246e0b22424c7af251a4132423c6c50b8d21165bf8ef29087) (ReplayFast.packedGroup 6 0x466c1e2805b10fe007407f84a3091104e6130835503ce16fc2de871b002217bc35d86610d96015402d818f07b21d344388663003a228428f412b8ab614b42c792550cde1eea002c261012e142c09586ff0e02001420e8d3902720f042c241398256001413080970a1606f40db819306aa1074380871b06da499416886c70df61bfc30b87be825717bc09c83c7027212dc25384b904c2008c04b85090a1605c493285bf0b7a1c6c008864d02a633dc23184890c32203c35a85190d8e191409581af0aa62a9c32590cf04fe1f0418f81c7030e145420d41879472082c33b415384c200440cc8a268273098401180970a1605c493285bf0b7a1c6c0088d3902a61aec3638139061606648b041538582098438d80970a16061c69c80230a1216f40c98553215e054c28c822a82a7142c0c985530a1204e408b8153092a06fc69a43018c6e217a160cd3904c2008c04b850b24ca1c6c0c082c10c6e44ec42f42c184c2025c0ee81b5002216f42df871b1a72008c28484c309c21ad43a985b90457108469a41a3837606d40c840bb84c2004431780ba830f34e4011864c82ef20e41d7872c8047008c04b4105886a2922011c479020a008c28491a90b8d008e01e8095004611e40c3847f02ee097c42e4177820a008c01e809500ee036c26d81c1097e171a082c03d012a008c03b847901b6136c0e08757030e00f404a8077250e11e4082811108fa05dc259822a82ef21cc011c105096e00f404a807708f24a1c088818708fa08ac0b8817d01b604140bb84db0382129c18184b7096200f404a807708f2004423587730222061c23f847d026206b42f783c50efa008c2fa841b0676419a011c02310a6068a115c3e904561e2a149c3ff1445049609282de821b20dc086427fa07e40e41f3903a81b74984002c26106d60db400280db080609fa002c26108fe1284002814305250016910847f0df606f400282c0852748841b5836d089e2a9c6ed8df11b8a1d741498300889f48840de8187089d13b63899258866f303c1308a348657017413086e1152d043e087833717e62d9c1958be6866f1a843c2833706862f8a20dc41b143a109450d441b885210fc5cf42578832095c20d44a18dfe0acc92c43c3837206f430d43a3894206ba1c0c5fd087a120a06ac2610a16141402e86cb096e13fc2718479261e0ab451c80d5112a10f427641518b420542191c163064621ac0d7408183ea4754040878e85b300b43f2424b83a6082a109c5430a72203c2a2420381ea449a0f7c06d0b6e1c342e883370d1207bc33682d883df1a2438691ff101620b42f6866f0d5505362668511016104be30e839a822721b46aa40bb80521b442e440298b3e16ca002c6790d15000609780111f4640d42af8def00020efc1de902b205a00ec0258065025a050c0a2813f1e8e409c15280051dca0c7c01380cd0e82059493b4005915240d400083bf20560edc39740019f46044c01a802d20563b9400081ef206d00067d18113005a3b940188f47006a40ac0008029025e00447f290350af6157c6f785eb0b1e1ffc39485cb000a091c0a68065205a353c1d1902f080e01dc10180bb07ba05f4109406580960f0c032414d82263e8c01881431e8d044e0978fe5206a15ec7d1855f02263b940a690370bd6163c4038767112e1fa20a6c1131dca00dc0978739205e07bc1ef902a82273e8c81a8fe50af604bc2af8def029a163c1fb880720561d9c01d8bd70fd2496c1168237206e3fec81485a30d5e450c8138dd71e8e0b54089818b878e01920a6d0350bd640dc1fb902b018b15bc062412f9fca40d42bd8fa30abe04bc8168045077a05340c587e90ebe1d84394872b0746109c2c7418b9f4600b40638ee4829b0a2402e8fa31bde030c06380cb1dca409c85382a51e8e0e040c583fb206104be0a6902b007604ba0a6c0c707ee3b92097c05d206a1f2c1db8261018e096c7729027025e18d42418aa7042e092c2f587c5206e14dc692814c8c6b18d4170412f809604ba3e5c05d08fa0f0c81382c50f561f2c1744087802200e4043886710fd22a61fe9036912f00dc1448fa31bde409c85382c7253e3d1c9458c8500e20b523e2cfa3047608b481b8c151ff51cc632e87ee8c574a44365919c828f0b3c023800b028e05f40f54113a04e0a2400b800b1bde429c7d182a51e8e0b3c089862a87ab030c1ea412f895204ba175c07f0d5108562bd87c50e521cc43b387ff041207f41758214881f2d845b1844514290a5e207829721423d4a447c71b0be51806300834c8a9f153c88140bf83ae02fa115c22b20cd221e34a92c08d2f221c0cb422b971e223c34b822b04720f9c80d4195832a055444b48a78a4a1b323e6c6fd0e02097c3e686d2914b08b4801433d867a0cec451486b85ba21aa451c8a31502017450384b9096a2c042228b049147228c45284b3161122962528b031a762bfa451cb05087a10fc5838261140d19d62d086748dbf1b7c7d340d981b2044c18146df8dbe3ba22ffc5ff1fd908be7488e9b045e3a3a017c7d3005d1f3e3e791648dcb1b940af48a1a45a11ac16243298c8a0ca2369c6f30da50df620c841f03820df20fdc02d03f50c2e18584e108c5227e5cc8a1908922e5a05dc047017521ee0dd887a86cf0d9c1b18c1c9137126c2614897820603f22d5c225044216ac5c2481788fa)) (q (ReplayFast.packedGroup 6 0x3d642d0851d1ad602ec7ad866f0bf20a8c84e41c7838e117a12fc3df1eb109461a38b6117d20d0458a423d84a208f47dd823b20e908f611b823d1fb1094675a8f2704723c0a0dec29f05160a8479541b78ece09ca078c1b90621000e12880f100060dac0db81bd04be017423d847d04d60b2413f83cb1a7213b2135c00308fa11ec135836b04fe0d640878e151a8637c44468e1084ff097c02e9259000611ec37d86f501361b3212fc25f01e2000c69c80c709d9097e001846708fa11ec13581b7037a0db40c8827f1566218416888810582097c0168e6f1cf20acc72e42d199e6347c6778d151a560b1c2fc920d08d90b06440816b04be00b46ad80bb1aa20ace0fe866f086509fe6b88d011a7a37ec7008df904be0ac4442426ba426000a12fc55f1b65094623a800281e30f1c00140db86921db457440838bfa0fb421e8261090501be32287e2800f014c02c80268007000c12880f101b6347a001c00304be020c9ae800380060fdc07880db09b201bc00382a71a55001e16d857b0006166426c806f01e200d43f480db0ebe34ac67e85cb059a001a12fc0f101b63402128c3f7000503ae06780ea847f29bc2148cb284630a24158829b1d264a4c76d41a98462307a019c033035108ce7428b2c8353159c0d44231846208e440e42319f1a08cc7d9420989f2456a003cd91000e0822112c47507f23c7a0ffc5650fb21f443b38813044a07fa115c38304c2106a114c07b0b020f62112c5bb0c8505361f1814c803347146d58111003105362fb83f908ea423200fc01f0299051e0dd83c281ab1b1406a401981b6051a005c0190015024e06d809283b3036c11f406580760192017c38f005d05f6426852103b102c62ee80b0811f09840474091807a02440be80db073902a637580a8842700dc43c400b801608c2101c3b70859071e2b6880e82db15fc6e94163888210a4646415382a62d82074c3f507e60f7c84740ad8d6227dc2238482811f096c2e38be102c602b429981c7182a1a5404780e904be1b4438e81a7032503a62b785a3044a01f460a801d243601741a881cb00c201741ea80e9092e130a0b1c05d0b46089403e81c7003a486c38c873126de4c641ea412982da213c77881691e9d02b60e385a30d9602b4112880d00fa0db402e806107aa04a416e87ef025f14142614123905e154426140ad8b46089400e86cb101a071c0b9847905920a0a047c5a303be171c047916b045230549b1835308f24492047c5c70a16048c056805d0b8e486c28481df0b46023c35d86af02c604a403084c304aa197a091c5c7015a017490d81df0b46146c04786af06a6058c88f812f093a0954308408f815a01742e3850903be071c2d181f323c2465c03a808f0d2a094409187d50265071e2b68be080271c6400987d6837f120c22185fc835716742f24199914a3eb20c9c0610fe9062e01d818a830f15bc3d9418383061c3c3888c668307329c38b8c6a82f3319c2248c68800b177c3b780b3074e150c29c922921c641f42e280050b91054e5178085162903de16480f72389054625a8a3a82730b140ce8614817702ec09c8f6c823f017425a8872817702ec74e81531a72047a05dc15301761cbc7c140bb830602ec0a8817883070fc47bb417987fa3e0a05dc15302f202ec7b641798e5e047e7c183f908ea3df205dcf811e6e157c1c781791ee20efc05d8f37006a3e0402582610bce359401b8a3b07e63df40c387610e56163c2ba83b3023e060a0c3c7e925220ab20bccf371eda3e042af85e7077605e49a641398272031c05d415382a60f1c7b64179900a1ee48f441538176016c79b8061006a1ce47bb8f391e6e3e047a983b70abe0f147b88045042a353a09cc3f707be3a747bb80ff806e1ce205dc3f71d39026e05d85bf24520012043c43b0846286a002c0870d961c2404385050d721b2c36280bb000a16fc2de826104ba17bc04d8d3521c2138c28281390a160984008847901fe0ab402c805323f6080c3ac84eb22620b9a07fc71b04c200443308aa7098620bc27082d31be2380469e82af0669021e05d85bd0b7e04e407f809b0bde001422e826102a6021c16981790d761ad4309843b148105e6077864f0005021e05d871b0b7a16fc09c85ef04c2004437b86ff105e021c20c84df0721021e13080110b7a16fc41786ff0dee02ec38d887704c200442de85bf105e1bfc37b85ef0176021c9b6841f098606ec0da81c100f602dc02c837d004e12bc071846082a702ec2de80ff000a09840a986ff031e0f6443882ea82a71c6c130815301de1a4c829818e82a706dc29590a2813716fc13080110b7a18e41b685ef01de026c3498585107a45a41d69285038206aa07fc005017611742de85bf02721c6c13080110bde03fc0c786390cc245a4349928506c104e613080110aa218dc15940ff8d620d340858645058a0b2424483510c2902ee00285bf0b7a1c6c1308011078e12dc12e85ef00b603fc03180bb0d961aec33081788177098425885bd002216fc38d84b702a602ec09c821302f32a9c22e41538b7e16f438d82610022138c36286b90a16198455384eb02a6452c1568179087e09aa0a9d0a7163e0cd207fc5ef0c8a03fc1648479027316fc38d826100220f142c340ff8b7e16f438d8261002217bc35d866106a21b2c32284b909620f1c00284a70272) (ReplayFast.packedGroup 6 0xff41fc8f1a83eb0a242c441d984621dc20d5c5c7108e1b2c09841958926102a099c1951d2604cc7a581d9081a3d341f081aa83b304cc7a58f5107f206ae23a8f4e832b04cc7a5847507f63d3a0c8c0c7038904ce1ef83f71e9a1ed474941218f7e037206cc2f918bd003e007863700de0984008866b024101be00784b700de04cc00786370e321cc49b785250aee142c393850b06aa077c38c80c300ae014406380c501b247042e183008267003c08bc6370fde142c08b41218a1609aa037c50910e5007e1bd8192801f142400f800f06aa214a007c01f07fe142c00782630f9a04848c5806f022d048693a8120801f026c73f918b001e0b82090c2e5066206cc0e090b303b21a6a00fc50b0266115c02b81330a160ffc090801f07fe049428482f703be0b8416f91c3225a06e40c8808d087a1d4444582f3042106460c88487043504862858195231649d200fc1f50a16007c89692750ff206ac19a8121011906ae0ef8817032104ce1ff8261247e05cc0d586670a1204ca0d5c25b07e2100c1aa808f14f2077c1308347035602bc1b082e08807142c08b9275032b077c8c68103011a06540cb43ff954e191466e41c38292083c0e142c397a60d3c16143f381361dd41eac09b111d0eb604d83ac82972fdc22d814b16290e86023842085b74d2433d409381260062159c2c5069e0b6a142c47b08ea4262125c03104950a067e78f75049709cc3b287430ebe1f4415883a1219a13bc86941eba50a00dc51d929f0fce07aa110c2a50565071601b83d482f74ac451d40d784d21b8c01ec0752399007e30586c90d7e1b1c35b81f5007a007c02e914f01ae19040bd866704fa148c145417b8e4e130a06bc061003f1b1c23d801f0d92086a01ec03d0d921b1c23d821a807b182c15c9283254a1b1c060801f8c160ae401e8dbd05061afc35b817b04c6035c8e68641003d05ee0bd86bf03ea1c1c13e81c50bae18ba0bdc60b057200f46de8284807b182c007835506a60a14932800f06a600f4891860b06aa0a1400e8e530d92123434b81b524f609644478262807b182c007835506a60a04142812105ca003c1a9860b06aa0a1400e8281024200f40bd819f03ea190434e419f84a6088201ec00f06a6394c30583550d921a5c0da828503ea0a04090801d0a12190417286fd0d3a088412e8874801f003c38d850b110e00f40cf9204807b142c007871b110e394c34d918b05c9003e285824b2316182c1f98a79250e003c01e869b033e0b9414143f3a316182c729869b07e64a1c00782e5050d0fce369918b0c160e8c38a43f18d6a1af403781af01de15b4982406f80de1b1c362824b88fe065a037c47f07e60fc467b86fd034e017404d864b0c6e1864284806f0ef2120495782f5049501be67b81a700dd0fce04d856d0d8e1b142a9883b04c50fc630286fd0d8e040c3628a27184a06242d0858308e6153c0cb43e984c2004427e43e786f60e9a1c5c255263501b603691fe86b301b43aa432580da1ff2181c06d0fed09f635f86b7035d09ae38c88a6845309ac44f8445088e2eaa0c2c0492389040621e873481c74b4c1af40dd830a098407f85ef00220f1408980e302b204048cd83d3083e06d40c880dd01f647bc1ac41018b4209842f780ff078a044c0718159030a21c418184b1030e04041db8327096e11742fa8a4504560be417a822907f602248988a00845318fc2be850281c709840c285ef0022018c07184b103cd038e2d0805b06ba018c1e2873b07ce1a7c34787bd23de038c11441858b420984008919907d20f1439d818500c6016c1af835d0e06149c192827d04531f0411484a7071506162f783c5030a14041f343e98b4217bc268853110b20f1420f4127824e03ba1f3c37d1aa904062b6810087c705ec1ae43d984c2438c25b83ca83ff17e40ff845487ab02541e5c07100e60e42175c4a51a9501ee03d82ea87871a2461f4323864617fa1ddc5c706921fba1d7c63901dd0eb60d290e8874f476413143a58cde489c18e40c980ba004402c8053019104a6134812911450a761d386d4846b08bc11a823b1e510a6e53f8a0314e234ec5284299853a0a6c05d829900010a6e14d83a4874f164436642319dee08c475143a38662098a191c3f707ea3b0a001c00306450e7600192e48737000c1d1430180060c021c8c0030d510e2e001876882ff000c0bf42eb80060baa1c1c0030735036600180d886ff000c1ea437d80060df21bac00307210dce001863286db000c3c4436b8006189a07cc00301f10d96001850c86c3000c41940df8006037a1a6c00306e905ee001817a8693000c3ed4347800618421a0c0030c350cee001851e866b000c274431f800619ca188c0030a2d0c2e001863a8157000c05540c180060302027c003009d0c16001838a81df000c077430380060dfa173c00306e50b6e001836485ab000c18242d380060b520f5c00303d506be00181ae85a30b44215841085a31044222924485832a742c58a9a85670a9c05d42a383a6143a150c6f70cad0a2e0ba833883bb0be49a340c9800607740644257a3b214cc12b427f807e1ce212fc27f1eaa097c7b0847507f23d7213fc25f07ea3d82135c89f258e287a12fc26b0e5e3d5413f87b504bd09fe397827e84d70f1c1db8f2f1eaa00d47a4826b04ff3d541fb8e9484d73d7c1f983df1eba)))) (q (q (ReplayFast.packedGroup 6 0x4082070c0e1057d063665582f918d1034e06984b304d62ec2069cbab031a059427980d2831b2e2c1358bb1114608a413f800f176606342788280831b08a4451827f001e2ecc3858a9b03a609ac5d882f316ca0bb45ba828f17020cbc1bc87ad0fe212cc0c68baa851f0d3c238427f84d62ec4147827f17650a3e1358bb1114614245d58e85096e013a13fc27f050312cc5d5427f89e23a12135c26b174a08a454d8d3b1715034e5c5826b174a44c40698e84845312d402e84b9045109ae253826b00c21294324426b9732287c25284451755097e178887c825f1b3c01986d081a72e2c19e8b650b9e224c09780d325ba2dd417682ef153613045d840d38372034c25c8a9a81a70be4069412f9716097c0dc812f153634ec069c2ed1762034c5ba425f97164b745ba82ed05de2a6c25d8bb0825f1484097422f8f421d2a000c0010531056604b818e800300041538158819b0334433812d242d087e37782a082c710ec0b1402f805e08ba0c2c5490309067e03c819e83bb074c0ee41478362051a0f9c1bb043d005e0dd81f28017005c005425184ee0b82081c1030751092e1448658843f06c41b941f383620db207cc1f301f1077e13b82de82eb0d7c1ae83130589056614882a91e5504060998fad0562417a046c5a322861abc1884001817600041478298809f148410f8261009e10dc2798890809f087c2718521051605d40ac804f06f61be42d380af04a20f4c130808d018e092a046c52119720402027c1750a420a2c271821f015e09441e98159073a077c027825f0d2630942d3849f0a92023212fc437043e09841e742518ede1be48b0408d811a092e0ef830484730b540c4421f8a42138c4398235087e13c421b8a6082eb10dc21f843d09ca29641308c9e81df2af40ba40bf90323aea014c5ef01de161401440898bce0cdc0448bed03ae026c609821f0f5a1cf412e8bb7013e02fa11ac26100220fca111c5a3230a088a119cc830fc22abc17a8af6830b14e42a18830827b04f40c24005816e105400283b2846300bc033822f8fa63a9c0158f30844b11dc2bb41c38ef61e640e1421990e61a4469a42118e7609ba0d3ca39155e2fbc3e48c0882e710cc139416984be473c152828f1f39052e413814b10523f520a5c2390dd904c602583a0825f0174114411786b21dfc10c40d588f2026c037803301aa1b2c362930f055a0ba430384470ca9035636581030d7203542df85bd075d035603786cb0d8a0354098850510e50356362873080df035402e8261006601bc36586c509c6141423c8709055a1fec12886dc8067142c04d86cb0d8a00cc25b80d5026100ce23a811704221b2c36286a10a0a13fc23c8465026600cc04b8cf7055a052c08481a7051500ce77b8ee71dd23bbc15785f90065045e08b86cb0d8a0844285850509fe08ba08bc6cb0d8a084404d86c1022e4dbc28580d50449045e0b4812f0d96045a0b4c12f0d8a1cc4334809b02e6084436586b909c61a8428284ff096e11d423c855d0266023c1188289046a05a41198b3a846b410c8a290388463094441a82970c1108be23c8709055a0944304412f8136084436586c50a16089402e80d5025d0896098855c8423141410886cb0d8a11e438482ad0ff508461db81b7851617641ea4095846a08bc79a822d1e79019e23d846708ea025413083c702aa0a2c25284b5096646a48af87230362019c1d68181830206dc0ffcc61085229220dbc1b714ae29645308a0d10420f241a283fd0c0506de2148b351912165464841818876108c5348a4b14c627f4535917b141d019e03384dd001a1be41ca856f0be5055604a847508ce019434885d9083e06ec0aa90c109ba1bbc0c38abc82ab0f1c04a80650d22176420f88590a7648a209bc2251e4902560328137012a0e9c3114137878e0254145806506f61be437986fd2682017423a847d08ce11ec01f8155098604dc89f875b24ce2ed439786cd066619241c0862c82ab019404a828b0fda0dea04ac47500ca129425a84b3096205540c0914f233e1c14379837b161a02540db8c6919562b7464b886f0f8506de2138c91190e2b546308c8f068a1f0a0c0c065074e12c425984b5094a220c0b18a57084e0a6a0aac4b1096612d423a847d007e0194933850903c20d6c29591c107ba1bc42e381550cfa0b94056415582aa48a42a084d2818b2c3404ac439084632d465f8ae7198245ec638403f818e00fc062809481a30d0c149843f109503161e383ca8157031c04b407f866a06041b24065846211d406284670156034403283fb1e3901961e0826b0782126c245847d01a202ac23d92290076012c0328541036e01fc1fd8eb2836f0fec793407f849617e47bf8e9b005a06dc3af87d108aa114406684c7004e0a0403f837e836f00b418e8f5081a3119c05583c108f63f4c84c90930bf211f47bd80d104d6122c22a81b70fb101961e08065095609aa055c0ab042211d423e847b04fe122c1fe83f91d5e3a6479180d100620ac40ff427f878209ae91480c18a721e4a055c3c1018211d423d85b101561b541e090c90a7209ac252879284d70e6421b911281570f048648539007e02ac060c2612192150429c803f04d502ae953929d018202ac8808872842308c4108426b82e2499413f83b10b0206b2118c3c1219214e43c984ab018e0192108c47508ce) (q (ReplayFast.packedGroup 6 0xb1416e83e2803b011425b807f017e007402280c10ade018c12e805b0b7e17bc130801107da214c23882c90086305443f802308f2044411585f502de1b5c39f407f84c20114060856f017e16fc06e86910bea0c9c07b806302fa007402a825d00b6155c1db80110bce16c4044803509ce0f6404b929100fe29141a78115094e4d2417c80d506f2049c3b987a90ca243c207bc0bf003a011406080630b7e14f42f885ef04c20a24429852505ae092c0ed80dd084a10fc34881ca817f12c40224035876a114c0488807006a1d9c0f440918b1e04ac04840358ffe201c3948767216a3c147838d4f1d79007602284b1008a03042b780550b7e14f429c85ef04c2004400e8691083e095c05f81bd024202cc69b84eb021e0cb407d82c8803b01142538045045603042b7853d0a7217bc1db85e7016e03dc39982790b3616941fb8113178a048401a8eb9003a34dc0fa881881ef098402280c10ade17d4031817d0b7e0edc2f383d9148a4d240a780230f521eb4099881f0fe203dc093865123c60b6c0958805100e1ee43b383cd04e63e9a093c2fd047d03de0f8823f067e085205bc25d22d614cc13c404f896e011602784b50182013c022804f00ce030400980b704c2025c2ae80f7024e1834083820906ba132a093c26100f62f1207bc0bf04c212cc252809b030102fe06085d902261a4205bd163009f0304130828b0432176420f8113016e013c0c38d7f01ed013e130801101820a2c04d81751d12086474181890bb2107c05b80b300ce025c2ae804f04c200442f38d7f000e00bc08380e3055a02fa027c261051603042ec841f016e019c10c811301363a0c0088e89031235fc093826100220304145809b02ea157404b8e8904323a0c0c485d90226019c083818f0cba07643ca804f087e29220c7d2f707da07620c3c5d904c206f20bac0c10d22061c00940f78a02068a050c09f01422f1a016cd0f03ee07e40168f0a81830f1406040db8d62036c21789f68183026c0608e8324f903061e285d9013617c4070859f00ce03dc06085c882b7219c0ad831081ef06bc99c85f104c2004407b8175035a160401b818e82eb17c499c83ab035e03dc24a85d904c2012c6c480110472122207bc5d901c2167c1e2826101ee06b403d853481ef17640708261009636241e2809b002210540598581000e00dc254847701ee2a9c13c40f7802203dc1598174835f09841e284ab10cd03861e281af093203820ded37f24fd0226030822b045e022206cc327021e087c19040d582fa29142fa822b0b824d241bc82f901aa1e9c3bb8243041e03648ef8ac282d305a40de813305560a547cd41738ad205ca142c37b0fda004a027c04f22610a06130822484ff0b140ce86ad0c610926647841718c108b60a683ea832b102c0ca848e8453133c2574215887e29d2101c2730265071e22c8fae838b08ec3108197854a0a347a240d981b22b1a07ac0f515c104a60cb812880ef212403b92f880eb01d42b84105820a31a20d0c439090505c61a886c282a31be420986a3061502fe75280bf1dfd03d656487cf15810386025837481ab0f941fd9019045a3f32056c1450706001a01ec0c7007902360b88150810f1c7c0d0402787fa3c1200ac53b0a96168441540138026476400a8045018a165c009868d04ae071401340458bb2107c0da937926da13e41be4013802609740e280c5076e01140349285220e15c2034c011027e051402c805305ce03d42fd8310808b1a3406281c5010e009e39b82848027004c00ac0c504c5004e03483b7018a2a340228253038a004419c821504520054009813f028a0164029808d06220e0c07080268027168c12a8011250a447c0ce81c70ada0d34056801321c900566bf8143027a005488f81df096602b2034c68d018a2a341018249054a050c06a4045848e0714346827f05020a141de83b9008a3c2c0349010850b1d141df8824850320441df86a484ff031410a4249851203141db829f054a0d2c05d80d4845315c437242258872034a10ad2bf01a5072e52589fd05da28fa0e2c3b7018a071206ac7eb01a905ae6bf8143059d03567b283bd1ed103161db826101aa0ce406a84b30189035613083b706f61bf437981cb01aa453c0b583490aed072e13080c704ae1b941bd86f30396453c24241cb86f6017454680c301964d0437e85df0bb6015c02880c704ae1b94112878d042e1e2c17182e107a609ec967846e81ab017406a919c818b05ac062919f23390316063816b00ba09841db84a5233e086c28380c482d701741308a8d037e01741db85d2807f00fc066c249047621a205dc867238a05fc0e540918af615e47f840498a664cac098403f9fb202ec063809101760854114803f007600446bf8048817708a40488467212a3c9c23e8285017605ac6f3822120c102461c2803f042a081c10a803f006e15ac02e8143002201261e580bb20c2009c11080cc807f426c04880490176012c8459061058e1d943dc803f1d1a4212048cf27009202ec0489085050a05ac830822108ce42541148de681230e3c1c2404988f2426423e9085009210047934049808e012400a80c7012108567ec8063213608541e2908a842b3fcc83083c7210a00d42b583b7008a0854400827f0ec21cac213839e84ff41841e3908500c242d414484b704d712c442942298aca) (ReplayFast.packedGroup 6 0x1b41308867007201cc03d8289055a174c9a1407b84c201b403d803910ad01ee039826100724a14433806d00f60b2400184c308ee11a4094870702f501ee001826100f6130c20793390dc60a0c2a58c4480f7098403d407380da098401c82bf02d201cc03dc02905ee1114502407384c2097494280390006103c06b85ab0dc501b613080110006021a035c009077e1b6a02fc0390e3e011e00180ee8073019c2588261011a1c8c001826120fa01ec40d403584fe0b22011c261002214fa002c4ab000900760a880e08033000c2e34015839a0272006c00d005210c400680150a264a6c02285d1008e00e43d1800f003200d400e82cb15922cb40e48c3d041e05240118265060e1e743cf87df0efe09346e8816d267247c46314023841e435c0928c630236008c630805f013e2924084837b0766160c170405f86d2045a011c369014e460c3bf8358803300e43d18019001a005413b81611a4a0d4499382230372462c0118bc080730114006929b008e1c3428985d106d2006400a86a103de16dc00e8ac9187a4bb413b930718c62cb40838651023600e4632868709de43b41924039a536011c32880990d1e113410684910fba1ddc5e74019801a005437b801904a200e2023c01d18d50116014933e8073144c1b4929b0d0a00a400a8039006a01140c682f90ba21c3461e820f03de1e8c3498c6522de1e6c19286512672318a022cc6b19562f2c0cd8c4c80732b2456e819b158100d6552800f0d65008e0118029002a030c172865b0de21bf420f88230671008e006802904c5006600680290861003600a80190072010c123802300be00d40038865008e11c4113800c806b096c1239285006a011201cc04304b604f401c82e503be02d437e8259044e1a64169928480330054021825b2672091c02f80290a861774058806b000e04f401c879300324a6c16f81df08120adc15d80b9223e08f40a5866f1e7501ae00a80b10086091c011805f000e01ac432400d802a091c02f800d00d6010c12d91c5007213dc93a406b802a011c123803500be003412d933900d60074564406b8052063400a847100d609242f188390172089c891854302620eca035c029020a10d44314047802a091c01a805f001a096c03592b3007649d409280470dfa09dc12c86e9044d01ae123803500be0054006825b03d601ac13b806d00fe0b940dc81b300e501fe37e8259037606d4039c35b228e0d72036d11f224641f2035c2e105be0b1437e81b90382191c322835b04b213d44184035802a017c0118035001a096c942400d808604748b481e30dfa01ac0068383081101ae0218006806b1eac25a85d4804700a401a80230f56017400e852102f22922011c0150a4200a412d806b00460a3c9b291fc8047148400a825b03ce4ce4036827708e203c40c282e1063e1bf4014802307ce0b42036c5210052008c9b282d080d71484022c015023a077c014825b04ea02e48fe4035803a2efa014c045006a0074014404f803a2e1a022c261003a292201ac4b5008a098400e803526f207fa01ac01d04c2292421f886480672924014c43f18cd007600e802300520174439402980460054022884280470074432802905f2008c130843d195500a600e863d003a2194011c43f10c500761b18015003a12d401482f90e222b8401989fb006a2b04197868907121e943cc802315464ce40278ad704ca194407a90f7061201b45438ad9041a17348ed86f10661008e3bd801500462b742e883030ca24ce456b402380462b548c1929a806b12d401482f9003a00cc4fd8ae10f560054976827715ae19440278513006a4a6a027c125030a0ecc8ec825d02c500d60eb82f9006a2b74022870705c100d612383430b6e174401a403385f22b843d5801504c2079412d8add0a2617440198ac125da09dc56b929b065619441a18035132a055c08882c2806b1c4417c836306f22c943d287a70cde0c0c40a830d0d0e138c0358ad880670be41308add04b6144c954929a805312d400e8caf0052297c130825b1956144c2138c8f006631349548b9a806702bc1308cab0b6a1eac00a825b15be074c9768277024a4a6c44483430a66477c3478ca0805312d456f8441085206346478023808a4de200ec01d096a467c431401d803a12d4220933e803b02f402280110a7e223a00ac6b1096a112c358805d087e1322001c067003a17c42f7800305aa15b430c80450182098400885b108ee097402a805b0052192c37b867f01363a0c2e48be508d2472c11c8229002a12c40ac822b148a17d40be93590416034406a401d89720112001c04500c600742f885ef008a03041308011004600d4256806700b600a437b80030b921984019812f06d61172001c0c104c2004400e803500521bdc0118067016e17c42f785430b7a168413c809721c601c403991a903c218ac23c80030b260b2406c403580ce00d4011801d008a0edc06082610022179c0f680b702fa00a404d864b1d0617242d0801504f208ac2fa8a45012e1c440a7820b0f52207c16d8091100e1d9c027832702060342027c27104f209842d88593048a20fc1014035804600742f8826100220f642d480670bc1008e02284b100ce011402782610022030400e85ef07da1df42e4801500aa09742d080290dee2f944298289076e179c0f68035012e199401193590592))) (q (q (ReplayFast.packedGroup 6 0x140184029846a098487e4005800a00ec022803304c22864385805f0052000c12787ad0fe201249bc804280932a5c5cd833f172d0116004803304c2286401d870b00be00a412787ad0fe2228c25a81cf172d010e2148b90807700ec0218003111e179c39a853e808700ec021800304ba4de402f8033005209845308b9d195e2cfc04280a10e220902021c00326f209842848a610852324201dc261036e298421f8ca88067000c0199379007500ce1308032807709840ff4031807612cc6558c69096a2b74022803103a6053c0f887a8807700ec21f8ca48077006c52e4031894a325a012c00d25f1007e390874e8037031c018801b004a01841308193003e192463e8fb7080e0a1412b93410aee135c2a6863d0cea23ec1f7819502da057a018c2610036018431483bb018e006c032866904364be41b8856325120c8c2bd8477070a0a9c23c8231074a10e46dc40258966006e01280670062006c03082eb018900960128031818e0174030800d00ce00c48cf801a806309842e392f8804b031c012805d04c2068414080af0036079402b806100ce03140258261267218d41e883b3010248fc035402580ce0984063803b0449006e033801b004a031c22e806f25f1009602e80610ba6012200dc19300ce018402e82610036004c12b80c7001a130c99c804d0b8e1b6200dc06100ba09840638043009200c4026801b19562b746348c2b195a04641a181348037031c00d806106ce060c02e84c304c21c9412d80cb032602bc2f4805115b6319c4d28bc9194e32a461480250ca64aa43d2830318961a143438537193a0e6c8be917480a3031c00d85e900c20d9c0c180c700ba226c1bf80a900b2014402983ef18d50146028805700c230744aa8c2f1d0a14bc0ae814080b3014402b806100ba098444e8ac90a5e057415a8e8480a7194c028805700c218941f7874712fe31b4181853702ba0f0a026c183152e2e1c5cd8b97173a2db40ea8e8504be1a9c1f7403180c201240338261007600c4069403b80360efc36f808f0e6500c622180610092017401d80308093017413081bf0019010e030805d0ba500ee2c58b8d00ba098416080250f521d240e9858b0546459c5bb9339174d00c65b98b891532028c5d6401b9de606640478844801b00343d5401580720014130859710b50026018800904c2018c0028014801f11dc0004009803600e4130804900120f1c429800e803712dc0244009807201b4004801b009200d41e3800e806b09843c3843f10a1006e031801b0063019c007402b827e032200dc00904c2005601c806d0b2e00a2004c009094e0012004c00500c600141e38009001f000c130807724fe4be2004c261000a01b401c83c500061c1c0048a450bea1c4434181a5078e04440be828902ca004400783ed05f20a3c02182e505c2043409387c1022a09ec1c9856306f219441f484cd0f5201d42d787df01fe124494487c70129002601c82610bb2107c12b81bd038201cc17283ec800b017c0248089028604b404380050012051400a8f331d6200ac00186db012200c409f826100220974173801b05fe33e47eb401580f6022401c801504c21802018cf9f1dc608ec81940098012021c0018035007e000c0438049028600d404a807b00be223400a8003010e00c494440358092050c02f800900f600e4130825d01120132018c049006204fc0a2838300761ba462240318092050c02f8009010e01ec00185e70ab2065404a857b007e19bc44682a90b1a00544018809184e119c42040098092014c00480f9000a0984008804904ba002400dc147027e051405682e7061e0392004c08700f6000c23d800900be0efc0144015800a021c02482610022000c00a801b05720af404a813f028a016412e8069068211a443d401b802a02240438003003600d404a401b8216012200ac089051200140438049025a000c0738015047600c436d8035057240cc067847b003500d612e8034806301ec16387650e8600541448049025a022c076401581120a24043807b009204b400180151d820654018847b1d7a03cc2348ebe8063039c1448ec5027219bc0b98ebe802b000c04384d500f600c40448005064e01242f380970af60e9400a82b91e4e024406640158512039c162847b0029025e001808709aa01ec6eb87650e8600c40448289000a012409686db012248c4771409183e60c3c0cf8310802b375c3b0872b0ec61e5c3b287430ebe1e0c2e5812d0bce15ec2c68671002a3b7c07984691dc1005601880cf01d60b343b583db04da0bec05281c30f4a0052026c0350c010016024800310860124043807b0072000c130826f00be00a43008143057e0b240f9847b0622004c1298005009902260248003108501ee03d80878072061c145407f80062af203dc049028a00e4145807b009201cc03f87930a86021c0dc81c10621021e1c18c4480ff12ac024407b84ae01ce00186d8809301241308073238a012c049806d007211e43c0847d042e1172024c26100e64714025809300da00e400180490db21e0442a404984c201cc8e2825d250a00e4024828a80e701b4130803910ae098403981eb00da00e400184c300f6117423392b30e0e4ac203dc03904c2000c03981eb00fe1b64193807a80ff098403981eb04ba4a140018c450a6614ec91490aa80f7138c2cb87b080e7) (ReplayFast.packedGroup 6 0x6c40008253000a19a4020801703e6037c17286f1002200b4384852a800300841298001001e000c89182270a9600ac0028669016e02740168287000e00fc0bf80a2800f00d423b847b0809000e007800100420c5c12a8253000a19a401a834f02ae0c3c00d835300060c440038015005a02ec0708033001600e2007c001004212d40f080b7013a007c1a78157061e000c05d800f00ed007e014803080030954129801f00060d7c6ee8315017e0d5c00480010622087413e8641015d007e0108253000a19a400f86f1007a1abc113831106a20c3c00d801505c214a4252833a807b08741ae80090085007e010831704aa038400f85ad043a1a041ae80090515007e0228021062e09540708289007a094c00286690d5e021418891d9015a007c1c7801301221dc2022c021006a14ec113830f259e191c23e803e800b011c0024007816e02d4003402180f201f2005c03500062a9c00f838f0042071430f4005800a011421d800a808b10e4002c043096601142208004808f12cc0214041857e05a4001403f858a000400140358132002400c401d896a010a001c041003a12c40018004805b009c2e9401d8882010400184b100b9002600e85090a0a0024055821a8013141400e802d0e3a1424004401d81421c7405380230ac220e485f91d90d2616b400e402d806a008c0168560806b12c4018402d8e3a0ca438e84fb006a1b1c01640358c1a1c7427d852b036a0e1c1a89123096212940188035083e05dc01140358bc6008a016c6931bb1009e02383c70962026401f92f9005a0a24013402d8132086c0248040804f011c1e38323078a4a241db8407006a013444c802d0ebe1ca46e9802717a101361fb83f5218e0dbc7894049a51211e423b8220808f016400f8055006e02ac039806321c601c41e2806f012e00fc0f084ad067612f4040805900920f1c02387f303520132023c52b0de21bcc023405980aa01241e280ab00de1ed404b80e90a0e00fa024c0c30031000e0018048809b000c02640578006034a029c0030465011e00180b08063000c01840438006026a020c003012900fe00180868077000c241403980060e5a014c00300d9008e0018060802b000c392400b8006010a004c47b0539000e00180090155000e0018015078e41f400a8063001200e41e2805500b6002c011807500060974299822b0422022436c8703096e020a011c0290e360f54011804680531c6c03f8041096e018c01d871b00fe00a40018039013e1b6400f90bb0f5d00ee38d807f00820f5403580b3071601a4133871b00fe00a401d80030db200fc337803901150106258822a8077000c00480390156005401d800b2176000c36d822a807708b40a68167026d007e033804100be3e9c029806500f6012c051820702663ba436f8733046e026488f90391c12007c0ce803b0032015c02c80c080f7017c029806521c63ba4399873b04e1014e02f807b023d0106033805f002a019c02f864900ce412c02080d30b16111c25980528083019c825805f1f4e0804063804100964114064875f0e52200420380a8819307ec09d8ee9012604ca063c0672096017c25a8fe91f4e08041038ee905b207ec3af8729152e02a4028840703a2374c2b984a5172503162c5844700a502a606982251635017e825805f209a17ac1db8fa704023fa41cf83fd100e3ba43b3803701021b9c09d88490f22369c099405f80be0064054805901561172061c0990a1202aa05ec0812501004609f80108167000c0b840a9800602f2011c0030045029602580c680eb000c0d2406980061c1a02fc4bd01310166284809880af000c0348067014a04cc02b80750201015e001805f00ae129402c40698466111c034405f80be111c5f74057955e111c02b4059947207743f087a9103e069c223837700b1029e0018099096200c60628030814b004c02580a6814312c404cc09900060f1406180868133000c04d407d80fa02a203ac3bf007500d61e291d8801712e401a80670016000c9bc8075098a02643f987090191026623b84e301561fcc2808709055a1edc3718bb5109100d6033800b006a11dc1e280030bb2223c03a90cf04ae02cc00487c101c609ba01ac00326f2131401a92f88017000c2ec800b00b60f1405280090132436410d4075800601d423c8155043501d62ec800b26fe028403a404d81a6110404740318062058c213804c809310ec21c80488037006c0ad40c9803609aa056c01b01b5004600880ac818f006c6c440078022001a062c01b1105023600d808c8177006c05d40c380360e9a060c01b02a502fe00d816a817b006c0d540938036024a05bc01b03d502d600d83ca8163006c1d140af8022048a054c01b0721029e00d8d7e814b006c0c540a380364712050c01101f9027e00d8852813b006c433409b803621ca04cc01110fd025e0088212812b006c307409180361572047c01b10a1022e00d8a44811300441eb40878036188a042c0110cc1020600d928680ef00441824075803645c2039c0110aa901be00d926480db006c9b2406b8022151a034c01b1409019600d928480c3006c131405f803628b202ec01b145d016600d8a3280af006c4fa405380362882028c01b1431013600d8a568093006c51b40458036297a021c01b14fd004600d801080773e9c158904e806718840cb81c6800b)) (q (ReplayFast.packedGroup 3 0x31402b400380063eb2002c0270039000e013819100ce0074023800300021e2c00240038016042c005847d004e000c004800b0146024c02580190966004c012400b804e019c02184b5008612cc00480190ac60a24046802f03fa1d7c2e580010016085c97c400b8046091c046800900320b2c191820506e1001e223808e800b00d497c4003804e010a000c023006220e40008003000e024c0a18004800f094c001800100820c6c18c8311000a00dc05e4005800a19a401a8269029600342c5803b08e2014a001c0010042094c11385430a96002c02080030622027414393390f26001a005c0a5000f02e401840038372) (ReplayFast.packedGroup 1 0xa009c000805700062e1c0288a9703a6011c027838d0f521d248b38b9326720a8c5b640038002015c0048003008e001a004c0470002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26062 : (runProg 6 (evenMask 217) (s26062,get4 s26062 0) p26062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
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
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h68 h82 h84 h86 h88 h96 h102 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R Z7430 u92 92),(R u1 Z3 1)⟩,⟨Z934,Z4747,Z934,Z934⟩,⟨(R u38 Z1942 38),Z5561,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2930 49),(R Z6490 u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4044,(R Z7766 u116 116),(R u65 Z239 65)⟩,⟨Z1283,(R Z4905 u86 86),Z1283,Z1283⟩,⟨(R u106 Z2179 106),(R Z5749 u96 96),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u108 Z3109 108),(R Z6703 u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z496,(R Z4290 u86 86),Z496,Z496⟩,⟨Z1452,(R Z5078 u86 86),Z1452,Z1452⟩,⟨(R u106 Z2381 106),(R Z6054 u92 92),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3261 127),Z6990,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z711,(R Z4516 u96 96),Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5360 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6202 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,(R Z7171 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R Z7486 u116 116),(R u65 Z30 65)⟩,⟨(R Z1070 u86 86),(R Z4797 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2029,(R Z5604 u96 96),Z2029,Z2029⟩,⟨Z2987,Z6540,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z309 15),Z4092,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1300,(R Z4955 u96 96),Z1300,Z1300⟩,⟨Z2235,Z5781,Z2235,Z2235⟩,⟨Z3177,(R Z6902 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),Z4338,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,Z5125,Z1496,Z1496⟩,⟨Z2454,(R Z6091 u116 116),Z2454,Z2454⟩,⟨(R u127 Z3296 127),Z7032,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4570,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1787,(R Z5394 u86 86),Z1787,Z1787⟩,⟨(R u113 Z2732 113),(R Z6234 u83 83),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3595,(R Z7225 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3886,(R Z7641 u92 92),Z88⟩,⟨(R Z1098 u24 24),Z4836,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5659 u96 96),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u106 Z3008 106),Z6572,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u88 Z382 88),Z4140,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1336 u82 82) u92 92),Z4992,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u108 Z2288 108),Z5836,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3217,(R (R Z6929 u83 83) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u68 Z602 68),Z4402,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1514,Z5169,Z1514,Z1514⟩,⟨(R u113 Z2529 113),Z6125,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,Z7096,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),Z4644,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 Z1846 108),(R Z5460 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2800 u102 102),Z6298,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3647,(R Z7253 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4002,(R Z7687 u92 92),(R u84 (R u68 Z186 68) 84)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4867,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2116 106),(R Z5709 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3057 127),Z6660,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4184,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5020,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2347,Z5879,Z2347,Z2347⟩,⟨(R u63 Z3237 63),Z6965,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4466,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1553,(R Z5330 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2546 49),Z6163,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3489,Z7126,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z788 79),Z4712,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5520,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u127 Z2850 127),Z6411,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3722,(R Z7297 u83 83),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,Z7434,(R u1 Z18 1)⟩,⟨(R Z941 u20 20),Z4756,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1978 40),Z5574,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2946 113),Z6510,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4058 u86 86),Z7792,(R u38 Z263 38)⟩,⟨Z1288,Z4917,Z1288,Z1288⟩,⟨(R u106 Z2187 106),Z5763,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3128 63),Z6710,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4298 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1469,(R Z5086 u86 86),Z1469,Z1469⟩,⟨Z2390,Z6063,Z2390,Z2390⟩,⟨(R u63 Z3267 63),Z6997,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z715,(R Z4536 u96 96),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5369 u86 86) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2658,(R Z6211 u82 82),Z2658,Z2658⟩,⟨Z3560,(R (R Z7190 u82 82) u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7587,Z35⟩,⟨Z1075,Z4811,Z1075,Z1075⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5613,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2992,Z6554,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z328 79),Z4108,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1304,(R Z4968 u96 96),Z1304,Z1304⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5785,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3198,(R Z6908 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z557 79),Z4356,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1501,Z5136,Z1501,Z1501⟩,⟨(R u108 Z2499 108),Z6096,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3318,(R Z7038 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z736 15),Z4578,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1798,(R Z5408 u86 86),Z1798,Z1798⟩,⟨(R u113 Z2743 113),(R Z6250 u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,(R (R Z7229 u82 82) u92 92),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3934,(R Z7648 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1141,(R Z4849 u96 96),Z1141,Z1141⟩,⟨(R u40 Z2050 40),Z5666,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3013,Z6596,Z3013,Z3013⟩⟩,⟨⟨(R u88 Z393 88),(R Z4148 u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5002 u96 96),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2314,Z5856,Z2314,Z2314⟩,⟨Z3222,(R Z6934 u92 92),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z621 15),Z4410,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1518,Z5184,Z1518,Z1518⟩,⟨(R u113 Z2533 113),Z6132,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3434,(R Z7107 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z759 15),Z4678,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1873 38),Z5469,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6307,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3663,(R (R Z7262 u82 82) u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4012,(R Z7694 u116 116),(R u1 Z200 1)⟩,⟨Z1247,Z4881,Z1247,Z1247⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5714 u96 96),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3071,Z6668,Z3071,Z3071⟩⟩,⟨⟨Z471,(R Z4258 u86 86),Z471,Z471⟩,⟨Z1397,Z5034,Z1397,Z1397⟩,⟨Z2352,Z5915,Z2352,Z2352⟩,⟨(R u63 Z3243 63),(R Z6972 u92 92),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨Z688,Z4482,Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5340 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),Z6168,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3498,(R Z7134 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z811,Z4720,Z811,Z811⟩,⟨(R u38 Z1930 38),(R Z5532 u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u40 Z2865 40),Z6436,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3756,(R (R Z7333 u83 83) u92 92),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R Z7450 u116 116),(R u65 Z22 65)⟩,⟨Z1027,Z4762,Z1027,Z1027⟩,⟨Z1990,Z5582,Z1990,Z1990⟩,⟨(R u113 Z2955 113),(R Z6522 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z294 u86 86),Z4068,(R Z7815 u116 116),(R Z294 u86 86)⟩,⟨Z1292,(R Z4939 u86 86),Z1292,Z1292⟩,⟨(R Z2212 u44 44),Z5767,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3152 127),Z6886,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4306 u86 86),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1479,Z5103,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6071,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7006 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z719,(R Z4544 u96 96),Z719,Z719⟩,⟨(R Z1736 u42 42),(R Z5374 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2671 u20 20),(R (R Z6222 u82 82) u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3575,(R Z7196 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,Z7629,(R u1 Z43 1)⟩,⟨Z1084,Z4818,Z1084,Z1084⟩,⟨(R u40 Z2038 40),Z5628,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2998,(R Z6559 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z340 79),Z4118,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1308,Z4977,Z1308,Z1308⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5823,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3202,(R (R Z6914 u82 82) u116 116),Z3202,Z3202⟩⟩,⟨⟨Z577,Z4366,Z577,Z577⟩,⟨Z1505,(R Z5145 u96 96),Z1505,Z1505⟩,⟨(R u49 Z2511 49),(R Z6103 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3328,(R Z7043 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z742 79),Z4588,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,(R Z5415 u86 86),Z1814,Z1814⟩,⟨Z2753,(R Z6262 u83 83),Z2753,Z2753⟩,⟨Z3620,(R (R Z7237 u82 82) u92 92),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3978,(R Z7656 u92 92),(R u84 (R u68 Z173 68) 84)⟩,⟨(R Z1154 u24 24),(R Z4856 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),Z5683,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6619 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4160,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1349,(R Z5010 u96 96),Z1349,Z1349⟩,⟨Z2329,Z5860,Z2329,Z2329⟩,⟨Z3226,Z6938,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z634 15),(R Z4426 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1533,Z5190,Z1533,Z1533⟩,⟨(R u113 Z2537 113),Z6146,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,(R Z7116 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z763 15),Z4692,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,Z5503,Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6326,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3697,(R Z7281 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4028,Z7710,(R u65 Z221 65)⟩,⟨Z1259,Z4891,Z1259,Z1259⟩,⟨(R u106 Z2170 106),(R Z5729 u96 96),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3089,(R Z6691 u116 116),Z3089,Z3089⟩⟩,⟨⟨(R Z484 u42 42),(R Z4263 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1404,Z5047,Z1404,Z1404⟩,⟨(R u38 Z2362 38),Z6031,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3249 127),(R Z6978 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z692,Z4498,Z692,Z692⟩,⟨Z1625,(R Z5347 u86 86),Z1625,Z1625⟩,⟨(R u113 Z2575 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3517,Z7144,Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4732,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1934 38),(R Z5540 u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u88 Z2900 88),(R Z6450 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3762,(R Z7369 u83 83),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3849,Z7464,(R u65 Z26 65)⟩,⟨Z1046,(R Z4789 u86 86),Z1046,Z1046⟩,⟨(R Z2024 u104 104),Z5594,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,Z6535,Z2965,Z2965⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4078 u96 96),Z7851,(R (R Z298 u86 86) u102 102)⟩,⟨Z1296,(R Z4948 u86 86),Z1296,Z1296⟩,⟨(R u108 Z2223 108),Z5777,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3163 127),Z6897,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4314,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1490,(R Z5116 u96 96),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6086,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3291 127),Z7014,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z723,(R Z4551 u96 96),Z723,Z723⟩,⟨Z1770,(R Z5379 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2707 49),(R Z6228 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,(R Z7201 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R Z7633 u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1094,Z4824,Z1094,Z1094⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5648,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z3004,Z6564,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z346 79),Z4130,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1321,Z4987,Z1321,Z1321⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5832,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3211,(R (R Z6920 u83 83) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4380 u96 96),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨Z1510,Z5152,Z1510,Z1510⟩,⟨(R u113 Z2525 113),Z6112,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,(R Z7067 u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z747 79),Z4634,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1819 40),(R Z5432 u96 96),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u38 Z2769 38),(R (R Z6282 u83 83) u116 116),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3639,(R Z7246 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3990,(R (R Z7682 u92 92) u116 116),(R u84 (R u68 Z181 68) 84)⟩,⟨(R Z1181 u83 83),Z4863,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2109,Z5702,Z2109,Z2109⟩,⟨(R u127 Z3049 127),Z6626,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4176,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,Z5016,Z1364,Z1364⟩,⟨Z2342,Z5865,Z2342,Z2342⟩,⟨(R u63 Z3232 63),Z6945,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4452,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5316 u86 86) u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2542 49),Z6156,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3464,Z7120,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z767 15),Z4704,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1920 u102 102),Z5511,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),Z6346,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3706,(R Z7292 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4036,Z7744,(R u65 Z232 65)⟩,⟨Z1264,Z4896,Z1264,Z1264⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5740 u96 96),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z3095 u44 44),Z6698,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4274 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1413,(R Z5074 u86 86),Z1413,Z1413⟩,⟨(R u106 Z2375 106),Z6042,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3254 127),Z6982,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z703,Z4508,Z703,Z703⟩,⟨(R Z1630 u24 24),(R Z5351 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6195 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3531,Z7159,Z3531,Z3531⟩⟩,⟨⟨(R Z886 u20 20),(R Z4740 u96 96),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5547,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u49 Z2920 49),(R Z6470 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3771,Z7419,Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R (R Z7431 u92 92) u116 116),(R u1 Z5 1)⟩,⟨Z935,Z4748,Z935,Z935⟩,⟨(R u38 Z1943 38),Z5562,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2932 49),(R Z6492 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z247,Z4046,(R Z7767 u116 116),Z247⟩,⟨Z1285,Z4908,Z1285,Z1285⟩,⟨(R u106 Z2180 106),(R Z5750 u96 96),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6704 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z497,(R Z4292 u86 86),Z497,Z497⟩,⟨Z1464,(R Z5082 u86 86),Z1464,Z1464⟩,⟨Z2384,Z6058,Z2384,Z2384⟩,⟨(R u127 Z3263 127),Z6991,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z712,(R Z4522 u96 96),Z712,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5361 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6203 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,Z7172,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R Z7567 u92 92),(R u65 Z31 65)⟩,⟨(R Z1071 u86 86),(R Z4798 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z5605 u96 96),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R Z2989 u42 42),Z6546,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z314 15),Z4098,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1301,Z4956,Z1301,Z1301⟩,⟨Z2241,Z5782,Z2241,Z2241⟩,⟨Z3194,(R (R Z6905 u82 82) u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z551 79),Z4346,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,Z5128,Z1497,Z1497⟩,⟨(R Z2477 u44 44),(R Z6092 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3298 127),Z7033,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4572,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,(R Z5404 u86 86),Z1788,Z1788⟩,⟨(R u113 Z2733 113),(R Z6235 u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R Z7226 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3895,(R Z7642 u92 92),(R u1 Z102 1)⟩,⟨(R Z1100 u24 24),(R Z4838 u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 Z2047 40),(R Z5660 u96 96),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3009,Z6587,Z3009,Z3009⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4142,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨(R Z1337 u92 92),Z4997,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 Z2293 108),Z5853,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3218,(R Z6930 u83 83),Z3218,Z3218⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4404,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨Z1515,Z5178,Z1515,Z1515⟩,⟨(R u113 Z2530 113),Z6126,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,Z7103,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z754 79),Z4646,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u68 Z1848 68),(R Z5462 u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2801 u86 86),Z6299,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3649,(R (R Z7254 u82 82) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R Z4006 u96 96),Z7688,(R u84 (R u68 Z187 68) 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4877,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2135,(R Z5711 u96 96),Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z6662 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4186,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1390 u92 92),Z5030,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2348,(R Z5887 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3238 63),(R Z6968 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4468,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5336 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),Z6164,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,Z7127,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z791 79),Z4714,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5521 u96 96),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u127 Z2852 127),Z6412,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3724,(R Z7305 u83 83),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,Z7440,(R u65 Z19 65)⟩,⟨Z943,(R Z4757 u96 96),Z943,Z943⟩,⟨(R u40 Z1983 40),Z5577,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2947 113),Z6518,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4060 u86 86),Z7796,(R u38 Z267 38)⟩,⟨Z1289,Z4918,Z1289,Z1289⟩,⟨Z2189,Z5764,Z2189,Z2189⟩,⟨(R u63 Z3137 63),Z6711,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4300 u86 86),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1470,Z5089,Z1470,Z1470⟩,⟨(R u106 Z2393 106),Z6064,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3268 63),(R Z6998 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z716,(R Z4538 u96 96),Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5370 u86 86) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,(R Z6218 u82 82),Z2664,Z2664⟩,⟨Z3561,(R Z7191 u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,Z7596,(R u1 Z40 1)⟩,⟨Z1081,Z4813,Z1081,Z1081⟩,⟨(R u40 Z2035 40),Z5614,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u106 Z2994 106),Z6555,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4110,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1305,Z4969,Z1305,Z1305⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5786,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3199,(R Z6909 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z562,Z4358,Z562,Z562⟩,⟨Z1502,Z5137,Z1502,Z1502⟩,⟨(R Z2504 u104 104),Z6098,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3320,(R Z7040 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z737 15),Z4580,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1808,(R Z5412 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R Z6254 u83 83),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,(R (R Z7234 u82 82) u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3950,(R (R Z7649 u92 92) u116 116),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1142,(R Z4851 u96 96),Z1142,Z1142⟩,⟨(R u40 Z2055 40),Z5668,(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨Z3018,Z6607,Z3018,Z3018⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z4150,(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1341,(R Z5004 u96 96),Z1341,Z1341⟩,⟨Z2318,Z5857,Z2318,Z2318⟩,⟨Z3223,Z6935,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z622 15),Z4418,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,Z5186,Z1519,Z1519⟩,⟨(R u113 Z2534 113),Z6138,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,(R Z7108 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z760 15),Z4680,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1879 38),Z5471,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6310,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3689,(R Z7263 u82 82),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4018,Z7695,(R u1 Z201 1)⟩,⟨Z1248,Z4882,Z1248,Z1248⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5715 u96 96),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3073,Z6670,Z3073,Z3073⟩⟩,⟨⟨Z480,(R Z4259 u86 86),Z480,Z480⟩,⟨Z1398,Z5042,Z1398,Z1398⟩,⟨(R u38 Z2356 38),(R Z5943 u116 116),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3244 63),(R Z6973 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z689,Z4490,Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5341 u86 86) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z6170 u82 82) u83 83),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3500,Z7135,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4724,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1931 38),(R Z5534 u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u40 Z2871 40),Z6442,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3758,(R (R Z7334 u83 83) u92 92),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3842,Z7451,(R u65 Z23 65)⟩,⟨Z1032,Z4767,Z1032,Z1032⟩,⟨Z2015,Z5583,Z2015,Z2015⟩,⟨(R u113 Z2956 113),(R Z6523 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4070,Z7838,(R Z295 u102 102)⟩,⟨Z1293,(R Z4940 u86 86),Z1293,Z1293⟩,⟨(R Z2214 u44 44),Z5774,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3153 127),(R Z6889 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z506,(R Z4308 u86 86),Z506,Z506⟩,⟨Z1480,(R Z5104 u96 96),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6072,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),Z7007,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z720,(R Z4546 u96 96),Z720,Z720⟩,⟨(R u106 Z1752 106),(R Z5376 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2672 u20 20),(R (R Z6223 u82 82) u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3578,(R Z7198 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3878,(R Z7630 u116 116),(R u1 Z44 1)⟩,⟨Z1085,Z4820,Z1085,Z1085⟩,⟨(R u40 Z2039 40),Z5630,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u106 Z3001 106),(R Z6560 u116 116),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z341 79),Z4120,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1311,(R Z4980 u96 96),Z1311,Z1311⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5824,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3203,(R Z6915 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4368,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1507,(R Z5146 u96 96),Z1507,Z1507⟩,⟨(R u49 Z2514 49),(R Z6104 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3366,(R (R Z7050 u82 82) u116 116),Z3366,Z3366⟩⟩,⟨⟨(R u79 Z743 79),Z4628,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1815,(R Z5416 u86 86),Z1815,Z1815⟩,⟨Z2762,(R Z6270 u83 83),Z2762,Z2762⟩,⟨Z3632,(R Z7238 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3980,(R (R Z7657 u92 92) u116 116),(R u84 (R u68 Z175 68) 84)⟩,⟨(R u88 Z1158 88),(R Z4857 u96 96),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2105 u42 42),Z5693,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3025 63),(R Z6620 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4168,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1355,(R Z5011 u96 96),Z1355,Z1355⟩,⟨Z2330,Z5861,Z2330,Z2330⟩,⟨Z3227,Z6942,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z645 79),(R Z4428 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1536,Z5191,Z1536,Z1536⟩,⟨(R u113 Z2538 113),Z6147,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,(R Z7117 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z764 15),Z4694,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1912,Z5504,Z1912,Z1912⟩,⟨(R u63 Z2826 63),Z6334,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3699,(R Z7288 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4030,(R Z7730 u116 116),(R u65 Z225 65)⟩,⟨Z1260,Z4892,Z1260,Z1260⟩,⟨(R u106 Z2172 106),(R Z5730 u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3092 u44 44),(R Z6692 u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4264 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1406,Z5051,Z1406,Z1406⟩,⟨(R u38 Z2363 38),(R Z6034 u82 82),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3250 127),(R (R Z6979 u92 92) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z694,Z4500,Z694,Z694⟩,⟨(R Z1627 u24 24),(R Z5348 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6188 u82 82) u92 92),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3519,Z7148,Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4735 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z5541 u96 96),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6454 u92 92),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3763,(R Z7397 u83 83),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,Z7466,(R u65 Z27 65)⟩,⟨Z1048,(R Z4791 u86 86),Z1048,Z1048⟩,⟨(R Z2025 u104 104),Z5596,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2966,Z6536,Z2966,Z2966⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4080 u96 96),(R Z7852 u116 116),(R (R Z299 u86 86) u102 102)⟩,⟨Z1297,(R Z4949 u86 86),Z1297,Z1297⟩,⟨(R u108 Z2224 108),Z5778,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3164 127),Z6899,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4322,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1491,Z5117,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6087,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),Z7023,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4552 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1773,(R Z5380 u86 86),Z1773,Z1773⟩,⟨(R u49 Z2719 49),(R Z6230 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,(R (R Z7215 u82 82) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R Z7635 u92 92),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1095,(R Z4827 u96 96),Z1095,Z1095⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5650,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u106 Z3005 106),Z6566,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z349,Z4132,Z349,Z349⟩,⟨Z1324,Z4988,Z1324,Z1324⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5833,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3212,(R Z6921 u83 83),Z3212,Z3212⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4390,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1511,Z5153,Z1511,Z1511⟩,⟨(R u113 Z2526 113),Z6118,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,Z7078,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),Z4636,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1821,Z5438,Z1821,Z1821⟩,⟨(R u38 Z2773 38),(R Z6286 u83 83),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3641,(R Z7247 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3994,(R Z7683 u92 92),(R u84 (R u68 Z183 68) 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4864,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2110 106),Z5703,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3050 127),Z6627,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4178,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,Z5017,Z1366,Z1366⟩,⟨Z2343,Z5867,Z2343,Z2343⟩,⟨(R u63 Z3233 63),(R Z6959 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4456,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1549 u96 96),(R Z5327 u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2543 49),(R Z6158 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,Z7122,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z768 15),Z4706,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1922 u102 102),Z5517,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6402 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3716,(R Z7294 u83 83),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4038,(R Z7745 u116 116),(R u65 Z233 65)⟩,⟨Z1265,Z4898,Z1265,Z1265⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5743 u96 96),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3096 u44 44),Z6699,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z491,(R Z4276 u86 86),Z491,Z491⟩,⟨(R Z1415 u20 20),(R Z5075 u86 86),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2377,Z6043,Z2377,Z2377⟩,⟨(R u127 Z3256 127),Z6984,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z705,Z4510,Z705,Z705⟩,⟨(R Z1631 u24 24),(R (R Z5352 u86 86) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2598 49),(R Z6196 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3536,Z7168,Z3536,Z3536⟩⟩,⟨⟨(R Z887 u20 20),Z4741,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5549,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u49 Z2921 49),(R Z6478 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3773,Z7422,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R Z7432 u92 92),(R u1 Z6 1)⟩,⟨(R Z939 u20 20),Z4749,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u38 Z1944 38),Z5563,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2940 113),Z6494,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z261,Z4048,Z7768,Z261⟩,⟨Z1286,(R Z4910 u96 96),Z1286,Z1286⟩,⟨(R u106 Z2181 106),(R Z5752 u96 96),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3124,(R Z6706 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z498 106),(R Z4294 u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1465,(R Z5084 u86 86),Z1465,Z1465⟩,⟨(R u106 Z2386 106),Z6059,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3264,Z6992,Z3264,Z3264⟩⟩,⟨⟨Z713,(R Z4524 u96 96),Z713,Z713⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5362 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6204 u82 82),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3555,(R (R Z7173 u82 82) u83 83),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R Z7576 u92 92),(R u65 Z32 65)⟩,⟨(R Z1072 u86 86),Z4805,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5606 u96 96),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R Z2990 u42 42),Z6547,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z317 15),Z4100,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1302,Z4962,Z1302,Z1302⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5783,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3195,(R Z6906 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z555 79),Z4352,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,Z5134,Z1499,Z1499⟩,⟨(R u108 Z2492 108),Z6094,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R Z3316 u96 96),(R Z7034 u116 116),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z732 15),Z4574,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1796,(R Z5405 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2738 113),(R Z6242 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R (R Z7227 u82 82) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3915,(R Z7643 u92 92),(R u1 Z104 1)⟩,⟨(R Z1102 u24 24),Z4847,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u40 Z2048 40),(R Z5661 u96 96),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u106 Z3010 106),Z6588,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u68 Z390 68),Z4144,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨(R (R Z1338 u82 82) u92 92),Z4998,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2295,Z5854,Z2295,Z2295⟩,⟨Z3220,(R Z6931 u83 83),Z3220,Z3220⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4406,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1516,Z5179,Z1516,Z1516⟩,⟨(R u113 Z2531 113),Z6130,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,Z7105,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z757 79),Z4648,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5463 u96 96),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6302 u92 92),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3651,(R Z7255 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z189 68),(R Z4008 u96 96),Z7689,(R u68 Z189 68)⟩,⟨Z1235,Z4879,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5712 u96 96),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3062 127),(R Z6663 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z455,Z4188,Z455,Z455⟩,⟨(R (R Z1392 u83 83) u92 92),Z5032,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u38 Z2350 38),(R Z5891 u83 83),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3239 63),Z6970,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z671,(R Z4470 u96 96),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5337 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),Z6166,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,Z7128,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z793 79),Z4716,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5528,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2855,Z6426,Z2855,Z2855⟩,⟨Z3733,(R Z7331 u83 83),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,Z7442,(R u65 Z20 65)⟩,⟨Z1023,Z4758,Z1023,Z1023⟩,⟨(R u40 Z1984 40),Z5580,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2952 113),Z6519,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z275,Z4062,(R Z7812 u116 116),Z275⟩,⟨Z1290,Z4919,Z1290,Z1290⟩,⟨Z2203,Z5765,Z2203,Z2203⟩,⟨(R u63 Z3140 63),Z6712,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z502,(R Z4302 u86 86),Z502,Z502⟩,⟨Z1471,Z5098,Z1471,Z1471⟩,⟨(R Z2398 u102 102),Z6067,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3269 63),Z6999,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z717,(R Z4540 u96 96),Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5371 u86 86) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2669 u20 20),(R Z6219 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3566,(R Z7192 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,Z7604,(R u1 Z41 1)⟩,⟨Z1082,(R Z4815 u96 96),Z1082,Z1082⟩,⟨(R u40 Z2036 40),Z5615,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2995,Z6556,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z334 79),Z4114,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1306,Z4975,Z1306,Z1306⟩,⟨(R u108 Z2273 108),Z5787,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3200,(R Z6911 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z565,Z4362,Z565,Z565⟩,⟨Z1503,(R Z5138 u96 96),Z1503,Z1503⟩,⟨(R u49 Z2509 49),Z6099,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R (R Z7041 u82 82) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z739 15),Z4584,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1812,(R Z5413 u86 86),Z1812,Z1812⟩,⟨(R u113 Z2745 113),(R Z6258 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3974,(R Z7650 u92 92),(R u65 Z127 65)⟩,⟨(R Z1151 u24 24),(R Z4853 u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2083,Z5670,Z2083,Z2083⟩,⟨(R u63 Z3019 63),Z6615,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z406,Z4152,Z406,Z406⟩,⟨Z1343,(R Z5008 u96 96),Z1343,Z1343⟩,⟨Z2319,Z5858,Z2319,Z2319⟩,⟨Z3224,Z6936,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z630 15),Z4420,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1520,Z5187,Z1520,Z1520⟩,⟨(R u113 Z2535 113),Z6139,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,(R Z7110 u92 92),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z761 15),Z4684,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1891,Z5484,Z1891,Z1891⟩,⟨Z2806,Z6311,Z2806,Z2806⟩,⟨Z3690,(R Z7268 u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4020,(R Z7702 u116 116),(R u1 Z213 1)⟩,⟨Z1256,Z4889,Z1256,Z1256⟩,⟨(R u106 Z2167 106),(R Z5716 u96 96),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3080,Z6671,Z3080,Z3080⟩⟩,⟨⟨(R Z482 u42 42),(R Z4260 u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1400,Z5043,Z1400,Z1400⟩,⟨(R u38 Z2357 38),Z5947,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3247 63),(R Z6974 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z690,Z4494,Z690,Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5342 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6174 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3505,Z7136,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4728,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1932 38),(R Z5538 u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2881 u24 24),Z6444,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3759,(R Z7360 u83 83),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R Z7458 u116 116),(R u65 Z24 65)⟩,⟨Z1037,(R Z4785 u86 86),Z1037,Z1037⟩,⟨Z2016,Z5584,Z2016,Z2016⟩,⟨(R u113 Z2958 113),Z6530,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4072,Z7842,(R (R Z296 u86 86) u102 102)⟩,⟨Z1294,(R (R Z4941 u86 86) u96 96),Z1294,Z1294⟩,⟨(R u108 Z2217 108),Z5775,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3154 127),Z6890,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,(R Z4310 u86 86),Z512,Z512⟩,⟨Z1481,Z5105,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6078,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),Z7012,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z721,(R Z4548 u96 96),Z721,Z721⟩,⟨(R Z1761 u102 102),(R Z5377 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2673 u20 20),(R Z6226 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3579,(R (R Z7199 u82 82) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3879,(R Z7631 u116 116),(R u1 Z45 1)⟩,⟨Z1086,Z4822,Z1086,Z1086⟩,⟨(R u40 Z2040 40),Z5638,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3002,Z6562,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z343 79),(R Z4126 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1314,Z4981,Z1314,Z1314⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5825,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3208,(R Z6916 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R Z588 u44 44),Z4374,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1508,Z5149,Z1508,Z1508⟩,⟨(R u49 Z2515 49),(R Z6106 u83 83),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3392,(R Z7051 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z744 79),Z4630,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R Z5420 u96 96),Z1817,Z1817⟩,⟨(R u38 Z2767 38),(R Z6278 u83 83),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3633,(R Z7244 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R Z3986 u86 86),(R Z7663 u92 92),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u88 Z1159 88),(R Z4858 u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2107 u42 42),Z5694,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3037 63),Z6623,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4172,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,Z5013,Z1356,Z1356⟩,⟨Z2338,Z5863,Z2338,Z2338⟩,⟨Z3228,(R Z6943 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z646 79),Z4430,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1545,(R Z5313 u86 86),Z1545,Z1545⟩,⟨(R u113 Z2540 113),Z6154,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,Z7118,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z765 15),Z4696,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1918 u102 102),Z5509,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),Z6336,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3703,(R (R Z7290 u82 82) u116 116),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4032,Z7732,(R u65 Z226 65)⟩,⟨Z1261,Z4893,Z1261,Z1261⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z5738 u96 96),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3093,Z6695,Z3093,Z3093⟩⟩,⟨⟨Z486,(R Z4266 u86 86),Z486,Z486⟩,⟨Z1407,Z5052,Z1407,Z1407⟩,⟨Z2364,(R Z6035 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3252 127),(R Z6980 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z695,Z4502,Z695,Z695⟩,⟨(R Z1628 u24 24),(R Z5349 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,(R Z6190 u82 82),Z2594,Z2594⟩,⟨Z3527,Z7150,Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4737,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5543,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2912,(R Z6455 u92 92),Z2912,Z2912⟩,⟨Z3764,(R Z7411 u92 92),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,Z7484,(R u65 Z28 65)⟩,⟨Z1064,(R Z4795 u86 86),Z1064,Z1064⟩,⟨(R Z2027 u104 104),(R Z5598 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2976,Z6538,Z2976,Z2976⟩⟩,⟨⟨Z300,Z4082,Z300,Z300⟩,⟨Z1298,(R Z4950 u86 86),Z1298,Z1298⟩,⟨(R u108 Z2225 108),Z5779,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3165 127),Z6900,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4326 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1494,Z5123,Z1494,Z1494⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6088,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),Z7025,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4560,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1774,(R Z5381 u86 86),Z1774,Z1774⟩,⟨(R u113 Z2727 113),(R Z6231 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3593,(R Z7216 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,(R Z7637 u92 92),(R u65 Z66 65)⟩,⟨Z1096,Z4828,Z1096,Z1096⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z5653 u96 96),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z3006,Z6567,Z3006,Z3006⟩⟩,⟨⟨Z353,Z4134,Z353,Z353⟩,⟨Z1333,Z4989,Z1333,Z1333⟩,⟨(R u108 Z2285 108),Z5834,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3214,(R Z6922 u83 83),Z3214,Z3214⟩⟩,⟨⟨(R u68 Z593 68),Z4392,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1512,Z5154,Z1512,Z1512⟩,⟨(R u113 Z2527 113),(R Z6122 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,Z7080,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z749 79),Z4638,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 Z1824 40),Z5439,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2781,(R Z6288 u83 83),Z2781,Z2781⟩,⟨Z3642,(R Z7248 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z3996,(R (R Z7685 u92 92) u116 116),(R u84 (R u68 Z184 68) 84)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4865,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2113 106),Z5704,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3051 127),Z6658,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4180,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,Z5018,Z1383,Z1383⟩,⟨Z2344,Z5869,Z2344,Z2344⟩,⟨(R u63 Z3234 63),Z6960,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4462,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5328 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2544 49),(R Z6159 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,Z7124,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z785 79),Z4708,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1923,Z5518,Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6406,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3718,(R (R Z7295 u83 83) u92 92),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4040,Z7746,(R u65 Z237 65)⟩,⟨Z1267,Z4899,Z1267,Z1267⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5747 u96 96),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3097 u44 44),Z6700,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4282 u86 86),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1418 u20 20),(R Z5076 u86 86),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2378,Z6050,Z2378,Z2378⟩,⟨(R u127 Z3257 127),Z6988,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,Z4512,Z708,Z708⟩,⟨Z1659,(R Z5353 u86 86),Z1659,Z1659⟩,⟨(R u49 Z2609 49),(R Z6198 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3538,Z7169,Z3538,Z3538⟩⟩,⟨⟨(R Z888 u20 20),Z4743,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5550,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u49 Z2926 49),(R Z6480 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3774,(R Z7423 u92 92),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R Z7433 u92 92),(R u1 Z9 1)⟩,⟨(R Z940 u20 20),(R Z4752 u86 86),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z5573,Z1977,Z1977⟩,⟨(R u113 Z2943 113),Z6495,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4052,Z7772,(R u38 Z262 38)⟩,⟨Z1287,Z4911,Z1287,Z1287⟩,⟨(R u106 Z2182 106),Z5762,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3127 63),(R Z6707 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z499,(R Z4296 u86 86),Z499,Z499⟩,⟨Z1468,(R Z5085 u86 86),Z1468,Z1468⟩,⟨(R u106 Z2387 106),Z6062,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3265 63),Z6993,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z714,(R Z4534 u96 96),Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5363 u86 86) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,(R Z6210 u82 82),Z2652,Z2652⟩,⟨Z3559,(R (R Z7186 u82 82) u83 83),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R Z7577 u92 92),(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),Z4809,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5607 u96 96),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R Z2991 u42 42),Z6548,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z4104,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1303,Z4966,Z1303,Z1303⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5784,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3196,(R Z6907 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z556 79),Z4354,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,Z5135,Z1500,Z1500⟩,⟨(R u108 Z2493 108),Z6095,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3317,Z7036,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z734 15),Z4576,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1797,(R Z5406 u86 86),Z1797,Z1797⟩,⟨(R u113 Z2739 113),(R (R Z6246 u83 83) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,(R (R Z7228 u82 82) u92 92),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3922,(R Z7644 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1129,Z4848,Z1129,Z1129⟩,⟨(R u40 Z2049 40),(R Z5662 u96 96),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u106 Z3011 106),(R Z6591 u116 116),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4146 u96 96),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨(R Z1339 u82 82),Z5001,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2300,Z5855,Z2300,Z2300⟩,⟨Z3221,Z6933,Z3221,Z3221⟩⟩,⟨⟨Z618,Z4408,Z618,Z618⟩,⟨Z1517,Z5183,Z1517,Z1517⟩,⟨(R u113 Z2532 113),Z6131,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,Z7106,Z3432,Z3432⟩⟩,⟨⟨Z758,Z4676,Z758,Z758⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5465,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6303 u92 92),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3661,(R Z7256 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z194,Z4010,Z7693,Z194⟩,⟨Z1236,Z4880,Z1236,Z1236⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5713 u96 96),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3063 127),Z6667,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z459,(R Z4254 u86 86),Z459,Z459⟩,⟨Z1395,Z5033,Z1395,Z1395⟩,⟨Z2351,Z5911,Z2351,Z2351⟩,⟨(R u63 Z3242 63),(R Z6971 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z682,Z4474,Z682,Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5339 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),Z6167,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,Z7133,Z3496,Z3496⟩⟩,⟨⟨(R Z810 u96 96),Z4718,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u38 Z1929 38),Z5531,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2859,Z6434,Z2859,Z2859⟩,⟨Z3739,(R (R Z7332 u83 83) u92 92),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7444,(R u65 Z21 65)⟩,⟨Z1025,Z4760,Z1025,Z1025⟩,⟨Z1989,Z5581,Z1989,Z1989⟩,⟨(R u113 Z2953 113),Z6520,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z284,Z4064,Z7813,Z284⟩,⟨Z1291,(R Z4938 u86 86),Z1291,Z1291⟩,⟨Z2204,Z5766,Z2204,Z2204⟩,⟨(R u127 Z3151 127),(R Z6884 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4304 u86 86),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1478,Z5102,Z1478,Z1478⟩,⟨Z2401,Z6070,Z2401,Z2401⟩,⟨(R u63 Z3270 63),Z7000,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z718,(R Z4542 u96 96),Z718,Z718⟩,⟨Z1712,(R (R Z5372 u86 86) u96 96),Z1712,Z1712⟩,⟨(R Z2670 u20 20),(R Z6220 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3572,(R Z7193 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,Z7611,(R u1 Z42 1)⟩,⟨Z1083,Z4816,Z1083,Z1083⟩,⟨(R u40 Z2037 40),Z5616,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 Z2997 106),(R Z6558 u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z335 79),Z4116,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1307,Z4976,Z1307,Z1307⟩,⟨(R u108 Z2274 108),Z5788,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3201,(R Z6913 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z568,Z4364,Z568,Z568⟩,⟨Z1504,(R Z5144 u96 96),Z1504,Z1504⟩,⟨(R u49 Z2510 49),(R Z6102 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,(R Z7042 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),Z4586,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1813,(R Z5414 u86 86),Z1813,Z1813⟩,⟨Z2750,(R Z6260 u83 83),Z2750,Z2750⟩,⟨Z3619,(R (R Z7236 u82 82) u92 92),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3976,(R Z7651 u92 92),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R Z4855 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2095,Z5671,Z2095,Z2095⟩,⟨(R u63 Z3023 63),Z6616,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4158,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,(R Z5009 u96 96),Z1344,Z1344⟩,⟨Z2326,Z5859,Z2326,Z2326⟩,⟨Z3225,Z6937,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z632 15),Z4422,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1532,Z5189,Z1532,Z1532⟩,⟨(R u113 Z2536 113),Z6140,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,(R Z7114 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z762 15),Z4688,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,Z5495,Z1897,Z1897⟩,⟨(R u63 Z2814 63),Z6312,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3694,(R Z7270 u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z218,Z4026,Z7708,Z218⟩,⟨Z1257,Z4890,Z1257,Z1257⟩,⟨(R u106 Z2168 106),(R Z5728 u96 96),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3086,(R Z6690 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R Z483 u42 42),(R Z4262 u86 86),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1401,Z5044,Z1401,Z1401⟩,⟨Z2358,Z6030,Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R Z6976 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z691,Z4496,Z691,Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5346 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2573 113),(R Z6182 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3506,(R Z7142 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4730,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1933 38),(R Z5539 u96 96),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u88 Z2889 88),Z6446,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3760,(R (R Z7367 u83 83) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,Z7459,(R u65 Z25 65)⟩,⟨Z1038,(R (R Z4788 u86 86) u96 96),Z1038,Z1038⟩,⟨Z2019,(R Z5587 u96 96),Z2019,Z2019⟩,⟨Z2961,Z6534,Z2961,Z2961⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4074,(R Z7849 u116 116),(R (R Z297 u86 86) u102 102)⟩,⟨Z1295,(R Z4942 u86 86),Z1295,Z1295⟩,⟨(R u108 Z2219 108),Z5776,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3162 127),Z6891,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4312 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1482,Z5111,Z1482,Z1482⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6079,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7013 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z722,(R Z4550 u96 96),Z722,Z722⟩,⟨Z1765,(R Z5378 u86 86),Z1765,Z1765⟩,⟨Z2700,(R Z6227 u82 82),Z2700,Z2700⟩,⟨Z3585,(R Z7200 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,Z7632,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1093,Z4823,Z1093,Z1093⟩,⟨(R u40 (R u38 Z2041 38) 40),Z5643,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u106 Z3003 106),Z6563,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4128 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1320,Z4983,Z1320,Z1320⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5828,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3210,(R Z6917 u83 83),Z3210,Z3210⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4378 u96 96),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1509,Z5151,Z1509,Z1509⟩,⟨(R u49 Z2524 49),Z6110,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,(R Z7052 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z745 79),Z4632,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,Z5427,Z1818,Z1818⟩,⟨Z2768,(R Z6280 u83 83),Z2768,Z2768⟩,⟨Z3637,(R (R Z7245 u82 82) u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R Z3988 u86 86),(R Z7665 u92 92),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1171,Z4860,Z1171,Z1171⟩,⟨(R Z2108 u42 42),Z5698,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3045 127),Z6624,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4174,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1361,Z5015,Z1361,Z1361⟩,⟨Z2341,Z5864,Z2341,Z2341⟩,⟨Z3229,Z6944,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z647 79),Z4448,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5314 u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2541,Z6155,Z2541,Z2541⟩,⟨Z3462,Z7119,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z766 15),Z4700,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1919 u102 102),(R Z5510 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),Z6344,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3704,(R (R Z7291 u82 82) u116 116),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4034,Z7739,(R u65 Z227 65)⟩,⟨Z1262,Z4894,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5739 u96 96),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3094 u44 44),Z6696,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z488,(R (R Z4270 u86 86) u96 96),Z488,Z488⟩,⟨Z1410,Z5054,Z1410,Z1410⟩,⟨(R u38 Z2368 38),(R Z6038 u83 83),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3253 127),(R Z6981 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,Z4506,Z702,Z702⟩,⟨Z1629,(R Z5350 u86 86),Z1629,Z1629⟩,⟨(R u49 Z2595 49),(R Z6194 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3528,Z7151,Z3528,Z3528⟩⟩,⟨⟨(R Z885 u20 20),Z4738,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5546,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u49 Z2917 49),(R Z6456 u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3765,Z7412,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,Z7485,(R u65 Z29 65)⟩,⟨Z1065,(R Z4796 u86 86),Z1065,Z1065⟩,⟨(R Z2028 u104 104),(R Z5600 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2978,Z6539,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z308 15),Z4084,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1299,(R Z4951 u86 86),Z1299,Z1299⟩,⟨Z2230,Z5780,Z2230,Z2230⟩,⟨(R u127 Z3166 127),(R (R Z6901 u82 82) u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4330,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1495,Z5124,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6090 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7031 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4568,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1786,(R Z5393 u86 86),Z1786,Z1786⟩,⟨(R u113 Z2731 113),(R Z6232 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3594,(R (R Z7224 u82 82) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R Z7639 u92 92),(R u65 Z68 65)⟩,⟨(R Z1097 u24 24),Z4830,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z5658 u96 96),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u106 Z3007 106),Z6568,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z4136,(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4991 u96 96),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u108 Z2287 108),Z5835,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3216,(R Z6926 u83 83),Z3216,Z3216⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4400,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨Z1513,Z5156,Z1513,Z1513⟩,⟨(R u113 Z2528 113),(R Z6124 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3412,(R Z7095 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z750 79),Z4640,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1830 40),(R Z5454 u96 96),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2790,(R Z6290 u83 83),Z2790,Z2790⟩,⟨Z3644,(R Z7249 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3998,(R (R Z7686 u92 92) u116 116),(R u68 Z185 68)⟩,⟨(R u88 Z1218 88),Z4866,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2115 106),Z5707,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3056 127),Z6659,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4182,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1388 u83 83) u92 92),Z5019,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2345,Z5870,Z2345,Z2345⟩,⟨(R u63 Z3235 63),Z6961,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4464,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z5329 u86 86) u96 96),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2545 49),Z6162,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,(R Z7125 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z786 79),Z4710,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5519,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u127 Z2849 127),Z6410,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3719,(R Z7296 u83 83),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4042,Z7764,(R u65 Z238 65)⟩,⟨Z1282,Z4901,Z1282,Z1282⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5748 u96 96),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u108 Z3100 108),(R Z6702 u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4284 u86 86),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1447,(R (R Z5077 u86 86) u96 96),Z1447,Z1447⟩,⟨(R u106 Z2380 106),Z6051,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3259 127),(R Z6989 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z709,(R Z4514 u96 96),Z709,Z709⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5359 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6199 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3540,(R Z7170 u116 116),Z3540,Z3540⟩⟩,⟨⟨Z889,Z4745,Z889,Z889⟩,⟨(R u38 Z1941 38),Z5560,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2927 49),(R (R Z6483 u92 92) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3793,(R Z7424 u92 92),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26062 ok26062)
