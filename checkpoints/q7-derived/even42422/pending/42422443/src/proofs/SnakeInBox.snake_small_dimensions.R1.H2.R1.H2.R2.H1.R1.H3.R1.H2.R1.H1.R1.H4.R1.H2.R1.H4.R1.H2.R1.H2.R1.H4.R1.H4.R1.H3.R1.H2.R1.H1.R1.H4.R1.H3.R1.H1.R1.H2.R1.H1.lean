import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s37705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227913) (lf 1062942977795948586) (lf 57349)) (node (lf 10805813397) (lf 8855301930079440338968) (lf 10805813397) (lf 10805813397)) (node (lf 58829979639883) (lf 909832137216704520) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175145189) (lf 1098999268176199772) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731907719) (lf 3506497) (lf 9003074055346641010738) (lf 9731907719)) (node (lf 12282290311) (lf 123156980039726) (lf 12282290311) (lf 12282290311)) (node (lf 51132995624981) (lf 122605479264276) (lf 51132995624981) (lf 51132995624981)) (node (lf 62129722499121) (lf 1098953083654373384) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44533509398541) (lf 3408241) (lf 44533509398541) (lf 44533509398541)) (node (lf 62125695688721) (lf 116560447045686) (lf 62125695688721) (lf 62125695688721)) (node (lf 67626072694811) (lf 1099000915765919782) (lf 67626072694811) (lf 67626072694811)) (node (lf 16577781975) (lf 9002920912068589207564) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 7600923328666862616592) (lf 14429642887) (lf 14429642887)) (node (lf 16845856939) (lf 131956428636256) (lf 16845856939) (lf 16845856939)) (node (lf 876647) (lf 990896933730746424) (lf 876647) (lf 876647)) (node (lf 16980599021) (lf 828752495148138532) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 990889780730806320) (lf 1409359877)) (node (lf 1319063) (lf 8265105198911463276568) (lf 1319063) (lf 1319063)) (node (lf 44535523139655) (lf 860277698176778252) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040960235) (lf 9002641686692668473352) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885902347) (lf 3244363) (lf 9003074058645175894072) (lf 2885902347)) (node (lf 1044936279761125512) (lf 136351656640566) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 121510330785941) (lf 1004396186398179364) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852679251) (lf 7453151215494289850380) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570224147) (lf 3539321) (lf 5570224147) (lf 5570224147)) (node (lf 133053122240658) (lf 136351925076026) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725987057755) (lf 1062954526829281322) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775554745) (lf 738671708118220820) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10268893333) (lf 8043708236831480463376) (lf 10268893333) (lf 10268893333)) (node (lf 516151) (lf 9150593980134220103758) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 1004423676336767044) (lf 7852630117) (lf 7852630117)) (node (lf 2105583) (lf 8560118002699601379364) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 945863679390810160) (lf 11074183301)) (node (lf 2214830097) (lf 7600923335263932383260) (lf 2214830097) (lf 2214830097)) (node (lf 53331750412305) (lf 909832137485139980) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091627) (lf 8117306057544056471560) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321394720907) (lf 3473751) (lf 8707908158857985982556) (lf 86321394720907)) (node (lf 7315267627) (lf 1753174) (lf 7315267627) (lf 7315267627)) (node (lf 65426781003847) (lf 945860936114782244) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007157) (lf 9002749775282748817420) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 83572547584016) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617327796375) (lf 8855392024062220468288) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733455517) (lf 14965932080) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615731) (lf 909808493555744788) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 9298167898639304491024) (lf 3959660571) (lf 3959660571)) (node (lf 178127595274309) (lf 9298276037806919712880) (lf 178127595274309) (lf 178127595274309)) (node (lf 9003074085041038983332) (lf 1062958376529264710) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 8658067569) (lf 8117513238520078680100) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355786375) (lf 3326259) (lf 120952453726256) (lf 13355786375)) (node (lf 15100813457) (lf 102266258800686) (lf 15100813457) (lf 15100813457)) (node (lf 12470512453668838203410) (lf 1004393986301149204) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16175194343) (lf 945830694041813000) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 3162467) (lf 9731956871) (lf 9731956871)) (node (lf 91277957943850287122169870) (lf 131955623329876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761433) (lf 1004403883113906214) (lf 1761433) (lf 1761433)) (node (lf 1135043461982863572) (lf 76971183046668) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 954846693886673028) (lf 9297942718657935556624) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416639129) (lf 138552290541646) (lf 12416639129) (lf 12416639129)) (node (lf 1843423) (lf 1004411580500721714) (lf 1843423) (lf 1843423)) (node (lf 16846119099) (lf 1062930883168305172) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069837) (lf 9297942723055982067736) (lf 51129237069837) (lf 51129237069837)) (node (lf 14430101703) (lf 1004384089891045384) (lf 14430101703) (lf 14430101703)) (node (lf 16577781927) (lf 120959097602128) (lf 16577781927) (lf 16577781927)) (node (lf 17248952545) (lf 1044926379994775590) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 828755795293700138) (lf 155655)) (node (lf 10537312397) (lf 117657945423896) (lf 10537312397) (lf 10537312397)) (node (lf 1486246157188972619) (lf 945860934235734024) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16712081641) (lf 1099005865245966440) (lf 16712081641) (lf 16712081641))) (node (node (lf 10268778629) (lf 3195205) (lf 9002893914660080746552) (lf 10268778629)) (node (lf 11208532105) (lf 9150512897748741242926) (lf 11208532105) (lf 11208532105)) (node (lf 64327672045637) (lf 1004423673115541524) (lf 64327672045637) (lf 64327672045637)) (node (lf 111225898279995991998988336) (lf 8707854069482969071624) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 79724190736521) (lf 3506545) (lf 79724190736521) (lf 79724190736521)) (node (lf 62126769446929) (lf 131953610063926) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510733439131) (lf 860288695306485802) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 8560235083095773691916) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 9150449830861283524624) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980123835) (lf 138554572243056) (lf 16980123835) (lf 16980123835)) (node (lf 1892581) (lf 1062950674377465912) (lf 1892581) (lf 1892581)) (node (lf 17249050861) (lf 90165322580004) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 882806686598234160) (lf 2483134469)) (node (lf 1269911) (lf 8855446045267516456984) (lf 1269911) (lf 1269911)) (node (lf 61028197556295) (lf 860280996711710732) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943819) (lf 7231790284410349322248) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 3457359) (lf 9002956971651933814852) (lf 10403029131)) (node (lf 3959808043) (lf 123157785346106) (lf 3959808043) (lf 3959808043)) (node (lf 14832804037) (lf 860285396368900132) (lf 14832804037) (lf 14832804037)) (node (lf 8255332403) (lf 9002677717688710758412) (lf 8255332403) (lf 8255332403))) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 117660629778496) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605853) (lf 105015306240048) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283625) (lf 8707601874500905631764) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88520954912905) (lf 7896161305839299887120) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564855) (lf 9298140914424935563348) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 1062972120760156228) (lf 7852564517) (lf 7852564517)) (node (lf 2056431) (lf 8117450188125295378468) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1105927) (lf 3326247) (lf 1098986069003108400) (lf 1105927)) (node (lf 4362346521) (lf 113260167282716) (lf 4362346521) (lf 4362346521)) (node (lf 1513262256791076880) (lf 1004418175020449804) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 131957302051044) (lf 747672308155727880) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 79174300680324) (lf 3440987) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288637453) (lf 2031736) (lf 3288637453) (lf 3288637453)) (node (lf 12618104422856248573974) (lf 1044940127917113380) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724936103172250681444) (lf 8707610877302113878028) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182981046451145187346) (lf 7600743184681767469072) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9076653869361651925142) (lf 8855446067257749012544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053717661) (lf 122610311200816) (lf 139103053717661) (lf 139103053717661)) (node (lf 8255332411) (lf 1044916484390125588) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537361555) (lf 85772107743256) (lf 10537361555) (lf 10537361555)) (node (lf 1459221260487139332) (lf 14965792816) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7047274567) (lf 111063492853834) (lf 7047274567) (lf 7047274567)) (node (lf 8658034785) (lf 8560280132286187012132) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355901063) (lf 3506487) (lf 990907372917112880) (lf 13355901063)) (node (lf 160535408844804) (lf 116559910174766) (lf 160535408844804) (lf 160535408844804)) (node (lf 120410819158163) (lf 122605479002132) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040943791) (lf 1098953083654111240) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 3309923) (lf 13892706443) (lf 13892706443)) (node (lf 131403384971431) (lf 123159932829786) (lf 131403384971431) (lf 131403384971431)) (node (lf 2040033) (lf 1004411579695415334) (lf 2040033) (lf 2040033)) (node (lf 2023543) (lf 1098955282677366796) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 1179664) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184537) (lf 131955623329876) (lf 136902151184537) (lf 136902151184537)) (node (lf 1843297) (lf 990896933328093234) (lf 1843297) (lf 1843297)) (node (lf 68727732084829) (lf 8707908119275567382548) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51129237020685) (lf 116558433779736) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630405) (lf 1004393985495842824) (lf 1630405) (lf 1630405)) (node (lf 13282196226605860044900) (lf 129755190755408) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162371) (lf 7748515307749944885286) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 8707755008982864412714) (lf 1138821)) (node (lf 8117288054694580748428) (lf 138548666662936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129207314800843) (lf 1044940126038065160) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449976939) (lf 5460866824533992112136) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187977) (lf 3342661) (lf 1044936275599687736) (lf 1187977)) (node (lf 15637733513) (lf 9298140893534214635566) (lf 15637733513) (lf 15637733513)) (node (lf 12544308438262509879316) (lf 1062954525352886292) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153054011731837160) (lf 9003074032256896827400) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 87970662170764) (lf 3277173) (lf 87970662170764) (lf 87970662170764)) (node (lf 1378164161762451474) (lf 8855446061760190873654) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 138003407855771) (lf 1004411579963850794) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528306077753) (lf 9003056020057410568204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31337759285257) (lf 117657408552976) (lf 31337759285257) (lf 31337759285257)) (node (lf 16913006778) (lf 8265096221399022469198) (lf 16913006778) (lf 16913006778)) (node (lf 1990887) (lf 1099000916973879352) (lf 1990887) (lf 1990887)) (node (lf 16980549853) (lf 1062939679261065252) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630814725) (lf 3440927) (lf 945857082320945200) (lf 4630814725)) (node (lf 1237135) (lf 7822203199355556839452) (lf 1237135) (lf 1237135)) (node (lf 100949364644899552838074382) (lf 860285394758287372) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 8707529810309797806088) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3162451) (lf 9003056050843736145988) (lf 13624270987)) (node (lf 129204361715851) (lf 116561118134336) (lf 129204361715851) (lf 129204361715851)) (node (lf 14295802005) (lf 882810541331480612) (lf 14295802005) (lf 14295802005)) (node (lf 16443662547) (lf 6567779557548658819084) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 136352327729216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718556701) (lf 107764957872176) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905641238713) (lf 7748380189865518874644) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416393365) (lf 9150539902853831098384) (lf 12416393365) (lf 12416393365)) (node (lf 11806492703664705568800) (lf 9150666041026793046100) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241477) (lf 108864469598278) (lf 15638241477) (lf 15638241477)) (node (lf 2023647) (lf 8117459195324550135844) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4764803079) (lf 3522861) (lf 1044943972181000240) (lf 4764803079)) (node (lf 6510092321) (lf 123155772080156) (lf 6510092321) (lf 6510092321)) (node (lf 50033618231379) (lf 1044957718492545036) (lf 50033618231379) (lf 50033618231379)) (node (lf 1957999) (lf 8707628889501600137224) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 3318163) (lf 1171471) (lf 1171471)) (node (lf 1351106279309082636) (lf 119860592590926) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 16577650887) (lf 1098983323445657636) (lf 16577650887) (lf 16577650887)) (node (lf 13724936103172250566740) (lf 765688907835981836) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 86321931657363) (lf 9150269686876188377104) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558553) (lf 9298239982621621616704) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135030266232520860) (lf 129755190755376) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599027) (lf 7748461254658811691028) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 8855139800492854706200) (lf 12550627475) (lf 12550627475)) (node (lf 125358554259588) (lf 122609103093823) (lf 125358554259588) (lf 125358554259588)) (node (lf 6912794663) (lf 1044946177043005514) (lf 6912794663) (lf 6912794663)) (node (lf 8657838145) (lf 9003074047650059616292) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13745036271623) (lf 3391803) (lf 1044956066809086000) (lf 13745036271623)) (node (lf 30239724199943) (lf 7084369475098456277038) (lf 30239724199943) (lf 30239724199943)) (node (lf 1089990970954121427) (lf 1004403881905946644) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8855513644349823500462) (lf 9002839845076273135624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 3228009) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260774) (lf 138554572243056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 945860936248999974) (lf 1794139) (lf 1794139)) (node (lf 7986798679) (lf 828739302619283468) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838921751) (lf 123154966773776) (lf 5838921751) (lf 5838921751)) (node (lf 67623924949035) (lf 123159664394326) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095471648) (lf 1098983324385181746) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 70926889492573) (lf 765702099828031524) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10478164982626875817996) (lf 136349643374616) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630345) (lf 122604673695752) (lf 1630345) (lf 1630345)) (node (lf 1621361844068098148) (lf 1004423677276291154) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3260675) (lf 9003074048749571244070) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204363) (lf 3293461) (lf 828760191729549360) (lf 1204363)) (node (lf 221199) (lf 8855364980474223640600) (lf 221199) (lf 221199)) (node (lf 128656686538890) (lf 1098983321566609416) (lf 128656686538890) (lf 128656686538890)) (node (lf 7449960491) (lf 7453115184498247565320) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885787659) (lf 3293511) (lf 9002956965054864048184) (lf 2885787659)) (node (lf 15637880969) (lf 1490998) (lf 15637880969) (lf 15637880969)) (node (lf 16443416787) (lf 1099000914557960212) (lf 16443416787) (lf 16443416787)) (node (lf 140753663525096) (lf 666609713886167052) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (node (lf 133602945163411) (lf 116560715481146) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029609626) (lf 990896932791222314) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710259417144) (lf 6789140490831622602772) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10330428900450345598984) (lf 136349106503696) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16913006748) (lf 8265105228598277226574) (lf 16913006748) (lf 16913006748)) (node (lf 7315726437) (lf 122608700489796) (lf 7315726437) (lf 7315726437)) (node (lf 1007735) (lf 8707664933691781955620) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 1098979471933243440) (lf 13221568645)) (node (lf 1826959) (lf 123155772080156) (lf 1826959) (lf 1826959)) (node (lf 999912930287337614) (lf 882810539720867852) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584194667) (lf 6567779555349635563528) (lf 7584194667) (lf 7584194667))) (node (node (lf 7453250302387237781643) (lf 3342675) (lf 1062977062656868432) (lf 7453250302387237781643)) (node (lf 128655344099466) (lf 136352327729216) (lf 128655344099466) (lf 128655344099466)) (node (lf 134705007206549) (lf 909832139095752740) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315731) (lf 7748371178268217606156) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 3441023) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 8265069192104676802624) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441811996) (lf 111063492804656) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249018041) (lf 8707628896098669903892) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393353) (lf 8855419019271705673744) (lf 12416393353) (lf 12416393353)) (node (lf 17248559289) (lf 9150666044325327929434) (lf 17248559289) (lf 17248559289)) (node (lf 15906676901) (lf 990900782491205702) (lf 15906676901) (lf 15906676901)) (node (lf 1827007) (lf 8707773020082839044132) (lf 1827007) (lf 1827007)))) (node (node (node (lf 4765048839) (lf 3522863) (lf 945866977925742640) (lf 4765048839)) (node (lf 15100813469) (lf 7896134290838605381660) (lf 15100813469) (lf 15100813469)) (node (lf 50033618214931) (lf 1099000914021089292) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449960495) (lf 882780298319101960) (lf 7449960495) (lf 7449960495))) (node (node (lf 5301723147) (lf 3473761) (lf 5301723147) (lf 5301723147)) (node (lf 26941189349415) (lf 138552290541646) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761493) (lf 122606686961702) (lf 1761493) (lf 1761493)) (node (lf 139104933028053) (lf 828739301008605196) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670533) (lf 8043483056850111528976) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405189058732695576) (lf 119860592590926) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 794719) (lf 134155384815664) (lf 794719) (lf 794719)) (node (lf 16846315739) (lf 8117450179329202356244) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 95667712540696) (lf 14698373275) (lf 14698373275)) (node (lf 56630687883271) (lf 127558314950719) (lf 56630687883271) (lf 56630687883271)) (node (lf 15638257831) (lf 1098989372571549770) (lf 15638257831) (lf 15638257831)) (node (lf 17249050817) (lf 882796790993518630) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1188963496369373188) (lf 3350935) (lf 1099005860212703280) (lf 1188963496369373188)) (node (lf 1324114369164140550) (lf 9298023799943902789678) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1089990970954113170) (lf 1004411578487455764) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 62129856913457) (lf 909801896888844296) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 18143082815497) (lf 3244397) (lf 18143082815497) (lf 18143082815497)) (node (lf 3288719377) (lf 8265006136212335362102) (lf 3288719377) (lf 3288719377)) (node (lf 67626206978123) (lf 1044957720237375526) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130775) (lf 8707745985290935238668) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429659287) (lf 100065222246416) (lf 14429659287) (lf 14429659287)) (node (lf 12550824107) (lf 123159932829786) (lf 12550824107) (lf 12550824107)) (node (lf 1153045214564941984) (lf 1004411580903374904) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 14020102025499227553884) (lf 765702101975515172) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 121506572230805) (lf 105563317338136) (lf 121506572230805) (lf 121506572230805)) (node (lf 15637979273) (lf 882810539452432392) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 1099000918718709842) (lf 16712016103) (lf 16712016103)) (node (lf 3326211) (lf 93463857463338) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3260681) (lf 1098971775351783466) (lf 90117)) (node (lf 121506840682645) (lf 9150449835259330035736) (lf 121506840682645) (lf 121506840682645)) (node (lf 50033081278475) (lf 1004413776705437704) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712016101) (lf 1099000919389798492) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268778631) (lf 3522881) (lf 7748515317645549535288) (lf 10268778631)) (node (lf 15503646887) (lf 131953073193006) (lf 15503646887) (lf 15503646887)) (node (lf 64327135158341) (lf 945860935041040404) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129454063665) (lf 8117513223126915891208) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44532435656713) (lf 3441009) (lf 44532435656713) (lf 44532435656713)) (node (lf 4362477585) (lf 117659958689846) (lf 4362477585) (lf 4362477585)) (node (lf 104576584825608357357961242) (lf 105014769352746) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 990868890010124300) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 7822284257551779889168) (lf 14429905047) (lf 14429905047)) (node (lf 138001260044443) (lf 136354475212896) (lf 138001260044443) (lf 138001260044443)) (node (lf 942183) (lf 1004423675531460664) (lf 942183) (lf 942183)) (node (lf 16980599005) (lf 882795691481890852) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 1044932977064558640) (lf 2483101701)) (node (lf 1319055) (lf 8855401009271242670104) (lf 1319055) (lf 1319055)) (node (lf 61028331806795) (lf 1004392886252634124) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846266603) (lf 6051198663690790535176) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033385995) (lf 3260747) (lf 990899676335702084) (lf 5033385995)) (node (lf 127555698213000) (lf 138550679928886) (lf 127555698213000) (lf 127555698213000)) (node (lf 134704470319301) (lf 90164181729316) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679219) (lf 666609716033650700) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (node (lf 133053390676114) (lf 8043735281518988918842) (lf 133053390676114) (lf 133053390676114)) (node (lf 53332555816989) (lf 1062972119015325738) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712130793) (lf 7748371182666264117268) (lf 16712130793) (lf 16712130793))) (node (node (lf 101715094462601) (lf 8265069165716397735952) (lf 101715094462601) (lf 101715094462601)) (node (lf 516143) (lf 9150666037728258162766) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1044942878508122180) (lf 7315693637) (lf 7315693637)) (node (lf 2105567) (lf 8707691955289546227748) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3162407) (lf 990899676335603760) (lf 13221666949)) (node (lf 4362346525) (lf 8265006121918684200988) (lf 4362346525) (lf 4362346525)) (node (lf 62127843434513) (lf 1004413776973873164) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091621) (lf 8560027915313891016712) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 86321394720901) (lf 3490135) (lf 9003074078436385194076) (lf 86321394720901)) (node (lf 2885984269) (lf 1785946) (lf 2885984269) (lf 2885984269)) (node (lf 47834326425623) (lf 1004418176631062564) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867123) (lf 747674507178983436) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 46730922074117) (lf 6715299469142098378768) (lf 46730922074117) (lf 46730922074117)) (node (lf 135801968418983) (lf 9150539929242110165056) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 115461539381296) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615723) (lf 81369229557780) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107144219) (lf 9150666003643397701648) (lf 6107144219) (lf 6107144219)) (node (lf 178126521409540) (lf 122605479125012) (lf 178126521409540) (lf 178126521409540)) (node (lf 1892455) (lf 1062972120894373958) (lf 1892455) (lf 1892455)) (node (lf 8658067553) (lf 8560235096289913225252) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 127550328799280) (lf 11208351879)) (node (lf 15101075617) (lf 105564793733166) (lf 15101075617) (lf 15101075617)) (node (lf 120410953392339) (lf 860280997248581652) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194319) (lf 990866690986606600) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 3195235) (lf 11745239183) (lf 11745239183)) (node (lf 91277957943850287122137102) (lf 119861129461846) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1843413) (lf 882810541465698342) (lf 1843413) (lf 1843413)) (node (lf 1117027414004498644) (lf 990868890009862156) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 954848892909928580) (lf 100065222246416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 117661971955796) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 105015306485810) (lf 1827035) (lf 1827035)) (node (lf 9298289549712696230074) (lf 8117513229723985657876) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 18143888187405) (lf 100065759117336) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503843527) (lf 860277697908342792) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 122610311200848) (lf 15503777959) (lf 15503777959)) (node (lf 17248952513) (lf 1062940778772693030) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 155659) (lf 3326221) (lf 8560118005998136262698) (lf 155659)) (node (lf 121506572181645) (lf 119856968712216) (lf 121506572181645) (lf 121506572181645)) (node (lf 1486237360290619402) (lf 1004418174752014344) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1974505) (lf 1099005867393450088) (lf 1974505) (lf 1974505))) (node (node (lf 1122437) (lf 3227973) (lf 8707755016679445807160) (lf 1122437)) (node (lf 15637733541) (lf 8043735274921919152174) (lf 15637733541) (lf 15637733541)) (node (lf 51132995510293) (lf 1044940126843371540) (lf 51132995510293) (lf 51132995510293)) (node (lf 111225898279995991730552880) (lf 9003001974662858768392) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 720655664502898824) (lf 3539313) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11216124835161333678096) (lf 7822347328837284118582) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 138003542139083) (lf 882810541734133802) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440393833) (lf 8560280119092047478796) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31337759301653) (lf 9298023783451228373008) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980074653) (lf 138555109113976) (lf 16980074653) (lf 16980074653)) (node (lf 1925349) (lf 1062950674377728056) (lf 1925349) (lf 1925349)) (node (lf 17249050845) (lf 945846087204601892) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 4630618117) (lf 3490077) (lf 891813885987192880) (lf 4630618117)) (node (lf 1269903) (lf 9150666008041444212760) (lf 1269903) (lf 1269903)) (node (lf 43435743043599) (lf 1004396184787566604) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943787) (lf 7453151213295266594824) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3490127) (lf 8707854102468317904964) (lf 11476770955)) (node (lf 32438747488267) (lf 131953878499386) (lf 32438747488267) (lf 32438747488267)) (node (lf 16443482325) (lf 1004400584444756004) (lf 16443482325) (lf 16443482325)) (node (lf 7718199347) (lf 6125057699778824273932) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796951) (lf 119859653066816) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057749) (lf 122607492284464) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018101) (lf 9002749779680795328532) (lf 17249018101) (lf 17249018101))) (node (node (lf 10805780629) (lf 8043735258429244735504) (lf 10805780629) (lf 10805780629)) (node (lf 1564847) (lf 8855446078252865290324) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 1098986074036666436) (lf 6778560549) (lf 6778560549)) (node (lf 2056415) (lf 8560172045895129923620) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1006706695) (lf 3375405) (lf 108857020432432) (lf 1006706695)) (node (lf 6509830169) (lf 116558702215196) (lf 6509830169) (lf 6509830169)) (node (lf 1513271052884099088) (lf 990896930777956364) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 138554573168874) (lf 8707610875103090622472) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 85771571798154) (lf 3539291) (lf 85771571798154) (lf 85771571798154)) (node (lf 7315267621) (lf 2064508) (lf 7315267621) (lf 7315267621)) (node (lf 14430134471) (lf 1044957720103157796) (lf 14430134471) (lf 14430134471)) (node (lf 13724936103172250681428) (lf 9002758782482003574796) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10182981044251920580612) (lf 7822104113566684741648) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653869361651826838) (lf 9150593972437638709312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520916) (lf 127556167467056) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8255266907) (lf 1062930883168043028) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537361547) (lf 7084252369413516525592) (lf 10537361547) (lf 10537361547)) (node (lf 15369674949) (lf 122608700391487) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 122609103142986) (lf 7047274535) (lf 7047274535)) (node (lf 8658034753) (lf 8707854084876131860516) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13356032135) (lf 3522871) (lf 1044950569250865200) (lf 13356032135)) (node (lf 15369281669) (lf 123156980039726) (lf 15369281669) (lf 15369281669)) (node (lf 133604958691475) (lf 860285395295158292) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040911055) (lf 7748434226463977652232) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 3342691) (lf 11745222791) (lf 11745222791)) (node (lf 131403384971407) (lf 131956025983066) (lf 131403384971407) (lf 131403384971407)) (node (lf 1843353) (lf 1004413778718703654) (lf 1843353) (lf 1843353)) (node (lf 8121147507) (lf 9002812825677532119052) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838675991) (lf 113259361976336) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 136353669906516) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313297) (lf 1004423675128807474) (lf 70925010313297) (lf 70925010313297)) (node (lf 68727732019293) (lf 9003074038853966594068) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10477894764999764770828) (lf 119856968712216) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15637995717) (lf 860280996443275272) (lf 15637995717) (lf 15637995717)) (node (lf 1621357445551800420) (lf 129757338239056) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3187075) (lf 9002893904764476096550) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 9002920928561263624234) (lf 1204357)) (node (lf 270359) (lf 7822347312344609701912) (lf 270359) (lf 270359)) (node (lf 120410416439435) (lf 1044957718224109576) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742795) (lf 6051162634893771505672) (lf 7315742795) (lf 7315742795))) (node (node (lf 1253513) (lf 3162439) (lf 1062950674377605176) (lf 1253513)) (node (lf 12416491657) (lf 9298239972726016966702) (lf 12416491657) (lf 12416491657)) (node (lf 12544308438262509764628) (lf 1062930883168428052) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507124990184) (lf 6051198665889813790732) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 87970662170760) (lf 3309941) (lf 87970662170760) (lf 87970662170760)) (node (lf 1378164162030886930) (lf 9150666024534118629430) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 9224371956933029675210) (lf 909832139498405930) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259515496) (lf 9003074034455920082956) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10330320810210796666888) (lf 119856431841296) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138551351525532) (lf 8855392031758801862734) (lf 138551351525532) (lf 138551351525532)) (node (lf 1990891) (lf 891820491177246788) (lf 1990891) (lf 1990891)) (node (lf 16980484317) (lf 1098968476816900132) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 9463472261) (lf 3490079) (lf 990893079265738800) (lf 9463472261)) (node (lf 1564823) (lf 100066027552796) (lf 1564823) (lf 1564823)) (node (lf 131405532717199) (lf 1004400582834143244) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224444023324234301610) (lf 9002677715489687502856) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 3227987) (lf 9003074065242245660740) (lf 11476885643)) (node (lf 102266259726474) (lf 117660629778496) (lf 102266259726474) (lf 102266259726474)) (node (lf 16443416725) (lf 1004410480049553444) (lf 16443416725) (lf 16443416725)) (node (lf 16443662515) (lf 6789140486433576091660) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 138551351017536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12839492374438441861204) (lf 122608700391472) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16712114361) (lf 8707610881700160389140) (lf 16712114361) (lf 16712114361))) (node (node (lf 101715631349897) (lf 9298113855443775946768) (lf 101715631349897) (lf 101715631349897)) (node (lf 11806492703664705503264) (lf 9298239993616737894484) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15638241445) (lf 122608834707526) (lf 15638241445) (lf 15638241445)) (node (lf 2023615) (lf 8707755005684329529380) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617368583) (lf 3359023) (lf 1062958370958917680) (lf 2617368583)) (node (lf 10805813401) (lf 131951865233436) (lf 10805813401) (lf 10805813401)) (node (lf 63227757764691) (lf 1062954524816015372) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584211023) (lf 9002776794681489833992) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973575) (lf 3375457) (lf 1140973575) (lf 1140973575)) (node (lf 1351139265060618276) (lf 123159127523406) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 14430036119) (lf 1099000915631702052) (lf 14430036119) (lf 14430036119)) (node (lf 139104933028083) (lf 8707628891700623392780) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 117108525670547) (lf 85771570872336) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023607) (lf 9298276011418640646208) (lf 66524816023607) (lf 66524816023607)) (node (lf 1135028616763703452) (lf 129757338239024) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980599019) (lf 8707691946493453205524) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 95667712540696) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 14965932095) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1044957722653294666) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 765703199339659302) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9739988966106397196292) (lf 3440955) (lf 1062970465587003440) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 105564793733166) (lf 56628540203047) (lf 56628540203047)) (node (lf 981902380739747986) (lf 882810540257738772) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1974385) (lf 7748515291257270468616) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3309929) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260750) (lf 105565330604086) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 1004418176765280294) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986667575) (lf 8560117989505461846028) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893331) (lf 131951059927056) (lf 10268893331) (lf 10268893331)) (node (lf 67623924949019) (lf 131955757547606) (lf 67623924949019) (lf 67623924949019)) (node (lf 12987084341976450596896) (lf 882810542673657912) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 68727329366109) (lf 6789167521225479897124) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164982626875768844) (lf 7084369463003828371480) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 15637995657) (lf 1004400582565707784) (lf 15637995657) (lf 15637995657)) (node (lf 136905372803303) (lf 1044957723190165586) (lf 136905372803303) (lf 136905372803303)) (node (lf 3285391) (lf 828755793683021866) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 80273610948740) (lf 3326229) (lf 882803388063301680) (lf 80273610948740)) (node (lf 188431) (lf 8265096191712208519192) (lf 188431) (lf 188431)) (node (lf 128657491845258) (lf 1099000913752653832) (lf 128657491845258) (lf 128657491845258)) (node (lf 8255266891) (lf 7748263089678137262088) (lf 8255266891) (lf 8255266891))) (node (node (lf 5033271307) (lf 3342663) (lf 9003002001051137835064) (lf 5033271307)) (node (lf 101166211170440) (lf 116560447045686) (lf 101166211170440) (lf 101166211170440)) (node (lf 14295916693) (lf 860278799299035172) (lf 14295916693) (lf 14295916693)) (node (lf 1990771) (lf 6789068428839538032652) (lf 1990771) (lf 1990771))) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (node (lf 133603213598867) (lf 117660227125306) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 1004423674591936554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872528070710125199416) (lf 7231862348601457147924) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10330428900450345582600) (lf 138548129792016) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564735) (lf 8265123242996786741326) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 945863686705791044) (lf 7852597349) (lf 7852597349)) (node (lf 115457138689183988937637950) (lf 7231952429390097743908) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 891820483057057840) (lf 10000375941)) (node (lf 8191210140627507527822) (lf 131951865233436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998050958) (lf 1004410478438940684) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389501035) (lf 7305649318299359805448) (lf 8389501035) (lf 8389501035))) (node (node (lf 1155085) (lf 3391829) (lf 1099008059235991632) (lf 1155085)) (node (lf 1053944579064422538) (lf 138551351017536) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134704470204565) (lf 1004413778584485924) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 8117306059743079727116) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 8855365002464456196160) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 122609103093808) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712016057) (lf 801722100888240148) (lf 16712016057) (lf 16712016057))) (node (node (lf 6789122479188201341064) (lf 9298140877041540218896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 17248559265) (lf 9298239996915272777818) (lf 17248559265) (lf 17248559265)) (node (lf 16443547845) (lf 1004423676470984774) (lf 16443547845) (lf 16443547845)) (node (lf 9445859000902036996286) (lf 990882084149657636) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9597689991) (lf 3326257) (lf 990902974870536240) (lf 9597689991)) (node (lf 10805780625) (lf 8043735265026314502172) (lf 10805780625) (lf 10805780625)) (node (lf 12470512453668972429395) (lf 860277698713649172) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 7449731119) (lf 891787497708060680) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 3490145) (lf 5301723143) (lf 5301723143)) (node (lf 61026184060943) (lf 117661971955796) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150809) (lf 860285396503117862) (lf 14430150809) (lf 14430150809)) (node (lf 139104664461525) (lf 882782497342357516) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 702645114753925252) (lf 95667175669776) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12953526455) (lf 123159127523406) (lf 12953526455) (lf 12953526455)) (node (lf 778331) (lf 882810542271004722) (lf 778331) (lf 778331)) (node (lf 16846315707) (lf 8707745989688981749780) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 7600842268271616311320) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1468229559387799623) (lf 860264503768612872) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16040911047) (lf 1099000918181838922) (lf 16040911047) (lf 16040911047)) (node (lf 17249018097) (lf 891803990382477350) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1188963496839159814) (lf 3375425) (lf 1099008059235991600) (lf 1188963496839159814)) (node (lf 12282355879) (lf 113261375242286) (lf 12282355879) (lf 12282355879)) (node (lf 1744981) (lf 909832138022010900) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 990866690986868744) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175837705) (lf 3211631) (lf 26939175837705) (lf 26939175837705)) (node (lf 7583703087) (lf 8855301946572114755638) (lf 7583703087) (lf 7583703087)) (node (lf 51133398212635) (lf 1062954526560845862) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130743) (lf 9002893890470824935436) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 8855256889685120040976) (lf 12282159251) (lf 12282159251)) (node (lf 12550824091) (lf 131956025983066) (lf 12550824091) (lf 12550824091)) (node (lf 843877) (lf 1004413779926663224) (lf 843877) (lf 843877)) (node (lf 14020102025498824900700) (lf 8707628904894762926116) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10537361549) (lf 7600923333064909127704) (lf 10537361549) (lf 10537361549)) (node (lf 1908873) (lf 1004410478170505224) (lf 1908873) (lf 1908873)) (node (lf 1908967) (lf 1044956072647655516) (lf 1908967) (lf 1908967)) (node (lf 3350935) (lf 945849385739485226) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 7231952432688632627242) (lf 155653)) (node (lf 10805813389) (lf 113259898847256) (lf 10805813389) (lf 10805813389)) (node (lf 58829174300683) (lf 105012487913480) (lf 58829174300683) (lf 58829174300683)) (node (lf 1908965) (lf 1062977068226936936) (lf 1908965) (lf 1908965))) (node (node (lf 1122439) (lf 3547567) (lf 8117450199120411656248) (lf 1122439)) (node (lf 1035927981531652230) (lf 136351119769646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 46734814781461) (lf 1004418175557320724) (lf 46734814781461) (lf 46734814781461)) (node (lf 111225898279995991999184976) (lf 8707809033486695284744) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 44533509398537) (lf 3457393) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583834161) (lf 119858981978166) (lf 7583834161) (lf 7583834161)) (node (lf 104576584825608357357895706) (lf 122606955397162) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 1062926485121794060) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026202252887867526) (lf 8265006115321614434320) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 138553498501216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 1044940129259290680) (lf 942187) (lf 942187)) (node (lf 141304224719085) (lf 891802890870849572) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630585349) (lf 3522841) (lf 1062947375842476080) (lf 4630585349)) (node (lf 1564833) (lf 8265123213309972791320) (lf 1564833) (lf 1564833)) (node (lf 61028331806791) (lf 860278797688422412) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906726091) (lf 6272559592575707807752) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 3293515) (lf 1062957271447371844) (lf 5033517067)) (node (lf 127555698196616) (lf 1523770) (lf 127555698196616) (lf 127555698196616)) (node (lf 117112149942421) (lf 105014366699556) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896979) (lf 8559955859918876213260) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (node (lf 1089973376620322962) (lf 113262583201856) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725718605909) (lf 1098983323848310826) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775456441) (lf 8117306064141126238228) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268893321) (lf 8855364976076177129488) (lf 10268893321) (lf 10268893321)) (node (lf 1581247) (lf 8265123246295321624660) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 1044957722250641476) (lf 7315693605) (lf 7315693605)) (node (lf 2105535) (lf 9002839860469435924516) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221798021) (lf 3211559) (lf 1044942872669356080) (lf 13221798021)) (node (lf 6509830173) (lf 8855301932278463594524) (lf 6509830173) (lf 6509830173)) (node (lf 62128917192721) (lf 122604942393356) (lf 62128917192721) (lf 62128917192721)) (node (lf 1135039063399416036) (lf 8707601867903835865096) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 702640716170477700) (lf 3539287) (lf 9003074085033454960744) (lf 702640716170477700)) (node (lf 7315218469) (lf 1835104) (lf 7315218469) (lf 7315218469)) (node (lf 12618104422856248672326) (lf 990896932388569124) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727597867093) (lf 6789149493632830849036) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182728842672787832836) (lf 7084234350616960499728) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 8855401031261475225664) (lf 135801968320663) (lf 135801968320663)) (node (lf 139103322218709) (lf 122609640030256) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615707) (lf 945837291111579668) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107127819) (lf 9298239956233342550032) (lf 6107127819) (lf 6107127819)) (node (lf 178127595151364) (lf 122606552866852) (lf 178127595151364) (lf 178127595151364)) (node (lf 7449944167) (lf 1098987173548294214) (lf 7449944167) (lf 7449944167)) (node (lf 8658067521) (lf 8707809048879858073636) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 129749620490288) (lf 13355835527)) (node (lf 8265006124671490523280) (lf 1425454) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 118211795902611) (lf 1004396185324437524) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194287) (lf 1044909887320358920) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 3228003) (lf 13892722831) (lf 13892722831)) (node (lf 91277957943849737030778894) (lf 123159664394326) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2040021) (lf 1004410480183771174) (lf 2040021) (lf 2040021)) (node (lf 1135041812513980628) (lf 1044912086343614476) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954848893111279748) (lf 102264245534736) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12953526425) (lf 119860995244116) (lf 12953526425) (lf 12953526425)) (node (lf 1827031) (lf 122607492530226) (lf 1827031) (lf 1827031)) (node (lf 2072701) (lf 9002956945263654748180) (lf 2072701) (lf 2072701))) (node (node (lf 51129505521685) (lf 105563317338136) (lf 51129505521685) (lf 51129505521685)) (node (lf 13893165191) (lf 1004392885984198664) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 127556167467088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248821441) (lf 1098969576328527910) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1161938600137375748) (lf 3457297) (lf 8707691958588081111082) (lf 1161938600137375748)) (node (lf 14832345237) (lf 123155503644696) (lf 14832345237) (lf 14832345237)) (node (lf 1486246156383641610) (lf 990896930509520904) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2040041) (lf 1099008064269221996) (lf 2040041) (lf 2040041))) (node (node (lf 10268844169) (lf 3260741) (lf 9002902921859335503928) (lf 10268844169)) (node (lf 12416508041) (lf 8265096203806836424750) (lf 12416508041) (lf 12416508041)) (node (lf 64327672045589) (lf 1044957719029415956) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192107241) (lf 8707908112678497615880) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 720655664502898824) (lf 3178869) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466419) (lf 8265069186607118663734) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 1004410480452206634) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528440295481) (lf 9003001976861882023948) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 18143619751945) (lf 113259361976336) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980123805) (lf 7896161339924160348238) (lf 16980123805) (lf 16980123805)) (node (lf 1990885) (lf 1062972119954849848) (lf 1990885) (lf 1990885)) (node (lf 139104664527069) (lf 990882084149395492) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2483200005) (lf 3522845) (lf 909828284765110320) (lf 2483200005)) (node (lf 1564827) (lf 9298239960631389061144) (lf 1564827) (lf 1564827)) (node (lf 100949364644900102929465358) (lf 105012756086796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 7748299118475156291592) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3211601) (lf 9003002007648207601732) (lf 13624254603)) (node (lf 102816082649227) (lf 1572928) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832803989) (lf 860288694903832612) (lf 14832803989) (lf 14832803989)) (node (lf 16577896691) (lf 6272631652368769122316) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 123158187999296) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555767837) (lf 105015708942384) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956283577) (lf 747678905225494548) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101715094446217) (lf 8265096187314162008080) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581121) (lf 9150593983432754987092) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1099000917779185732) (lf 15906709733) (lf 15906709733)) (node (lf 2056383) (lf 8707745998485074772004) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1543577607) (lf 3391789) (lf 945864778902454320) (lf 1543577607)) (node (lf 4362346513) (lf 117658213859356) (lf 4362346513) (lf 4362346513)) (node (lf 1513271053890756624) (lf 1004423672578670604) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 138554371817700) (lf 765686706665242632) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 85771370446980) (lf 3244381) (lf 85771370446980) (lf 85771370446980)) (node (lf 7315267597) (lf 116562057658446) (lf 7315267597) (lf 7315267597)) (node (lf 16577650899) (lf 1062954526426628132) (lf 16577650899) (lf 16577650899)) (node (lf 13724918087124272316500) (lf 765688905688498188) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10182981046450943836164) (lf 8264825971336519286800) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 9298167925027583557696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008927827197329564) (lf 127558314950704) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8255266875) (lf 1098959680723877908) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550643867) (lf 85772107743256) (lf 12550643867) (lf 12550643867)) (node (lf 14295801989) (lf 107764958093380) (lf 14295801989) (lf 14295801989)) (node (lf 7449927751) (lf 1004418179181199434) (lf 7449927751) (lf 7449927751)) (node (lf 8657969249) (lf 8707908128071660404772) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7305658333200028598407) (lf 3277113) (lf 1062964968028782640) (lf 7305658333200028598407)) (node (lf 15302172804) (lf 131953073193006) (lf 15302172804) (lf 15302172804)) (node (lf 133605361377491) (lf 1004400583371014164) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911023) (lf 828737103596027912) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 3178857) (lf 13892706439) (lf 13892706439)) (node (lf 131403384938639) (lf 131956428636256) (lf 131403384938639) (lf 131403384938639)) (node (lf 2039961) (lf 105014501179430) (lf 2039961) (lf 2039961)) (node (lf 8121147479) (lf 7231952416195958210572) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691175955) (lf 116557896908816) (lf 3691175955) (lf 3691175955)) (node (lf 1116998273120780440) (lf 138552693194836) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 53332555735073) (lf 1044957721042681906) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889558125) (lf 747687701318516772) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127537679366701088780) (lf 123155503644696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13356277897) (lf 1004396184519131144) (lf 13356277897) (lf 13356277897)) (node (lf 1621361843598311524) (lf 134155384815696) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195139) (lf 891803991053746214) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 1062942977796210730) (lf 1138823)) (node (lf 270351) (lf 7896134288639582126104) (lf 270351) (lf 270351)) (node (lf 128657491869899) (lf 1062954524547579912) (lf 128657491869899) (lf 128657491869899)) (node (lf 7315742763) (lf 630578717843881992) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3211591) (lf 8117513249515194957880) (lf 1138699)) (node (lf 15637880997) (lf 102266795671606) (lf 15637880997) (lf 15637880997)) (node (lf 14832804051) (lf 1062972117538930708) (lf 14832804051) (lf 14832804051)) (node (lf 140753663541484) (lf 6124985642184786214924) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662154376) (lf 3252619) (lf 87970662154376) (lf 87970662154376)) (node (lf 102816619585683) (lf 105565599039546) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191345281055680184474) (lf 105014769614890) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259515448) (lf 6272631656766815633428) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428900450345598996) (lf 123154966773776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138551351525532) (lf 9150539936938691559502) (lf 138551351525532) (lf 138551351525532)) (node (lf 133056612319460) (lf 1004411581708681284) (lf 133056612319460) (lf 133056612319460)) (node (lf 9445872513900345131228) (lf 7305712384087305895972) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10000343173) (lf 3522847) (lf 1044936275599491120) (lf 10000343173)) (node (lf 1826967) (lf 105563585773596) (lf 1826967) (lf 1826967)) (node (lf 131405532684431) (lf 860288693293219852) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 6272631650169745866760) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3277139) (lf 1062958370958999622) (lf 13624369291)) (node (lf 128655344124075) (lf 123158187999296) (lf 128655344124075) (lf 128655344124075)) (node (lf 134705007206597) (lf 891817740586237988) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 7231862344203410636812) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 7822347334334842257472) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839366271999406669852) (lf 108864469516336) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17249018089) (lf 9002758786880050085908) (lf 17249018089) (lf 17249018089))) (node (node (lf 10805780617) (lf 8855401004873196158992) (lf 10805780617) (lf 10805780617)) (node (lf 96718788228421268019740704) (lf 8265123247394833252438) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16443613413) (lf 945864786217418822) (lf 16443613413) (lf 16443613413)) (node (lf 1958111) (lf 9002902910864219226148) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764852231) (lf 3408175) (lf 1098987168514752560) (lf 4764852231)) (node (lf 10805813393) (lf 136349911810076) (lf 10805813393) (lf 10805813393)) (node (lf 63228026200147) (lf 1062972117002059788) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584210991) (lf 801715503818473480) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 3408225) (lf 3154255887) (lf 3154255887)) (node (lf 1351139265060569100) (lf 131955220676686) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 16577650839) (lf 1004396186532397094) (lf 16577650839) (lf 16577650839)) (node (lf 139104664576213) (lf 9002776796880513089548) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 86321931657349) (lf 7084252365015470014480) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279136281) (lf 116562057658446) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232471708) (lf 134148203733040) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16980599003) (lf 9002839851673342902292) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 6862972505321892069400) (lf 12550627467) (lf 12550627467)) (node (lf 56630687948871) (lf 122609640030271) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577798375) (lf 1062960575552520266) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 801731996492890150) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9739988966106397196292) (lf 3506491) (lf 1098999263142838320) (lf 9739988966106397196292)) (node (lf 1324114369164197927) (lf 7600923345159537033262) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1089988771796639890) (lf 1004410478975811604) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129856946281) (lf 9002893888271801679880) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 3342697) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 7600923349557583544374) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 67626206978131) (lf 1004423674323501094) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130803) (lf 8707691942095406694412) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268893319) (lf 138548129792016) (lf 10268893319) (lf 10268893319)) (node (lf 11584834533905444192282) (lf 136353804124246) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 17248821469) (lf 1004410481391730744) (lf 17248821469) (lf 17248821469)) (node (lf 114852675792889672658419804) (lf 7305676355290286866468) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86322065875085) (lf 8855256894083166552088) (lf 86322065875085) (lf 86322065875085)) (node (lf 1908933) (lf 860288693024784392) (lf 1908933) (lf 1908933)) (node (lf 16175145191) (lf 1062972121699680338) (lf 16175145191) (lf 16175145191)) (node (lf 3293443) (lf 882798990016774186) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1089541) (lf 3375385) (lf 97861903990832) (lf 1089541)) (node (lf 86441664369572614215221262) (lf 8855392002071987912728) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212746) (lf 860268902083624972) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7181262891) (lf 8117197971152999383048) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885804043) (lf 3162443) (lf 8707908139066776682552) (lf 2885804043)) (node (lf 127555698213028) (lf 123157516910646) (lf 127555698213028) (lf 127555698213028)) (node (lf 121510330785989) (lf 1004393987374891044) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986913395) (lf 7231790286609372577804) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 102266796662930) (lf 119859250413626) (lf 102266796662930) (lf 102266796662930)) (node (lf 1810525) (lf 1044940128319766570) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 7305649324896429572116) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 84122774184073) (lf 7822347307946563190800) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 8855419053356566134862) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 1004418178778546244) (lf 7047258181) (lf 7047258181)) (node (lf 2105595) (lf 7305739405685070168100) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 909834881834975280) (lf 11074117765)) (node (lf 1318945) (lf 7084369465202851627036) (lf 1318945) (lf 1318945)) (node (lf 1071978770998018190) (lf 891817738975625228) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389533805) (lf 738665111048454152) (lf 8389533805) (lf 8389533805))) (node (node (lf 1946296333) (lf 3359063) (lf 9003002015344788996178) (lf 1946296333)) (node (lf 3288686629) (lf 1687630) (lf 3288686629) (lf 3288686629)) (node (lf 9003002017000365523092) (lf 105014366961700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16309182643) (lf 8560027917512914272268) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 9150512907644345892928) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 5369225264) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445854497302812360888) (lf 828743699055116308) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269787) (lf 8855446040869469945872) (lf 1269787) (lf 1269787)) (node (lf 1153027620231119008) (lf 9150666047623862812768) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443547813) (lf 1044943978019749958) (lf 16443547813) (lf 16443547813)) (node (lf 2105473) (lf 1044925280483409956) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 1098989367538040880) (lf 10134560903)) (node (lf 12953329817) (lf 8855392004271011168284) (lf 12953329817) (lf 12953329817)) (node (lf 12470404365078758055954) (lf 1004392886789505044) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 110620845065368920025317422) (lf 909801896485978120) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5301985295) (lf 3514795) (lf 5301985295) (lf 5301985295)) (node (lf 61026049777679) (lf 119860995244116) (lf 61026049777679) (lf 61026049777679)) (node (lf 1843415) (lf 1004400584578973734) (lf 1843415) (lf 1843415)) (node (lf 9298276040563618513108) (lf 891789696731316236) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7822122132367603810436) (lf 7084333429808762830864) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288719513) (lf 131955220676686) (lf 106115288719513) (lf 106115288719513)) (node (lf 778327) (lf 1004410480989077554) (lf 778327) (lf 778327)) (node (lf 16846250203) (lf 9002893894868871446548) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 8264925054926368129048) (lf 1286173) (lf 1286173)) (node (lf 1468229558850871302) (lf 1004379691844468744) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 16040911015) (lf 115461539381328) (lf 16040911015) (lf 16040911015)) (node (lf 17249018081) (lf 91264834207782) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1188963496839159812) (lf 3440961) (lf 8707691962986127622194) (lf 1188963496839159812)) (node (lf 11745419399) (lf 116559910174766) (lf 11745419399) (lf 11745419399)) (node (lf 51132995625029) (lf 1004413777510744084) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129722695729) (lf 1044909887320621064) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361882121) (lf 3285391) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416622097) (lf 9150449851752004452406) (lf 35737416622097) (lf 35737416622097)) (node (lf 67626072694859) (lf 1062972118746890278) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880279) (lf 8707754992490189996044) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 9150404794865009737744) (lf 14429642899) (lf 14429642899)) (node (lf 16845856947) (lf 136354072559706) (lf 16845856947) (lf 16845856947)) (node (lf 876645) (lf 122607895183416) (lf 876645) (lf 876645)) (node (lf 139105067245805) (lf 9002776810074652622884) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14832345243) (lf 7822284261949826400280) (lf 14832345243) (lf 14832345243)) (node (lf 127556637982856) (lf 891817738707189768) (lf 127556637982856) (lf 127556637982856)) (node (lf 136905372803301) (lf 1044957723861254236) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178761) (lf 990885382684278826) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 7305739408983605051434) (lf 90119)) (node (lf 14832378013) (lf 116558433779736) (lf 14832378013) (lf 14832378013)) (node (lf 58829979607051) (lf 122604673957896) (lf 58829979607051) (lf 58829979607051)) (node (lf 16712081641) (lf 1062977070374420584) (lf 16712081641) (lf 16712081641))) (node (node (lf 9731907717) (lf 3178821) (lf 8707746009480191049784) (lf 9731907717)) (node (lf 12416508069) (lf 138550143057966) (lf 12416508069) (lf 12416508069)) (node (lf 64327135158293) (lf 990896931314827284) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279995991999184944) (lf 9002956938666584981512) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 82209907429036952849072140) (lf 3482023) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7583703057) (lf 123157516910646) (lf 7583703057) (lf 7583703057)) (node (lf 121510733439179) (lf 860285396771553322) (lf 121510733439179) (lf 121510733439179)) (node (lf 9150697582724241866934) (lf 1098955282677628940) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1253401) (lf 8855301925681393827856) (lf 1253401) (lf 1253401)) (node (lf 12953542813) (lf 136355548954736) (lf 12953542813) (lf 12953542813)) (node (lf 1594336947366314084) (lf 1044957721445335096) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 17249050869) (lf 909817289648767012) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 1098976173398310960) (lf 1409392645)) (node (lf 1826977) (lf 8855419023669752184856) (lf 1826977) (lf 1826977)) (node (lf 44535523106831) (lf 1004393985764278284) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906726059) (lf 666607514862911496) (lf 15906726059) (lf 15906726059))) (node (node (lf 9597722763) (lf 3342667) (lf 8117513256112264724548) (lf 9597722763)) (node (lf 1400875) (lf 116560715481146) (lf 1400875) (lf 1400875)) (node (lf 134704470319253) (lf 122606552743972) (lf 134704470319253) (lf 134704470319253)) (node (lf 8255332435) (lf 8707529812508821061644) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570453523) (lf 3375485) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 51133398294557) (lf 1099000916034355242) (lf 51133398294557) (lf 51133398294557)) (node (lf 16712130745) (lf 8560027921910960783380) (lf 16712130745) (lf 16712130745))) (node (node (lf 12416393367) (lf 9150512881256066826256) (lf 12416393367) (lf 12416393367)) (node (lf 1564859) (lf 8855419056655101018196) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 1062957277017636932) (lf 7852564549) (lf 7852564549)) (node (lf 2056439) (lf 7748515306650433257508) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 1062957271447273520) (lf 7231862348606289805445)) (node (lf 2214797329) (lf 9150449837458353291292) (lf 2214797329) (lf 2214797329)) (node (lf 1513271053890756686) (lf 945860934504169484) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1135039063399416036) (lf 9002749773083725561864) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 702640716170477700) (lf 3359067) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7315218445) (lf 1966192) (lf 7315218445) (lf 7315218445)) (node (lf 12618104422856248672278) (lf 1004423674189283364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 112434676557187077582389332) (lf 7305658327697637818380) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980732527781374738436) (lf 83572547584016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 8855419045659984740416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 120959097602096) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 990873288056373268) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 6420169582758764707864) (lf 6107389979) (lf 6107389979)) (node (lf 1459221260487139332) (lf 122606687084582) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 7986815079) (lf 1099000917913403462) (lf 7986815079) (lf 7986815079)) (node (lf 8658034801) (lf 9002956954059747770404) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208417415) (lf 3473719) (lf 134148203872304) (lf 11208417415)) (node (lf 1351717) (lf 113261375242286) (lf 1351717) (lf 1351717)) (node (lf 133605361361107) (lf 105013292957716) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040943823) (lf 1062924286098276360) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 3260771) (lf 11745222795) (lf 11745222795)) (node (lf 96218744414351) (lf 131955757547606) (lf 96218744414351) (lf 96218744414351)) (node (lf 1745049) (lf 891817740720455718) (lf 1745049) (lf 1745049)) (node (lf 1135043461982748884) (lf 1062926485121531916) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1237015) (lf 105562780467216) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 123159530176596) (lf 16711688377) (lf 16711688377)) (node (lf 1827023) (lf 1004418177570586674) (lf 1827023) (lf 1827023)) (node (lf 68727732084845) (lf 9003001981259928535060) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51129505521677) (lf 1245208) (lf 51129505521677) (lf 51129505521677)) (node (lf 1035945575865442438) (lf 860278797419986952) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1908841) (lf 127558314950736) (lf 1908841) (lf 1908841)) (node (lf 9482761497348356702400) (lf 8707691956389057855526) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 9002839863767970807850) (lf 1106053)) (node (lf 14832345229) (lf 131951596797976) (lf 14832345229) (lf 14832345229)) (node (lf 1486246157188947978) (lf 1004423672310235144) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1925227) (lf 1099008066416705644) (lf 1925227) (lf 1925227))) (node (node (lf 10268844169) (lf 3293509) (lf 8707773031077955321912) (lf 10268844169)) (node (lf 15637880999) (lf 9150539919346505515054) (lf 15637880999) (lf 15637880999)) (node (lf 64327135043605) (lf 1062930883168165908) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 9003056017858387312648) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 79724123619464) (lf 3195253) (lf 79724123619464) (lf 79724123619464)) (node (lf 63225878470707) (lf 9150539923744552026166) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410684874907) (lf 891817740988891178) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926621122665) (lf 8707908114877520871436) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 31338296188949) (lf 116557896908816) (lf 31338296188949) (lf 31338296188949)) (node (lf 12886425756) (lf 8043735292514105196622) (lf 12886425756) (lf 12886425756)) (node (lf 1925351) (lf 1098983324787834936) (lf 1925351) (lf 1925351)) (node (lf 16980549869) (lf 1044925280483147812) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 101160438923312) (lf 4630683653)) (node (lf 1826971) (lf 95667980976156) (lf 1826971) (lf 1826971)) (node (lf 100949364644900102929432590) (lf 122604942131212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 8117233999950018412552) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3244369) (lf 8707908145663846449220) (lf 11476787339)) (node (lf 129205167055019) (lf 113262583201856) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443416773) (lf 1004403882979688484) (lf 16443416773) (lf 16443416773)) (node (lf 16846332147) (lf 738667307924226060) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 3506557) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 131954281152576) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057693) (lf 122607894986800) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712114409) (lf 7231871355800711905300) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268876937) (lf 8855391997673941401616) (lf 10268876937) (lf 10268876937)) (node (lf 11806208975238511067168) (lf 9298167936022699835476) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16443580645) (lf 1004413780866187334) (lf 16443580645) (lf 16443580645)) (node (lf 2023663) (lf 9002893903664964468772) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 990900775847247920) (lf 2617319431)) (node (lf 6509830161) (lf 119857237147676) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 1044940126306500620) (lf 1728595) (lf 1728595)) (node (lf 138554573168868) (lf 6789167505832317108232) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 85771571798148) (lf 3277149) (lf 85771571798148) (lf 85771571798148)) (node (lf 7315169293) (lf 117661569302606) (lf 7315169293) (lf 7315169293)) (node (lf 14430134423) (lf 1062972118612672548) (lf 14430134423) (lf 14430134423)) (node (lf 13724936101522781798484) (lf 6789167508031340363788) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10182981046451145187332) (lf 8855121781696298680336) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1515577) (lf 9150666030031676768320) (lf 1515577) (lf 1515577)) (node (lf 9298167940976811344028) (lf 129749620351024) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8255135803) (lf 7231952420594004721684) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 8264843990133075312664) (lf 14698127515) (lf 14698127515)) (node (lf 15369543813) (lf 122608834625599) (lf 15369543813) (lf 15369543813)) (node (lf 7449927719) (lf 1004423676739420234) (lf 7449927719) (lf 7449927719)) (node (lf 8657969217) (lf 9003056033251550101540) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1122313) (lf 3359035) (lf 1098993765584617520) (lf 1122313)) (node (lf 1368103) (lf 138550143057966) (lf 1368103) (lf 1368103)) (node (lf 133605092909203) (lf 860288693830090772) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040714415) (lf 8707691939896383438856) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 3211625) (lf 13892968591) (lf 13892968591)) (node (lf 855780147877691534) (lf 138553498501216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1117015867253227672) (lf 122606687223846) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8121147447) (lf 7305739392490930634764) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838659603) (lf 117657408552976) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 119861129461846) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 1062954527366152242) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926889558109) (lf 8707610890496253411364) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10478164982626875818004) (lf 131951596797976) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1908935) (lf 105012487651336) (lf 1908935) (lf 1908935)) (node (lf 1621361844068098150) (lf 990907379560972370) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3219847) (lf 9002956955159259398182) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 8707908131370195288106) (lf 1204359)) (node (lf 221207) (lf 8043708241229526974488) (lf 221207) (lf 221207)) (node (lf 119860593516682) (lf 1062972116733624328) (lf 119860593516682) (lf 119860593516682)) (node (lf 7449960523) (lf 6789032397843495747592) (lf 7449960523) (lf 7449960523))) (node (node (lf 1812045835) (lf 3227975) (lf 8707809059874974351416) (lf 1812045835)) (node (lf 15637717129) (lf 105565330604086) (lf 15637717129) (lf 15637717129)) (node (lf 14295916741) (lf 1098983322371915796) (lf 14295916741) (lf 14295916741)) (node (lf 140753663541480) (lf 6272559594774731063308) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (node (lf 133603213631667) (lf 113262180548666) (lf 133603213631667) (lf 133603213631667)) (node (lf 9224371956933029675162) (lf 1004418177033715754) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543863466164280) (lf 738671705970737172) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10330428896601853558792) (lf 131951059927056) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16912957596) (lf 9298113889528636407886) (lf 16912957596) (lf 16912957596)) (node (lf 1876069) (lf 1004413780731969604) (lf 1876069) (lf 1876069)) (node (lf 1056887) (lf 8560090981101837107236) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 1062950674377408560) (lf 11074084997)) (node (lf 1564815) (lf 1277980) (lf 1564815) (lf 1564815)) (node (lf 1071978770998051014) (lf 1004403881369075724) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727060930667) (lf 738665108900970504) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624500363) (lf 3293523) (lf 9003074068540780544074) (lf 13624500363)) (node (lf 128654538793098) (lf 131954281152576) (lf 128654538793098) (lf 128654538793098)) (node (lf 121510330671253) (lf 1004411579561197604) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 738667310071709708) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 8043708263219759530048) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492372788973043740) (lf 122608834625584) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141303956185273) (lf 765693303735009300) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416458905) (lf 8265123208911926280208) (lf 12416458905) (lf 12416458905)) (node (lf 12953526433) (lf 8855446081551400173658) (lf 12953526433) (lf 12953526433)) (node (lf 15906676933) (lf 1004418178912763974) (lf 15906676933) (lf 15906676933)) (node (lf 1958079) (lf 8117477209723059650596) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764917767) (lf 3506479) (lf 111056043720752) (lf 4764917767)) (node (lf 12953329821) (lf 138548935098396) (lf 12953329821) (lf 12953329821)) (node (lf 63228026216531) (lf 1098983321835044876) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449960527) (lf 828737101985349640) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301739535) (lf 3440993) (lf 5301739535) (lf 5301739535)) (node (lf 1433647) (lf 136353267253326) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 105014500917286) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104933028069) (lf 801717702841729036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117108525703317) (lf 85771570872336) (lf 117108525703317) (lf 117108525703317)) (node (lf 66524816023577) (lf 117661569302606) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 134153237332016) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 7748515297854340235284) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 7084333434206809341976) (lf 14698111115) (lf 14698111115)) (node (lf 47834057990151) (lf 122610311200831) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257863) (lf 1062972121162809418) (lf 15638257863) (lf 15638257863)) (node (lf 17249050849) (lf 828753594659766310) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1188959098322862084) (lf 3522875) (lf 1062977062656868400) (lf 1188959098322862084)) (node (lf 1324114368627269638) (lf 9150449847353957941294) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1089990970819895442) (lf 891817739512496148) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 62129856946257) (lf 9002902895471056437256) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44531361898505) (lf 3391851) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362477615) (lf 7822284278442500816950) (lf 4362477615) (lf 4362477615)) (node (lf 51133398278171) (lf 1044940128051331110) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130791) (lf 9002839847275296391180) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282175639) (lf 7084369458605781860368) (lf 12282175639) (lf 12282175639)) (node (lf 11585104751532957843482) (lf 138552827412566) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17248821409) (lf 891817741928415288) (lf 17248821409) (lf 17248821409)) (node (lf 14020102025499227619420) (lf 7453250307880231714852) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361557) (lf 8855274908481676066840) (lf 10537361557) (lf 10537361557)) (node (lf 1613961) (lf 1004403881100640264) (lf 1613961) (lf 1613961)) (node (lf 16175145191) (lf 1098993770618060882) (lf 16175145191) (lf 16175145191)) (node (lf 3318163) (lf 891806189405732906) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 872488965) (lf 3408153) (lf 945853783786012720) (lf 872488965)) (node (lf 1319067) (lf 9150539907251877609496) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 1004384090159480844) (lf 1695823) (lf 1695823)) (node (lf 109412288176133265261412394) (lf 8707493781512778776584) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5033287691) (lf 3195211) (lf 9003056044246666379320) (lf 5033287691)) (node (lf 127554490237064) (lf 131953610063926) (lf 127554490237064) (lf 127554490237064)) (node (lf 134705007206611) (lf 860280998322323492) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255348851) (lf 7305577262904345001996) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570207763) (lf 3506553) (lf 5570207763) (lf 5570207763)) (node (lf 133053390700723) (lf 123157785346106) (lf 133053390700723) (lf 133053390700723)) (node (lf 53332555817045) (lf 1044957720505810986) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130805) (lf 7453223277486374420500) (lf 16712130805) (lf 16712130805))) (node (node (lf 101715094462613) (lf 7896134284241535614992) (lf 101715094462613) (lf 101715094462613)) (node (lf 516155) (lf 9150566958536455831630) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 990899682979577924) (lf 7047258149) (lf 7047258149)) (node (lf 2105591) (lf 828752496758816804) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3309861) (lf 107757508788272) (lf 13221601413)) (node (lf 2214830105) (lf 105563585773596) (lf 2214830105) (lf 2214830105)) (node (lf 62128917192783) (lf 1004411577950584844) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314408036) (lf 7748371176069194350600) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887580933094851559428) (lf 3424599) (lf 9003074072938827055186) (lf 9887580933094851559428)) (node (lf 3288686605) (lf 1736788) (lf 3288686605) (lf 3288686605)) (node (lf 1761367) (lf 122606553006116) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 8707601870102859120652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944596496389) (lf 5756068777307456864272) (lf 15944596496389) (lf 15944596496389)) (node (lf 135802102669463) (lf 8265096213702441074752) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766869) (lf 12818448432) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056315) (lf 882786895388868628) (lf 2056315) (lf 2056315))) (node (node (lf 1946378251) (lf 9150593946049359642640) (lf 1946378251) (lf 1946378251)) (node (lf 1613893) (lf 9298240000213807661152) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 1044957722384859206) (lf 15369543845) (lf 15369543845)) (node (lf 8658067577) (lf 1062939679261327396) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208302727) (lf 3195187) (lf 115454224498736) (lf 11208302727)) (node (lf 12953329809) (lf 100067235512366) (lf 12953329809) (lf 12953329809)) (node (lf 12470512451469814947858) (lf 860278798225293332) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16175194347) (lf 74772159791112) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 3539297) (lf 9731956875) (lf 9731956875)) (node (lf 91276186993368266130636814) (lf 123159530176596) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 2040023) (lf 860288695038050342) (lf 2040023) (lf 2040023)) (node (lf 1135043461982863588) (lf 909804095509233676) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 954848893111279762) (lf 95667175669776) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 136902151184567) (lf 136353267253326) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 891817741525762098) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 1044916484390387732) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129237069845) (lf 8855220865286147522584) (lf 51129237069845) (lf 51129237069845)) (node (lf 1468229559387742214) (lf 860268901815189512) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16577781959) (lf 122609640030288) (lf 16577781959) (lf 16577781959)) (node (lf 17249018049) (lf 990883183661023270) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9731907719) (lf 3473729) (lf 7748515314347014651954) (lf 9731907719)) (node (lf 15503581351) (lf 117659421818926) (lf 15503581351) (lf 15503581351)) (node (lf 64327672045651) (lf 105013293219860) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926084186193) (lf 1062924286098538504) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 44532435656717) (lf 3375473) (lf 44532435656717) (lf 44532435656717)) (node (lf 62126769446959) (lf 113261912113206) (lf 62126769446959) (lf 62126769446959)) (node (lf 50033349713947) (lf 1098983323579875366) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577880247) (lf 9002902897670079692812) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 105562780467216) (lf 12282159239) (lf 12282159239)) (node (lf 12550758555) (lf 138553095848026) (lf 12550758555) (lf 12550758555)) (node (lf 942181) (lf 1004418177973239864) (lf 942181) (lf 942181)) (node (lf 16980599029) (lf 801730896981262372) (lf 16980599029) (lf 16980599029))) (node (node (lf 88521223348365) (lf 8265006119719660945432) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 1004411577682149384) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 1062972122370768988) (lf 16175145189) (lf 16175145189)) (node (lf 3211529) (lf 1044928579018031146) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p37705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150c87342f187560bc2289c5630a2510e62b38438886f159c21b443d8ace10f21a3c3a9068d0d2e1d4834a869b0ea41a64385874e0e12870c0af21c1135e2b284d686930ea41a4451b8ac6146a28bc5630a2d14562b185148a33158c28c45798ac215e288cc3a9223112ee02184baa40716bc36f5201832a47fe46b8821923a20827d4c52b1f5147f60fb823aa3f700bc1e351f99fde05328fbc4e70dc147d643488c391ba230a432c91d10c947ce031823aa3e3199434851ef84b6044a8f6c6cd23d70f1c8f4c88f12253cd608e91ce9e5f3cbc79a51e79032244a8f2c5e10bb21cf28f1c5b707a1478632086430b29477e0eb8164a3bb1eec176823aa3b701ac2f183e69fd303ac073801a9e6315643e8856e9e5f3cbc798848f1fd13cbe24384831e5d47362968fa8a14f121c85341ef8f9214b485e824511be07bc416c88510593ea612891cc9e4b3c947d38f1b09023ea22b9c5590ae54766330865f0b29475e46b891b923a246a85ec559048a14b42b74b4596822d142288b46a15b3d9c8568485217947563cf87a70f29473e017814b1fdf462c1e34feb8d7a473a79acf351fde12147f551d3993237e42428daca3a341247a6848520dd473e09c847494ab29542968b82a39b15643e8856f228e0eca8e5c6310b29472610f82290375471e11382350375471602283d0a38704bc23b51c18aca158427751bf8ac6159423851bd8bc217743dd51bb84a606ea7e0c12f08e93c967e08f2308fa3c927e0c48b090a3f028a0c7d5228146e62e480510bda46de03c91b591e6201646888049e0f3bfc78084211e0d46ce06a82e2a36318c405b82b885eb0eac17a51af8b7a09b28d6c59d0bd946ae17891a98cda19a42ca43bd8fca0ef28d3c59d078d469614383490509468e8d18e5701fa3b628d1c101020a385a55cd1a315722a5c550c35715412ae61a883551571468e4f889e306a627928d0c04102b5467e5bd8b890a422e028cec3a70d5e1acc1c2519b805646662d183c8911f234444751978b7a1b7a40cc8d11031465601e826ca32716d43c786dea3231e4425586e0a31f07a48c6d117226e462e448881b90f2206a741ce83091a12047434e839d06121c74547638b1e16443b151898b5a17648ae51878caa0e8c18080d505c146160718110a30715643e684450ae146062d183c4a2ff03f44ca517da2ba1f4c3dd517b8ace15941f3517984c2033a39bc7250e6e1eea42ec92310b9045631e8b84821f0454111810ea2ef03940865175a2ea16a42d290b2a2eb3eb42d08faea2e704e423c433187420cc28b8c025078a01d48b7c7ff1111450e1ce9142a2db00941e2406580ca03bc1f3514d8ace45346774319803643ac18c8348a2d702b420b5169888a459e21f898ca2cb21ec429c93510a5458e1128237021945862ac857103da457e46a88279256209a8aec75322b71d442ca515984be033e07181128197032c00880cea2af02b420c51558c5a10543ac8594a2a70e941de515184be044c03280e507cd10ee2b380ef0875453e056841aa29b01ac1f3514b8eb2119c28b51498b5a189432451479102236e46e88daa28b097c089514384a20ed28a0c65f0f7544fe35e8139064144f6071825f021544ee2798b6ea2731ab42ca86f70dc544de247811d029944d62cf8268a267174402c83dea26320e43ffc9250ffd44be3328694a25b01440c38078a25720dc13451298eae1eea893c7d50f29449645e89351039448e3f58886a2431e4c325511f86fe08ea88ec88b11f3245447c511b83f608ea3f9c7f312221b3a88cc70503060d2244ec89d1246221a0d4c1a9033a08ea88bc5a7005e445624783c8a227121c08f814ca223053440bc83d0e5323f440b471d8e3a1ca43dd510f9046237448f510d8966057a885c6630d294426111822105ea1ebc1a551078cca0bd2709c3a102d21bbc199871910c624d448b41658eaa145a0afc1650026057a39ac73505960b2470f47359c260b3472247238156031234cc7230e6a1eea349c6930f421a6287ec631016e1062095c12b025208ea486c85d12462432421d0fd108510ee337843a85e70eac17948498ace10ea3fdc7fb109122664688898a20b248c44e48938b7e09b23f5c7eb1125440e00091018b9609da87fc89321fb248c47650fb912a227a87cc179047522d63f988b4a1ef17241ee48ef8bda1fbe3f788eea1eb17b42c186c6912b1fbc44a485f8c261032422c845124a217a452c925108912ee2dd84bb07a10bbe1d582ee8fef1fdc45250f38f8e1c52878c923108543be2e585eca1db04bc24d8162901b241c406464f84aa030c108417d82fa060400d464b8c9e162c32550eb82fe05ec00d50e98ac60394070801b08d2145c28a862d083105ce0ba81730035439e3aa81cf0a2d249e34a85ad0d2d21be4378935124d0ece1ce83b28dcf04b4190407f80fe021c00d46e18dce163437050e59da63b3416790009da70b2c16482bd1da5438e7578f91058e3dc2870c2e70565437e7e88f93059a3b0286ec2cf05963ba286dc6830d02427286cc12d21af1acc19042038b361c4436341f98f4a1e8c0fc820304754356244847d2131434e19a836ca1a3164418b8284a19f018c033823aa19b00fc1e850cb8076058a864d0c92196007c0118e92a197432471180291c2143260108027005a384a863c2510761) (ReplayFast.packedGroup 6 0x1f5493d854707162c845c18b5f150a2cc4128865b01ba0aa417b922722ca0b8256bc5470faa2e0c56b8998a5e326645c18445170d4bbe35986e2a30f1d3c8c348ff91ce23fa976c1710de608744348330a5d700cc06252e1a5c2074c18e52e98b6a1b7a973c04f04f14b3e33792cea5c344fc970831ea5cb0c7c2c69194a5c718bc15c482986021a220f9c82903e54b8635d8516a5bf0bbc15690eaa5bb0c547f452db885a4b6645488d88eef14ac1258776a5af04b418e4777a40e47743bb52d5866221ac3cd520b8f86482a969c27d05e94b467f482f4a59f03bc17a51878552461c42a8376a59b1bcc19852cb887646c4908481f802e056a0f5c81f03d51f963f28578a5931e743d092c78a3208ac42452c586b6454c3cf87a1257121564388854905b07043a3882d03e14b0e410882ea58306c40af52bf8b3a0f1295ec7ef11c54ade13d82f105de1ebc95b52bba512103a95cc27b05ea4ade118834aa42303bc90852b590162242959c5ed25631fbc44452af80de09bc2f382a2a55b0244089528384b24a0a955c03f23c54aa68ee9206a54f08ac08952a5904221f41ce43e587ca10e2910c25124414a8e2c585930dc524c615b82b30c6224c2950c037253f16e4136529d917e235a94dc3e50879041e06b8106a4e749cc1e3481181ae204294cc7e124cd07260e481cb00354a5e1a0832091ff23fc34452918caa035446988d910a6203448291872522041a94ac60b0d214a4e37e87ba8d6f1adc3dd5291858e1a22947c04104d94a362f6928b8fde20e2944c7f710654a1e02081baa50b07043a38376a5071f842bc52818c4e0ad293dc66501c61a5c93d81129da30b2476850f98aca43e293fc7e30d2d49f60aa8151003549ee1489106a4f321e447552058fca09642bc820f240949de47488bf0991151e3eb8546a3ff15cc8ff8198a4eb0bbc17a8669057149ce4208890a4e3023412d925d24df08c40dd526d8762485c0cc526b8ec2146a56bc44115ad49a633292678c161a5a932c25d06ca454a931c091248949860489158a4bf146c28c84630aa94976046825b0215496e0bb8348a4b33adc76882bd1dc1495e2c68320a4ab0bf406a880ea4a700ec063480f8766203c083431b8eb60c6a928c0e102250c6e0e8831b0709493e0489178905320a441081949263076428c482d8ef220b44984ad795ae493630590c6a49716e414f52498122043a923c60b0d2549160728112a4870b3c7685241811e47ba91fc2b7070948f61f98112a417482c2b8523b839e146291cc22b021948de0e185290e8a141291ac3f10225486690c8688a46707643b08518a4630f8421c522fa44e48b6440922b91b615ca914c7cf0765203e407888090ff038c17945478a8e09642bc484f87660b54427887ea44f1f441d9522583d23d228afd15f03e1488e0719212a4431f441d991470ae1487e05680cca43b1d5428c521b9106242a40fc827103d486690a8572a42f208c440521591b62422909c66505e5484633782f2a41f196c171520d916a2232905c77923bb23f446a43bd874a0ef28d9c88111b63cc28d5c88f1065469e81b8ff3058e3b628c7c8e711a545861f383fca29b095c8a9405d80b6017411d514184ba454a89bc21d11d5204608386891022242a884c663087943d62d391ec8b0f23ec2c350e98cc61a3a863c6630d2d384e7c185a71f2524f629792069277120c79f49399c2a399c1638e4c926f3b9483b82c71ffd24d633282f0926704e435e83229257037c87449298756477218cc3a9063124962cd90f492470eac8d5491d848a45822b7c7c90add24561aa8e12922300948d349078ea6450246ec3a3236523462b2914c915700bc8c74885844a44221dac02f226d0e761ce83b485c30e8c17045718ab215c2199c3a106650b8e1d182e285bf0e8c16f432f87420cba172c3a305c9156e1ce90c687630e741d843af873a0eba282c55b0a0910b62af842c906322144184883910a220a43bc88510ed21ae442886a90b3221442c4851910a2142412c885104920464428810843b237410e482b91ba20aa43cc8dd1155203e46e880e90472374411400d90f2003242dc87910b5210643c8840901721e4405480790f2201a430c87910c11fd646887f4916f234445b4905920e2412454c9071151213e483884e917f247445f461f9256187a47ec92b125122ee49588ba90e324ac438484d92562132473c93511cd1fe649a87f8918f24d446348bd926a22f2431c93510c523ee47e8910919f23f4467486d91fa21b2466c915119922be48a88ae914324544504809922a202232ec9250cb922b649288ac91c3248c47047e992461fa2458c92311611e6e49e879a91ef24dc3cd48eb92761e6a474c9390f35239e499879a8cbb23ec32e461f91ee187a2c3c8e70b0d2396472858691c7238c2c348e191c2161a41ac8eb0b0d20ce4748586843b20cc10e4831906a0872417c83104391fe6417821c801b1fe400647f58fea00323f8c7f100191fb63f6800c8fd31fa40065209808612dc1e84375873e0dd21bbc39f06ed140e2ad8502898b157426244c78aba131a264c55d099110c62af8430885f157c21752078ab215ba8efc56323bd3cc61288f3082cb158c0b243bd84c60ef28c1c24f2305450e3e89142a40b097c8c251738d7a45ca8a5c5632295441e1d59106a1cf)) (q (ReplayFast.packedGroup 6 0x20d257fcdb11b6a03f44c784511325218e1fa8be727120ea424b84a909ce4e2c27284e315fe0b6c6dc8db509e6282c5be8b0502d64c4c376934285b72f9c9c482370f6e10f41d483a505b62cac5058b7916fa2d6458287cb04924c4c210922b10d10b6e5f39389046e1edc21e886305b52bfe6e48dd100de1edc11b87a5044a1a5c0898d39020a1a0c4cb486388422c0a16dc55d074e0e6c1d483ab074a2c945ad8b1715fe29ec5af8a0504961f240e3874f0de605c41a9931310d2218c432821d10f623a416d839c960737842798ddc94ff13cc5274a0997ce282403793890f6e08dc1d583a507ea139c27084eb09da10f41e88b2914fe2d5c5b88b75007e1f24128916313222c0c2209254941301bc5f39389074e1edc11b83a9075628248e283d1001e0044009801d008600fc1fa8285087a458c2c7859108320aec19287f51636137458153998f221b729c9c0fd08422632581c7b70f4a0eac1d286971606257c4ca899722d225fc17f8d3e96372644581c0fb01fa34fa504cbe7271208cc3d9849709ae28241d4823317ce4e243d9849709ae2c0c0b483a5165209241d38b1b27162dbc0e383ab14fe1edc11b839b09ca10f45ba8b5727264c4a946c59f251a44d29cbc5a904d14e568988078a7274e3c434539199920a1c6c2538f8abe037410e494392860d4c4a24817823a205a9c6cd13058632e23facc4f183a30f46188c4117b63084614811d00a2029489a87f5107d4e2e3d6822d092e12a428b538987520eac9c3c5e300d60a129c2c02d0322205a9c1c3a90756105420b93818b1e4dfe00a8284a6fb18948a7537b8412031a9bcc507229d4dd62dd934a94e316ec9ba49d787520eac1d28a7106aa275a9bbc6b10db94dd625a90cca69b0e9c1d481390d7a0c9267dc5b1219933de5a7835515f5216642c879a99b70e9c1d5936899af0e9c1d5928099370d4c1a88c5f8296479c3664c2584120e3a5f3d34d26ea336c64d937717ce1eb41d387a5074a46541c785bd041e1e525f3cc2519ae4dd467d8cdb19361edc3d283ab074a317c07d8be7052e33dc348867d19bf2adc17e8a6c98bf4dd49bc8cdf19ae33ec66d8c9b0f6e1e941d483a518be0a5c67b86910cfa2a7c55b897306a202344f74c5fa6ea4de466f8c5f046608dc1128be70376042c0c88940a6f3309466b8cfb19b6326c3db82370f4a0894149829517ce042c67b869101f619f44b95377874e0e941c85375874e0e941c88cdb26d6326a9b9c6b3063d4dae9b883a7044a08b41d2879326d54dc62dc9194a69b4d349aac3a7074a0e3a9a6d34d074e336c64d80410f5a1e941d2826d0b7208343ca8390a69b336c64d8cff808246ba678c3a9074a06c4671c73306d9336e671934d26aa338c14c8be7004616ac134883f10320ea41d2873b06da061c0d88c5f19b6052c242847b091e33c467f86b119cf16bc3714ce399ee167c6738ce3006244d441f888f078a338a9b6c78d0dc147d68fa932499cf33dc9aa87b707520eac1d2936d19f6339c5f3809301220db466b933d0cfa33b655b8a6d05fa25ca673d36d19f633dc2cf935507520e940119135107e20e440287ef19da1c241b6818700f201441f48ce699db17c433d8ceca6db4db4133829f26df16dc9a5536d99ee4d541d483a508f612c462f8cdb005a44d441f88190296061c272836ca6d708441c7536981560aca9b3c1e90299205e0a5881722694d96384836ca6c717249b0c05107bd4d7e01693598296205c1345355a6aa08cc1129359012606ea9aec5c923594d669aa8267035e0a6a7e0c4cb1f814d5666f83a9074a2ae49aa872f26b14d6e0978160a6b3099c14e53578b7612bc9a5535599be0ea41d28ab90f4a1ecc9a9c60d0e794d4647d883ca69f1d940ee8392a69b0fd4671534b80720f429a4c6a30d994d1e3c7839099b70e9c1d48117023a0c7466d53458de605c49929343a3ea13228e1c6b1238520a632a8828a683218c43d533f8f9e0934184880e930309441278980a67b1f6c30486908d6f1aec35b47798e8e1de299dc7e1267309842bc53378daa1b6c8d453358dda05ac26452db849e035c96d8572a667008c2d4933180f24cbe8988268a65b013c012807922de0f0a995c1d90ec2145a994c0df01c2006a3f2c2630fc94c9e381834c820f093c2208106a64b1bcc0b88332a647097c98dc36726354c861549284a63f05ac37684c6a63b16ac1e3531b8fbe454a98cc52f0c7a20b298bc573262621ac46f5315815603328afc2450386148c8af9206a6070d54981531386aa05a43778332a6234c4416782cd1f1d4c4677282cb1d794c3e9878ed905963aca987c2cf059a3e02986cef505923e8a985cfcd20ee0b247874115822a2e02984c18309ad4c1e1258198a60b1bb438a530382d24bf2980c137026608ea97fc2cd1f954bf63e491ff849647fa94dc00f002a033294bc3a7039a08ea868c53d0af12e8e076866325352e563ce875b0ebe249c2ca49b1972a11044d84b21a1a24a5a170c54716422e0c17089bf887e2d7a170c2e1170d269e4d38bbd138611045d149a7934e11142218ba0934f26fc21f89a6a5f719bc077843ca3d347a436352f98586329297bc3ed07d60a7a966c17125994bd6100812aa5e702ac56b5227a5660f12590c2e10a8e4bc412a926295af189c15b42e18faa493456b838d04aa) (q (ReplayFast.packedGroup 6 0xb2461c4c0d87520eac2ec8285002e0054024800f05220a2c2d38cc91b7a11ec2448cc5181a351c0188269266620fc0c3880502ba01dc07d8209189536f62d38d93004a0f1c6bb889101e621049bd82691b47329407d8c209b27169c6848be299930ea41d585d9050a005c00a8049001e0a441458cc91b26082c0664d77804a35da6c9c5a71ac632945f18c21004a03ec6bbc3c722de01da6b1c5a71a1300c46dc4cc988f63046106816296070a3c696828b195a0af49c08d088f670b6c5f387b316052fd60c391ce97d7226441949d7804a224444488070fde01e41aa91ac8f673044702828927124e0414387b31ae6364c5fc805113ae23cc4028beb003a010403c819118e52fae6858d3104da16e41608da693af4e246c985c91a6238142f5867d19911ece143938907520eac6b18beb004a368c3d98d7717ea014403b80f301920054142858904d91ece9c48d63050e2fac6d1802507520eac91589d70f6601e403e804901f60a1461e8a778b1246523d9c7a507521ecc1d28dbc93af1e943d98051271601dc4eb91af0e79275e0c383ab074a0c0c17c89d714ed48ae01287a507521ecc1d28d35271636f60c391af0e7a2ae26d1c02527120a2414383a90756003c01e826b050a170c5fa8da30e12489a5facd771a5a30d4028922a97d72fd42de826d05122fbc9c08beb007a0afc5ed4bf585121e943d9873d17ea2b226b1c80711ea0a246de801d004a358c14391af17ea46b26d1c233044a0ea41d2826d250e2ae26c2c00f04d9304670282891b4630440128d851b7b201c44883c49b0b4e246de82891822014401287a50f664e442de828700f21cf40c38d84a7234e246de8289182201440128267272201e40c8928f19154e7e2c7864ca7030e9c1d483ab056a4e041594e05a73e368c2d18e050b4e374470453a1900a4e2a9cfc5990b3a33266d38cd71a1634c49b882bf18712c0e16d8b031992167c2ce8cb09993368c2d58cc896070b6c5818be69183219441746458b1e1912454c8a911814e763c785b50dba4e6e2c98644a72705ac982910fa21e06529c6c6730bd536d631291569a2716d43c686dc97fb23ec3664b0396062ff46588db51a2613b45818bfd196236d4689873317fa33243db87a507520e946568ca5197a1a5c3418dc5955a27bc1a88a9e9a270ea41d28d1315720db46564d138b6a32c46898ca9030e371462d9255896637a63c786e09b8b04748e7847b090a1b8c3588cc09b6b33246898ca907520e946688db515921c44656836d030e06c479a8c5a9b6b33243d287b30e121cf49c48cb5051a2f8c012935d1abf34544794bfda7121e941d487b3075649546f48dbd1b2637140188d5f0e121cf41468bfd04d220fc41c888f0fde24448d6847b0906123c2e18db518ee0a1409781b1001e05826afd3891a26357c1d483a515921c446bb836d0362061c79a8c769bd335bc6f44d8587520e9455c836d1b093cd62478f349b9300c46e48268a717014403c4bf598321c445fa4de98f4a1ecc6d18dab1bd22fe41468d7327071cf49b2c71115914d1e0168191266149566e88b02a45703ec03b4de98b920ea41d2802300a209a441f8839100a1fbc03c85ed030e1c2455c836d1ae537963228de18b261b7a6eec18726c9375623d83c69ba30e9c1d293469b9320e43f7935c9b83120c6dcd27304d136c68d583c69adf00c468ecd1d04d13486028819100f1344e1d383a907560c7c18e8591002e0a1260ac3a7075236ac9b98d5a96072c0c60a8cc89a1f02ac15d4c159c0a0b2c6a54b03982a343c5818da7059634c2581cd6300622c0c6a8913510721fbc2f586831bd12c0e6908c0116060ea41d5805f050a163c6894d63a7120ea41d585c30b920a1402f8bfc9a431eb41d387b707520eac689858f0c660a1400a82b29a3b20fc68ac88f0789344e1d383ab05960b1415a8d029a1f1edc3d283ab074a33343488ca50cfa341e59782f715053056037938907f9302641f888f22d930061d383ab163718c405b82ba962f19f42f545b1908244d2192c8c311d50b6e5f39389074e0ea41d582db0b12165c2c5858d0b7e16c42dd85b7050a012400a801700be0aec58b832519a238341628d24864b0e9c1d4832507560aec58d8ca91a0e0b146b74b1b874e0eac15d87b7046e300458d8cc91c0a34740118615087a37941348419106e37448828421014a103258dc6a3074e0eac15d85c918121fac4708b1b21ee348420f86130832344a604c83711da17ac6028ccd0cf632f2602c02322692c6e2e48b1a98030e9c1d582bb196a37041628d0e96371fac47090f70c3a185420f84191ba92c5e60a8be316070b145f547f58c2a238216dc3f50fea0fdc16d84e7238a0f445f1803f17b60b245f742db8fea0fdc6088c050f6e1e9416d83d1007e458c5ed8bef0d2e1a0c080899685b71fd45f3938907ee2ff411b87b7087a125c254938b09ca13642718c09181a4e0c60082db22752bfe30e840c9413004c1e848638fd244aa3facbe727121edc11b83a9075610f43fa938327160f440078011050a163c20c47f597ce4e2411b87b7087a0fd450484bf00de1eb41d3822d07520eac43191c507a2003c0088013003a010c01f828522c6163c2c885c305760c9423a87f50a364e3404d8aff00a24e4c63f8de51bba32f468a8d63023e00342cf861d0d56) (ReplayFast.packedGroup 6 0x312c62b8791195930a63dc8c3118c630a408e85ab00620e9c1d483ab15362a9c534830f04d220dc42092e498c70474631827098df1fe443d427185b60e9c1d483ab15362a9c1388a6898c704742d580310916123c6258c5718c630d4635c7332321318e16d8bdb865209a441b90f110ba0c442c18279009e01645ed83f1187930661558c1918d6122c2478d69276235c260cc2ab18c631bc60c848b091211f46458c9718f6320a60cc2ab18c631bc63b8485091e30647008dfb1bde31ee2d786b10e5e1b8a60cc48f090a047463185ab00620b6c3db823704d220dc9d88e091bee31ec14c8c19009e1fa40528dd90a0e4de48b5859308e2132c21e4c7b85b60ea41d58d8f0652297c16c8d5698ef322c64393b1192e0b6c63d85d107de31da637c2db0b9634646378c8718f64ec464b4c7b8b5600c4351848304d2320c41b88e10c1e18749bc8c7a98df0b6c2e585ab0062122423e8c9719061ac46488c6f065209a441b90f1199a09d2648c73323260b146484d198b5600c41d483a5023a122c2478269106e20fc878881926aa077410781451c02061c67182db0b96360419493af04e9318e66d8c630916123c68c93b11a49218e1d383a5107e20f440c88fb029a4d3c36742ab8b563422138c2ab0b5600c41388862a733049c9cc53b1874e0e9410783938f220e4a9d7c2d91a8d4e663558460a6d716d437252e585b60e9c1d5827304e220d43f4860f012a0aea96bccdb1a153836312864c99a30c0413b4ccd85b2319a662c7330dc532b639986e099531f2c38a839d18b7220c49048618626218441a4b238f7232a46588b2318b632b265cc4f315b9327e25692c098b730841d383a5193e309462d4c9f984232e408e8e0d1226327c66886a31989327e1d383a519b60e4464f878f199a0b046524e0d805e0e9c1d28819111e383466883910f1e46646664e0d874e0e941da81dd071d33162d3802f074e0e943678765072a07748fc4cc1a3d61b3a029c09d00a6003265cccb9090a120c62d8cf119a132e666083a7074a32e4662820f071d32e62458c5b007632e2687c7910dc132f62c585930db932e610490ec993713cc2304c5387522a6a591cb2318411fee3fd8890989f09d460ac58306212c8e6528cbd19520b6c19487b70f4a0ea45918ccd0d2a1a045844b2399520b6c19483a90756343c64f82d914bd1ee660a8c4f18424d341d383a907560e9418e92d7063e00642c986b30576327c1c88cc11962316c24287ad074e1ee43d283ab074a0e3c10790e7198a12f43ca937d197213cc59182a91515313e1d383a927460c7c2c68c4f232a315a627c3a707520c7418f858d0b260eac00c82bb0d36045c9bd8e0d05b6313c6299195187230a461682d9091e00bc1d483ab074a297c64d8a62989f0e9c1d4831f0b1a4dec6278c53a32a3072627c3a707520c7418f858d0b260eac00c82bb0d36314c7068c4f232a30e2627c48f232a0b6c61a8c2905260a5430a8bdb189e24442e591aa98a74dac62983a707524b929b5d37b074e0e949b58390a22b06448e74e0d982a38342d385a1196230e49b88da69c1b30549cc85a32746334462b93711c19305618691150b5616a460a53ad8026006406453ab806209a29d4c01501914e9e00993918032031a998c04f266148ae906845ea22b4e44018937b269a445464193a31b82325a88ad39100624d341d383a904d220fc44791151a12121491553a58f2619329d1c3a707524dca9c8cc39272234c29ccc30d18294e4666d82bd1a154dee1d383a925ad4a1e38886cca4574dcc6fb50fb9a16381616c8d309a1f0e9c1d586271a1d36f6279840e9b4720dc41f88390fd620143f78d9b8b9201442f5807708860f72600c0511801364e2e48d1d8cf617aa65ac5c9181931fe03b8c41a36a17aa606c6830bd5300621083dc97cf30a46008c4097c717242f54bdf8d2e0444341810113492c1687d840c96071ac423a47b3823e444c367852908c10b6e5f382db0f660a2c1488b0516062f7c6068031004a2f8a606c3a9075617641428017001e0a441458c0d19a22f8c11b822518fe08240858da312d131fe2598162981b16ac68e4bf9841203325efc28b17f12c0e5828b0305162f7c5fcccb11a620af49c08d0a97bf0ea41d58291051e1764142804917f216ac0188c0d17be319c134883f100a31fa606c5ab268e08cc11281bb07520e9460c872f15712fe6148828b271232d45f18c5b19a200940c885af2716200c3948bf9029611ec2458485198a330439786b127312fe608e811f19524d346604b0596060ea41d585d9050a0054024800f05220a2c9c48b0517f2169c6068cb517c6316c0128191091e4e2c664d16f078d30362d3803104d220fc4028cc9181a06446338c7f80ee041463f4cc98b4e00c4134883f100a01e4606cbdf091e364a5fcccb117f234c463985a900460644134883f100a01cc07980fb019230e2582cb0307520eac2ec8285002a01240078291051630346588bf91a6216a40118269107e2014582807701e603ec61c820b018d2c162d48bf9004609a441e88fb107e201400b80150092003c6648b0500e603cc9bd4b058b522c14104818702ba11ec0c383a9074a057424d8d9b0d421b341aa835714792c160c38d9f0f5a08b41d481dd02ba11ec24d8d9b0a2e1a8436686cf06aa14a45824cc99a62)))) (q (q (ReplayFast.packedGroup 6 0x29fc6f953cd8f1a12ac9e653bd9c0e4f549de8dfca41316dc90453bd9b024f749de53df8aca158c23d848f090e36946f991e3002611ca9eec5610ac607743c98550a7ab381c9ea8027005632349ee8da4a7ab382c2b2856327aa4f749ef8df3025e11e42c6928f1a994f7e4f384e72386374c7058da509124f629eed1c31c164f5c6f984b127b711fc6e993d98f56322a9ebc4a51c014f5664693d51b4a16dc9e98d4d9a9a332a9eac48d03d222ac88b8d6d11224d5440d8df3023e051a9e9c04504d94f462b285630ace105c20a80190b2611e25e6cbcd1121462e9e58d1f1b3e462a9e7c01523494f362b085630a954f2e2b18567016e18c420e53c98f22153a9e3c6b306454f166cf8e06a253009c08f84852252466a9e1c7910aa14efe3b28550944b130c260842b085244da50bd3bf1449284e2b18567142e1144509494981fa10844a453c19c0237ca9dfc43f144d4ef623d84ad095212542558c8d1b4a37cc705802f0b4e4eee08f93b99fde051a9dbc3791a3d4ed62b18567082e1054008858b07a14ece21f8a0e943715842b38a1b142610fc50e40db81b2036c3f453b192361c629d7cdab26e208429d5c5bd23294e962799379a2d6374a9aac5650ac645ca984c379071d4b961a6836ca5ab36ac939ccff0f2948e602184b102c135361648d4ca42b479c36751c38ac6159c8b590fd1b3e314468f918b858e381a510c5650ac62dbc2908b76942b15842b28567142a288421f8a22a307158c2b0820d0a9944a68c581469ca7394c87dc7b50f461a5a7e0c4bb1b493a0e20a8dd29ca715842b28b711ca615942b38de71d0310fc5ab4809891e12147058def1be5200640488009ca715945b94e478f9a11148c192150d1538f6047810c9c5f02ac313864b07120ae2715c5930c9938962b285630d361a846248e09825e11e2408c81118a138163c6854a9c0315942b18dbc9bf704b48d04df788f6123c2428c59189237be35891be9b7b04bc2394c45841a153a408cdbd0b3a0f144438891111243c442e881b100e21043f78d731022307c6228c371bde09a46114def85260a1c6178bdd184e172c0278cd18bd6334403b4c458e121c4462c878f23261b8434d86b10d6611ec6248c33023e0c441aa814a902336f42ce83c511121fbc6b985610aca1c2444888071bde13bc2598c590e1e159c31a8df71bf62f744088c3f23b6309c62285cb0bd61a0c617481191121fbc4488807110e1fac2e48d9b183a01442f580770ca60c1c12388109bef15842b2859d078a22243f78d730e1222444038def09de11ec6fb8bdd1bf70fc461f8c45196a30ba6fbc5650ace4e2c9968dd99bb230fa6f7c5650ace061c0d78bdd271601e461f804f1bb3476c6134dbd806200bc6118c1f1b5716e49474d9f8ac6159c6c7c625082936062b085630f26152a6b9c59d0aca159c9ae8c3f23b643bc6134d718f861dea6b4c6a90e8e0c4a1b4c25d06d2454a6adc5590a561b142b791d70e2934963ea91289a330d841a54cf1a56217aa66dc21f24710f3e1e683ce999b0dbc15c4cb980b209da32cc27704f2196437792d4990f026c6de4c4f8b0a11821e7c0390086313c719803900860f3c6438e309923117c00483de990f011401c8043059e388a1e7c03900860f3c648847f1c5e32e46438e249973010c01c80451c460af47134c91808a00e40218e2319220b0c7124c9787ea0a92645c44f0a3a322a648c03900860f3c008844f0c4e3244715841b0c4e321c99582b8992300e402183cf07fe113c6418781190e144c65c8e2e990f1e4c6414c4f990e313a645c5131971321e2438abe9907189c3264c778c4e1922627cc4f079e00e4022844f1c8e31dc74182c3274a189c7294c77807200fc63b47018e02165263bce811cd2043c080898e98e7189420c4c4f87ea00e4627848718e6011401c8e451c8631dc33d8e3c98ef1a4c5b44c73859e0b247334c638c62106a627c039008a3a441678e469897061c2774097812e1fa2623c1b7034e08ea61ec54b039e155261ac54b0aaa073c28d4c298b96013c13b48b986f20c8a42fc09b10bd16c62d888b8983b172402883dc980317246004c198b964b9a5f3c5c90bd9229645287ec97b70cd41904bcd9036052a530c7052611218e01d81630b9f0064066427184e230c2187d20d079109c6259830f189616ac01882db0b9e2f9c1388c470d6233c47e08c35187a0ca42e8805904d209e4452883884e311f409382708b9f312c3d6822d07fe14648e18c47072711f465c430f874e0e94106839284eb0c3c13a8b230b9e21162d593aa8b9f16ac018847b24e50e6e48b8718861f09d423d8b230f72356c61c8c7319b6342c18782c51b4d0c3e08e8dd11b561a8c431427596461ee416d8bdb1ab630e46398cdb005a0474685830f1c0a09d21b8c5a90d4609a4196c31110ba20da13ac32d106e09a42bf857b0622211413a432da1e22174627430f9646306461c8cdb1a161ee46ad802d179a0b6c1d3839b07560e94194832d1ae630746148dab0e66298453186e115920dc4187878f0f96369c38a85a50c2a245c13488e7106e173c4704c29891a367c1079354983b0b6c61c8cdb21f5306661c8c19075629a260cccdb1a16381416d4863805a16a4431826897b72c8c3dc82db006216ac60c8c31183a04746148bdb186930a6614848b091e) (q (ReplayFast.packedGroup 6 0x89c2b38de7021a263607e898c914f382c2b2856308f6267c6468487114e37ca9d2c10308e538f6450885e933f11ec7058239044e4f5c6f9847f1bfa4f7c1f483f718a2379c0868dbf182603f443b8421276a374a43bc5650ac6159c4cf8451134103de70580f708f638f207bc0f7274a21dc6c353a59c1603dc0178c8d273e37cc350802b18a200142d38003030e1e8c3d885630ace0d3c39e8ba51bfa0f0444388b1274a118243bc025182600c41498cca81ef382c2d383c9111a23ec43b86a10d9a000c705887701ee04f422783bf030e1c248e093bd09794efe12587c9240e475c38c53bd8ac21a842d383c9111a23ec448881b2387158c5e6d1130d9e23260ee93be813f027c02a800c81ef382c43b86a101ee169c1e4888d11f6000c0c38c8d179a1c2436788c9174a37f25e6ce0b10ee1a8407b85a70792223447d86c7119232343b28dfd0ac2158c256854a919313cc3b993c51ba521de07b8e0b0b4e0f2444688fb110e2174448800317b215942ab85631be645cc6b68503273e3232281c6a31036169c1da811d0d9e1b3411f81c31ad20c4c18885290a0605a446488cb10ca21dc418931300a64a1207bce0b0b4e0f2444688fb1122206c443885d00062f642b2856301ee37cc8b98d6d0d462f346fe939f191a0ed408e86cd047e077c1888bb50a5e1b3a5dac5610aca155c2b18567176a2e6c0b8931f01b6391e45f882e979b382c44688fb1122206c2d38bcd0eca12542b2856322e635b42b08e010a9e32340ee83b4979b382c2b2856322e635b453fc6a30d9d03de70585a70792223447d88871162000c0c386a108b6118408f8c8d01ee37f45e68a7f0d8e1c245d24bcd8006061c3d187b1069e1cf45d2c4ad238129fe6fe8c8d000615842b18a7f095a2e9253fc16b04961f0c900920681ef382c2d383c9111a23ec35080f71c0e169c1e4888711621a84230811f191a22444208dab04d2332a07bc5a70ee61b3a001d1c31ba629fc30980f71b4a391c6fe93bd1be613cc23e8003179a382c350846100160014207889d23312f369de8df31c8e37f48e18dd309e603dc6d2847d14fe000c9cc8d6d179a323486c93e12782332a001c613116622d4450888d081e000c8cc53e18b7a2f3464680f71b4a391c6fe93bd1be611f48e18dd309e6279c11a87b11a320a24609802509664f8a9e0cbcd191a03dc6d28e471bfa4ef46f9847d2386374c2798a7f0c2600c48cc8887220a22c42079399014a35b468f86b3025a22e25e6c0f71b4a391c6fe93bd1be611f453f802f023e2f329dece471bfa29fc07b8da50aca158c8b98d6d273e3234017848b023a2f365e69198a73f126c7004e47a7c2391a729c06122f5391e28e8a7f01ee36942d186350f6a1e8c2b285631bce1a3c9cf93bd1c8e394c6f98e0108e6323408b91ce9ca729fc07b8da513ce394c22c84572782304c9f38887233200bc0d78c8ca7cf29fc07b8da50b46470c6e98613220a10342108dbf00c245ec2e188e0a78329fc07b8da50b46470c6e986130aca159c012916d110e441420684211b7e476c67c804f0fd1391e9cf8a7f01ee36942d191c31ba6279c2b08567000e100c5c88b930cee1a04723899d22e2023c609539f94fe03dc6d285a32386374c30989e71ca620246468e011be611440d78c13004a45b44438891220a201c207800700f138f624784832782323207bd39f01ee38f49efc5610ac6083c2a64e3d8f6a29fc31a87a30d1e379c4d38df31ca64f7c228939f2386374c11c8561044e159c71e8b91175610842218dbf27ce26b271ec7b514fe18d43d1868f1bce269c6f98e5327be11449cf91c31ba6279c11c82271c7a108421f84411b7e26bc9f3c3ed021938f611c82270ace2e4c2228e3d13394f7e8e18dd30ac6159c1f48dbf1bce4f6e2108b58a77b159c2b18b8f0ac22e943da87a31bce1a3c9de40f7a73e269c6f980f71c1629fc31a91c31ba61eac3d185631bfa1e5423f8ba989e61dcc5d4539f934e37cc07b8e0b2386374c53f86350f561e8c2b184a91bfa1e54279877316fd269e24b85630aca229e23991bf0207163450440f781ee37cc2518dee81ef16ec3608a7f0c6a470c6e989e71ca62f643da87a30ac2155c2b384af2696304c25d8c8d238e047c010834f0e660fa46f3868f1b7e130c2608051273e229c403807501e6040c07b89a7001a1c5c051891b105d4e7e6f391c31ba60fa46df842114fe184c204885f09e631445388dfc8fe71fcc44651e78b124e7a53fd3e114fd3f065628a370a462b0a53fca7f18a2381c2b285631f8237cc8b98e0108e646fc6f78d6d191a004c08b869b0b1a382c8f38dfd091a0f446d293cd8b4e473a8f3c5610ac64aac9ef854b0a9a36943b281dd0b4e1b3c8f383b49f83381c7e08d811bf93f067e08e0b23864f6a9dec43f174d3f067038e051f8237f2702c5610ac638127e0d1c31ba613cc9de848108fa3f0464653bda386374c11c8561044e158c2b38ba5171e379c21084411b7e48d44d54a7f9c0e470c6e98563277a4f346fe8a7f1b4a4f846f783931be54f961948d6ca7c737bc6f983c3110e13b445892ef273235b29f0c4e713cd29fe25793cd0b6a470c53f8dd2a7bb03f421089a0a7ab02ec113822f0ac604f40f4821109e6120452d4a7f9bfa02ec2b28227045e158c1e884bb00263234108847303d2) (ReplayFast.packedGroup 6 0xac2e683c5111603dc6fa85b519fe330c16180531a2d11262b085630a4e11222e6c47d191515f66f787ab0ac2158c6ce84f319162de42958b7f0f1e36a467f82cf196515ae1648d328a6b189c32343d99bde37346e78d9708fa0f646eb85610ac62d945b385210f1e2db207bc8a101ed14ce6f780bb0472089c1178563191231f41088c8509e614cc52d847d18ea4dd45f08c81021a03f44ac453398fa32246f78c8509e61eac64585610ac611262968b78888f12cc6448c7d088e32542248887191202ec113822f0422111c64a878f0b6a11ec1cb8499190a14cc636837918ca0afc634453389e64e6445988a1190e15f4299826d003a01141e48c74889302ec113822f042231f42248c888a6731741648c6889fb13cc9cc44498f1e22c4882847b072e126464284f3190e4e6430e8c6d06f23192223c5650ac6111c64286b108f2004c16791af18b9111e309847b190e4414443919b18ea16ec16793d318b910962e1917b1b75108e096832287b30b3c67f8cba81ef184c64382cf19fe330a04fc5b500a71e3c641400381ee014c6288003191a33fc6a6400387b220046d2805318a200ac04f847b01ee108c6fe84991be6047c21283c9110e224488288b11016118400185851a3e321c30c4425813e03dc1ec8053084612646f9811f1bfa20046d28c5108f615f42bf85a308c2381c45988a1190e367c6e94423813e12ac07b40718b7a1022001c05318a202644008da5005603dc00181e9023e02fc3f482c7058601c47038ccb182616d4204c03704d90f660298c51013e03dc24c84ab1be637f4279918b1ba5014e0298de687ab158c2b3916a8787158c2b38b5880a720046d280f7013e12cc646802f095637f423d83c3110e22c488284991be6047c02983d51ba613cc21084610b0a10221eac8011b4a03dc04f84b3191a00bc2558dfd08f60f0c0298889115a221c45888910006267c0b584991be6047c5ec85572796347c21184250b060f641ea8461001a13dc04e88310496091c2244425884620046d2856326fa381c2d193cb1a3e18543da87a30d1e027c07b84991be6267c2598c8d005e12ac6fe847b0786014c260888d119e221c001816b023e1b045ec85610aae159c5d788e10d4e10942238535173608fc0ef80db1061111e2ab85630ace15ac47389170e26111c21f84e5173d111e2728bb8884b158c2b384250a65108e4008da50ac64df470385a32796347c30a87b50f461a3c04f80f7093237cc4cf84b3191a00bc2558dfd08f60f0c02984c1111222b444688cf110e22c408f8bd90aae159c2118baf11c21a9c223856b09fa1e6c299c6771739111e2b085570ac614cc5db87710cee1e6a211c4c10b0617341ea846109ea1e6c2b5867f088d014e44888870006267c0b5809f01ee12ac6fe84991be636fc21184f3175e374c3788053118a1322211cdbf111a233c44388b1220a2244001899f02d620046d280f7013e12cc646802f095637f424c8df3023e11ec5ec855708c2161435386a50992231446180531ba6102420780db0846028c47588310ad608fc29a40538ace15948ed8cf90006267c0b588011b4a03dc04f84b3191a00bc24c8df3023e2f642ab93cb1a3e0fc40298c13031a013c41880a100192ebe4cf809f01ee12ac6fe84991be620046d2856309e6115c6e993cb26fa347c70386150b4623824cfc5630ace267c9bc4b97849620c427e499f81ee027c2558dfd093237cc2b285632275232e2b085630f1a1542400c09f095e03da282c80100ed027e04f8da501ee141425d8c8c90131e442a54505813e369407b8003030e15842b2937509de304c39981911b0d027e07b8def1be615842b1809f101211f46468dfd0f22311204fc0f70a0a027c0178031191a33fc665450581ee165c2d18e070f1e38ac372409f81ee37bc6f98003030e027c08b811f024e32346b686b30646058401d804118a2332c16193b6813f027c2824619a796374a282c56316c913f6212856b0f35027e1e38887175e382c6df809f01ee37bc6f984fd0aca2b6a27ec457133d027e1e38887175e382c6df800301ee159444588f90fd622446f78df30ac6159c5c6816b0982379c28287e907ba02542c085cd013e105c6e9409f838a000c12580f71bde37cc5ec855709fa13cc04f8dfd106238143cd8e070f9a1f0c31f450581ee37bc6f985670aca2e342608457000605ac1258bd90aae01541ec88e10c1e3a0c418821d11be232c28284f30c2637f49038e070f861e345cb45058e962f642ab8dd30a0a4f2c2b58d1f0c3223aa741c5630ace13fc74153c180b217441ee4e0b81ee15842b28003030e13bc3998d87046a1ec42b391db07e233e41a58c131bce06440278d77191a110486c93e516152ebe2b08ade933f158c2b383d707aa1fa447080950806183c20e8dd2914f1a8490a911281ef03dc6d2899f278a37f445384971be6379c2b1856722d6374c27993c0914f03dc6d2899f278a37f44538e0b0f6a1eac3d185610ace379c9558e070f2a1a3c3b98baf172e10fc5d953c589524f7a9e0c5630ace4f045ac499f81ee36941fb80f71b4a267c6e993b5182612a46fe8c510472089c11784b1191a08440f48de7021a03f44ab47f1916a1fc24cfc99f01ee36946f393c188420fa46df449d8aca158c24e93bd88e646fc00b859122f5267e6098c510472))) (q (ReplayFast.packedGroup 6 0x85426284c700ae0f7210ac5610aca159c5cc852314b104962b285670b96172463091db18f1036600180d9190a13cc09241938c263252092cc81017608e411385630ace0fa41fb8c7917c204349ee40d9813615942b18497237e11cc2c8858d022e005c9a5917b17c231e4640801f084201443f688951839002e07b80bb0472158411385630ace109400593d701b212c41f483f7021a04946ef8db71816108407e899d1346147c4d0412581ee109400580d9024a11fc6f680bb0472089c1f483f71b8e043460d816f884203f443b412581ee109400580d909624f6206cc0031bb603640b781250e2235ec0d884b1238105be6ed93d71b9a11fc5e880bb04721e8c2b08565044e155c3d885630ace1cf425881b11b960fa41fb8daf1806043407e899d129626b44d589a9084e05ac3a584f709822e5a092cddb27ae373423f80bb047215842b282270ace12c42778bad1b9606bc08689b081b34f5c6e68ddb0d42000c2cd847f01fe1eac3d184b11066226440280d90b6e1e546eb877316d903666e58bd1017608e42b08565044e155c2b1934b07d2300c0868daf003e03f44d48051183a130c260842700ea26b44d584f709ea2e5a005c42501ee000c9cf816f0b3a00ac00580d91b9a376c23e86a10792221c47080ff8aca159c2e585c919d6476c6d740d98056000c2ce939f0aca155c2b3809b03262f546fc80ff0912244406c8887112222243f590f1220a201c40587ef081e103409084f9024a36dc8ed8cf30b96013c60c8277265a17b42f586ef0caa05a43878618824b17240288429024a0f7a0c9c02b08fa321c44e83c881ff000c2ce939f1bf2302c24483f1079236dc443910503261032005c42501ee05bc01580030b3a4e7c2b085570ac6159c2c0858500162f546e68df90136185c30d84890792221c44688fb01fe302c0d783f11b6e085402a80571bbe10845ac8b5b140a13ec290856d0ff2080c40e8198842b4e7c1f88db70fd6373487b81938842377a07fd39f01fe03ec6a241258bda01e4385870f064a4c7a07fc48901b200ac2ce83c91122202c09088890fde2f542ab80bf03c246b46bb870b0e1e013489b40d98b3a012c07a8d76801716142c0842501ee05bc01580030b3a15942ab856708fa0f2444388b10cfe2f446ed8193180603649cc845b08c2002c0048125078603fc67581e7a3b60ff2090c02b03ce03e405f40ff910e43c40158c1904ee14144eb80dd25d903665e8802b0b3a11f41e488890fde221c87887eb0b0215942ab85670e9613dc06c8c1d1b5e476c675804f183209dc99685ed1aee17ac377865502d21c3c07a80f9226d036627b874b17a200ac2ce847d079222244568887112215842ab80d902420f5c22c821501b6026407f43d78ac215945b842158aca159c22c83d7001a36bc02791db19d503fe32b8bd10ac2155c5b384e517061c2c38788eb11ee21e410e861f085a03fc33d844c824322c42c2812108be05ac5b384e71419036632b84f70e9600ac2ce847d0792223447d88911016221c45887eb0b0a1484363870b0e1e239c47588d310f2036421887f109861dc206cc21501b20f6c2b947f190f208742b6842c832703dc33f8ddb17a210940b7802b0006167423e83c9111a23ec44388b10fd616142c0855700de06bc3f8874b09ee0fc46d781930cae1dc422c84c10986036c40085210d8e1c3c475821d0ada372a400c5610aae2d9c50684e517061c4438781970fef20943cd47718b0a160464843d788b20f5c3f443db8056148c3b8419387e236bc0d7806f17a215842ab856707b60f7426180551b962d6c502856d2586064a3f8c02b0b3a11f41e488911016221c45885630ace1184005811716b206bc01a85610ac6372c0ad8b7903ba1dc622080be8edf004415c467f884a16c62798563158505be9cf80031b2e36b46ce859b0d4213cc33f85b10e261da4309816f1b5236ac6594769a512321a389c5650ace172c2e486f199ca476c6ca45b19b2e158c2b383f11b2a4f6c6cc416f9796000c385870f005211fc35085b10c2e155c30d88eb118613cc22d846102de13241e983fc8a0b079c07c8505017d19fe6d6939f1b3a11fc35080030b362f2c2ab867f0b021a9636688ef121d19fe23f84f30d42166c64388a30fee23ec45a88330d8e116c23085c50b8e17243b4876f02de49da33bc4fd024e1fc230cc4fb09f244da2bec5650ace34048ed8dc689ff15942b18e08884b10949cf8df0884b03dc2128dcf0006380c2be84b11b42166c23d83c911121fbc44387eb088e2f5c2b085650aae158c2b386190e22360c0d8867707e2378c6dd8421140a2d5c5ac8b5b07ba05ac125819509fe015496146778ac203dc21280031c0615f425880bb08f636842cd83c911121fbc2238239044e159c60785eb1bc604348b4917e8c33000c223859b0bd915f601584b11b411096212802b003e00a46d08c0f198e16fc9a544259c0638046f886a10006166c6e7809b0afa17346d084830aca158c2b38b6316ca2d5421283c88b9b010c8f1457d9c0237c400187b50f4615942b18dff1bc61a3c33d8b7b16e611445b4453385923522223c5650ace172c2e483d999ea476c6dd40f78006111c29984bb01ee0f62212c4590802221c3f488e100920f5c21243d999fe331c16782c31bfe027c68d40f787b237bc3d5857d0b3a) (q (ReplayFast.packedGroup 6 0xf5e2b2856707ad1fde05582b68feb04b410484b321951fb639987ec8ee31d2c090800b0ee21fd4276820922191fd692a812080a704843fa85b5097634cc15e80531a191fd630b80028fdb06c425991c0894f129c7004771902230ea3a5c4bb024303640058003183e31740908c950e96167c3b88c7500620f1444487ef0b6a1fb463282bd18d11dc625792aa8e9732643a58121192a000c06c8c5d0b3e0494640861718ea16dc3b888e30fde31a43f8c59f18191fb62cf81250c4e4e343244771824232543da87a30c1e1a5c32446178b3e35ba2f4c5630ace02b420e412181b231741658c6881b3185c9d5861f0c2e03649b88c9481b3187c09080d918e9048630b93c50241036630f85670c2e158c64c916b18fa184c3a580030b3604942f480d90ee117a630f861719321d2c001859b0ace158c8b58c7d0c26049406c92bd0bd11dc6472883311f2223c31f86c507811d2e2b285630d421a8c642917318d9196610585610ac612b42a6461f8242185c10585610ac6153425681208c2f04840058c1f095a185c10692c08c2f000c30b8c550b3208d43d187b1186e187c1a58c270b96109c39e8c590cb21c447128c3f0e9612dc61d8d7311da238427f861318564f2c621474b884e31641ed8c4900821d2c5878329186604b4608474b89060fa461d465987a630dc001861f184e172c30b8c550b321e8c3d8873d18b21c4471284ad174a061c0d786590bda4ed44768c430c262382363c8ed0fd644ca33fc1af1749187e30b8c5500061ed43d1822722a61a441448c2f0cfa0f6c62482390aca089c2b1810b095a2d1418184308c2f20449048c3a89ff16643fa41218f561e8c30b812124e6048430b800b09fe187c33f87b50f5608e43d1822f0412465414382f507320e5c2c5858d24ca0d6c8d086e7003248fa33fcc4d18aa1dcc67f8c588c3f33fc30f465998aa30ec5ee8c3f0b3200948dc461f8c3e1e8c1138c590412454c1cc461f8f46089c8a986590ee6187c62a4659989a187e10483988c3304b492b928e8adb0c841c244ff8242185c3da87a30d22010400187b1235e13fc39e856d1ab234bc3888b8a8adb089c3d191530ada19f47078d8d0e220c145a9456d8ada15842b1919e8adb37fc6a48e031b0619f43888bc089ff01048d787b504720a1c94782f50b2e162c2c685bf052613fc2b68dff1a92380c67a8da1181e37c433e804f09062a4c17c8d768adb08e43da82f50ac2158c2b384150ada186430f867d233d187e6eb84f31be918665dd82fb152115b62b18d3b0ada3512090c6170016000c3d587a30aca158c2b38c1f024a325464485990c3232643ca877322d631f43098b7f09e632148b98c6d0d46239447c81208c33002c9d58c1e8c2f002c6d59371183d15b62798b7e894312646f7400b8016367c25044fb8cf603f4218449f893e37ba250c4a109f6002a282d2b1235913ee9e582c7059a341227cc01f237112860058c950942333c2b18567082a162c94744f58aca159c2e585c9085112d600c815a8943002c9e584a1059e0b0c69144a19b3e002a24ec5bf238910c62b285630861116e21093c080af34ec05d82390aca089c2b18dcb02220404218400b88b6015c8c1800a88b7002c256805688b31d942a74431935e26e422889b48853370c8ed8cfc884f08342b0856309724f22212c59f0b3a166c6598cff1b59102e31382b887b7128470043d78b9617241e1cc9d23b632da192c4831221085612887d123660e720c9c1b11749015e63e80571902108464080bb00061ed411c87a3044e159c5ef8c6882db12a46c040f78ac2158c25a880880af31e402b83e918e9015e0058c7d00ae000c092859d0056064c1e2888f1b023254309816d10661d9434d91bf190a115407b4193800631e42ce85670aca476c630847b07e22f840278d7701fa32020b6c88b11f21674309812181b218fa07bc003024a00ac2ce83c9111e20cc34d888b11f222243f780d90c7e17a436182cf0e1232648cb8c5c81b319f4634405798f2026c28e80030ac2158c2b380d903ba03dc63a859d0056015c23d854907922de45ac8b7f110e2244882880b081e02fc309861b0882093c905405798f203dc63a800300ae0fc45f04057805616742b3856518f2476c630809b024a2f0c2ab804f00ae0f1464c8887111237bc87891050fd21fbc6428279081e05b409385ed0bd6275c30d87c70cb103de04d8003024a15842b1849d190a12a42a58d810f22325464c85990c261a8495d40d98006159c2b28c7923b6318404d8125178615842ab856307e22f8400f80d918ea015c2ce83c51932221c25591050a9e103c3c6819281b315842b184a90a99015e2cd804f003e026c1e28887112222248789105100e1fbc13c8277081e102c03b85ed0bd61bbc06e86550c3603f43879279085d002e05d80030aca089c11785570ace03dc0058c8918fa2f0c1088c990136166c06c8c75005612241e48887112222248789105100e202c3f7812500ae103c30b861b042a31e48ed83f118c22f8402781210fd246b403c827902da1c2c388870f0fee065210acc99191231d4244859b00560f244439105013602ec113822f0422015c20584211901015e09284890b3600ac1e4888d11f6221c3f58bc30aca155c2b184f309f232148b98c6d0d464d24385870f11c2185c20088eb1186) (ReplayFast.packedGroup 6 0x15942ab85670d9a1b3c40b89a30e1e1c2c9898d6923b6219469b88e90cf217aa52dc5e7273e048252cc60f0c2617a467546f18aca159c37849eb825a058a4ebc5bb219926c66ca80f71b7526a6355831108be4c943799342916b047c08e88b506561af406949a399d2129c41a80230b3e09a441f888f078e0fa467248c5830e014a30bcce9059e0b144598cd501560de415c83230b1e005c8bd45c38b3e4e140049346894f0fc46d983f11a6e1a0c3d185e70f6a1a5c2e186170b1e158c462800b024222cc25384270bd20cac6dd8daf09e62baa462c3f119d20a2465b8d37005a01241eb48b58aca158c08b811f08f20caa2e1c57d0e260fc42e147138aca158c35086a3065645cc06945c3918a32dc674805f0afa166c30b858f0092179c45a85c30016048445980350bd236bc470861d1a2202ac00d8117025a1c4c06945c3918a170c65b48b5906e166c13480311169234619a86e6918b0a2467446179ca633a430b8289196d185e7298617116b0fdc6ca47138156217447083130c1e33322e1c02d009213d66d98d3707af167c3f8928b04d1034e2b2856701a50d6603e8079048201340258e470991014e2b08565095e1ccc27740498b92172c2b085650bce014c024871307ee20d41ac800b01b2048445983d7036212c4955802309de13d438488b486b317242e583590afa170c024871307d233a4029890f0b8e17142bd85830f6a08e42b285570ac6008446883d704d220dc41f883d10ba22c440c88fb118a267c1959173092e11cc8df8d61022e006400b859306260a141b789a185720bca4cfc11f090e117c0a584610d9a1b3c0b5870f0e8a49da468c5cb0b92014c024871310db0fa41438ce886b3012438985c90b96014c2bd84af0e6637bc9ba91c1065620d40c383e9023e0084674835902961ca441e88d086b3172402487130b9612bc029873307d236cc8e0818726ea37bc1ac832a809317242e5886d009211ec24784850afa37bc19548d184d20a1c1eb48c5864e0cd46b0811d06210126436802f118a0f5c2e485cb00a615ec2e1828719d245ec1f888d1009220d46bb810519b1256601783c7110e217408e83112626473a487c5650ace2f3c8ed8bc6918b15ec6dc486d8b92172c029857b0bce036409083d7273e1fb4018832b1b8215f23fad35104d113ee2b0856313da27ac29182091391111e445818b91f218fa092c20b0a99034e6b091db19b9014e2e585c901fe15ec069935500a620d4092818b027a00840c891c70656047c43684fb0e260fa46d989e906b30fa42e585c9106a00842bd848106b2111c1eb8a7104d230fc41f80fd100a01f227dc11f090a4452195c5650ace33cc8ed8db6831704942e585c901a6179c00581210fea22ca092c5cb0b9203fc3d187b10bce4e0c2be405381a64d542e585c901fe15ec2c183f11b6e014c092832b09f6062c2be871107ee47b4389418b81a6172402981250b9603fc1fb871326aa17241f88db709f60cac08f8bcf0b8e15ec2c18557078e473c4438891031e062c458881b08c2117c0a684c90386231441880db0ac2159c5668ad30956148c22344fb8b92172c23d8485090e1c4c9ba857c80a706bc029432b805e0fdc38940d38b96172407f890f024a0cac67480d3005a00841eb828917fd034e2e585c901fe243c092832b19d2034c1eb8289121e04942e485cb01fe0cac6b0811d106a13ec436c1910b92172c2bd858308f644540a58713103212bc48992870af913ee2e585c901fe243c09288350322034c1eb895906561e8c3d885e723821cf44f483598b9237bc6db85cb106a1ed411c87a3044e179c24284810e26111c0228a7123c636cc61f810d09ea1a3c27d432b8b9615ec2e185650ac6159c8ed917b07e233745f483e9002e04740c88713239e121423d847319e5034e48781250b96172407f857b0b8615942b38269107e201406991db07e22fa40c888e481a7172c2e480ff0af609a441c87ef107a21b441f888f100a206441b885d121e256409285830aae2f3c6b0811d06260c44195899f106a4e140c8847b028a47040e087090be20d6403e93470f9e090c069830918de0eca4cfc57b07ee0f1438949598126471a487c5e7027a187c02988ef835e0a92472d17b009201e241ac5650ace2ffc8ed8be880a717242f3813d0c3e0f5c41a84b323821c2402984f5116a00c4011871307d20fdc5ff48b58b9215ec134883f1072223c3f785f10cf622d438983e91b6522d62bd83c4906b179c09e861f07ae172c2e480ff0af6160c3d185610aca1ec42be873d0e2213bc23d84b10e2600c48f640ff8aca159c6bc91db19c101862b1937d024200ec03088110ee22394001857d0b3603642b2856701fe476c65b8daf1ac23444351861d11c61fbc69b87f11b6503fe00180d90afa166c64e8ceb19d2337466a86a30c3a20d44208c0507e22fa2030c8110242036400580030ac6170c2bd85cb0b920f5c459937d01fe22d46748cdd22f601240308be90046301441b883f100a223c03b80f311de335405287e9024e33cc9eb8e011baa1c4a477c03b04121c8a45ac03b000615942b391db116a23960558bf8916b172468885c9057a34da459c5650ace3762408c12103622042451c27710ef43c43fe4811824204b44088825807608240ad48118242002c4089239187520062c9858d0c99))))) (q (q (q (ReplayFast.packedGroup 6 0x226c44a800d11c60254203841d19d5077e029813d00c208d42b287b10ac6159c2f3844f22e60d340ef8ce507ee125c6778def237e11cc069859300320d3c20e8ceb08422e3458586f302e247d426341df8aca101402985610bce16740b781df1bde46fc680869b23da473c3848c4a83bf0f1c44688fb1122206c443885d0aca158c8b98cdd089e10145e38557092a126467a8d010d46077a202c5650ac6047c08e8cf322e633720b7c02f0062036464e405388f610146f78503005a167c02980610ac2159430b816f1b3a2fec24082691b4220fc0f288050e66312c9c5416f88f637bc016859f0ac215942428c0b02de09a4399883f09de2014896461788f6140c016859f04d219e438486168cf320e43f7859f009217b230bc5610aca024c27744058a0600b4029847b00c201242b285630ace185c6728dad090e367423991bf022e006434d8593083a365c2028bfb051a36b43d187b10bce1cf49b28d748c2f140c016859f00a611ec09e8061009215842b285630ace123c8e98473237e045c00c869b0b2610746ed8dc90e1213bc2028093183510162cf805104d220dc3f587e911c2101460e450380a6179c28186171966123c66946178c2e19e424782871a0119e61438ce48c2f11ec09e86790c2e339233cc47b027a123c68086178512034a281c50300a611ec0308def1b3a330c679859d005e0a1c144816f9afe04f460591c702dd140e029847b00c212142408487196633946d68da1051231ac0f2c1e50b3238146d444a78b7a33120f2cbfb004204f48e38d7502df47040c887092371014e03080530b7e11ec2c691bf0b76140c9ef83f702dd014e23d934b08f601842b2856303ca014c866816f141211ca0b7c16f1816121c07b8c1a82df04f4864847b276a08e411384a7184632ec661810d02de32fa253c59f094e4cbc9c544a78b3e11ec024818704d220e43f788170bd9014e23d84a70a06185c2408cc31816377c01180510cf201e40c3819100a635fa33cc7fd0fd6307421093b51b99185e28180490ac2158c6638df1181e378c2cf802300a2185c3fe88070fd623d460e83df0bd6114421f8b788c2f303c02883c3118a01e2281c5031c06121c6f84503891a12046fc44a788f615942b185671bde11cc8df80190b261074281848d19a6306c6ed84a71bd9140e6638c0f1bc6373c253c421180a3074214c899107d0f0e6c18c0f06b3008469041e588f64712069c7a30ac215943d891c70e7a13ba030c0610786034c2ce86f1008a165c1e880d30b3615f42ce89a281a7129c41a85e700c20f0c06c80d303ca064443680fe83cb034c0f2857d094e179c03083c301b204f43d187b106b20a1c07f91c70e7a1c444f8435987d233a20f2c0d3095e0d62069c35908520cac24c84290656159c2b281e523b61bc41ac847b094e20d4488888d11f6224444385e700c20f0c06c802101a6125467a44298a06129c41a80610786179c06c83590de211ec48888911036159c2b281e523b616f423d88b500420534255842919e9140e22786f106b211ec25388351222223447d88911036179c03083c301b2008409e85610ac615f425e871317990796378835908f6179c03083c301b222d48e78ce9094e20d42f380610786185c06c40d38afa206c42e86f108f622d409e890f0aca155c2b1851d097a113c8b9871301a6077e1da91ed239e1b3c18881df03ca140c2978bb48c2f064414380fe885307a48ca88b286b3179c03083c3094e0d6421480d919d204f441a87a30ac215943d885631b6643ec14380ff238e06442778a150e7a37bc1958451142e284a214c0610786127437884a7106a244444487ef009215842b284290c2e13ba214c4a706b233a42f380610786036409e8287238d0d662f3806107860364253883506b215f42de842911ca003c022917b0de2164448888890fde19e437148e580c20f0c2f380d906b215f42de8429094e20d401083d10de224444488889100e1fbc33c91c1030e1b8c2c888e48cf3012430bc709235910a627a832b090a10a21acc4f50656179c03083c301b2121c27a8359065513d62b2856327790d6638985e700c20f0c06c88b5094e20d4010890f0aae13d4384870b2382061c1f486f11222221c44888b11036201c22f8461028e070c1ac44f5894e20d402485ed11e6223c488842987d21bc21e1c5650ace0f0a030c4a7106a179c133859f09ea0cac47486170afa19e41658429133e002c45980610549267e3508023116a121c1349359107a061c47d86cd102f1c248e04679894e20d4011859f04d211ec27a832b0c2e15f435088e9094e20d4011859f121e01242ab85e7106e20fc41e88391162206444788fb0fde24442f585ed0de219e438584b1133e0482214c5650ace10a230bc4a70bce185c40b812091d315942b38d3723b6336240bc2670fda0a9230bc4f50656185c24284810de20fa44d84617916a13d419584a7106a008c2cf93850c2e034c40b8269031220dc42e88b11351185e2538835116a4e1407f86b30e6615942b3861723b623a24d1c4af0de1185e35991930c2e33f2474cce91a6e0cd418f8379057a344227ac4f5094215f227ac5650ac645cc06984a7106a008c0248a5b11d211ec23991bf002e16448bd84f491d3129c41a8c05107a23ec01188b506e220e43f7883710ba1a8c2cf890f0092) (ReplayFast.packedGroup 6 0x15c6d481e50ee110c635986de878700b4888826883cb028c0f28053196600b40248d9907ae34ca02bc0a303ca014c65982cb1a65014e0f280610f6a1e8c2b085670bce12bc1e1805108a6014c01080570c6a166434784311b2619ec4798b9317562014220807680af12bc22983c300a616ec9ab81e50942015c65f8deb0b8635f43998de880af014c0308239044e433408684f308424ed43da87a30ac2179c6218dcd01fa26b421f869700ad13ce02485610ace30745c8899d0fd603f422288ed1846167c2f544538bce1d2a218ccbf05963502207c4ed0dc50f0e2f3874b09424d5c60584af0b760f4401f8bdd01ee4ed460793d518050796250800d0472158411385670bce036409e805303ca4d5c2578287238e43ec8e083c3081e302c6038bf102261a0c2188b9308822eaa207c5e701b206446bf8d7d0472089c69781130d06041421843c38472089c50e8a1b2636044c6a089fd0612252a0f2c5e701b2014c2de80a3094200340308d9d023e0a245fd8021050e35d40c88d2110061ca40a39195187607a46d084ab03c9028e20780a30bce114c1e1840f01461674029802f023e0f1c448881b108209a42794453801604842598427189a11f455f43c388a60d3c20780a300c2167400680490bce03641448053005e047c1e388911112206c40387ef1a4217b45ee870923224d9c1e144f3829a15842b181dd2786308c0f48cc689830de41a444538146114c2608c37059234ba260c453006216742f387ed0242014c6dc4453814600342298c23050e30da229c40f00c200342f3800b00a6114c65784c105122fda260c0490b3a179c0058027078e22243f785ed0bd61f1c3848891100e221c45891050fd6047c09e86c100de014460e8d9b238e0f7c6bb865323824c1406b84ab123e0f0c43c85030859114e03080490b3a179c005802700a60f1c44487ef0bda17ac3e38891100e221c45887eb081e047c360800d0aae114c5e2828d17ca014460e938b07be35dc3298189031a130498280d7122e248441888e70a021a9c2304453850e0032207c0a300c2167425086c1001a01242f38c490016009c02983c7110e224444487eb100e1fbc20785ed0bd61f1c2298cc30512302c028938b07be4c7c22ed305117a245a229c2c91a89103e2f3800b004e01842ce8053078e22444208807001a009c6908c0b04d20a2466140a380c2028c207802f0b3a014c1e388890fde1284006804908a61174605828919861fc46ef445d8b3a0f1c44487ef1122201c44387eb1b36377a229c4a11a89103e2ce85610aca179c06c8121273e12cc661803104d237246048709181606bc27740a380c2028c2078453081e028c017859d00a60f1c44487ef009217b42f587090ce611542ce802f00a60f1c448884104d2333a22ac5b523261e3c9cd44538b3a15842b285e702421dc42598ccf006209a46e4883f0e1220142778187035e4e2c60b440f814601842ce800d0bce0364029802f078e2244403828705124dc460b8d211b1910165758aed02df1f248af412597262eac22089ae814701842ce80490bce028c06c8053005e0f1c44487ef0bd6364c33e8d4081470184051859d1a1216741e088890fde364c65f40a380c2179c029847d0242028c012803117ca331c0d7820b2219028e23e847b0b3a0124051812511c215942b1845308aa2b8a092c5610ac620dc1348125198d028e2ce860f0c2617a465d8dcf1b9209a43848c090cfe300a006c049046a1ec42f3800d001603640908c27193a4e7c2cf8cf30146103c3f6834b21b23374355840519ca05bc3b8826919fa20dc52c88e0880b179c00680d90242002c613939f19e6028c202840f9a02120c23f8ce5278a33d2051c5e7001a04840058c2701b232749cf8cf30b3e01242078d0101461a840c3845d09e633940b791ed078e1c244438ba51162238467a860f14b217a467e8ceb102213f466e44f39a024e7c67987ab0f46158c25883d5278a4aac6758cf519fa1e545d4445d881e028c0c38d010bce003409080d9193a167c03087a30f621cf467091c10e2212c46e48ce4881f179c00680d9193a167c2078ce502de36e2207c5e7001a036409084058fda4d5c15040a38bce0034090800b184e036464e859f00c234040518ce10e22372467283f70541028e0d889e9036212b427d8cf4801b014c202800d19ca16748e780a300a601840068ce50bce05bc2ce83c711121fbc0c391c10e124d720efc187102d028e029800d19ca179c0b7859d078e223447d88911036077c67980a319ea12ac68086a10ac2470a051c05300c2003467285e702de16741e38887116244140ef8cf3080a2f1c2b18567014633ac9e58d9f22d6335467e82c7184d028e2b085570ac6159c279845d16f211845ac85850d4e139c272840f14162df4051824b0f922892281c4f3189e321a006c1df19e600342548cf500c233bc2818ceb27960f5466a8c271b3e0b1c67e45038ac6159c21084f316b100360ef8cf3080a014c03085630ace140c9ab8be919de00849da8ceb084200345c7859909e633f46c08cf4801b014402485650ac6159c2108b8d171e307422b889b112a003420388e28a07077c6798061009234042cd86a119de4ed4675842107ee2fa42818c1d0c1e2faa281c02100c201440ef8cf30d42166c20280530092158c2b38c1d171e)) (q (ReplayFast.packedGroup 6 0x265c557c303167611045a446a99f7e0b047bc464f84923042034cceb155e33ac35480690c9e341a034c4df190e16cc2de85bf069e162c2c483fd22a20a1c67e8069182533f63d487a104aa0e643ca8ab78a3a2adc2ad8aec885f32141b68cef07210dce1a787a10ca22adc5648aed15aa49941ad8559049e1f2406b89ef153e2cdc2b9842f074205a437788d711a621943fc88e726260cc4091861b06e533ae35485b30b7e162467483b719fa0a1c67587ec99fb33a41db85bf0b660ff41a787a1050e09ac932835b06ce33f433787ec99fb0f4c2c6858b0b121edc3da8671190a01a426c84d3099608ec0688fe91a0234144de89c3129e26bc4bd89c5049633f2682c651085d34061c6838902be0c7c09d4cfd8dde2d12217cac915da2b543e4824f088210ba67cc30316922cec5a7824f01ae11043e4842f885e4b642b94c85845632141774cf583b2073c1cb47ed8fda25ca679c37b064533be677823125bd33be3db87b50f5e08ec96e834c99d32adc1818972955f0edc61f47ed85f229b2354c5b30b7e0d3c3d0830705f60a1c13587ed155e0edc932835b0d5233a44ad858919d70ff426e806899d30bec1838ce912b52f064b1894112e22b240b486ef26061f34125857311ae2084432891b032a4c4c38c8021178133a633782fb060e16fc67440698cde1edc3da83e700ca00540344ce992c625044b88ac912d605a437787cd049610fc8ff857311ae219448d93130e322f0c33e90a495670c1c1828966955f1fb417d8307060a259c3278a628fdb0c1c18285b3069e162c2c4836706c60dac27484df09ca259c557867101ca1fb2557c305060e0bec0a1c66f02851fb60878113040a1fb40af88a399d633a20a1caaf13ca2ad454b8ab3156210fc3e6824b02d21bcc8ff857311ae208445f8865032a1324199814300a2174445180768c9f09ac14387af0c9d33ae34186811ed133a67b0867d1ebd33961f8843899c31bbc0b4913699370fdc64d4cdd8f92092c2b94cd9850a003c0338c9910d933560878113087209545044cd18ff6296a666c2090195332e0fd80c4981b00ec6064c3f8b16162461f406980d249d488f82ee998b211c44c913299371ccc2e04c098b1a0e645e28c08993302a40fd80cc992b18145e74c9189d613a41b64bcf99222f3c7e64c918d0219f47de41f1838207c2646c0511aed322e98993410761321e130858b0b1245e46094c8586fe02cc93a4c7d86fe0ae2608c3b1276221f2354cc1117d10dce35485d106e62182637c20d02bd31b605582ee98d3088c102872305dd302612a8be88c9f193c6044c65a40215ca630c389064531562e585ea98a30e340654c2f84a230ba627c2570195312e104815e988b04ac0ad4be997d2310e118810a987f4564609455b9e62451c2ad4c2f8fa248b42ad4c2ba36a01da60bcc170199309e12f9152982f0064054856c978b0ba43d487b50f421ebc1c88399039a08145e289288e9f1d3c8c74c118b1616246088c13a48a19c2608c58b17a219e4055838701993036104939102b530265e880e324ba042c1b6822104aa4c241a6464f8b161ed45e880e30cf202ac0668209041e081494b90eb0c9e0db20f9c23f03e52f165e28384980f083c0654bffa60211e25f5c0930549287613d8a1c97d3162c2c487b719b6042c43680e30ce12f7e377871897b3009403b8bd7a2de45b25ead1d70ae52f4607182ee8d0b23644828684979f1a0c7df4bcd85d219c25e5c0e304aa044a5e3c0ab019119de04d8676978b04c41904bc3804a2f060278c2910ee01da5dcc03301912ede2e58bb58bd623b447990f1111e440c1e24baf8d4604741894ba999e20f125cfc2550215114e08e8452973b245c38a4b9b809e221c448888921e2201c3f78cd097330ba415a492b845624aa453c487114d2e5e2ce9114972b15749764b938f522e525c7c0eb25a52e361839290901f09344074b7d8b364a1a459c24d116509c63dc8270968f166468e4b458f7e356a58bc599162d2cde22092da964316746e44b0b80ce2c82571d31126151dde3e18776918b174c4624811848a2042548c02d04d1015e240805694b716748fd4a59874e3492526c02b079129162cc8d92946b0e8c9c7456f8ab215ba512c7c9122922d63f1915282ff05fc45a4a1d82ee346250dc25921a1156e3e8855a8c3f04f430f4a178ac6439a006c00d19f128561c88a13873207341c24a118b3a45b2504c03f243d27c62df919489e7121c27949b1808230424d4c12b02c5268e01a81af02c1267e2e985d50f750cc6377833092970a6c2d982a2921f14f494148e98156029c17945718ae24b6421748e5839e145a46ec7af0f521afc8ec42298452088410848c58c4216b42ca48b585020d2a459c2fd075e459446e489584aa038411d4879823a0f0a138c271187121b62b380e50475193e114864e906b09240ca48178bc64572408c523240d1fc6121824d049224fa3f6ca35156205044f247718ee2148c522843f14811dc659b843f168d1d2e34b829f0cc20a12389d3710d251a9e33385948c9f0954108864f018205ca33cc0ab0571185e3d087a90f290da63ef83688bd3094c938808d018603042e1c173037507c612281f08a031f2498244fb88422d72279c02d114d114e351831083cb159452640a38a42284202bc11f1935014e2f380a300a6) (q (ReplayFast.packedGroup 6 0x50a0f5c23f03d6065210cc3051a2201a42dc85ad053e0bb413d82a5069e19bc2db8218847b0a7c64582a48437161c367421984de19440878c8723de044c05d823d04aa0ff41e991db09b2086410d8a0316962cf45238b4302d21f3421f85730282480210dc7c70dde15c44fd89cb13fe27f4296843f043615ca2b8c7c702d24c4c48a88690d06208c98b81951486050459f421993e62bd457e8a3d15f22bdc3e3852d028210fc48e82190ae1322e13d836c97d314ec28c43339a2201a433785b90b5a0a7c2db83d70b7216b414f82ed04f60a948f7836c843715c446b821b10ca0cca1ebc3fd09be476a034cc8b01220f5c03482bd0596322c07982670c0a0a7c1378be905d236dc80b802300fa1ffc41c913497d301a41338605053e0a941eb82bd0596322c2c585890ce22fa46e0810f0fee405c80a868314020bdc4ef4c09990a08ea1ebcc8b012233548ac80690596099c64580910c0a0a7c13782bd19aa36dc01182e9202e09ec15281871812170480a83d70b920fa48084dcd8b924a3266ac06904ce322c0488605053e0a942c585890f5219c466a810e9b9330ac5f14dc7825606125f4c58b0b1219c412f835b0f6e0a345f44dc38dde0d5438c46858f9a1a142b94dc181ca47ba6b6c3e10ce1325609a823a991701a413387a1192a18147698dc119160a746b682e9044236968a98bc499170b2c1648da504ce18145718ed31b82165c1468ec90b9617ac47690f119160b241658cb907e23bf26e0c58b0b120a7c15282e9178a0adc1ad937e9b7f23b48788cb89b73060c1a54da585960b243028da49b5f0e343704da59e1e1a0c7824029804600a470f4c9580d2369464a8daf1b7e1fb26d7c60504ce1624152829f06b609bc6dc828505d20b2c15e8db712e6041480a4c9580d23694302858b1b5e00cc16582bd1b82325480a4dc18d06325480b4dbf8f4200cc06580c904ae31b414691529b5f18141338589054a0a7c1ad8db9050a0b2c15e8dae9b731edc3da800f002a018c03380c504ae446a6dbce5105d2392a6d7c29f05d2405434190169b4b01a43d082cb057a2f143378ab31b5e00cc06580c9015636926d7cab3178a19bc03482bd0596181413387a1053e0ba40658da5980e081480a8579167532e62e88cb89b27083c30b4cf3826a33ca6c0d30108ed33d699780768427083c3f2419b99ea14620cbc19b0426065a6bdc4e30dc133964328330989f0ff42708435a3b6019417740698f4201a421a8d8122a608846728c4f085e35ec6b6c58b0b121ebc02f82e91732130626082849a1346b495883c099cb1e848a982230442499461383bd0f5e16f42d982890e7a0d2c6278d871a12162c2c48cef1ada364c33882b7016e33926c9c66f1b1b2b544b9844115d9361e6ad830719d9313e3d08c4e9b0335cc21a4d7b8c0a0a726b9c0911a7535b677882cd212535a61828307130535861608f729a9b083c1cc4ab78f96332a21ac0690b1616243d087af086a2adc8a98c27044209744a58d4d0b6610bc1748b99056e0de400a8349050935364a587a10f5e0a942de873d1a9a34246b08ced04f61fb26b0c30705f6356c13d895a9ab72b244a0835512c535362c585890f6e1ebc1748b9906f24f3c15b4d3b956633a2684cd091dea0afc8064d25860e259a691cef7059a4282684c2cd05823b3a55bc7a10f5e043c5e2894b0cde09ec174842f0b7e16f42d9873d07fa476c27084dd1572342459d8ab6886b01a43d08435189f454c6138c4e99db2b2454f835513dd2ade84982c1201110d60348605054a16fc4a583fd156e13848ed866f086a47bc5e2cced060a0c1c17d895c956f0a942df894b07fa1ebc3d085bd0e7a16346848d070f521e84337827b178a476c55c879509ba2ada688cd07060a0bec5314d09860a0bec6778ab904f6298a677d0db212619f48484ceb80763262217cceb1a2101a603483fb00d202442174ccb849249b25dbc0a9199510be034828d0526165c5e7842f15c60fdc5db8c8b85f2265a217c069085e022c1468c8b0b16162433883f119de03a40644cef8872326e05680c89917162c64a8c8b05dd325633c83870e4510be0348293179e0a342cb8ced05ae10bc64a8ae298d3270c1818b4e885f01a41fb806905262f3c676808b051a31a464d8c850cde024c2c587a10f5e17041b68c0d085e33bc36d87911a1219e42bc8aaf05de26bc1188f2512660d3266cccd91f5934060e581d5072d33661668eb499370a4c64d4c9587ee2eda645c0e701912ede64582cd1d6a2edc7554c8b9f5a2edc7b7490b9f7e0b3475b40698c0a01a2428c851121501a664a8069053e2f3c6454c0998121b5c1b64c8b8b1616243d4810f191619c466ac7f701ca044c12a825b04be087c66c85c107d23352645c58b1916043c3d4866f01c60ba48ac81131a02087c12d82550b2e33642e083e91412348c1608f7509f63dda691cfcd1f723ecc2108cb521fe307266cc733071e434c1c24be999b22fa2690c1d90709347e01f8c989a3b45bc03e4d19807e033264ac0691929345e0278bd89a233dec15f8ebe992b181464a4d099f7e1aa416686791d6d325664a858b053e322c3f682e91a0204144b94c6d81ce31b2682c5cb1852210e42185ea9a03391467ec2c11c6933ae16682c11d59322e7df86a9059a0ba43fb8eb698271f2c1248c8a9677) (ReplayFast.packedGroup 6 0x25cc54f8a3b1696070405e8a029447286410c866514821e5c27183bd069e2a7c51d8af115c21efc5114a418cca2bb2513c2cb05923a9a512c63d1595288e11f81410d8a35c250cd26113cb0c1c4b4494f8a7e119c97086be87ff0d541ab8afa86e700f439142198cca08644f78ac906e602441ff4771a61e4c321ffc94f04320dcc7de86650cd201a43d783ff021e0db48ca82a50536179c1378a251611086610c8ac888db0b2c15e8f3884330c1410c894f13c9086623687cd060a0dcc0718fbd0cca19bc125894f04321a0c21f8af501220d545ef8113123e087c12a88db1482481c85e851d0ee2452c59a4219929e11b455c830508da253c10c41ef9bce085c0f749878a82394210cc36d04322a5a4a7d26106e5161e3d08e5288db0dcc7de86690f5e02441ffc0e30226043c1108e4683df05040f743739592161c1b98fbd0cca19bc3d487a10ca21f244c38a47129e27d450c83030dde28048a9821f04ae274405e8f7d166e05bc46b83ff144e22fc28d844f08da32e45114a47930e161c1b985690cca19bc6c38a9f1b1a08624c3c5870cca1e5c674482386aa08622c3c5870cca361c5e085878f2e2aca1b9cac9202240241a78fbd0ad2199433783731046261c3e485690cca19bc16b86510606093c5578587198a235c5238cf886e740443328973202240242b486650cde363412783ad0f920d3c2b486650cde331446b891b153e1bbc5ef87150b360dca808d009069e2f06183866f22ce0c1c2b482d7178140263cb8ab30cca33a24c3c98716772cec6174fbd80d246a20a1c7c30a56050a6f7d1951bdd3ee694782a49f6711b435f4ed3811a3b4c30582a49efb093c22085729ef716442c986709ae305a43778d709eef14fc8a54f7588da285a672c65f1ebd20be672882e9edf08c4089474b8122182c08791950e953d7e32692468433092c66291d70431291e0b88a4684331f2410c4ed3a32a4a3c9384ec98f521e842a48ec18daa1e5275ac03b02b53ab631086469d5718ac3fb4e838c421922729c35b184d1a9e33586a69c97060c7258a609ca3119c4724171923605c436093049c971af41a6406d84fa01b2723c27b069a2f4418b8678910b1af42ca479786b64b14379c27b1109086610c9303255e2f7a0b8c6f302e21ea43d788bf10ca1e5a6f3c24b0282480485e439b917a0e6a6ebc46d0a991e5e26392cd089e0c3435f471b8d621b8a38bc71b0f2e1c5a66ac6ed0e3117f6324806980d233543318dd70bf91aa66f386a89c6b0be44b34e25825a12b44d84e0b81e208ea6ebc5890bfe375c04784e10b6e47bc1fe80e107cd37ce047810e950f02bc15b45fd9be617f403486651bae190c54382f716651d2e613835b0e95379e1658de6945f05045174ccb82d6332a2fec0690bfe17f26f3d015057a3efa2feccd500d217f433186930b7216dc6f345fd80d219942fe8df30eef276417b89f88e9702443a545fd99aa01a433187770bfa1a4c2dc85b71c151d2e087874b1bde003c00a82550199382e04884df1c0f079c14f47779be601a4332877715020bdc55a4a8581220a7c70283fc8eef37cc66a8069150a0bdc30086930b6e16e43318b3101220a9414f83fd069e476c26c8777164d2a1630086930b6e16e43318665150a29cc1ab80910eee0a7c1fe8a7d1c0b13648ed4dfda2a20ff26f9ccd504be1e8461380690cca18041ad86930b7202446f7c11301c21d2a6f5c4950a35379e048891c9bb3047c1e1432d8d56049c1964dd78bfe1a4a6eac2bd1ca1247648e829e885f3b4c2174dd385ee256a3bbc24b168a1b143cc87769b830c0c17c8a629b6f150c91d4cd599aa25a26b8d10f0e2933b61bc82b494f72a042208a7a99ab0be4034866514c933163e48572990f006400b80f0967b060c1a64143a55235c2034c7a10286499403489ef02862cf46434cb982e2131a643c30702861e84932806912812bf6636927480d301a40a18af915f9313e3c987e4969728ec0a08ae095fb2d2c6348c4f1696061c0a183ad00d216e42d685b50b2e19bc6438d8d15da2a7c57e816919da2b2497e837300de0a92643c66f05ae313c5a5814300d216b42da8afd190e0c1c4b84c87830e0c1c6c3896b087e2f02627cb4b189e31a63f682fb060e256a627c0690b5a050c2dc835b187f09ec14e435f86be1cf25a7cf7d057e3b025a5c143167b097c0488c3e86e70dcc4b94b1396263acc15e8ece96270b2415f8f7295fb1e843d783670e792be689087e4948f331465c4a3d871a192a501c16903d527f613091210af121a63e1852b240d050e4348143012233a24fdc35706a22c4a4f9d12503311a1621f824b0d0921a6559809102850f5e0b483308667146428981d308e9050e688866f00d216dc2dc85ad053e0f5c68880690b7216b414f827b02860ccc411826f054a0d3c6348869060627cc60984eb129d27ce688866f02860ccc434830318d201a42dc85ad053e09ec41182e904de16dc2c489f3189e253a4f9c303137a1f2c59d821890d3050c1998d1100d216e42d6829f05d219bc2db8869123b0ff426e91da90d3261c2dc85ad053e09ec411826f0b6e16245578c4f0b0d208e4bd830315f5161e5a78a01169215c63e4821882870c14183814312cd086612593168287344403485b90b5a0a7c13d82a504320dac64384df09ca0b5c1a78305060e)))) (q (q (ReplayFast.packedGroup 6 0x9a27acc5a322e93b4e028804f1fd9242e48582cb1e0a0b244854ec19f123a361678ee09cfb3fd41628f82939f3e141628ff692df273c4b74e6d86ae28326b8c52316c928d60a0823f06aa35c24b7ca3512dd316e3e58c5b073939463db87b51c8f4c042394d818f6e1ed46c04e459ec6120c7ac4e358f9e0e726f7cee50e223ba2197c6ef065d1a263e78688927724ec7a24de7a45a450a6eac7cd243135b612887d1245d356e3e786869a4b1f3c3438d07a43648a258fcb1f05522a0267cc51908f1131637684c4939f28d41248243139d26fe4df8b8699ef176c6b64ce9895212725eac7c917aa14024c5c09305450c064c58309060114fe29f879498b7316c38b4ce59de203ec7364cdf95760bf45374cc58882281265cc05904f124f63df893c86eb0dd49424c9587c2135a5a6c7cb1699310e152833b053d2a4e34186812189276e62d930492cb0a7c4b28a4292ab092411f895493170c0417e8a9288df0d5c4ed446b88d611bc27749618d6612ac37148fd92c2262a3bac8fd0ee92f065e0801a98270a9414e80830509290e3db87b5148647cc1424c1187f60a6a5a8c13908ed29e6564896706ae2502500cb2b08a22ca24bec96715920d4c4b1430196a20c0453c49778dde0d4c5004951888a2cba4a1c95112860d5c1aa897692a326244a8835112f9302646d8f7c94c7087c2bc49c599be0c241808a6292c3258417f89c497bf1ea43d08ec085cb03741724b4d8f7e2d325e0c7b70f6a04c464a4b4985260a241a54b3b86920a341a64b378d0243021d8c7cb07612c462db83fc95f70ff4575c5db07cd2abe55786830cfa39fa557ce7d0d023a32555c0e508712a163e487cb16910e6e376839b263d28063e58c1093eb27d41a98a0093f727ec67b44fb8d0213ea327c7cb0c9d290e033821a946b094451a4a419692304c5884a35848a092c4e54a2380320c8a50cc221188524b62c4892c938708847b7496f93fe08fc52149658ba6177414f494f965e2cb421f8b24925b162c338491d8b462f6210dc7b70f521ed43d0821a90df18a420c48558d66465a415c0a9014e08ea408c7b70f6a0ba41758c088fdb1edc3da8a1b150e447a3bbc00f002203c21bdc13506f60c721cfcdd51c890bde31582b684330ff427083e683df02cc11d417182e213ac0f787a102e2499410c8bc50f5e287433782f706060c144e1897b06a60c1459d839e85ef1e840b89265043234940f787a102e2499410c8ce8843746f4142421982e2086c10c830505ee07bc5414219843205c410dc0e32481086610c87a1043605c210cc7a102e249940f782fb05ae341a0f7c17103de199410c87770606257a3bbc6650f42086e9328a6284331e84932821a83df05c40348ed302e2199412d87a100d20d8459b417182e207bc10c874b93a60bec4f74171843207bc3bb87a100d208643a5817084e7087c95341f38c52455a0f7ca1903de2bec0f9838d0432341a0f9c1ef14320864683827309c607bc10c8d1103e609ce0f78273159107ce50c81ef0432341c10c8afb0f4205c41c48a1b184e0d3c729806903de3a0c50c826116961d242bc842f0a3a02ec54f816903e628ea3a6c65f0c9907be564817114461d340f780690cc61ea43d780910c161d2414f82a5150a434c8ec86d5092e1afa3bdc03b019a1d3e00c815c8e9b07bc511817100d21d243a6933b09de0244305810f053e0a9434992ab21a60ff4265878f11b91d3603481710e9207bc511874d09de0244305810f053e0a9434990cd21a61e341fe84cb11b91d3603481710e92198c048860b021e433448e474984da4654043810e83df05c40f7933b1446161e3c9924682e305c43a482f9128107c629793210b0e21d4166882b03e11d2610c817113a5161e990837590de1de20b8c21902e20dd42c3830314c5161e1ba821912b50dd60b8821b85ee38d20b8cac902e207bc10c8a190fda313c923417183de286410c806914820be43f683bd06b60d3c26e84e30fca1474923897512c625bc4b686350f7e47640b886c5125a1dea0f7c1ef0f42097c13982190b0d07be55782f912e209cc3318afb071a1d9455782f90ca2156412587c906ea0e244a98d5b03de25ac4b28963055207040b4821a86eb198c1c682f90f4219443d7838906b6454c1108349069625ac4a98965061a09bc06e82a903820b9442a837484e72bec5578a19043201a43f68aed07121e84613834f071a1d941d187a90ca21ebc2ac824b0f9228ec55581ef1ca60aa40e08ae1153e1bbc0b4821b15aa1a9c36a8273129e2baa139c5590e9e204210dc6ef0746037451a8857123e23ac1728bdf0e2a1d243a682730b36086a2c3c0690b0e2cde048860b1bde043a57dca1900d233945634af58a422b0a557c21914c9291e78a82c11e51290610c8a1914da288e32f80691ebd07be3e481ee943718ac15a4a198432280e17d8a64937b230c440439f96920c0c4de42199406493c3328219073e33a2501ca230433280c10c839f060a493c5964a0395660e7e10c839f1406493c4f64a03873e19944f7839f060e25021cfcac9043228645018a41240a0e343d0866515e20e1c5558747073e1efc3378ad50abe19443cb8973153e091c06b86ef02d223ac10e81c714362baa501ca03249e2864511c2191481280e50c82190cca288c57683bd09c60e241a787971556) (q (ReplayFast.packedGroup 6 0x8e43d182270ac6159c6a4869702261a0c08289a500ee26e43fe88070fd223d42018b170a66373a27dcd490472378c4a182270222313408084fb1b42027c66382350f461ec41458295052e0d2c6c19153181e0f645ec85a71c061cbc4be4943813e331c4a193711bfd250e6f18d4909f636841fd8c0f020a0f6448e44fb9bc61ed411c87a3044e13ec1ea8d9f189a37fc6a481110d2a0404340899689f7373c4a18dff07d636ec6f187b50f46159c6a4869509f5250e6f1809f198e08e411a87a3044e1ec44c683f925563524089828b052a18342738c0f020a360c1a59153128526361f58dbb1bc6108411c82270ace313408883f9131a303a04cc0990fd1322607d8dc88a67367c6ff43d98aca159c027805107b1027e9548c89013e14cc644cd1b057a3522299cc890a663132644ce03191237c495380ab256235ac895885d06260dbc957512b805a16a489552b181560de4957c40b255132266448d4905924aba3fac5a90fea4022957cc4d01562fe601d8bf8a55337fc1658d489be3047c08e8df0a54f1a8c3508df19ad64d546f85291823e121c945c6a108c14a263f18690a36715cc8a391b2a50f0eac33687ba83af476434b41d383ae074a91cc03324714a1626f86e2a5071e3c326526ba4d613ba93cc7dd0fae1b82935c3e124d610f2863c7590b2a104428c455d87de431a2acc5590ab91abe35786b111c915662ac84dd158949de26f86e0a4ab16d492a46078c0e1a5a93ac04307a1074e0e9801aa2ef09548bb526b8462135a5f4c1d924d5298e3eb853b14c62fa23aec51b0eb31d643ae8594a4e7198c424527181ca10f22aec55d158149b605a841a8e9f00443a7525d807a031292bc0ed003549563128594916f22dc489524589ba0f9a5a3c58f0c91227e456889e8c7f18fc2c08b46a48704b40b052419082301291fc1dd019548e6056801a9137226c4038358a45f04bc00d522d89621732914c6ab062137961428591063d224e0228892905f11142218ad2823716d46f241198236046408e882e9637286c58d8848a44b14ec3f2521b84be498a90cc6d30dae1a9a90bc3a90df61eea907c66521c9318e05b8c628df31be439e4ed58fc2198c2bc82230879249e0348926969f2d3c16482bd1da9433e8678284a41711947f4520587024b8a900c6b7063d47ee2c68706a3eb1b1456451f38d721ad43dd51ed98e643f407382f2a3d71f8c93451df8c461932457c23f0482251a445c8af11151ab635786ad0f75276e3988d0e8f9709343e589db0739475e2de86e4a3a31d5c1c24ad182a605647f44acf81ba483a228c5650ac6159c5678ad108a22b328e2c87d110222fc46d93351efa2f8c87f90f6a3871bdc37a8594a373182c93f51b58fb6478437a86d30e7946ce1848e34a32f198c8c9c7e10d2d463e0b586ed0f960e7443e8821117e246c41a931f090e1c528c5d2171c6915ce3e68572a3071f4c3ca517f87c24bea2b9c24f088a15ca466c357228501f63c9821080f701f4000807a8a6f123488b88cd0a6d0ed62d383b50d46485242cc5df0f751da63508768839705540a883ab1fd208ec0e5927c8abf0934344406d810601b21d9c24d07650b8e2af83a30cb62164171517b82ee06ea6b4c24d18b526be3588470930740fc830848b1e850c0e4c183031ad1260e4c18305135d35a66b48b40a2f344b48219075091e3d1a8b2c48b208119162c48644a2bf110c99f513ba08641a42428f46a23b188c323510f8f521e743484de78f521e742fb86908c0309446f345f78bee18048ae405380a6000a872c609029f1f6c34b41498b56121408f935e800b053c00281489b93014433e85991b9141fe08f811d20fd438e9128ee4a1b73b941618ffe89e716a42794b0b82622c2a7e3c42f1f8d2f363158bcc9f9b16ac7e64f598c6a3d625a6c7c9169925561238954950b1f1c5424be98eaa2fa21ebc35507ad392e3828e4a973318ac5cc49878eb2261a6dbc7551b6d36e63828db89ee70b3c7b950158c7e44741e04fc7a1c6436c87282c31dcd3efe88790151e0a0b0c7df4f2b8b5a19221d7c199242e0eba466c8cd111535be2d58d6e9e473c8c7e38f2a9e47120c2478f229e83169c017848f23d61b4249dcf4112764742896d12d1e9a122479f512d891a122c8245015a21e4052892ca190695447e3e39392a237038c0854d5b9ab638d2888c49707a12f362ee8bcca21f443c1629242a21f3adc1638f78a207167c87dc05119e9439e7d18ef50586403286dd0e3058a4392868c4cb0275356e90d8d5a8d1348a490d868895ff029457f50cba3be31ca860ceaf1e2e07a47c650a58b6e3a0a84ccb6916ce10fc5aa4f55823e169c24191ce9ea3169c7e74f4f9e9e3d542418f50a123047c24291cea02f120c87a50118b5241ea7e6c5a30b3a3f32743c59f0b4a16ac8574e7580624a32739d07b091e3d2a719c02521e9384e70985a90b564122716ce2d091e121484c4e2da112121c8414e299ce638a471684831c6539ce739848f090a3a1a739ce75090e39ca7e3c4851f8d3d0680891d087273d047a38f3f07263d12808c487091e41022e7c0130b9d402635086ce9f4f3e9c78d84871f5d3fde7338e37058a39327f6d065058a3fe27dec2e905ed33d60118cf49a3b45b40128d1c9edf00bc24790f49ec701440278fda96a31af45a84f5f8b4a) (ReplayFast.packedGroup 6 0x1124527ca4f0a5a35c2527ca4f0a3e292a9e7c5930b1a19229e1c78f0c954ef62b085630ace2d645ad852314914ede2db8648a753013c0288060a483490447a5395801e4ea26aec6a10d4636749aa8d5c88931584528856108922d9a91ec0e5247a10f29a0c53b26713de6220844317553b465988305170d1c8e10287228b7f16fc9474825825a209262fc19118bd3ade08f848508bd33062d5803109063302692c5a709121dcc3f99198894b12942e64af595ea2b12604c6551a492c363f78c19064e2c325d0cb3d06d92c362f68ddd00f1215e60488568d130c14344497783920842318c0b70c620ada48cc051020a30ac65a4001800200240a5465b80624e544224461823e11821c1c7590706076a172c65b05c922ee5868977174121663d787a10e7917c60a893b68bdf010c09784a502c115ee2f8857b0bdd176e2ed885889231c5c24888bb12310afe15f82bd1da10afe7bc82bf1d6d437e9a090dea7630ba42174ef985920b2c77c534185920b2c78951dd805626341e343af84920eba8d9c7a90d2d461e1169340913b1f148ee430f88fa0c3a345c6550d1520462d1889c8a7f1d5429f40eb84a246ca036c0eb00d91fb640887ec9be307449d84dcf8cca373a526c5a71499250e2d5894286bb0d746f84ce18b3e2a4227dc25109f522fe2b088be972b02ac9024a41874233821ffc3ff14811fb631587ec8c9f0d5c32741f18f8607c2342c6530d09290e1d08b9486331bfc18c493d847e24f22eec5dd148510d690884349fdb3fb47c441c7838e461a9ddc0e510910a8604882a0920b241441453b98c160a7a450c8a115fd203e8e8838e81af1f4406b880e881f139c20753b784b6055493e9329018204329d9cb55087e2da2961d2c317a14ec618a8384a74326fc5c14d158b4e00941948cb91a2a211a395c71f0e561eea2c0c581088d4e7e2d5859d1f1d4e6e01793b8a7332b7c222896ca72700bc9dd53918fb61cec34b538f8a3614543aa8554a31709248c58834a71b169c1e346018fa218029c2c60d05454e0e7c48b21207d4df617e8acea6f302f474c4bd78f86481a471c02517ad1d0e3a1874111c547763bc91dd1e614dd626a8706a6cf0d3c8a94c65849631929aec59d14b617248d553598a9212f255bc357156d4d1e3ec8c2696272c4c9a353519fe63e0416290368ae7093c2b953479fe63e041618ed88eeb1dd446a53438ca210da345c7cf05fe1a2a9a0c22f0f750c3e01885ab061e13f244ec4212576227442f533f8fe60f0299dc5a322d92f5e5eb80789973174465c532f8c160ff2992c09107f94c861c582b89343088c4d0531786464b7a989c25726354b7e12e835d02ee4b7c1a4530d83ba1542985c4d90e0d3c363298dd49d173c3474580fb20e94c2633184368d731ae4238530784a64a5a298c53114a114363dd850d26094b762da92dc9117222c2255305a3e611da981c7d523cd4bf63c091e6a5db06a410852eb863e4342971c7810c950aee317838105754b8631086230f75382e4158e0aa3fb19948fe52df8f3e454a96ed1a90b2a189c17952db969627ba96cc6210c4e21fa6f0c58b1bc13f3690283b90f753eb635884769d0f3a1c7e68fad0b323eaa96bc6d30dae1652969c22305e54b367cf82cb21254b1647492eaa5874b3c87e52bd8f22475a678c3c10b9633c295dc02b07894ad62728170a55f00d495752b1835a31ba957c1ad02c14aa63ed81d6a2bf189c8af52a791d20322952c02f07894a4e07280df08314956015922f8b3a172c5d452298d2605c432691fd8faa1a5a8e2c8e90199463e3589254a2f71e7c3d78696a2bf102c15a80af05e944ae75e81e91e4d3fbe017848b23f127ce0b589f326693d463318aea9153038c17a44c78c4e19e2216c6ed02d6110c32980d7085a22a42634f4f8d460c42716cfef00092cf63828b3c8a0b14145084e038a0e2d426ffd07b1dd20b1c8014df184ba45ea5c6d0a1171a3bda644c01f1911142e316850b083514ce16c85329bc74e8441f4dcf84f60bd2460c16911820f5a58dc2b301d22c6a6e4c09301222502526c489149930961d383a51849371e2b292929b7713343834da788f6057c8bc4da58b6a19226d0c5b90549317e350811f18bd360e2dd83d09ad704ac0b08163034247f2515c9fb145521de2e8807710ee4b9a6a4c035245d20c61d08169106134c650693b31409124e903849311762352428c0d722bd0b4e16988510d0d346e2ce8d769a1716242c886e4971b0b1c80741ef856602bc0f745738f9a15cc2228b8c99ab38b47a74cc78cce49c2658cabf23ea2b2a626cac906ae279a0cbc197187309249524c21824e48a2607c62508352c5e124918e937317e4301859484e309c461049a59b8e08ea4c6d2b5017d25362d1859d0b4e43124a1c59d1ea122fe1d587e10cca1eea452c6fb069121f68ec86908a67229413b45018a02369c69882cd05824b5c61c45019a62335c68582bd196201f61d38225045a0e946d58391071e4dc403e44fb849209344a6440390fa246c45f882106ae09448d987c9266a05ac66a8501260e166c02891c487b3292c5b6852f16cd0c462e583290bda23b4878885d04f20024188409f87b2303c27d809f198e1ed411c87a3044e352434b82890526024417a8da487b3027c66384fb01b200841ec806f1be2000c0248de30f6a))) (q (ReplayFast.packedGroup 6 0x3fc403854f00a2082c6b8807483bf028c04f8c7107b635fc011870903be1cbc1fa8d911aea1a8480b41df8046000c024928c8233046416c80a3092a027a08cc119080e35fc051809f0ac615840ef8119080e364416c847b0d4212a46ba85a7095a359c9c6888d11f61b3c3b2930d18e111462d39114883b1a8c1948453121a2df2203c1190f46089c8a982d909ca028c04f82d9092a12a4203847b03be046411a87b115922ae41a5828b000603643888c1b1b5a37e408f8b96880f0b6408c80a3013e12b48e342d982321ed411c82350f46089c3d884070c3e0a2c1a5915305ea107422882390ac2159c276860b23de0b62228c4070c3e046411383ef07ea0a2c11c87b505ea1e8c8a980a3013e0f6c0ef8bf71b2235e46bf8d2f1aea01442d384831aee182c4e2441d880e107430f4407823208d411381bb080e107630691c0880f077c08c80d28803306c605848317f5077e9ea81df0006046471642d992fa2f146a0882f16d9077e051809f095604642f380d90c3e06fc051809f03be03dc6ba41df8232179c30f80d9037e077c051809f093e0b6424e8d9c85b3179c06c811f03224ea401080a3013e15842b1807910061ca40a281dd2791077e08c85e701b2187c0df80a32766027a0dfc227046a06ec02480a3013e127c2b08565005e16749ea81bf1816121495984ee837f00bc1138235037601242b08565275213bc38491ad11e620144478079122206442428d7e8233028c04f81bf0956028c04f81bf093e0a5406c8287001a29b408c80030b3a00bc02482390f6a0bd42b2856303be302c242845115ba2b6c534845705b22fb49e58c03080236c20efc0a3013e127c2ce802f00924ef45cd84850e664db499d8df4837f0a5406c8287001a29b408c80030b3a00bc1df804904721ed417a8c4d080e06fc9d493bd091e26ac8e99367237e37dc9e885930fee376c2998d26837f0d3c60d848f037e306c2ce841d0d463cd40ef8f6e880f0a5406c8287001a29b408c80030b3a00bc024847b277a306c536829500061674143800d01b20464017804908f64ef41a780a3013e125460581bf8d42047c2ce802f00924ef41e38407239e3dbc44388911162206c75b9113047e27ca08cc0030b3a00bc024834f0146027c2ab8bf117924ea45bf8d59091e4e346bb88871122223444490f11162206c40388fb0fde440460c80790bda17ac32a80d50dde061c0c681890e121c3c08c91c10fd2053424a81bf1a8a44dc804874525152dfe051809f093e12ac3998d452382047c2428bf494db33a45364533814a14ca536cd3304721ed414382f5052a003400187a327a64dc43488b7f14da0b6468693d78fee162c8ca53d39a662fec11c8227021630ec07d8968a61b047c448881b261a053227fc6a109fd4d762d38f34a63b2fec87a8c1a99d3028c674809e97e7224c1fe441d8aca158c5f991731815101e02c811f0092158c2b38a5b26ba221c5cd860f11621fa42308095080e107460141c5838a290a668ccd1197145be011931d22de4f4a898d13127a52dee2da8b7aa5671c2495983c6a7ab028c255809ea7a7008c0278078a77b2e6c48853b381ee2fea4ddc0a31376027a9b3c0fb009e16745ec481f801e207a8b5c20d193d26ee25589ba9ef312b44d14e2d9376028c213809e9c0304740a54dcba20a22c42814d71986e03f46be4bfda22e221c42e811d0d46114c2d39117279a22341aa8bfc9acf359c017802517c1359e63a802117f530861948c208baf175c1f34c65806a056a626c2950c3d30ce0f48fee972300bc7164b7f9b5219f46994b7b8c4e1e3c3234b6d8ac2159c6c64b658b5229fa5acc6a10d46330c9aa8caa95eb3de45c84a21805a4a324ddc235044e1cbc8e083fb037526ae2b28563022e047c2398df88f9b1a6c35086a3237e359a3d5c9ab0a5626ea344cb610882266a250cc4d1559028e05184258f6a1e8c9334311933614844c941e5827a002a08acb2b0a422cca051c0a303ba4f5a051caf503ca0c4408a8157014612842b3842516d24ecc6e58b26884b158c2b3851f16f62d645958305087e35b2188c1e5022a0c44259851d0d120792188c11523821eac25d87091c0204f411a87b10e5e1ccc001805300161094137834b21b208246198c3718921aac18847ab8a3a1a2605187ab0f461e5431a86888147158456285630ace1f340518b590a420e345b047cd8ac2158c1c6919e81471f3421f80a2941708bc224c52b0a3e2dfa117cb6d0a422d92051c1150f46089c8a9834f0ac60e34510813d045e06c4051422f82d63192051c0a31415079608a813d0ac2158c9de844914a2294c6b881e509ce27320f2c56114a21f340f2816b18ca08bc6e58a3e845f1e8c1139366822b14741178227022a08449eb44a18ac22b1208ac51d27a604542508af49b970c146b64af58ac2158c2d8caf5159512863d587a309421e5208ac561158a04542b393d50ac6159c8b58dca822b4f4c2d8851d0f561e8c2b085671bea04543ca93ab19864f645628aad27aa0b2c6b653d9871a4f5e2b085631f8104562b085630ace04548cf863d16c210fc6ef53d38c6a192c9e9838d0d1315842b38ac7158a2af49ea8aad0ca6094434453d5958e10fc55e53d388924f0c28e85cf0ac615949e78479097a0fdc0658239044e044a6b8c43f14a6148c5bd44498ac6) (q (ReplayFast.packedGroup 6 0x32721eec3d501a60a5c02a81e519760f04891845a87b70a5c069432b801a034c60f823518460a5c30f42d98e1219fa11cc5850b06103400383dc837f0fc465b400d83ca00bc0068119257e000a006c11905b208e444487ef110e21740df805503ca000c024859d0bd61a0c6538055000619ec341870901a6028c04f82930512354c6ac8d2f001a1e3424f88551a8a308469542d991121fbc0f28119000601248d64239823206fc44487ef05b208e40f285a700aa000c0248cb5235a1c4465380d3052634ba16cc3f101a508e60f285a711121fbc02a8119000601242f586831a6d06fe6b781e483331acc45c405583ca028c04f80550e1213940cc8ddf093e0f6c9aa8ded037e32020ccc0550e12034c1fd800300920fc46d981e5164246b465f88f301b2223c2428a5a80ab079406983fb000616741f88db317a601bc051809f0ac215942ab867f190200bc3da818709de11ec2558495078e37b46ef888711222234350811f0fd622c440d88fb08be4a2c0a68b7d2012130c0e1823f0332207446387f9246e015421590f6846b0aac0f2422796be26642208b8283cb07941fb80d283cb366406983f11b2a07946cb8421084a34cc2b380d316ba1a0c1fd800283cb4f2c6cf83d51a1a36a41638c3a837717444704193a1fe116a08cc3fb01a503fe22d84211c7a225a07bc47b1355034e06980f717f635bc08c40f781ee034c07f834f0146027c25493c523822f741fa81e5238d03de051809f0e1203dc0dd8427032506ee38480f701a603fc1a780a3013e1e8c3d88c1b0e7a0fd45fd81bb07b64d545f081bf8f9a3dba0ddc0d31836302c20086a10af903de06980a3013e11ec25584a9092a15f460d86a11815034e07b80ff069e028c04f85610ac606ec2a681bf07ea083406941bf837603dc07f811900460d3c1138845107e201411a8239030e4e2c0df42398f461ec411c423581fe046415585630ac2028c04f81bb0a961d9407b834f0f461ec40b6848f046a061c11cd353238108d6422883f100a16ac01180a3013e115c9c5832b07b613d463c42278ac61584051809f0376152c3b280f701fe046401185651b5a35742d48269107e20f440288fb0d921c2438884ef0006061c1f7938b1b2906ee07b80ff0232028c04f847b095a12a41558c751b5a064408c847b0556028c04f85a92666115c00493a900a24d7c00186f107d612dc63c416d8d42330207bc0a3013e109c051809f01ee05b20c9c227046a03fc1a781bb023226ec8e0800302421c240248a2082db028c04f81190ac2158c0b682ab08f620220b6c11901fe0d3c63a89bb0322101a08cc11917ca03fc1a780a3013e08e411a82270ace05b40c9813d032206ec16c83e909524f149da8cb71846043465d8949197d0b663848cb31006000c3978cd316b23dba0c9c16d0e1204645f28c5d05b2064c001872f07ea334c6598b59090638ca0b6c11917ca028c04f856b00060fbc65b80510cb2317416c84ad174a0fd40c38cb3197e1164669816d0b464db4667416d914e05b222cc0250146027c2b085630906169c9c688a7111a308c47d820b08b2402232cc56b000604645f280ff069e028c04f82350ac21594113813d032206ec4dd84ef19a612a424a8cb31eaa330a2b5c11917ca03fc1a780a3013e08d42b08565044e064c0dd8c5d09de06442548802832704642f3813d001605b632c8c2281ff04642b580ff19660fd400183e9196e1ca46118be502da333c6448ca681ff1ca408c856b18462f9407f81930e121cec399800b19a62d642478e3283271ca408c856b18462f9407f80a3013e064c464800307de32dc02889a7121a169c4ed8cd2934f04642b58be501fe1ca461188c900060fbc65b80510326317400f80a3013e11ec255849519a6330c9c6811f110e026465093cb1976026c3f448c9832631741df801f1006061c464456b9ade15aa486d1c1030e229c3da8c80914f03f48b8456b938a008c07f80a3013e15ac4538003024201240d8890d1749229e39d83f5032631d22b5c9c50e5203fc453816d0ad630ea0b6c0a302da027a453c0a3013e229c25489a6914f028c04f85610ac6152c2a6876503ba31ac45389a798760b3c6d448a780460fd44d380030b3e301441f881913e60b3c62c88a7189127ce6fa91131c1d27163948bdd05922fc24d5c0a327be027a486c70925192326051809f0ac2158c659859d121a11ec25584951222334c6618891111a2d6408f881b11f61b3c464814c921b028c04f85610aca158c277854b0e121ccc3b28f4119a519660518659013d200e051809f196616748488cc3093e4d54669935d1955064e0518193013d1ed6051809f2122377c24f93551bda4d746b247298146027c11c82270226301a2f6c7ef17c515f608c8be517f600c498e43138d560c4a16cc0a3013e330c1ed8c5c837f15f46d685ab08ad03fe07f813d17ee046465782d91aea06fc4dd8d910a67123c15541bf827a000c0df82ab08f6034a16cc0a3013e0fd41f493c5000635e46be8c3703bf03f488140ff823232bc5fb80230146027c2b0856518e212b40ef84ef030e0b646ba80ff1b22101c1f78d7927161ffc41c884488af008c99844078006014c8988c0485b331c4051809f095a0fd49ef800b186d03fe051809f07b635fc35084ad004615842b18483271a33048b788910eca) (ReplayFast.packedGroup 6 0x3c641648e9a98e33bdc1648fa4989b05c405b828d05e2457c62683890c9531366b980b696b31e4c1cc4ad5816e02440458ad516b211349534b59812231c256ac0b7011602444dac171254d25ce4da8ad5088225ca4dac30722cd02de05b8c4d054a26d45ac8c7186ce34ea5acc9b502e2192c3c4879316b248441798223057e15e45638307188f45a44b84b598b6e31da05bc2a518e20d9c6238c4d053e09ec13f80b6969f14d44b6830715c115961db8d01055a08441cb40b782e20ee41d583fd016e0b9c03282bf09ba134426c84b7013e2d643c085b5169e22b429ad1f515e20c1c4ba40b787fa0eac179856523b610ec96580b7071211648fd85348acb0ff41db84d309a21592638c29f04fa09ec13f82a518e217f61d587270e7212dc97185fd013d31c6638836c98ff0eac179842518f30dfc059840a98e30eac10c8c59036e069c07792cb18a30dfc0304c47989a038c89e8cdb25b20a7c13d82a50756192432580690f02311a626cc4d0b6e26d45484c4d854a31341b3817118e231443254c7592820c1c96d4c719c5e21fa626c29f04fa09ec13f82a5189a316262ec7810f12027a626c2e9189931669088bf504320db2626c8e904f60eac5ca840b05ce31261bf8c47884a31161b68c3b8e4e1ce404f4c3780d20bd2112c225046e044a05cc0af01e101fe03f9329017130ae90a814c91e3456c326418b831623c2611d1c30e79307e0d081ab00c1306e13685b90d25302e388859b1e9d300e2f2915c89a7134c1fe4bff9b7604ea5fdc3fd099613ba5d2c593064127ce5d282fb13e50ec62e583b08cdb02d4639444d8cda11325fbc5b90a692fd61fe84df08692ace5598dc497e309bc16d8235068612dc2ca49f59b8227d25f6c5510aaa1d646f54be5a71e15325f0c26f05b6018487583da97bb01a48ca4bd38b722a82557caaf0322228a5e4c9f9060a283a5e1c5a3111645b25d4c7a70f3a1cf259cc03f0cca23a40648bcb019926d696c93b692f713941e848ada7322b82405c4cb23b511363d787a100d205c43108ead25ae1cf21d8c02f13f501361d5804c83c309bc4da82a504f60d3c9a2897a817f26644c786c5133501362da92dd1672191a003c59d003e03ec34192bb1a3a2f644488889000e0134025880b10b61fbc45680bf061615ec226824306ae0ec42ad888103c208725d2c9f3060e2f0a5cdc18500c12dfe1e1800919e92df62db864c96db17244fd4b5da38603625acc647102e16543ec8dc696731e141ee4aa1a5b21922548ca591d0623a2536d24117c5296601f80c8945700fc5e34a218b12163c2c892a9245127ee2ce8ba8836706cc0d1806093e7013c2e580250b3a27ca4facdd312fd27ce68285eb05f230aa4edc4df07cd273e19a9386938b013c2e58c7e836b00cc5e341a5834a06d403049bb82320a124d5c401019126a62da864c934f07240304953825a006a262c56f253a13124a0c96d128205044a949a5934a3afc2cc8ebc934b167c2d28f0e933f073410848bb91762ce24a4cf9321ba41ea495cf871f1a3e2c3da8eae9253242c7609064921b3aec97f8f8c920f074c28b48cb844a08dc08848c98eb2144a34ac79f0f5e1a52463c9fb13ea28aa45cc9cf20a5229e7c68ffd058a41ca44ac771101120ae81981e91db120762d48a9090134c3c81b480380324b423fcc6a91fd90afe92c80bb057e3e241618ff88f9b08d419045118a22461a3ddc7590a311ed608f81e9004e372c409814c8f6324cc91991728f4708e41cc473783aa074400d472b83223472394c35115411c7616c929a8de305ec09d46c98a8224aa086d3290219015612a80e300aa042a35bc22324dd1ab61d4817700c11a96729835b0536252c3cf919522491a6666e9147119919fe12a81e48cb30de4499461f80ce018c03045db82721af45ed45d18d423ada2bec59b21dd15ae00c816083eb07d403045678ace15ac7b284891ead15ae23e847f1eb9159e7228f668acb11642b1c0b300c10d7e37d835e882f106420b862d0a2d000e00185da8ac3000c395455780064802286c003188913d60018e0a8987000c97644b780064b8224fc0030a19117e001930488b3000c7e6445780062692215c0031ad5109e0018698884b000c62341ef800607ba206c003250d101e0018e468397000c0e54401800620aa1f9c00323e50f7600186ac87b7000c86743d58006485a195c003135106a600181a885b3000c44a423b8006267a11cc00314b108d600186b68417000c97a41e580064a5a0dfc00326010176001805c8257000c49441218006241a08cc003237903de001873681b3000c8be40d380061c72051c0030255027e00187ba80c3000c11d40558006030c060817304a60eac071823b260e072413e8afc80a7000c8f98bfe8093000c0fa8c44801b166c352400b8d6a2cea001c00d000604640054003801a079406980a3013e014c07b8c1f0cfe0464384800301b2012473a8c2280a70cac11a800d03ca034c029859d0b46169c0018055052e317202ac0d30146027c10582970146027c66788cb19a5014e1ea800d00aa079406980a3013e0f6c001812101b232ec1e08887111a1fac88288fb037e0184029842119a608e416c86cc837f079402a83db001a03641e088870fd60f5465d80d308b606fa1edc0d30522034c1f9840107ba0f6c65b440187b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42cc7488f6b129a03ec39543bb859a0b5c6c38383a10e39bc6c5909d1b12001c849426b809a0b34023856505120ba42ef82e704fe01943cb80550756010439a850d09ca010439a847b251e16341b988931b0e46846fd83bb1a46421c737909d022e04bc83e87071222425c35184bf24550136023856505120ba42ef837311260154026870906d2139463a815f1d523a947538e111d3a168433e80251abe15ea026c0470aca0a2417485df06e60194449879700aa267402684d909ce09766c38eed1de6385c77a83830cfa476c20f8ef123462f0a026c99d008e159414482e90bbe0dcc173827f00ca0ef4449879700aa289c0c3926504ba1f642708397169e0dbc1bc82af009a3bec7898f111dd63aa4135894d0cfa04742ca8ae114762b9c5768ac915e2424434d848b048a131431d85c910c1289e6c38c7505592676023856505d20b9c13f879707560104947858d0e6a136438383bb0a1b499412e804d0fb20e5a1ddc0412342143400c83bb240a027a39ac15f04ba0caa2efd13d007a4712032c56507560d9c0b88047050e0bd4073845911520d941dc82930f2e01542ef82cd06e6224c4ce873518ea224c0b882f501ce481426c83fd0756000c03247358e6a208c71889f31eb526d67f890b313e63a422efc56506ca011c143836702e222a402a889305260dcc3cb83ab05ea039c22c899d144e31d44da84d904d6177c15c8a478b1e2ec2513c7351d4a38444f98e9c8bbf0abc51385df07f9289e0b882f50b2a1bf403283fc880b101451d49b582e20bd41188c8504da1ca496885890b1a0de45ff499da51e057c2c4858d261525ce4ce843f13590e0e1568d231dda123c1c14919a5960862485c7591f65208e75282cd1ed1200e24c84a68e5309b42c5806910060ae22b2cd3b008e038c39185650e520e2c5cf877197564652394c04701c61c8c394803d021d1cd674a82cd1e651ca602380e30e4609b408780692389159602380e30aca1c8e01b8289186e09b2381c5671c52064466a456597960e6222bc1bf08e911363c5809e83b72f2476881db17ea2bcc4118b2c83b71ca40ed43839dda3bcc70b8eef129a0c1a156ce9b059a3d4a0edc35515e506d67f882cd1d95015602a80470b7209b400881b50c961e240e9844d25a6454a0e9c28706ce05c417841b597ee0e242054055808e2f4c69d40538e061bfc2ca404d87560ab41bf817300c1011e02382a518e20154026809300a606d498984e518f106d6023804d00a61dc4152809318e21e5c02a8d8680a7011c1528093011631c402a804d136a4c6c9898723258a4ad40af8c7508d9011e026805518e20d9c1b28047051a014c16b92cf15c60eb41fb83f112163a1c6248683036a074c1c681db08f60f020e9c90b18f2138c4b941b58d062244444885b0fde0c2c65a85eb0202172c763405382e206d41784047853e31c41b2836702e22e3c1db83b90f2e015402683ab148e10bc17381d303ba0e1c1c6855703b613640f08047079a12a44bb4047944e11ec14f842f05ce1cd413f836702e22e3c7438c49004a0f1c4488841008e014c63590df231a20747cc82cd1d6107860fb845683b71b845a790de83a70134523873515c60a7c638836500aa31e426c81d3095e12c486f890b2192166c3418105123207820e9c04d00aa31c41b28a4718f2136423d829f085e0b9c39a8ae304fe0d9c0b88b8f076e1e5c7438c49004a0c1c1e388911082076c513804700a631ac86f881d0e6a242c5e7810503c1014e1db836707721e5c1d5805307ba1c1c22c809f0efe1592029c3ab097a17041f9805323961d640e9851883b70eac886850d193e115c051849b0b8200441bf81db070646c42894c7998ea057c5134a47853e09fc638836702e20edc1dc879700aa01344748a4703f60e1c1c6820f18f2320426c843514b20ff2640d2110dc22d3c2bc86a9152625ce4b98aec8bdb13448ed430780a224446bb8889060e17b263cc3b707560b9c22c867900c2164c9ba4a4780aa032a236c46d148d1c863e98721081a4b5a0c2d3ad01920614200462d8c5a027a638cd3b00ab024402a4c4da1160b2c7ce4c499df23362622c08701992fd61828c2f07fd2ec62c9870680ab456402a4bab8b1619e202ac29f04fa09fc071804d00aa1ea4034817105d219a49d88bb1007e2f041c88399142609545d54bc1a5ae185c25490cc97630a7c02a817105d209fc5fa4bab81822f0202ac055021d2e9e3ab8c3a944f289c74982cd1e511cb6390872d013d015643f8b95053e09ec15280e307562e9c02a8c49071d2e9e43f8b950756311252ecbb114ba2eac0b78ba687ff28a41ff8bbc964331345908566989b42fc85990b721020c3c8614b21891e12348554ad5897a13ba261c253098502de383809e809b01341fb80b69567457c17845fd8e061bfc164c6270b29013605b809101262b5402687090bfa0a7413d8c9d15664c4c1f884e518ea057c62682c91d3a3a7c5908ea4989b3c847938f1d1d26328478d415b80320612026cad5016e024c048808b075605c4626829d04fe09ec69d8d871626189c1738c79009a31c4640864b0f021e243c98389071a027c20591b1003214640ad84bd07e6133423c4c9d87e2329c1648eed1de63bc477780311939329e7cd8eb31f423e7c7ce8ca1805632763418b6c99032d3c1c68c7502be) (ReplayFast.packedGroup 6 0xe4211cc697124e1d32034c10f06364a6c34286a500d205c48ca932304720e3a352c69125121f541cc42398636001c14f82a50d4a0d6c19e8363073205c411c46a5850a086c2f092890f451a1694d831b000e4dc414f82a504de0b6c34287d50f02165c4dd4685853e0e648f38729050917a63ce91b28637001c18d8c688a6b0acc15a80110b1609b218dc31b021d14862c483da86bb29bc5358a670c7a1a1218dc521074a14d42f4835b0e520ef401e93ab176e0d7c06593ad180e032412b8209015a27c48ca915308020d742c6879d0306146418d435f8fbe0d7a2f4c5350a420e94003825f0e5600f49d589f1232a4dc41ad8e530d4a0a0c2c5879f0f3a1f6414087f70e6a0e1c060820f041217a487591a512661c0425e89ef0e062b82380c00705f61c044ec4735993203341cb840116160e12395c5210a6a1ca61ad82a48a6b14841d280070e5200fc29a8bb713e21cd414f82a5076e0f6c3958589030a13641e8473586ca0a9229ac7350412030429083870e5227c4003803f1932148412f83a513861c7414f83db1bca14d239ac52104be1ca401f85cf2652044a394c729007a1cd45db80070a420e9406580c904ae005420091950b120f6c151836509a6061239ac5210e6a1ca20b7ca5d05f62a345188a8f02de2a2a39ac03d1932097c1d289c307fa044c2009329019a0e1c10491950b12163497591508e57003c5db861e8e53001c391c29f270e0ff2380caaf19dd165e3c087890b2d18ee3d3837d0699177e08c83da83c31e4c0f045c3892e12722cbc26f05b60cf41b18171013d0e7e1cf82cb19f9159627284e706d914d600d8589222204ea226c783089910169c08223080914860038d10898b0ccc2384405950e163c1ed43bb8c821f54321878100a6027a1c1c40515910da61b483fc86e715542a8849517d10da626f8aea863711e456a41d38b9e3ad2003c0070cca49fc0e9800723fa0e42185c48b0acd08d62b3848f21590786111822b275d074e00381d3126a09fc909822b0cca0eac0f087d523a247c411a91e083c3001c349830b0126001c0e9893504f60c2c14681e12426039c911808b01922c4c9078ab886170c2c00381d3242624d403180e7073249f435b836b04f609fc273831b18b216dc8f18013174a48a218dcb9314250c2e185800703a624d413d827f242608ac2dc831b070a09b40098e2b06410c2e00381d3126a09fc909822b0cca0eac152830b06360e1461d90d28637188c3ad859486170a9400381d3126a09ec13f921300c616dc62c41d383a647f400343079b8e1c0212ec52f146d074e003866524fe097400381d3006e306a135c5930571074e003869304ba022c048826b03a62f1c14e827b000e024c9078ab9193909ae12e80070cca0e441bc8093051a441c118826a85831104592426b8d2e1e7c3ed8b3b06d9097600391fd000e1a4c12e85b919050976003866524fe0a7c17382a504f6001c12e836d0cca09ac3ea8c7f23e109ae14f82e7054a09ec003825d06da0eac1c8837f0849097613f866507564cf4313825d07220e0461d425d8cca0eac3218b5c83a716dc6414055a596476a026c7ab0a3e14844d9404784962512003c04700aa001c0f0804d11260974185879703a64c4c12b8387071a0a8c0b8827f04fa0bcc115826b058208448c8817105e61adc6c38d23169e136421a83fc858305c417980e719fe2b4493e8b4f1b0e2e32135c17105e6039c118822b112600f49d5919504123fa42cb858d0b860c7c6c3813b06362d3c29a920b086a09ac16090071c9e4014183900a8637403c16090a08617011c00381e1009a097469d42cd807a032212ec1e101c621fc5ee8b9e83c300dc14482f100d209b2026c00700aa011c0f0879703a60a8c13f804d2636087c11182f300d221648d4825d233a0e5a026c2ad05ae05c4179822b0446039c8a9925d0f3a1f641cb8385009a1adc273804113d501364498dfb00990ab643f87a1184d0786003839903c20a8c13f825d10fe34ea12ec1710cd2082e96b885883c3011c003828717a234ea0dac31b070a01963af8594800f011c2b28007070e019401b82890e5101960238565000e4c4c1c3838d03c21dc48d882570f2e015489e8065054609fc13e82e7036907862de8de10ede09b20dac89303ba0eac0da89191b0e348c1568b4f09b2097416680271cde421c84e908f01f6284404d898c836b01040fb80610342082c0f084d902c101962b28047000e0e1c3b8913d11264c4c0b8838d0f2e01541d582870e52004422c82b90b1e164c6f0870700ca13645a74065836a019416689b52189019677d8f1113e63882003c5650f2e015402382d71126019400382a3006e1c8c13687290446038c2cb85bd07124c6c1b982a30126361c691853506160b347f39087213a172c01583c711121fbc67785ea86173b147768ef31dea172c33e8bb484d7422c8438e6f060e4272003c2e9008e0a242b2806511261e5c02a82d70756177c1b9800719fe16f41368011240a158402692650fb247da026c3ad1b0e289c23d804d059a0e0a026ceed1de6385c77a89110cfa224442d830b23463bc2003c0470aca0a2417485df06e6224c02a82d7009a0b3413583bb06d2139463a88231c623d6c6478c93000e3d821ddc2cd008e0dcc03288930aca1e5c02a83bb24ca1f642738b4f1a46)) (q (ReplayFast.packedGroup 6 0x491c931810f2556079a501c9fd051a0a3c923810f0bd21d6c869836d04f64bcc50a475b93fa0a3c2f4828d138609cc087826f05b61f6c90783630eb527f63058091053e1c4c08749f786fa0c7a4fac0c10186006a4f9c9c30cff0e6433f8390937b26f41ce49eb87ba339a407c80f07311cde0e4873693cb4cac7f582bc82330b6c08c49e1892e23724efc59b13891ed624087b48dbb16d436e427184e209d24eec7610a310b8e00c8c7281bb037417149d58b6a37444ea49d98fb645ec95485b50e7927563af872c93a701745cd49d1964e35b45b349c7a55609d24dfc3fd0432038491a4527949e2de45b3852714a1146e1ab8b168a33146428d849508e926d64a1933e875f05ac1d749b382d62ada187d029205a40cc80c9031061e3e024cecee9131b3e4c161900292733b8481f90671e864074455906092573fcc8178fd7205a02948154919800e3b6c7c182c31fe9210e2e58843183124562c783e6913f12bc37047378e6e0e52445c02118bd1876445918088971084225889f15fd029630e80a488b7168c2448773202902960528421160a116a3a5c0070e9518be31782b4918f2b1410a8aac90bf108442f889f089522ee2c98822916b001c6168d51059e3292430d0e710c20b1c7b948619d660b14767474b8e96411a42dc0071fed208e2ea87068fbf446455c47aba0e240cc38890748f4724ac78b46a999ae1aa23afc78123bd1d6e38e89ba8e97001c73e472b9ade40a238cc00726a11c063ea864303ad1aa60038d0325f230b2340c26f05b60a1497e89ba8a9f3fd476d82c7208d14fe620807a8a1b16742cc90468983001c49c446d800e37fa22cc007234d0f0e2d483c2885f169480843ff8fea2d9480f438380a60d221bfc05324b50d762d6864c85f708c414782f4816702cc63e42af86f20c7c2c98678855b0abc1bc821380a60d32003c701000e279456341f18536252c8ca41db891e4f320b7c2571169042e1ff829a811b44fc15e408181024942003c10b011a084c003410b800e076c9918171011a07c40b7825f074a22d49a3810b070e1cd40488a190c960ab2085c1db184e1e7c9a3825f116a001c9918171011a07c40b785fb01222864085864b01c21cd41cb842f09820a6a156c1ef085d02360b781db000e00ec104870305f602341b2829b06ba0d94071850d05590d7612f83a523de09cc99483ff025a4b7a17dc16f059708240e942918f8e1c6211cc7c90f7e2efa109c299021d05be0b7924883e344f414888a882df076c0b7808d06ca1d320b7c1db03e20ee4380816f13fa084c0b7870103b64c8c0b8800703e20a3c454835b052a0b2c23684e304710b2e1dc83a5172a02ac22c87f70476164c26e870684734b6c17d8a69145e274a0b7c70103b605bc51e816f03b6097c9918171000e1c040f88299247a36d42fd85ad051e22a405d82730c961e4c3dd838282df1c040ed932302e2001c0f8828f1152097c2f3816f071a1d2c91e8ac705f60d720b7c70103b64c8c0b8800703e20a3c454835b07720a5405d825f074a05bc2368239072e17ec302923d0d520b2c698837f0a7e0e0a1cfc5a70b563d647e8438394060e0a1bfca0316950b2e1ee86e30efe136405b423983b64c8c0f88007052a0d6c0b8828f11521c040b783b905320e942fd860504e6173c3e68065870a1d6c032416f877202ec0b883a5000e2e5405584590fee4da4318837906fe08ec2c5859307121b7c38383f509b2133428d854f02de3c941658b2083e3001c0f881db264605c4454829122b107c604881db077a4d1c12f88b5000e1cac14d85d903e203040fd83870186192c9b48be10d02039469886a883e31cac0ed8c270f7a0ef49a3825f116a02ec11c936903e2192c340423983b64d1c12f88b50c96076c395829b04be22d4613879f077a097c1d2800704e6270c43683ff06920de411c839f08da1aa40c88d3083e307c43af82fb13ba27844ea824526311dc64e186848ebf07c417d89c68e6b16cc94741db83b637cc003875f051e076c1b5817111521cd23afc1db011a001c3af8703053609bc16d82090076096c3b7c1a10d091d7e0ed808d0e9b1adc8f743ff8bb20f6a182c4b70c91076e0ed80070b5a1c045508734829306440a441db8122001c3068735249e001c39a8171115209ec147828b04de21fc3808bcb12de0fbc97d90fd1792001c2f381db259a31344a783ff060a26fc3e889151611076e4638305129e076a39ac7011a211cae00387038b664652174c2e905351a061cf8239032211b21ffc3ff11761a04210908e81b3185c06c47018c16001a37bcc5103dd1a963c785b5096e191a2cbd1e50e7a1bec14241f193a227dc4ef8a2903e228b21afc62f0b2d0af63b08d2080d31f54348400780d21a4c00342398472403415e8fa284730b2c6b04007800e1a94634406984721e3c3c48069000e0214380870306ce0d7c950873d053a1bdc14247038d4a001c4fa470182e208e43c486a50d2e001c6344185840a061211cc64b04721a94003864b02e249fc4fa46a5812201a211cc7db04711a1620080cc82b700540ad42f983f6100427a800f019101a6034800712d20be4532459787020ad218dc3f308e901a618d8693021e01a40fd80c3000e4bcc9b880c104aa0c6c14f82a504de0b6c30f801b04de0b6c00385e914420f6c1ad85971be2) (q (ReplayFast.packedGroup 6 0x35ce1d3831c9ae3348c91c84389ad71f5c99c4d6787721f9a47ec2ff14d10c0618088fc82db419c81f816d20bd1d762778e4b06d90236046875c9acb1cc408d49b7874a0d6c1ed829e935b26dc4d649c18a563a2a4dbc9c10a4a26da516c35b1459358649984bc9abf418478180fb1cf53576820904908fe410a626cc4d07f9356689d848122c9354e14f8363270d03ae5638969155a03ac5624d4597ba1b8a6a0c29f06c24e1a69dc34d0ac934e619e836c9a6f132c7f54c81a07e418c72f8c811fb92e865d084ee9a6b09ec14f47fb8ff63062699c363050934be7138e591caa2b9c7344d2b853e0d8c1ed4d27816231ca0b0c56b02c243ac096834c9a4703a492b4d2180c610f2686c43d01d2303a681cb731d022dc2680c01f0fe933f68658d8e85c711c423a82e306652b6e0cf8060937b4e342d391e8920b2b244f48ae115b62ac44aa87c7137a4cd22b5c0110ad5219e48288668d3327a4558869915bd2cae596851f165533be875834c99d3250c2d4859f21612b0e561851f15892eee2228bba99cb073c28a4cd9863e3dec2ab4cd78c4a49b2001c0030b292ece2228bb299ab49f48dd4cd383fe26aa667c20d23a9329602785cb1949280e4ca80bd14a114c6501853117092a765648ab506a62a7226dc4db1045332e5648ab106a62a6a661c0af183d2d0e0b991ba8ac702bc2b146f7950e1bda445c7110b36222a587cb0f06a22d0a57bc35506ae2bda2fbc5f7224d127e266849e8adb35b42b64cc1803203c422b47c38efe15820c2c0cb019200540c247758f861dd45eb4cbf800e32ba65dc60b054532de155903e996b3a6407e8f42996735bc7574caf9e963cdc1638e98963f02c40304b1594e635b458f4a7394e60aa458a4cab8eae0e3a653c58d04d924fe5648e6d156916061e2858113f509161278245127d111e2d18447230132968db85ea99431b5436d8594818f10040634c9f87a2004c22f4c9d87e611c21e7ce15079e3982502ca0f128e110c5024c99949602f44c74671813e08ec3384c93a34633948174c8f80a60d2a2b3c56720511b4604f80030e0d1b2e7338e37059e385203ac02500e915fe368857f0d953216003902e9903172c2824c7f8d4e4eea63ec0e3150d31e609a832298eb1a9c21b4c71895615525dece35073a2a145de46478b26191a347c68f21d221ba62fcf231f4d2c964bf8443164929ee53d895e9807185c6014b638b62231a1d7cb63140e0ebc5934c598b524312628c66f15d52bb65938aed16cd313621d91da83a3081c0fe8060836b07440da4c498cf641ca623c67b1e95310610281fb00c130de27185530fc9308e01791f882fb05f41f884d6826b04c409a4c1b870a192a5ffd33909dd29861f88a608acf0aac7c0430ba07e0aac7c44235846a159c246830a97fb3cfc23e8f4497ef172c7ed4bf58c5a106a5f0c3791f8d1cf63e9873c8dcb1acc372461d8cf618725eecf7b07b918b6314862c97a32f448bc4bb590de2ed25e9cadf042a2ac25e8c50712752f3e283847294a7294c017802b1d312f2655e8ac7087e2b12417cd8d105e311a5e3c1e923b92f0e3c99178977f2b1c4b4844515892e965d28630976f1f4c6114429885244ca5dad155013d142e437850b013d2c6e58d8fc69763123c5fe4bab89de44647018a60974b4bec87e4b9b813e22a415d4b939e8612348334b8f8c623f1a464c46711912e3681c8f3d091e40a2366d3490d9a1a8480f4b53a0523cf42429030969f340c69a80a51a712d2e3548c5c8c8f16343234b47a3520bd2529cedb004e3cfa524ca53149210fc52843058b6a1e141824b21a07e40748338ae71e852c5e5738f7e96172c9c5b58a0713662d8a57fc55522f12bce2c48b469293437c4a448a7800e229a45cc0071171222e243888a95e312149c941cb84a6072a49bc007126d1016173840495db001c6b64ae7805e4632005c6bd00150ed624783b493ef001c8e642d1800e0b4216ac00705a91aee35d89f684731f1c11c4ad58fae4d02568c7c9217901b60ba806c94470de42c6858b14460ae2460c08b010a006a08cc26f02310b4e00382d28abf0e8446043098612157a55bc49926ed2abe78b8f3705863a62160c97f05822cb2550cf83208e2a3e1678eda951b001c78b8f4b059e3a62545cb6716aa11044c74a5d9f0a3e1c7b68f89014a3dc251fcb330a5e28fa52bcb4d0f862d4a527d0eb06910c2e240830b215128f65b88b2d1996283251dca3b1589084e1438212946330bc5184a3b8ab62ab2518d1ff13f115b64f68351153904d609a806083ab00640ea856c945f1f6c39e4a2da70e0a7a514c24b13f108d68568235214e159a501c5691405289e0df845e94070f64295852d14ad0e16305838514061a4a510c6430faa47848ae8dc68c1318243ea869714331a4c3c788589427476404f4a0381220a949b8810e93fb20040eb475b90022762235c29d25420a8a183c307013d0e164fe826f05b60e1412d846b051a0a3c1b091ef04e61a4c2f480e313764c0c1ed446b84de0b6c02f82730c3d0e164fe826f05b60e143f1825f051a0a1c147872924f609cc2f485de870b27f4501828d051e491c3ad810f04e617a48fe92f321a60e141c789fd0eb6284c501828f21a60a341399247021e09bc16d89c30e3a0db438089f508d608243784a1384c2138c26e828d051e) (ReplayFast.packedGroup 6 0x12b424d851701dd03ae564839903ba0db41c8847b00de0d3c43c8379062a37ac077923b24722d3c55689b31581026e0018293053233a48bd85e90116021404983a506b61f8c93f83b7249a12dc0b883a5100211ec04d81c901d6274c2568372813720041cb809b0ec20dce0cd80ee81d707741c3831f10f1026e40083970ec20dca001c0eb0992000c02ac60d09be0ff41b1829f1aa64e2402a806b18a22e9a001c4c901d618341fe87390e4e026c2dc878100fa4f3c00140eb81361154075809b09c613742758af9192213242a387d70f260e3c2bc821f17220ff41e9834f000e369c4824b918bf618145b1cc770c92365c0324afb905e0afa3e6cd97110903ae3e6809b069e03aa557cbbf06151f36264809b06ca0e343c987cd09b24b0455783fd052a001c6d38aeb915a0c2a557c4d9074a18d426884cb07c2377c62e89e9024a001c3288aae8f9b132404d838906b60e9402a8aeb0f9a0a7a02ac287051e0ff402a87228ebb1d74277836d0676135a575c6050a292abe570896d15be091c6ea47cd8b72145657993cf1d061c1c62e44d399663b6a264c09b0c95011e12780468137026c3ed924d0c16132432183fd23fa053c1b48d851aa5132604d84df0fb649343058801265e476c92581d68137026c3ea924d0c86182c33984d309921ea40b883fd0a2a1f3414f8dab232a09b4529800f00222abc5758c730996144c1c98afb1ab22a2a57dcfdd207e249e91790628f9b182c26483fd0136190c3c78665139e01ac5c84699a2f22ac43008ade8a2b1e4c04d450f9ae61f32269c09b0faa493430584d91c0e136404d87d5249a190c305826d001e2bec264c09b03f31f5493340ef8b622caa04dc5151002479c30589270f3a1e943f083fd16c64ba404d829f03f203bc27083e109960db48698d35000e1a642b58ad7142903be14f806b09de0f9c0778d4109924b2c66b850f265507e63ce83fd0f4a026c40092e923ce30f42aa80ef09c2134c1f084cb186a349c0fc80070d3103be14f806b09de0f9c0778d408137200497485b91b564654326826d0c4a004c6f28cb1000e39a482490671e9a41e482e8ee920ea45e42ce809b01fa2f1a6f2c54b187a30d4265851896c7182c49383fd0fc21e7428a834f09ce13642b28b63053e34d48ed90d3000e37ac23d879d165616c46f292c89bd714744634de58c6228525b1c80123ce0d3c2dc864d04da1894007801307ce49cc1158519000e2d8a5bfcf8316fe3cfa595cb2b2085249e28a88010c1649341fe81d70d2e17a449385b90b6a199414f8d41139e476c40584d909ba1a642b58fbd14291a6649d8ac915161a625e9c93b17a5334e8f6862526fe106258bc0cb0076334a43ccb171f063cfc43c901a962f0aac58b8f9296570aac7c6451590021f8c30583fd03ae16e4595437386e60e5a20bc4170a29000e25b80029bbf001c49d4ddb891211f4837496792ce08544b84dd3a79e108a043cd6f010e3e4a6e8c78f1b8f16d440086de9b8b396407e8eda9b673d4434b4d3f9b6641d25c8c8dd09963d425a7c8b5172224623b0c62521fa1054639876103a92c5e1558b171e2d272e16d8b4f1a7d1fc63f889ca93a7349c20c801913a53706297899a881b4b5c8e1840c9b770a9414e808502320a126dac4af093936c62738d9d89da1b820efc1df20c12c763a3874516393626469885326f9357e6ce8ab49a1f12bc1fe4c0fa2320dfc2774311862226525e0c0fb1d452eee6af8b419b623622595d27f0cca28b2557d19309ba3d42550d069090641d2548cac5157e14ac56540b985ce02e2292c805001201e2224c51f0a562eea117c22f08922bbc2928ae8916b001c557471d800e2a82116c71d27290126116804887cb03b41f244b98972343a354c6a9116910161158404951318ac60749b58b222f02043c6c1136901fe043807e93b3276434949dd8b6e2a42024c21f0091213e003884e83b307644ee47018e021a4a4b9cb2b164d191e323911d0fce02da117c22f15bd04960928a8912e52cfe2fd8594966b2cd45a08f0d167d17962fd83f10bc936ce8218f4715ce408269bd0a31ade3eea57ac49b1a6d2a262228af494eb3e246b7903e88df29d42378a889b5b0fc46d645e5851a179225ac011096905660ac8153003536c608281011c3936b61f782a49b534354844416d82da3e224a8c95112fd03be0778424848b092c1224c0f85d62a1a58fccd7163e303a561cac3157d367e53084ee86830d0414e457d8e2215f2608cc1105393676127896680a7014c2ca86a70bf60a0c1f185e49b330fd41fb82a48657010419549ef86ae27ba09ac13506392c965928b2e9b2f0ea419c84b689e713cc82f4d9589ca4aaa5c9cb9320c10dee35d837b0bbd1326143828f051a0d8421d8d4109911ed67a1906120ae3b843da905e9b23348c3538848899310dc21c80630435077e77190711f1a398c0ef904e88bb1bb40b5845d099102968018fe520aa029482e4d8d87ee0a7a6c5ce4d1d9a03f47fc4d899cc603f477149ada0d23d1c24390748cef361c33b404d809a26b233bce5f1f12412c830901d20ae3b8482f802300a219da6c3d06720c211fc82f4d7f840207dc02e4ce999d2250c7d7859b1f5535f6123824912fd34262ce8d089af306b401a92af26b604b435f437d86720df404f4d759a4610f20bec17d09dd)))) (q (q (ReplayFast.packedGroup 6 0x1524c2c0cd0f9a4c8c1c7875704e64744055810d053e3ef461d494d81e61eb455f47a584e6097c8ac89b6819b043414f82730f9a0e143d2835b066a09ec19e838f101e1d5c0558fbd0c62027c22693bb243a1f5c066803f1f8224b65e48d368f4b043403a87a506d91a0e3418c488f9b1f341ad83988f9b04341cc87a584be45644e187a48f5b3cbc714804f18be33d471447a58d0a00fc391435f86be1fb404f47838cf627123b8d0631f12397c881904a8e9b2e2c31e8b868e7316242e08d1f07b519fe1c7929b07321d5c4dd4645947205044f6410d821e4dc408642d98d062cda0eac4bd09961ec2086c10f007a27c48ca858903aa191408684bd05b2097c089932908ca37f216cc4bd138609cc1cc867f05b20394994846522c104364e182730c8a075408791950b1a27c401e8075021a097c98d835b0fca044c9948685070e0c7c5fd813a821b270c8ca858b13e200f41cc867f07222f2c9948a87252648cc1a78075021a4ce43ce87391be20db2086c10d22f22c9c5b38a0b0ab519160ea810f007a083c6a6825f0ee1075608791950b1627c401e828703aa475430b88a90fee19144e1874d138609cc25e8783071624cc69d4783897a203c06680ad09b21ec2322c1d5021e27c401e8287138619143a6c25f071a1a12322c617115204342f8d179157d1516267845683ab043c01e834f041e07542a280cd014e044c12f80071bd507564e182730f061e2c0879195007a0a1c107921f0b1a0e1406685cf0d0a31b4055825f04c20e3c407854d03aa0df49c78519125a132c55545219d06192c9e786490ebe317431284cd19f1142e2d0859920f1096e3ca91d5180508de2e58278821b0e14688408f8f122bcc5b14075811e06bc285808f00ea08248b1408f811e01d428584e7021a02ec061852100ea08cc11b83a50a16139c12d87a48a4346bc6c1827484b702ec9b889c6821b458c03acdf3011e01d428582090e9901d60d8810d04b6181414a828f06c20d94931810d011e096c06784e109da13ac1f784e71be633ec1c2864500ea1eb46d840758a16083c047818701e60e7c03a82af0f9a1d2a03ac08f04b6033c28581dd030e0e140798d111a5e45e47b1807516fd08660fb8ada82eb4884556410d811e142c12d82190e9a05540a885f1021a05d467582d884330d8428584e704b6043c06782730102498c0618219093a14841e84219843229dc39148fd81be0adc544858f0b261c1c5cd48bb967a4c9c1f345218a420a7a431c8bb17691dbe55888fd15c1142e047850a8217042c152450b89da043c273825b0a16044c43186b68d3300ec3b7450b929a043c2738cfb069e06c41b08365052a096c08980e5019e13842758273017609d41c2850b19ce1b843c38bdc8a17173c07280bb04ea0e142858a8721fa4da42c981d90a9a1a62285c0e5070a1a642aa880f1fd6142c18e46999792001c34c494d84b6253415282a309c2498c8ed8bf2929b043c12d894d112646542c49263137d253612d80cf053e096c0d3810f04de0b6c20083610e4634640874919863a0c7c48ac013194d142e07280df0a9a1e2c5f49293148e142a0c5c5990cf6062c522439f873e45d23b0c761064102d605a8418920b32ac3ca47ad8f0e35123d2c20f188219fc3d287ad0f2922be5e6809e9133253444c90b10b4242ba44cc5990b3642ca12ecacb04ba2b123f9c74b10b6323445c407580ea009466447cd9a3a216a3b0cf7b0a1d1cde15982b5002a2452363c5a70fe510be2178f910b323e3a322c5150c89191e1348f5f18b1191675686450c8d011e27d8046885313ec2148247130917ae823907b204a2b9c7a544c9846204ec69144678006491a214c4fb008e27fa122c7ed1f8d065e457824514a1021e5a681968007021c26e800307e2001c07584bf05260a345df842881d7021c001800705320a4c0778673097e0a341f880ea81df4e7c7c1859f208903ae23380ef108a20dc41c87eb0fde03ac82891331fc103be0778f8e88cf40ec7ec9133113223cc5f1904488533f7481f8f89209610a442243afa1b63e3a077cf8501de3db21b9cf8f05564112131d04905563e4a077c6c717c5021e04380ef00060a4c14c83f109d2001c3848bbf20c64e0c825408781de0d9c04380030532024c037834f0bd245ec00384e90e66098c3808d79118e44b41d7426381de13a40038367010e0d3c54888c681df021c077939d010e000c04984ef00de0d3c13185470f261f940038da7075d098e32580ef81de1e3c07780870006024c14c84ef0e02464c0b885e922f601bc6bc87930fca45e458540ef810e000c049829909de464c32f89a9010e000c049829909de464c33181710f6e022c0428801053217a48bd88bf051a03bc0b0809b12762afa077c36d0fca098c9588abf1276330423a409b9fd611d40bd8b3a810f1394043800309c6001c149847b155d021e00182990136138c3b28293012647f438087d50c82190c36a92290f2603bc1b68ce90d2e1a6c23d83730936303446e8ced010d0dce23d8b2b0b2212f43e6846710f207747e040ef8136000c14c82930faa1c0436a86430c8248a434b87b70d3647f43b2847b0116024c1ad8389030a4a04043c0871231026e27284e30c96371c04d40eb8bd62f8c5fb409b8006022c042809b0e6e0a4c14c8ce90bd211ec049800701d6) (q (ReplayFast.packedGroup 6 0x1c116849d060a395c81488c70b4e4e7481c430580ea1834250422d81220a6c03a93470c1a182c79592d9000e0c540798af3138609cc08792ab045a0a141828e130e5638dc7c18bd900a20fbc7c2472b89421caa182c075060a1e343c2870517fd1cae955872a816f1f5c26e80b6881b1f4c2068bb68f9f16dc4538c7e8f8b399407e90628f8316dc70647b78f6e1f3c3e28b888f6f2cbc3e08b328c77452c86343198066326a17cc0071e9905b60b6869283cf337c4ba413581fa345a042c29d0232304a005c4d90faa49341c282f90006182c00592a103ce32ea005c4e309ce1f549268641070a190c17c800309ca04d423d860b18220a94042808b24521a5c0eb91fd04361b5418c80190f26232431d849b001608a47e08b2a8c7712f446e8c6519da0e342508b1286f703f44ef4341a2563f2217cc3cd0c86182c13683f7053e0f34321826d095e125c27284e705f21f543058d9903ae17a48bd91fd0d7e0cd486983b706f504d609a82f98f6e07e209ac3850196190c320860b03f219843328663000e3284104820507160be49b882310c76278409a8337068118ee2a481dd01de18ec0da46fd8dfa242a4d9cc67090a350a4d4d0691dc641d47318d011f1923262c8914b0cda23224c2c7db0b2d25ee4bd8da9213525ee4bd9095090642124bdd0d508fe420a4a6c88711222224878880716191d3e256874e92630db414381608f4f1e7c3d387af0f5924b66ab84831a852436955800291fb001c4868ee3059e41ca478cac915460d4c55d48cd874e087c11581cd0655231e1458bd9009e3f5a462cfe31fa60b1c761417582ea2b1207bc0af15120aec07b4439886e2a2421c48af8b4635da164c091021e08969b882c90122089443cc0550549193e612827485931e24048810f0592024411245d980ea0e1432742c98592024402a81f085930e149e7918904de0b6c462809f115e16b42ec88c5059211ec5f8828b1ca609ec0488075070a0fd408782730596203c68881dd1c2621e2457c4d909ca208a066c3850199193e698894f0c9e4e82453c625276d21f60ad85628a1f1e7c19c850e90db16d440f856090c734346c7481f8c4623c23f9c6b125791cf62d4802304d110b65f38be3183a4d8c216938a823716d488e8ead0e5a046a34cc1ab0d311bee37d873c8f0703f43c1405d809e247202dc007204d012640f805b001e01240ff805c8fcf0a4c02a47cd8c2a184c80940eb96fa03aa3d6c09f0ac24a8c89c47a593d22b241ab8ab08ec7348c9184761851e2e8227dc95116590e7627d839c82db0a540b647518da621f239cc013002e4eb44bb47238cf21c8a345c7950d161d4c3a889b88e4702cc10841c792da29a456e8ae1038e2a9a378c54500c11b266ae8ddb15411a2e5d487948cff1ccc977440388062332338d205230518ee9ac838b1265119e1c284668c5b40cc79e8ed92052406445590388b9f1a8c08e8c2a849309243768357195116c63128da48aa3126c9ad4521a21a12cc6d7426b863a0c7c00c826a872f18b433842c59d2e3a9c1628e9285ff0bfc683868a87030e04596824914190e061288a28862b0ea455c8d2c84bb10dc21e8231163d05b61458297197504360aa81510036072466140f19126000a067d3871a420a12060c05b01e1023e7399046811b0cf4457405580aa043a040c09f067a26ea02ac05500ea0b2a02ac10f00aa0a3c14a86050102097c1dc921b011a0e341c485cf04e6270c8ac868526d200fc047838517921d943fc87930a42001c0b6408f84be03cc2718579244a0fbc26e879308e60e7c3d687f2811b020490d83b906b601542fd86050c1a0a3c14a8385011a45148ac808f19b20e1c2e78760811f45641c2864b011e0e1c9b48314811f45644e18273070a097c1cb868500ca00fc1c0863111fa497c2a8825c811b486c12f85fb0c0a1834927857904e6270c8a284dd041e100447e810d072e023461b408180aa17ec302860d051e0a541c280810182023c0ee82550716083c5e59263019e24cc1fa84bd078708d41afd09915d9033e6888bc907ea2c82047c9c304e6030403a836d069e0e141c780cf062e1654047838f06f20fbc6638385062b2f243fc40cf871e0e14032834d18ee0ab48ea851d1a22231a060c54709c62b546b585cf07ea13742398b59073e2532040c0550c1a01d41b6828f070a0e446a6839904aa030c0609263062a270c04080cf0c76006c6f88d11126216c45e49060862b0e6412a8d4d13864ce4040879f069a0e441cc831513e9097612e892c836b45e443c410d90c6455a066c6490c4a31fa02ac10f00aa03340618255021a0e1413989c31796044c4369329022e0e342a381dd041e34445e4906717263d0c1e18f88819b015412a8bcb021a0a7c1c2864b018603341b1873912f61c8a066c0551796043406681b506b61c8a0dac10d070a015432580cd0b82030c14f825502264ca413989c310da187c5e5807506da0e44869833d050606d41af87e7248a0ff2066c055041e030c086829f04aa044c99482730c3e2f2c4e183850c9603341ad83b90f4a0e1c4dd87390ec61b241e840cd870a192c03a836d0722434c19e86f1019a359c1af82bd0b62229a066c57922221e742c586f7142901560668985021a1f349918385071e1d5c61d829f0fa60d8c2e7867f17b619a42c693cf136a) (ReplayFast.packedGroup 6 0x13847f5437b80fa26aa17fc327227d0b7e3588802854f06c42a840df80fa037a141d2fb0c6210e2084c09107da000a077c07d0ded038693c857880af10a4906805681bf16f41d0408d81c6001c046803d01de0a1c14593ab054e27c408483fd0506038407280df070a476c88c84cb09b2254c92284df1276426416dd063205e4d9483342bba0c6172482542a780fa088c1158a7707b50a6e247809d08a240da025d0791e923ffc811804b208903de07b8af713d103de5878a1e81df023401e91af02121c0c03e87e70545023607180df01de0acc1bc808c81a30c9c360838501e60b6c4a78c5b2741023603e808d01de31f4071810901ca2a2406f82bb054e0a6c07b805501a2179c2c9858b0566001c070823100ea03cc371920309c60e243c3836d013e0c9c45d86e90bb20b6e72f8ed320963f740118876854f0234077840501ca042414782a701c244642eb80d1000e03cc16d8e57206e40ac2d290fa85b703bc046828f0462101415383490f3e2294111915305a301d425042a781c603bc06f83790565034607180e501de037c046863105660a9c00380e10462088c06880751f123e447c382db04de10141478379000e3e0405d88a5069244643cf85d705a2454c7c2884b0842214c16f846e85b7001c0848e371eda013c079891d07ea3e0a16ac5a50b3e41da046c0ef02120a7c03e8c7d0b1e038c06f82bb01ca088c1158385080a0a9443c88c7011a1e1c6f0427987d2414a077c10910b603cc07782d50e96001c13c805107de22e216ac3f501df01f406f8bf901c2042407280e3046208ac079829f054a21e416a80c313ea03bc8ed89cf21a103be42d88b900a203bc2dd8d0f07a103be00380ef17b21d2a16ac07d0212038c118822304561a1416a803f07f90b56152829f0f0a273c4074279923a2f642d58f9084eb1c4417c4233987220d20c7c01f0cf60dea03ec23300fa0b6c137818f1b1909c616a89550fe108ce449807c831f0fd403e400d8d42121c006407d85b6140403e8007031e34b411987b9185a09c46948c2518ce1a649d58d56846708cc00382751aae33fc003823304ea355c9d18d2900fa14042ce8c67023a30cc6a384ab04f21fcc4d94279800e09d46ab93a31a5204740c78d2d0a0201f42ce8c331a8e12ac16d832918a509d6280802b000e063c696807d0b3a0b6c605857d1a5223cc9a6937b111e26cc1e3418f831e0a4c35480bb0c9d063e00382db00fa172c280859d07520e945f7804f0a0a3774471407d800e1db4633827905b609bc1d482750176232c03e818f1a520e9c14a8d2d052e0ca45f78cbb05fe03f44b143a784ea08ce05d86a8831f14041d383a5269a4e8c6a1892d1aae047c2d39117111a23ec611934f201101f613a80bb1196319c28083a500fa35440f1818f269a350c6be9128831f09d405d86a91a52319c13a81e305b608cc1d482951a5a063c1948a3313c60a5c8dd407d80fa09d6616870304e901f605d807d0d511db63b68c250d511db639a8279800e352a138c2db0b9614043dc8271164609d40189135184a20dc62b8c3121e20ca413c46bd8b3a489a34cc48f083909c63278270875704740a242ff87520eac1d28a5f152e0bfc54f465d8b6a47642b0461189962c0a2b4c6bd11a114863888be689473b9c07e906488a7128c38d43a1808206c439984b30a421e9c4984377800e411a07dc0fb020a3c12025c48f0d46008408e8ae726ba445c7b78569031a221c3df885d0096114c5d781c10d3102762d086a3004215a488b8f6f0eda1d9c443809d11110dd6017848f0ad10b7601e931481b712fc2e8409d95ce4d7411f885d175e070422986a3023a123c01780db06ee1854470804b0d321714520404b809602743f440db8dde0e840b4811d005e21cc43a887110ca246c10e88f712b2370c06d85c50cea184416e865c813307043bc882d06ea24bc04c804b043920c601085ce8d8f001c83386c7245e3f92363c67b152641e234cc8311242370a2b4c6c7271914962ce8cf0887f10fc66e427986e2002413c450f805a20749af8525107d10a62458a5a8093309402442d3984a1a620ffc7af0a1d011e2148569008d02e603180b883eb0e1416940c584de0b6c3ea8a12807700ec06281ff184a07d2463cd2b054921360038b148b0316642c0478da2862ef23c2ca2d05491cae0198d70893f127c18d46fd96963f1a343c5910df919561258bd68c470ad415c82fb0ac503ae32f838501d513562d686250c16192218ac605167d0b5611f824104862512169c2d507560b4c5bd8627249202ac9b88c4500aa0c1679582a485ab0244979810e85a7192c169838b25010b4e32582d30716131a169c255230908b6003822d0f1e1e4c1fa82d309d618341de83150c163cac31185ad1d0631dc8a48af3279e179c31a83ef016e137463a92b705c61b2418242d38b5a18343c787930f1208b4169860b1e56188c7418c7722924f3c26a83ef1822272c13782d518b913561fa860b24ca16b41f784e118ea0b8c41786c913a10b561fa82d505b616b463b9149279e0fbc27784d518ea2c5c57d42d5a2f22baa169c7930f1e16b43058e8318ee179c31a8267051612746d582f122f22da453e8b6b0caa1f1c16986870552240458c884d0716326416a4305800e2c9c5b48a7d131e0934604422d8c1a182c0798091268e))) (q (ReplayFast.packedGroup 6 0x4dc40f0811086132efc4b48ac706122ab205ac7a109aa02d21cac00713390d760af8547071a1f7c277425d959213b42f7414f829e0e1434383190c4a0d7405a83f110c609740e783951746104c21e822304223524995927f07210e5605a868707e2218c12e81cf0c4a0e140a78395174a0c643e080030c9a16e41ae86d30832349c00a84c324fe484c28389850a830afc20a8b128a0f18941c287c1000619342dc8c10882b24fc160822706ae33144a34395974a3b541ca425d8c4a0d7405a825c872b0e5420a414f8c4a0d7405a814f04bb49fc1cc414f8d0e0fc431283850f82000c32685b906ba479c05a820704ba243c283854122f6053c1f88093182249ac5d58cd28d0f1894326835d0d0d045608a8b2c8d0f0e141b340b58c4a0e14331868d082a21bc87e80b522ae349c34385070f821b4c32685b906ce1a341c2800310b2001c0d28751041a1d3a3a8c93b06e6098c564871116251a1e34383850cc21ea43128663082a02d428b918f22ae43f4346864d0f82001c2dc800316260afc1d78395044e1c444c68dee872b1f9448784e309ba27941ca4687870a19843d486250cc6105405a8517231e1a3442c87c10005135631283850c861e4c3c784d5000e198c330868d23b2105443780b51a4e33f444286871eee004400a8db307a21d440018a188ea30f441fe806f034a13bc3f2890f1616057c5e844d589aa1a5a12ec25d1b1d1b4e2da92828be71e743ea8a14838307043ed86d70ea107060e085f30da619763be865c8be707042da87db0e3e12dc32641c19b2a07041c2814f000621620e0c68d038217cc2d6881e8ef716bc1ee85948c2312643084731807e17d62578d8287e73cac1ae85f50faa478434683f28d0b0894955458f80564602280ca25158d040e18e8103063d105e9d284708727443c893435184a601d40a8873885df3944643847285bb0224041846e8537023408940e38fe229a414d800701c6024416e8287051e0eb403a87330479038e16e809101c60a7c2d78731249e0eb403a92ef1741038e07192cf249e01d42de8cff168e4eac13688930d622e7c66d801125862f9420b884b07250b7604882dd01c603cc72b835105de14047eb81f5093a013c81b88af20510d4604882dd070a0d44145860d0b5e1b849518ce722721e1c34283dd05d21c621a8c2a52756043a16ec09106a20b7488d4351869e0d4413d93ab0a010d4603a835085bb0d3c03a86f306a10a6e92487f114d20244003858f00ea1dec03a924f00aa163c16e827b0ada0e1414d909924220de4965429b80ea493c02a858f05ba09ec2b6855910b6484421d81f514120d4480c90391e7a395c814811d053515b62b6902e90b70e1484c42dd80aa038c17782dd0a010d461a889e88b1f02445e5456d800e15b2105c20b0b1d0d461a88a9a909710a4525450181c622a428082ee8fe329a49308ab088ff26b43f88f4508fe0be241ac2c5058e0b3c78a4647a26a191a416c29f07da096a406c49708bd063e7268fd32002400c7ff8ecd031e3fe2401cc050046378a3f8c9ad0902123483747e785f21c447a440b792da2b845588851159901f603e80b68c4701f4311465d80fa19720d9c07d03651f0e03e887c8f7301f46bf456380fa158a3d6c07d0f591e9e03e87e68ef301f4436439780fa0e5a02ac07d00a91db603e8c9e84bb01f412e408180fa0202086c07d0219086603e82188a8b01f42a2432b80fa0caa06cc07d01b1042e03e810a86fb01f41be451580fa14521ddc07d0775061603e8184818f01f4063449f80fa127a3a5c07d118d1cb603e87c28def01f464e46f180fa27aa368c07d0da10c6e03e831a8d5301f463c46a580fa2fd20e8c07d03a1115e03e84568d3301f4620468580fa1a92327c07d144d18c603e8a208c3f01f462e430780fa0c1a226c07d0899177e03e8c1e834b01f40d245d980fa177a2ebc07d0e59163e03e8b5c8afb01f430f456180fa15822abc07d0aad13d603e84f4898701f426144b780fa12da22fc07d08bd10ae03e842a884b01f421241ef80fa07ba203c07d080d100603e840087e701f41f943dd80fa0f721edc07d07b515ce03e90f8835301f40d441bf80fa06fa090c07d024115c603e91a481a701f406940a380fa028a04fc07d013d018603e8060887f01f4378442780fa449c0908ca0875301f418f90d70eae005c04f91a913750d9e2dc85b700060a920f5d1a910fd070603e8426820f0d944f38107075210fc563838d146e01f41a7836506ce2b243e3816907120e3455281c109c62afc0af8429146a07ac36080bb0fce2a340fa88b4887f0d9c21f8ac88497092c11f8a50887f01f41a78091243601543608ac7158a1bbc879891f157a236c21f43a986b62a62083c35b15320e341b28107128e283c00389cd019602f41d484e3141a111477043a986ca001c0af84291d31041e1b38ac9158e001c4b483a9158a2efc2b88cdd0ae609bc46c8a65101a0e349678a37157a02f408343a992d20d94003854709c628dc065815f07524de2280c09105d1090e03e8c3a8483090412189f900ea25fa237c07d04a6269a21cc1dd02be10a465886e105f110a64f383a982822afa11dc7d52529046603e823b02320a8a08dc07d02350e9e349882e874b226481a8fd7207240a476c9019206e3fcc2e5802b078a1a8c30a91aa8743) (q (ReplayFast.packedGroup 6 0x332c18741618262094c05a804302ee4adc50e856323aa0e2c2054131816a010c09887af0c2e1994334838b02c24adc379827b0e46374c1a341618262010c003866f0cca030c1c6854702c22ae4417902e82c3183442c4131816a0584098818f1bce449a0c7c04302c204c41c586090a8e002c559827f0c6213ba0b0c0b500864ae413d91d507162aca098c0b5008604c40b0816d8fa61a2a0b0c1310716010c1c68ab902c208241008167800e202494791a70b160ae42b584d90f8505861c68ab902620e2c02180b50186151c0b381610c0a4b2c417800705b5059e18e831f00321ce42c989a082c3010c05a80c303ba058400381530e3228ac44a4161816a010c4499195000e18b2098c38b071a187c559827f02622ae49e787070086030c2a3917f105e3212098c61f0f021e2431a838b008602d4061838d0a8e183437c86f509ca4b2c41782e30262001c6c34131808e0c0c2b68b3481b31f5493440b58f161e4c1c5851d01860e342a3912f259620bc033c00702e9010e021838b259602d40618547105e04c2025c22304a6322c17a4043818602d4021838b009603642a380670263010c02580d91251019e58d882e808702d402580d90086030c2a381dd0262001c00187930eca16dc1fa8bbf00ce17f415f4131816a044e30f865101860e3431a8547061102d602580d90186151c089800b0f26190c305917b0c3e001c05a8db700060f4404583e91586077a089c6950716012c06c80690cca040e50d8fc680d311342fb80688097001c1c581311266012c107810301b2010c06185470eca07740b09359126611fc456811282c3029c52c41318096029c0618a5901b2010c003820f026207740a9404b8262083c06c804b00860e340ee8699034e0db419b800702a60fd41fb8c4282a70e7c0da41318f12012c0618103071a1e041028131013e000c2db8a5908020cfc1b681790a2904c608190a50879040e081800b01862432081c103041e17da081c7d51b261a4206cc0d91126030c001816c81b3224c00380d9052a226414382930086030c1c6854702060be483d8e69209241e401086c682072efc831903f1fba397c01280f1222e3d0a078c04f0b96253206cc0c301e1019e5c9811320c6419c7c48f43227e166c01685cf2039012e3e9804b0e4e12dc06180670c9216dc001406780961c9c1b180c30c86002c1c587810c3e02d48ec8db70006137c08184170d7d012e39d800700961c9c449806702a603641a7813081b31f4c06c882c82a70d3c0a980070262185a0a9c3630716163418f858b00ce012c44987270086030c1218755089a0584146800702ce054c17941678fa61d9433c91b10ce2432400c880d08fe1e8c323883d11f60ffc4a441538456088c11882cb0421019e025889307160d8c0b3824302a618bc2c488931b1a0a1403380630d323f1a0b3c617040e07f41fb896482a70e341b185650096224c02187d304861d5439380070a8e1d949a5844d07a21db4561803f08fe26a2025c0070095036613f80d882630e342a38dea8097012c39387d307160d8c0a9831d0aae1aec0988617040e09120a9c04b1132010c1a7838d0a8e07746f581b480970e2c1b1870900861d940ee8293050e054c48c918302c2001c317855922f22264697818f02ce012a0c7cf3f209220c480d41679a1200942c185cb137a3f920b0c61705e20bd4073867082a7001c2a4854302c2137c0a941618a921474021834f071a151c5e9415388e6245423840438186010c0c7819f05260a641468035035a01bc6678209069e0e342a383f70b82080410687b9054e0db430b816114c201a41f8815302b23f1c12d8d750ac61ef44178167146228f20cfc29305320fdc2e08ccf041a185c2f280d8831f030c021818f033e08241c685470716080410681f70c2e460c99e875304660ad410c8589251e3f1a119c38b0e12030c2a392cb046620bc2df892884674b2c003882f19020a1c494421986c61c245e2874b07b6010444982a70d92320427288ac833f180c2fc8725041a03620c7c043041a063c2fb818f0e6a08041c58043041208cc0a88155033e08647f484c28467063c14787350086083430b91d504020e2c10480c3071a151c1b68fc72362188c6db80070b26108c1a68b3d04620bec70488490e6e20bc33b418f8086083430b91d50716082409e834f01860e342a3806906760104449928f050e163421181b106da24c41a6847b02a6059c96880070a6a23140c78233109a2a149784233831e213453984c104664cb46e289468677010c100838b04120e340d8829f06da08f419d84c383de3f1a021c0c30086000a252c15508dd010e2df85b72412010c06185470eca1734252847b0016054c9e788a71b220e2c003882f0846419c7c49057203a418482f8b65116e13f221ec0c3000502be057840a848b1e5404f820f04890b2e2008a5883c320bc3fc41139f123d0c2799066822305dc23740e59ab22ff489d40c3a492039408880c30d0a0232061c0e5018617d2072c0e50222030c99480070226082408b81e1235e3e220f0cf43207e07742d58c23041e260a089d03f022e077408982091e85044e83385a7091e308a088c2552559039612a92490122044c003808d0a8e09541c2838b03ba1e3c3c981e1279e01d41c28bc901ca1f3c08886a91c260b2c0da41e184aa) (ReplayFast.packedGroup 6 0xe9c0418929235e0044042886f1b6d021600380131f5a021467f80351f8e2e6414f408581ca2742041c54701860e9c0578033000e010c6c184bb0022004c4378db71f5a1ed2019c7a90f5e015c021838d0a8e0e2c9d580830cd24cdc390836d047a09ec0198c6d19de24cc6cf40838d263aac06180432756151c0f0405781b603643d7838b008602141b09373016e07ec104877f0f0e4eac12980c300ae022404181b9053e069c095408986c219bc2ee829f011213240d9405781b603640428361016e07ec02193ab04a6030c074866f0bba015c14f40e980861ac406d80d9010a02dc0fd93ab04a6030c0419337087e06e4176829e81070d842ee829f0106068c27a40db810a0dac1b08043071a036c358856519cd036e04280d90086182c06180b7041216bc00380af071a151c06d86a71d920fd4073c0e5115a274206dc00704124eac12981a707ea139c3f680e5024a1fe206cc08506d60d84021877f0f0e0f7404f80d909b601a206cc0b700864eac04284e104a6010c3c383dd0efe027c06c840106c20dac06187070bc2036c14f40d986d60d840d1817910461c1c2f0829e810b02dc0fd820900861dfc3c393ab04a6030c06c809f01ce1a64356857301d202ac05688e90c6602142ea877a81d31dfc3c3809f07ba05cc019872d10460a9206cc0b70412030c06c80e7814e1adc06dc0890191036605b81fb00860e2c9d582530186151c06c8afd0cca19bc5cc81e081b31ab40d2810a81a706c447740b7815e010c061838d016e33fc44981ad069e0d841b582df09ce33fc360800701ca2c045b5898f164e1bbc1268ca8816f02bc1298043016e06b41b5838b09ce4a8c3918fc6816f06c402181570716094c3c3877f03ee3f1c05b806914361fb40ce82e8816f0a7415290e1035102be3c8804280d3034c37840578112068c1bd40438086030c057838d00ae2f1428e8547177e05d202bc587008702bc02180c30a8e02dc02b806901b21f54304860b0c86002c14e82a500be1a041dd81710cc60b6c9a591791515036602b80431b3202dc06180af071a2f141c5917901b224cc50b9359038d036605b80c3015e0e345e280571c2607740da406980ae02dc057804301860e340ee91d50c2e0e2c0348bc501b224cc6cc815281b347540218057016e030c057838d0c2e01a45e2838b142e11fc0e38d990979015e05b80af0086030c1c6876503ba015c06c91d50c2e05b4449838b00d224645e280db157206b455c9195040a07ec2c483db0126252a06dd02920723cf41da901881b3224c05780b70716015c021838d000e1e243c09371253e4a8448c81ad001e04643168285270a2ae202bc8930716001c05b917900ae16e40578043071a4dc494f81ad0452003c009878901b64d6407383230b26323c14585970f4a0362073d179114a1e9431640db926644641a483830dfe189407440d9808606b42a39029206640e476c8f3d0c5a2934499888726b240c445880db09dd015e05b80af0086030c1c6876503ba475430b816d11260e2c0348535178a45e406c91950e0600f42c680e7205240cc81c8f3d206a0ed480c89332062326c35080572059039e01e80e72232496c1a48a4f0f4a05ec05684bd01d336dc23c40e792660c8c9ac817b0f4a2d248dd40d9a2f206b411491a70f4a35841a440b7815e010c061838d016e2f1406c91d502da08241c580e711264a3c29a858d084604c494785890b6608040fb8bc507b6252c0498ab90749039e07380d90412030c05b8547105e24a2073c0e901ce0364104804302da0e340d780ec81d3036407387b900de08040fb838b0412030c021816d23aa02bc1c680b7178a224c94782890b1a108c1a38113046203a46a4815924fa1b2464a8b0a822706a4250816681cf036410081f707160824061804302da4754057838d016e2f140738113251e14d42c4858d1296108c1ed8131a4b612848d3411381d2042c35680ed89422252073c0d907164754057804301ce010408940e7840207dc098928f01da039c08541318b1216344a58423149e0f6a089c0af01b247541c582090c2e0acc37e40e792a6293a06cc0af016e010c06c878903ee08043c08dab01ce0a742ec86fb022615f42a38705068a0184074815924fa13ba076c20103ee03b2073c5ad016e3a0c07340ed8f7205fc08540e781b202dc0219149109203b40748159045903661c580af2502030c05b8547105e36ac10482be816f07e405b838b0086182405780c3071a151c30b8a1b0cc636ac1048540816f182c3ea8043016e1ea496a8bea816f1f5402186911b5623ba05acdab054902be06c838b026202d402180af0c2e02dc17882f304fa08c4073809319a902de05a838b0262094c8d88db7016e1c8c2c9816109ce0d4423b41618186010c09880b5071602bc0b691b1016e06b412987230b160ac40b082af031e46541c69359046a05da0c7c03f01262d0a05bc1f702a205547f485de815f02bc0c78131008619a405b8dab03ee05440aa8fe903520c1205bc0b5000e02bc90881310086030c1c681dd035a02ec4ee819f22f224cc9ac80b6835b094c108822904560b748e4419f800e4dc44ee8e130369063e0988253016a010c0618ab305e609f4115823101ce072c66a821101120dea057c13104a602d40218627098e02bc0598211035236ac18241778606))))) (q (q (q (ReplayFast.packedGroup 6 0x44e7f58db9227d042e2cd850e820b01048eb801502c5040e28b81651a161d62080d02f1cbe3d0c81f814920bd03ee005880081db386473c81011cb903a607d84a281a332d40828bc0816f00b405b40c3893e0c6c22f87bb099a1442031c75900c502de40e883f103220dc45887f5252214a48894063862223944ab8dc1132900ee0d081ab08020b4c01d806324f9020e00386ca80ff434c14f406981da01fc9d5808300d20ce41a18c1081071e1c3c8808326721dfc3c780ed018601fc9d5873100ea0e1404880b70b1616bc36b86db07fa13bc69a8cf6816f024435986a7235202dc1a783350e660a7c04887af267201d41c286b30bce0fbc18a83971ca605c4315896f01a2297205bc09113861ebc03a8385184e0d2c5e682a50e5e02da03fc08300fe4d5c087407f800e020c03a80c3221a1acc67987910f1e01fc074816501ca318c657884b0db6318c7e38409021d03a603f86b30f0e1e3c3bf81391266126424f862917c216f420484a70232221203fc6b319e6020c0748013033201fc08740e98f1e03a48d78be081d3020c07687871ca6030c1c740838f1e010c0768007010616f41368013033203a40818361234d040e3c7801500861acc04185bd04da004c63080e903324f1c00380ed19e61e1c8d384a7066a0cdc1be89230d4e1ddc03084e304c903a635980830b7a09b40098c61001e10243c780e901da1e1c3bf810309420f54397921906d1040e359840e81071e3c00a8083071e1acc1918019008603b47e387970565020e3c7808281db1e3c3598321002646bc07681030d660c840099373235e0e241bc878f00ea338c4309373071201d467187870d660c8400991af15721b5c38f872f07520a82081c6b30642004c9b991af07120de43c3878f0efe010c03a8ce302062ae436b872f03d636ea081c07519c61c6207bc4d10da103b6041937281d31acc0748323002617d2074c89301070de40218fc680af07a47a1404b8c1a339a021c015019500ce6c1801316050056021878f0a8e0e340198b2d0066012c02180150db2030c1c6854700ae011c360808309b22cc42508bd51651020e061838d12a100ce04180070096010c00a86d900ae030c1c6803314f235b4170844513dd00ce02180150106001c36c803301860e342a38057008e1b0430082e119521ba4034409d8ab2027204cc5590131039e2ac88fe81b715642af40d98ab2087206bc5590f3502be2ac88ea8113156447340838086005436c8547071a001c0618057008e24fc01986c100d21ba46548547170501a63c3877f013d012e019823a802b00cc11d8033008600542de87870efe1eb200ac007011202bc019805700860e341c580830022005400c80d7015646c44bb8db70f0e1dfc7d683dd00d2158495186e3056a16ec0258c3f01ca03dc40440d78022001c02180c3071a151c7e38205015a029c3c38d831b6e193c07340838066015c02180c3071a035c7e387870efe01a404f8bb90105035e1c5803300860ae43a98561254502260198057008633fc2b5808901ae4a8c99082091f8d035e021877f0bad022602b856b008633fc019838d07161e1c3bf82090402027c0348fc701060a7487080a3118102168178f430576397c825889b26c1020e152829f0bae34e2019c085015e0e2c0418033000e015c02180c3071a151c04480d70db24cdc2508a1b234e0a547e340d7800e16bc305882f125233fc20482951e86260c72f902f0322281a044c3f500650216057838b010600cc2e980430f521ebc06185472756021499b842714360782042c043015e020c01980850b5e4332042c2090176001c02180c3071a151c9d681f31b6e3eb40728a8b16aa2c9c5b380d7131d020e0218791008600cc2d786a70d62174c3338ca10106082486680d8810719bc02180c3006616bc353838b14361ac450b85d30cce32843318fc719fe224c044403380ae010c019866b0cde199c6508085010633fc2b582b71f8d020e04280330106010c35886a70b7a19bc1c581028107010c019866b0cce328490c8057071a020c35986a70b7a03a486980db054903a6021803301061acc35385bd0cd6199c650921900ae0a7c06dc0430d661ebc2a3838b0646004c00c817c8107010c04280e9006619ac90c866f0f5e015c1c6838b1436036c7e3826d001e020c2b892e481d31e441144083810a020a044c0070111036e2de8fc6810b00cc02180850b1a16ec06d820901b1036e02b820503f6010c9d5866b0cce328490c866f071a036c34c8d81037e115c6db8183030248e41b6810a81b7010c061866b0cce32842198db7275a3eb206cca170186010c337838b0cd6199c6508663000e083c044c0e5038d021606180430cde0e2c33586671942198c00386a70d62285c1078209038e275c0724033808602149d58089010a015c01987af071a036409086650fee02da06cc033053a015c1c68bcd016f128438c408981860214019829d0086151c0e08bcd03c102160198085053a0e2c5cc8fc6810b00cc041c0af008616f467f80070f521e843d78057071a0e2c1148071235e0464151800f0022004c7de93c7069215c4334840d1572469a019c7af00ae010c1c68033015e0e2c04186d906da021467f8287235e08a400993c7069902161c5804301064cdc50d80331f8d020e057838b0066010c061838d0a8e) (ReplayFast.packedGroup 6 0xb2006d03f006e3d0c0068148806f0fdc81f803720ce33fc0a441a98966057c00a8cac806f0fec83183f7207e052414482931fba40bc6058037203905761fb8a74829335bc7c4412d802a052432540df809e418c14a902f004a04b483390d9203a0ca406f8847100a01e40c384b30e5e0d74370412d809e418c14a902f004a4e34443889121e2201c03c812d06520d5480e90f50d361b9a096c0df20c503867ee903f1cbe0094193938d110e43c406fccb907de412a024d03f1cbe009469e812d12220124443885d1162037c7a180e10d8206a428e815d203a2c8408e86a302ce4d745d78375013a1c3c0c4823f013105764888891100e221c45890f1069e0094186828702ba3f7482f81f3009e30a408f92910ba2346c3f4807901aa091c0e241a9825a012481f8e5f1222221c45880df1e860384448880721e20d3c012906103520c34143815d1fba417c0f9804f18524a442e88d1b00f2035427b8247148506a683086c11e8640fc80e89390d4600f40d4837482bb44fc143832718323f72070d03f20ce038425593ab03d6009a070d06705be417c2ce84a70d363adc25f8c6b05be417c070818715e24eac0f540e18e664a8c2de867f09de1f94070836d0442084a06fc12d0092057406f906682bb40fc72f812d00921674488888d11f60104153905f0d4245ac83081a90d9d04b62f383fd207e11ec0968f43008233fc83384890906418482f82a70273132c09784730a122f3c57a901d20ce179c8178c0b1fba202c69185df1092057442c853d09dd04b62f383fd1cbe40fc247848520ce417c16f8611205e04e40d94049a07e397c012902f1222224440d880700923d0c0c8800100f101268178e5f207e244444487ef111a23ec0248cff20cd0126020859d0e2224949a481a9203a38948304037801a3d0c096803708f6268a01bd03f001a3d0c0968037205e06bc8d085511ef2417c83086a10352080c489888f149a3b84666804913e900b60168fdc83e71fec488402783e604f45c9906120ce3b84013834f112640fc45585a7149a221c87881f90c6a0a1c14982951fba320472f9063245e4cb468b8c1918521c3c0c48867066107e683390611dc240fc526888d119e04f449c8b9320ca0b1c3b98a371ff214dc29c80150cb213c425e8a0a83e73b84013873305be417c08f8c6b20c212046da90610b7a3b8481f81f320ca46641638a37110e3fe400a8dcb0dbe415c3578c6283e740fc1438455052a3f74339892683d704f402b81e198d641820efd03f03be417a0e0d06720be0fec81f81c1052a077e7c484850555070681f905f090a047c72f8451205d06d61a78e5f004206440da82a51f12070481f8845107e20141f781c7a716412a0e0c34f192e06d60168fdd051606d472f81910042407408e849d08f6052c40a87ff06b206fe1f4904a836b418c72f81b3a03a047481f8b9708f604f44c1819126ba0704833402da03a0474194802d1cbe00840c8804f02ee1ff403c402da03a0ca408e81b31f1200b41b8906726ae0ca481f8845037e20da0d9c29720c640740d98c0b20cd06ce2f3834f04de0a8c14e81b3203a0ca49ab903f19a206d20d9c1b308f64d5c81f81c1890a1fcc82f41bfa1e232e40dac3f1209506ce149902f052e418c1448fdd203a01c409e906717261072006c1b5052e0a4c0d98037235e1c241448fdd052e418c2e5829320ce06b4006905e836b0a5c149803720c206d438491af20ce06a41fb8f41207d06d616d806910a906ce16d85bd12c106b624a811283531dcc94f906483470ff46269386833f024406683e11621067651b84291519066600f85990f0505fe37587410d861efc0448b9c82fb01a421841659f0240a45a982aa80af015c770412185fa0eca076c835058a3ca41618f38817f0b3c7c340b78e1202fc54586c516c211045c24047830a12a424b83e907ea0f341e5804722124c24331822b016e218c34940b79746241c0b2863b23ce443a023c3e9092e12a40c283f502fe06141fa869307d202a42578497096212a4003818507ee0fd427184e509ce06641e5847b024219343078385100247646c78635044e19cc93f804705822d340ce831102fa03b47748e99016e213a076c0fd0f8a396c73480ed0b3617243b4419d9682413c7fe844b20b506661e586930242320a0c7c40316ad06161f4818109c620bc0c180a90506224c7e34183914e429421b418181520fdc087417f8d2617a428985170456442433640a987ee02a20adc68320e102a601f83f513e20a92053cf43205e418c72f90671116417a01fc03f0bea01544f8803f019205fc01f80a9014e10940ad818482fb41ac82f9059209a39840b68ffa82b70fd40bf80a9014e10940ad822102fa1ca40c0417f82fa05fc52c41818d3209920bfc0ad015600641fa803f09b24aac3b183a70ff1056e2008c4302b505f606583f502fa00fc10284eb09ba0614621837a82fb138c24e417b971211145c240af918602ba040c789010105e62db83d1002607fc4074177a1e2217460a92e682eb2c1460e4173800e3cf20b6cc010842228444b41678d463dba0b1c48f2089058683d871120ed054e3f089fd0d2505260a4834f02de12820a4c015248e20041a7860b13b104c68c984ee824b001c5af8b550a362d5a090c60b00160e4a08cd1b50c82190c2c8865d176d)) (q (ReplayFast.packedGroup 6 0x540c080cb008e16dc00385cd07a2263c24e80130dfa1e7c3c9878f018611fa073c00d01c3011c24e40df870a25a2060c391015f00541c740a78f2635aa052c2d902b50266312864d0c921e2426a4085800e395a02bc16b2315012612f91592492270c1398c2703e21e7c1a483da802f11c42c88473002e0f9c00c86b5026604dc35c8417135e36f4024882f000e015c54580850a9645e2042d1270a9a074401f844c80af1ad42c983f3000620041fe91fd145e03040d284ee809311cc2388591002e0f9c2c9801908361ad42c681330d72105c8b9804907e6000c9e78801069213a462784eb117e0a149148ad7157224aa024c473275a11c435a81370d7236f4024809f0fae13ac02b40498f4213ac042854709d20122042c47108e64eb42c680131b7a09b40ce40578fba10e451b85750aee0842024c473003211c42c9800708361bdc2c8801707ce1ad409981370d7226bc21c8cb1146e096420382ef02560bac052403f8cca198c643403782fe2382016c6a3005622ac08e8375222e2b9c0b3935d110e078c3df818910ba02645d74027a7561e9a011c007001b0034053800d0046009c01b849501a631ba006c023004e00dc24a80e101be015c00683ef007e00b2006c057207e009c01b84950046037c83380e1205e003472f904b00920a2c7ee8d15035a4072024c027006e125401180df20ce015c81f800d1cbe0384817906305761c4428240238092009c01b84951e860034011902f036a3fac265904b097e397c0c8802103661ff404287eb051644cc7ee4049801a397c0138037092a3d0c011902f036a3fac265904b00a206447c480490cb640fa024cd9900473d0c0138037092a01247c480e70046419c35887331a2629c47469064804701247c4800d1cbe0084013844f1a7a16a440e883710721fac3f783f520c60fa48258023015e200a073cf4300923e2481f8845107e223c073911720cd039e63580368093003414a90630092015e2e18026806f009c01b85c3006e015c7a1800d1cbe40fc4c1804920c60a2c14a8fdd205e06449964037801a00dc05382a4806f015c073903f130600da073c0e720ce1ccc01381018b76114a073c0e700ae3d0c7c4881d10721fbc41b87eb0b524184246800d1cbe0084013844f1a7a040482583f520c6008c08580af9b9a4d8c60e8be30d3e1a74387931f0ca602ba080c3e901cf015c7a18f8920c2123465b4057a0c2009c006805701ce034c152829f035215a4833901d0d46008c1f4903f091200b2073c05720c6009c24d800d0092037c83380e1205e1c4412e40e180820a9a06fc12f01bd015e013849b025e4184053828b00ae419c06fc6b10209015e7ee83f5207e179c0068e5f0912015a053c3f514e9008e0068e5f20c63e2460288390fde20fc40288370fd6167c0118027089e34f482582bb0ee22f9c60e8be311c210b4385870f0cae184c30d80e6807f419c020906308f6009c1f4903f091204e4830402da0c60034024830a804f003472f8101004e419c2598f43005a40bc0c8847b095e00fc0249063207e0a2c0f5402d820200340139067095e00b401fc101004e419c25984af03be3d0a013c101007e009c7c480a7096220747a140a7804e040423d830a804f1b04080847b001a009c024906303823d0c006804920c640fc72f828b1fba015e07080de804f0fd40068101096212a43608026807f1b04080800d0292052c25884a907ea009e053803f20c23d0c02b802682970524360800d0092418c0e087351e85052641f888f020211ec0068e5f1f12008c2d48149079240fa0a4c5a9001a397c011883d11f620fc40c88371162417c350810108f612c42548f430f664182080d05f001a397c08090670d42052c7c480230b5205247a1811f090e06fc41b883f107a22c440c88fb08c2053480484f103ba14a43b2855320c106fe0a48f4302963e24080881d20cd05260068e5f02963e24011810120ce4e5c0e290630202419c82f800d1cbe20fc4478149064a40fa0a4c14920be04040a5800d1cbe3e24011906722d641846c387f50ee6173483241498202052c0e2906320ce3e242d4800d1cbe40bc0a4873d207e20e43f78521037d071682f810120ce052c1fa903f0906358c7c4414b8202419c82f800d1cbe052c7a18041038a40fc241804920c6071c3818ee12336221c42e81e1203a490c145818703d74cb47ee41e1852a40bc610828b1fb9071e0a58f431b5641920e2c14b0b7e3d0a0a5c10102960fd40e0414b801a418c24e80488203417c0a58101038a3d0c242849d207d071625d800d03c201248314101838a052c82f81011e86071c0f0c3f50e5e40fc23e84b920c1071e0068e5f1f12008c8179063029240fc2dd83e92096071c977901d226a37340f588028203003472f8f8900460714817813d032204041fa906319c220fc402938b037d07160a5905f02ba3d0c24081e08297052c0e28f4283d70d5419641c7801a397c01187091b99071625d903f055633fc7c4415d836206a20a5d05f023e003472f802102ba40bc0c8814b102a1ffc0e29063172e4e2c0df903e838b00341f781b3838e397a0aed05f006e40fc0ae83f520c5057601b903f093a3e242dd859f1bb243340f54037801a0efc1558f89005b012414a9062801b0034149815c801b0fdc81780371e86003481f81490512) (q (ReplayFast.packedGroup 6 0x3b6a04ad07902c63d22036c0a907f901365d7901a807706c40a8815702aa094c01d8fe9085500ee026815100760e1c0bb80d3251e163498b404d84a607dc0d7817700da4a3c2c4804c80db05dc069404d87b60a8a01dc4ed02a205542758075002a06040c2826f012a0684036803b169a013405a81a512e22ad453591f509c20bf457286ed0f962a741408111039249f40868d2301622b4c06e873f0e8a1d1c5748aa9057a0c5c28c40b582ae13ac03a80b51562357c09040b582ae13ac03a8251016a050c534896d05fa2a4410a4143a3ea14ac5a287990ee902d612884eb169a09bc0a8815702aa01d41a980b51a46050c090896c8287050c53481751599050e1288121a3ea050a05ac1a102ae055427582530bbe11bc0f281cf05022a54117889c809b13ac00a803b169a06040d0806d030a09bc0a8815500ea2bbc55d81211a460134237828111e100ee0d78177016a06bc0c08095030a055c00a86e1007605dc0a8815702aa13ac1298075030e10ac6918227217642e47828e7f216a166c27c409582ce02540c28181035e055c00a86e102ee00ec0ce8195034b055c2758ade833b061401d8167012a06040d78157002a1b840bb8187033a2ac40d287730ab506968468e71213e3bdc028801f191201e4300880711ea29120cec03b02ee06568fa908d1ce2427c77b8c892071059e00a8abb002a13ac5778015012a013403a8689185d01360c081a100da00540a8815702aa13ac03a8d230bbe073c8848301009a18045d9896c809b0c0410a86010892013204ac18504de00540a8815509d601d40ce827b05020444691809502ce2bba0bacd891ef9059e0b3812183ce2b644ba8a6f10ae2b3a04ac185033a0a0493e8155022202c40a88d23012a06bc086803b04f609bc0c08157002a1b8427581750242059c0a8815505020444691827b02ae06540d291f515610696140810d007618d4236419582ae01d40ca896b14ce2b3417e8fa8832b0944137815700ea06544b6895b10d2234c42982c705c9065601d826f02ae3df4469885326fa0654534412180ea05440aa819d030a0a040888d2304f609bc00a84eb12e22b245698ab514d62d349be885310f604820bac1570dc205dc27581a515be47d40ba41a582ae1b840bb813d09d601d40c38167035225b48fa81a51dfe3c447108251130217242cc807b1312257429f87ff0e1a19f43a180dc83531b8409e824f034a29a40ba8773240e237c4418121156105d63e68eff1e2238847808f0702e906968fa852b1dfe3c44710849300a21664471419d830a06bc0ab80150dc213ac03a897d19962a74478803b032b08348fa89c0830313840c281a102a20554035818123b506160d781770545060669184a482ff2efc00641778c1613ac03a81a107de01b40bb817f178a20bc006417f82a2055c0aa82531a4610aa0bbc15502a200540d083ef00da1814305815709d6094c03a928f0856348c104838703de192c4178fbe80db01b40e5416d823a0ca40bb41678fa2295a0adc01b04fa4b420acc60b0e2500c601280311c6d053622d85851a4904e62c6813882170e14085403b80ea00ea0a5c025245d05262cd8520826308fc120403f846200fa094c73b0ec1028e67f8904810f1e3c164406f875a1e3202fc007075d00fe1108544806b017c0d783fb006a15ac666803e806b00d494f83f100be00540d7814b027a01bc27284e3199a04b43258c8502de001c4f38b130506021a02fc1af006a052425a9253253e053201fc1af006a05240a5846b00be0fc4051801b0252154400a81590c9620048bd89d9007e135c09840a380364a7c0518201029b001c51b812f09a5052e001814989624dba043c2270582105404340e3846a12f407141398b261acc1bf41378b6a479c3268779197904ce6f78ed8825f02f44b4412b91ae23544108827032a085c0f641258536043a01cca3702be00e2085c107268d040e1fa8102820b003402383f7093a0a92081c3f711260a9206fc6a724e102de29883d88067008c1fa80a907d20fdc27284df09d202dc66d80c324e22aac8bb87af0f4221642dd85f500660044352921918e2040a061c385179102de01184e9177e0fd400b869280fb25e45838445161100e62148172802f001c0068017008e12746cc40178072005c003800d008e37a200bc07d01860fd43398039000e00342db83f701520fa402383d10022005c05b8663086e1a5c3ea87c0816f03cc003822718e6037c05e80fd146e39a400a80b681bf3b7c70a8ee51dba3ba42cd8be321fe300200bc5b7000e003402383d100220fa405483f707ea17a48bd80c301e6464c26e9197117e054c08282f714c6362c00b83cf01fa3b7c772816d1db901f601c80c301e6001c00685b70c9644849e78af31d0600543af861f146e032c1fb83e9245a06141fa8bbb03060f4424e90e3105e004c86084dd09d61f9403e84750b3e281406f8b25064e0cf41e781251d8621444214039800e003401c810b0b6e2bcc741881f0485042e2db93910cc219941fb804707a212740078d33277100e62db803927861f6c39781d70232200201cc007001a042c2db864b008e0f4424e8039045a0a92085c7db07ea216430341058c4a1f04639841b0a763b5206fca37000e02f464c894712fe266428d89908187037c003800d0b6e192c5798e8318ee) (ReplayFast.packedGroup 6 0x202007c07f00fa01ac001808b0b72102494f88931b5632ec00780110026178c405924500de20046398de50225022e0018dac8103381465d407f80d601fc400936a80ff00e403e80031c0a11aa03ec3f100fe01f42ae87db0fc21f8c3cf800307d232ec1f183e107de01ac1c28367054a320c3268159086a18949c39273045608c435b834909de075428e8bed025a324c003896680ff15743ed806b1b8d01f600183ef070a0d9c7dc406b8faa4934001806b07e232ea035c3e90c821f5432180030bc601ac2f68817018a476c40589db248a0c1c26c84e10cca005410d8c0f0f26057c359811280df1ea43ce926680cf40ac81a8b6d2051017e1ca871100bd01963228ade80b73d2c713891d1e7d015e01c80548093049c189403987f61cbc2d785fb00b600e41a782d102fa012201cc05b00ea279c30580070e5e1b042f3803909ba138c55f80650dc235ac2a38ad50a3a28dc098814100ae316c500849080cb042c6bd403980b604ac1fd803900c7097c092403980b601d4095860b00460fbc39785af0d82179c1c0806316622cb44a7871724e2037c48f87af0d62236c2b7851d00ca2f7c3ae84ef12e63dd401c40658a3a2cb451f86af0229018e02d8075070204ac3058023000e0fbc39785af0d82179c0378c5b11022e1c9d08b8311b649c406f8f310ca21acc28e8d5b0e9a0b845ef81290071016e3058023000e1cbc36085e700ca016c031806725e21c5c490888309f635a48a1899480cf001c26e84e309d6151c4f38abf146e09c40a0805718b62cbc88f8b2880af001c5c38b7500ae2cc2031c72f1af6182c02d87b700ca008c003872f0d82179c97887171242220c6d8839d09f5016e02d8db10e5e019402d8d7b0c16008c1f7882f25f604342d785fb0bce279c03386e104ae20bc97d810d07461b049788717123e236c48b8239156e12ac26c84b30222018c1c3816b0dda05ec12380d501b206f431d8211163a37848a793430111019e4f383a30d8235ec9788717123e236c4178ab7146e31c40cb86e109b20444031816b02f6035449e80d9037a070c31d8b7880b70194305806709c613ac2a3805a80cb01941a783bd00cf182c5df802280cb1cbc250834f00461cbc2d784eb01ba01f2031c991132a01943768063277d01964cd899506221952005cfc100cd000e00580150006046c641400381d60204305800b002a200400185b723b249fc05c81d70be643948f3864d00ca0d841fb807e80cb0204305927f21ca0db4032808b019e4bdc06640eb8152000a05cc8930005022e001800b002a022c2db8c832421022e04588930102024c59c93b904fe0196049800b0076020444993b904a60d9427580150f8216dc1c2860b0bd2139c0d380c1039a079410880b9186a176c032408b811616dc040866501d60db46e7827b04622acc156893481d747ac040408ba41e0202005c0810016022c07591b881170e64005c003112602041c280cb0b6e0d3c00587d50c820f4493a924d001e00440458419277209bc083926724d21944003800d1f7a086c1b0833502121374531841702422372084ca7b058222d44598940820f020400188930b6e002c1e8808b27721f54007835b237249a410d40818046000c0438893114e16dc083882f0c962bcc852881f03060f9421d83eb0212020414f412f8b961af2083c107023716dc0014113846a2afa083c64b0c9231dc3eb8793096e1f942bc821f09c6192c2a38179000501a6399805480b7041c01c404b870a49345454005805e206c0a28009000a123c1d58841027a0efc422804b023601a402d8ddf091e11ec7f584bf0996044c4a18fcf025e3ed2089c47b05260a240894069823601c4420884500d2206c0028485000e3e2a034c04b10822114017881b028a045c004800508f60eac5818611097e01a47cb8f950b3a04ba034c81b000a00bc0a2811708f62c0c03492768237012c4208845005e206c0a2811700120014242847b0756201c09c811b005e01e47218e3f0b3a2c0c30884bf025e38ea08dc8071036001401783ab028a00240258139022e121423d85bd00f2050c08d86b3081e00544e441439cd61ac49428b028273123c02d848f08f600bc09e83bf00f23a3c714859d1fd612fc2658e77025f17241ef87eb110e4a92025c841108a00bc40d814500120014242848f08f60eac403813d077e01e41fd812f05160a54025805b022638a2025cc7b1cd61acc025412f9c7e38e405789e68257182c306845482431e3c32686210f1e27546e3411b8b7a1b92088cb73132211145b8410d95022a0c222895e81c7050409540cd8b16164c3128c7480fb2a74305895125e20d4c03e4003810e000a057c4e70741021e1c293c3070a192c04380af01c60e140868ba9279e192c3c987d30df2044431284c50b1603346b58091268e0a946d5849d0785044604883850c962bcc08680af01c63684105410d81c60e143259347279e1e4c6b5807509de02bc0cf80910942005c5fd897b06bd038e04880550f1e0e1408d40af870a02bc071878f1ac9038e057809100a902be9248c1b015e0e2403a87931ad60e2c4b7878f059204342f3809103ea0e1431a91490d0a48cc13991d116a208d407182d70ede2b846048ab0815f306c057934718350436924878f00ea089462540dd8272103a05ac12f146d02c674c8ee9091e)))) (q (q (ReplayFast.packedGroup 6 0xd3c00680b9010e006c4f38053047203243608de108ba453c1e983e500da024439540c980361bb4001834f097a113c8b9931f0bd634fc45e919f122e19ec14840c78152017400a820f04120d3c2f3803922f2031c39d800d157e138c26c84e7097a021c00d89e7089e08e41cd40c78152119a062cc6b1cc5030e6358f8c8037006c08840bb803613ea05ac01b016902e600d83a6816f006c64c40ad80363332055c01b177d029e00d8a02813b006c113409180364eb2046c01b180d021e00d92f080eb006c4ca4069803625a2031c01b132d015e00d897e80ab006c4c940538006017402987e5070e0ee4965910b003631a402b40538036015402e8209097a11a42318987018207642098411019200f4001856500a60c542e0405d8036032a02bc01b02fd015600d80cb09324cac67288e5172a484400d93ab00720c6406087851a1d006e00d825500b9006e00d8003069e008c0488075070a0234924805500ae1b0404e80a70496001c51b8b8100d2275c55f932502821ccc2778b8307c2018c4a78c5b0cf6057c7a54069813a023400380a70122006c02a86c1010e01a490d8b83165a09240568b7080d3006c0488068814f0274046807513d9027603a89e7014e2b24272809c814f28dc05580a6815b006c048805700aa0f8468740a7814e006c046834f243628ea055c0a7013a024400d80550d82015c1a7852f0a46343c1f183e107a602ac5bb8b6f0db61b542ca841118fd02ae3e4845c814f006c04880572492023406f83d300ea0e140118d31013a0154360834f0e6613649d087c908ba029a04ec01b0122015c02a9249017602341a7802300ea0e144eb93250e6613bc1f08a491a624e8484c823f15a214b40714087811a030a02ec01b00060244092401b80c601d400d84a10122027200dc01b1126024415283f50037021c00d80ab0516033c00380911fae40dc02e8e568157033c0038d6f1f01006e048801a814f008c1c28d02813b183400dc01b054902369248091014e098414d4029805209a203ec89f00671ccc019406180fa24da02cc32900b208da021c67b107620e447c87ef0c7d00fe00d80ca806f001c00c91950b1a224c00d8ccd007a4eac02183b7006e11ec8bc893b041e00fc063403780361c0c449919500320a4c003804306b616349b88ccd275600dc83b90791cca41147a48061013a083c81193a7064100de00d923f0032010c1ad8007050e0a4c1a793710e064eac449889900363334603808d0156172c17c90491cd2141452d8525006e221a055c287232a16344499371199a02342e580ab07821494684888f0d8620cc31b8f4b20e617ac7f78117064102ae055837680871d940038019050e0a4c9b887032756224c44c801b199a35348bc8061011a010c1bb904901571dcc821408d9fc63f943b98fde80c341dc83c877320e1010e1e0888f110e0d3c2e585251a1200dc36188330c6e3d2c733802f01e100de83d8d550cea00da013cf2d1e92302c79d40198036032c00d93ab199a224c8ca8027000e1634102820f22f2010c00c80ab015a100455f84bd099e1ec423c819b057a1e748a680c08087006c16640278086006e04880c50036043c00a803d004e018405b889301ba07c2030c091021e031400a807503a6024408780c5004e4d1c00a838f03e2465444980b7010e023413989c300c2098401e801b01d64f5c03f80ab1f7a056c09d8465017103ae3ab858d002a024460b810e8037031400d87d91ca5037e048806c803702441398087021e02344e1806104c2009c01e93ab018a0054011807501e602dc8ca89f103e2030437d858b04f60a043ab87f7101e37c4412801b015a030c20f93bb02e212844f38a3702e6033c81a9037027e1872061c0c30045037690f81a280bb03cc02e40cf800e40a2062c091021e021c0468063012227ca031c0870122018a05cc09100ea137c5fd40378c6e00da053c385014e192a05bc5b30e91026e33d885e81174e6c00488e2810306440ed407f944609b203ed36508d901be003854e80d7123c04e4067801e1a4a025c00f248d00d6325800f80ce008c0358035000e000c02584e7025a003c815838509ca138c113816f0582136400a86730c9a320c3128ff3205a10844f3844b031e2d6a033c035000e012c273812d08f6005c00185b90acd00d600b804b001e0e14001806700de17fc2dc83fd006a024c003812d171a159a037c04b002a20048ec860b004601ac0038067002e012c00783850006464c1fe8a8b006a024c0968b8c80cf012c00a88010b6a476409b404b870a003c00180670f5e1e843d4868d0cbe1994003806f00fa012c1de84eb09ba005c1fe80350da601fc40081530b7236ec04d84a102c901fe5e18abe8097005c033868d00fa003c1fe8093009501f600181190eb5012e1c28023001e019c34683fd006a1e84037804b000e13bc03e88010f1e24ec6eb917880fb0e14011800f00ce1a341fe80350f4201bc02580070e021b7457f406f800e1a340358023070a000c23d804709ca138c11380fb23b216e42da837304c61c442b34067870a032c011800f0ce6000c87280070c1646e4037804709ce1284033406f8046499c3ea838500d6439494c82270c16001c00181370aaa02dc3d5406b801e198c984860b0d2e1f540a740679db240a40158066801f01f4001800f07e2) (q (ReplayFast.packedGroup 6 0x2b47ec93ab232a3cfc62a8d052092162c47682d710ba1fdc7fa82a9005e0132018c003003e003414380e71fb2066476d401b802e019400840178022000c00f800d0b46006c7328031050e005a018c00d0006007c2d1916d111a233c01283bf275602b41439079012a3d247f0806b1a2e408c0188445007e00dc0ee820f0a720292018c003003e00f401b807f088e18547ff401b801a000c00f867b050e006c05680311c920ec47134031804a00dc2c0401b801a19ec00d814b1d8603f4021401b9c92495470a40179cca3b9409a8fe08023005c0068003003e00447c18e371f1e19ec0a58f6d0062460444487ef19463a1c1a7858113f615ec3df85830b8e171400d814d0ece1b147c680d722d621ac78b89591efe0cbc19a804480371efc6518003003e0d3c7c98715122e02243b580c2802f35bc001801100361c72008c00d0022000c054808300060fa421780a9001a018c7578ee51dba005c5364063801a03f40318f8f002e010a031c2cf003d012e0258ae080b3012c28040518096021a022c04b153d010e0258062802f005c33d801e805f172c87884ff18320bfc820402d8b46238a015c04b09c602aa010c735000e02b4015801f07de0fd40108eaf058e3dc40068eaf1f06007c7c28811174a3e1a015c00f09c600d4001822c804300ac1fa8020805700341338083003e169498882a502ba45ac4a488fd0ee6010a010c01f1ade02b4547401f803e3e440108e6707ee016200fc0211cce0a240108e6707ee007c0568ee7208e00ac14990371fc60fec83b812f19fe0582010c01f015a03a4034401f80a2011400f9077007241ec8238f4b052a14cc7c8401f80da0144286802f208e01147a58e6700424a94443889121e2210403a808f180a3e4401682871fc6013c0978c191852007c996832705ae0354773818d00ce4f5c06d87e901424002016c0510a1a00bc8238f4b254a22444208e6700ea41ec6028f91011e223447d8d4f005a29fc01b8ee680eb1b04028850d005e411c7a592a51122201c44390f100da01141a78e670042353c03a8f9100f63f8c027812f02963064614801f00f21f1c19386ef05ae03547738189031a019c38a93d70fd2247c80080a101b101ee0228075050e3e4203ac0510a1a00bc8238f4b254a22444208e67004244d2036c051208e01b46b78f9080db011414380510a1a00bc8238e671a2e3f8a028c89300a1019e08f811d20da44fc8124051805e3e441fa82d520ee3d2c7338021226a20dc41f8839001a1fac40287ef1b3609e2022c0511e9600bc733903703220084022904700da2244403807900f60024040907b275603a2022c04507ea41da022c0451e9600bc733819100420fa4829938b100e23d40a485f520f501467a5802f1cce40dc0c88f9100a241dc670880320a60fa401780671ccd01460178e671e96064401c907b266601441f79052805f0fdc0178f9100b335bc823402fa08e3d2c1fd90770a1a0a4c14490371fc60fc40069053005e211c447806c805f172c017805919724094193913f20da12141e3888711121fac3f793c118aa46b422183551b9101b68238f4b005e445c83d803920ee14341e24067907e223c5089046803f172c07a80f901fa007c0278d4f0a1a411c35e916d245e238c3e3888721e2306413b81691052240c484886501b20f5c091809680cb224c822405f86f209ac29a87970181015e0378cbf091e11b2011c04b0156008a02ac05d1d31011e07b809e801f003c02a8035002a0174579800700ae011c0018dad001a021c5e480cd05063cac650805f1625015e4498007001a36ac01a801500ba011c02a80351ba2003c00184e70f2612f426c87810f1216e404c8e83010e2f244f38849258e088c8b991530c5a0d5c05d405589ca011e023803480a71f648a04047802a001c001805d0f26014c02a8abf0a5a27dc77180bd002e015c3ec9141008d015600a8a3680a71e4c00a805d001e4f3c0038003014e3b8c293875500aa13b427083330b624524099805280ab1e4c00a805d000e1e3c00b8da702be019405b8e98808f00543c78da68067228c0338f48805309d40b9401181c2004401482cf0052015403e87910b76011c9a5801709763a247188abf00661204742405581fa01a2014c0e1002212ec05485bb008e4d2c86483e907ea005c4d280551dfa3c3c70f8da30051015600b80e10152011c1fa89a5002201f43c887650b764d2c1f484bb00da015478580431c3901b674f8ea50316184c0768ba51d4101560238abf002e038405483f5134a004403e87650b764d2c24080331e12386c021c043180900ce0198100802301f43c88047015212ec0088ebb1d2600cc55f848102023ae2008c04700da01f43c885bb008e4d2c25d8033157e004407e8e411c4612040808e3e802301f43c387910bea00441f483f5002e01547e48fb10cf6217c031868f1f6d01560238abf006601f43c3877f0f2217d400883e907ea02a400b84bb00aa1a3c031867b1e4e12040808fc280ab015451b81e906823c7c04d8f1c80ab151c91d80750a3e0152036cabf002e12ec794807d0f223f2c240803302023f12033cc470019014e52a8bac8037001c06380670152017410782090036139439985f0803702a402e8015041e082400d86e10be1006e27384d909c6031c054805d002a083c10481dd0006) (ReplayFast.packedGroup 5 0x2142d188e323220024017882b2735000e0498893001a0a540038002801f389c79f932d1e5900360038005003e061c0008173207240a42d0935d203202bc8188af103ba00fc00d400589d6003a000c001001e13ac0184001869e006400083f5000200e40138025000e294c00280070982017c0144005800e0a2c00f800d00de017c002400d85160fbc0038f63032200b2002c191000e3b6c80d8fd902da013c3fe881300e602f41d54001804e009402c8007003e0d3c00e8033020a142c0008a53012a24ec01b80b100ae1964014800520921c4427580510019001600283c48053010c72c40278126012a002c891000a3472012c049197e017c0038055003e0d3c02d8f49003a00a4013802505f1016e0038e270516016a02ac0070092015414585b3251e389c02dcf2d009e389c06883f500b50156024805519fe007202ac04908f60164003801f069e00dc02a928f034206ac01d858b12960cac026806080ab001c00f834f020a00dc0c3850b00923cfc71380d11a39012602c8007003e0a5c03883f1006e00340d784eb197e1f9c02a4001804e001c00084c100be010a000c033000e009c00f850b00b201248cd88911036000447140499dca4d9477440439caa2ec47344027800e0d3c0828059208a4d94824401d80b2001c2de91af2322224c0be8013003a00bc0138e5900de3b6c79f90432036064408e8e011026205442e910511621ffc9c5903b0c2241042818049207a0dbc8d8402f88f61c6c0724027800e00bc0138e98805f001c02c9191003e46bc00e91991122206c2d185bd02fa00bc019c187009500be7008ed71caa40840f4808a804f001c65f805f005e389c14b8071004e0be2017c007003e00bc79f8a530b1e2244403806500660344021406585160fbc0688f6300ed016602c84ed0045018e1c7916b0c321cd446685df101e1014151404b800e00dc00f40258b42001c0258913111e466c1e480251c29012e2d08007269215fc366863d0ee6012c24a902080b3001c00b405585060272026c2e701dd011672a932d1fa9009e71382890526009c0b9403d951a123c38e4005817a001201bc02300b100c60118034805f001c017810311260fd4008402f8206224c003801f07f20fb41468ae3001a00bc0188b8f05ae00f41678f85006e3db201ecedd1d8600de6df8a448063001c05f8ede805f001c006802f059e3b747618193148900be0068eaf1f0a03fc7b6402393ce008c271802f157e00540af8031028228da018c015000e0152017c0150169006e02f8458802f016400f40038022005c00180e71cb1000e00d80170022000c00f8599001a19ec143803113e2))) (q (ReplayFast.packedGroup 3 0x162c02080c1001206840d5803b07321d5c00584ad1362018c215804d1be1002e000800900760e6402080ad21da0304006813d00aa028c99587d7157e00ac005400f8e6a0002006cdab00030004004c0230007001c01a80168003224c0018001000a061c2de93ab00e200241b0826d0026435c1b2828705be069c0db8059000e31ac060802f133e0e643c3877f000e294c0078c6b00720164003801f001a3964822806f1db641047ec901b208641fc2cc87ed0d5632940f4814707ba011c31c8813037640ea006c007003e168c022811d2736003406281e91c2900360038d1d265a02f4761400980b2001c00f81732052) (q (ReplayFast.packedGroup 2 0x2a340038abf0f2223f4245871d26ae002c152400d801a139c55f400d8152000c003847b00ba023400a8d9d22f1002e0dc8010800706bc01080d300030004056800d001e000c00481b1034206ac22c928f0b16262c059804d0bbd000e000800d015a04f4024834f0016000c029802280170004947834f1296) (ReplayFast.packedGroup 1 0x909ce00340018001000e2afc002800f129200f41fa800b0209003e27686e1000a000400680390006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37705 : (runProg 6 (evenMask 217) (s37705,get4 s37705 0) p37705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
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
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h84 h86 h88 h90 h94 h100 h102 h104 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have u22 := (R (R (R (R (R Z5331 u26 26) u38 38) u86 86) u90 90) u102 102)
  have good : Claims4 f s37705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3353,(R Z7409 u88 88),(R u1 Z3 1)⟩,⟨(R u94 Z709 94),Z5009,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1885,Z5998,Z1885,Z1885⟩,⟨(R u84 Z2686 84),Z6698,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u100 Z174 100),Z3618,Z7632,(R u100 Z174 100)⟩,⟨(R u84 Z951 84),(R (R Z5477 u38 38) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2143,(R Z6144 u104 104),Z2143,Z2143⟩,⟨Z2875,(R Z6868 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z369,Z3827,Z369,Z369⟩,⟨Z1192,(R (R Z5618 u38 38) u102 102),Z1192,Z1192⟩,⟨Z2314,Z6292,Z2314,Z2314⟩,⟨(R u127 Z3061 127),Z7015,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4851,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 Z1482 94),(R (R Z5811 u38 38) u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2514 49),Z6478,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3212 94),(R Z7203 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,(R Z7497 u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z743 79),Z5043,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1978,Z6034,Z1978,Z1978⟩,⟨(R u113 Z2727 113),Z6730,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3665,Z7687,(R u1 Z211 1)⟩,⟨(R u84 Z1020 84),(R (R Z5519 u26 26) u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2169,Z6176,Z2169,Z2169⟩,⟨(R u49 Z2920 49),Z6893,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3864,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5678 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2351,Z6342,Z2351,Z2351⟩,⟨Z3101,(R Z7046 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u108 Z595 108),Z4878,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5833,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6556,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3250 127),Z7235,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,(R Z7525 u88 88),(R u65 Z69 65)⟩,⟨(R u15 Z760 15),Z5140,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2039,Z6070,Z2039,Z2039⟩,⟨Z2781,Z6760,Z2781,Z2781⟩⟩,⟨⟨Z275,Z3721,Z7849,Z275⟩,⟨(R u22 Z1080 22),(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2203,Z6210,Z2203,Z2203⟩,⟨Z2965,Z6916,Z2965,Z2965⟩⟩,⟨⟨Z472,(R (R Z4737 u26 26) u90 90),Z472,Z472⟩,⟨Z1381,Z5735,Z1381,Z1381⟩,⟨Z2381,(R (R Z6376 u88 88) u104 104),Z2381,Z2381⟩,⟨(R u63 Z3125 63),(R Z7087 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4900,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z5872,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2593,Z6594,Z2593,Z2593⟩,⟨(R u63 Z3266 63),Z7279,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3561,(R (R Z7548 u88 88) u104 104),(R u65 Z118 65)⟩,⟨(R u79 Z793 79),(R (R Z5419 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2108 u33 33),Z6108,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u127 Z2837 127),(R Z6800 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3765,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1153,(R (R Z5569 u26 26) u90 90),Z1153,Z1153⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6248,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R Z3014 u90 90),(R (R Z6952 u88 88) u104 104),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z509 u90 90),Z4812,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u84 Z1428 84),(R (R Z5795 u38 38) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6416,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3166 127),(R Z7156 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z680,Z4965,Z680,Z680⟩,⟨(R u100 Z1796 100),Z5960,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2635 113),(R Z6638 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3298 127),(R Z7317 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,(R Z7427 u104 104),(R u1 Z9 1)⟩,⟨(R u94 Z714 94),(R (R Z5023 u38 38) u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6006,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u84 Z2691 84),Z6706,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u84 Z181 84),Z3633,Z7651,(R u84 Z181 84)⟩,⟨(R u84 Z999 84),Z5486,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2153,Z6156,Z2153,Z2153⟩,⟨Z2883,Z6879,Z2883,Z2883⟩⟩,⟨⟨Z380,Z3831,Z380,Z380⟩,⟨Z1202,(R (R Z5622 u38 38) u102 102),Z1202,Z1202⟩,⟨Z2328,Z6302,Z2328,Z2328⟩,⟨Z3071,Z7024,Z3071,Z3071⟩⟩,⟨⟨Z567,Z4857,Z567,Z567⟩,⟨(R u94 Z1530 94),(R (R Z5815 u38 38) u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2525 113),Z6485,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3218 94),(R (R Z7208 u88 88) u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R Z7502 u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z747 79),Z5051,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1989,Z6042,Z1989,Z1989⟩,⟨(R u113 Z2738 113),Z6738,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,Z7758,(R u65 Z225 65)⟩,⟨(R u22 Z1025 22),(R (R Z5528 u26 26) u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u108 Z2173 108),Z6182,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u49 Z2930 49),Z6900,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R (R Z5719 u38 38) u102 102),Z1343,Z1343⟩,⟨Z2358,(R Z6350 u88 88),Z2358,Z2358⟩,⟨Z3108,Z7051,Z3108,Z3108⟩⟩,⟨⟨Z602,Z4883,Z602,Z602⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5846,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),Z6564,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3254 127),Z7253,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z88,Z3506,(R Z7530 u88 88),Z88⟩,⟨(R u15 Z764 15),(R (R Z5157 u38 38) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6080,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6765 u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3737,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u22 Z1088 22),(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R Z2214 u44 44),Z6222,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2987 u26 26),Z6930,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z482 u26 26),Z4743,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1390,Z5747,Z1390,Z1390⟩,⟨Z2393,(R Z6388 u88 88),Z2393,Z2393⟩,⟨(R u63 Z3137 63),(R Z7092 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4907 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z5898 u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R u49 Z2597 49),(R Z6602 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3270 63),Z7287,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3578,(R Z7553 u88 88),(R u65 Z129 65)⟩,⟨(R (R (R Z888 u17 17) u20 20) u26 26),(R (R Z5424 u26 26) u90 90),(R (R (R Z888 u17 17) u20 20) u26 26),(R (R (R Z888 u17 17) u20 20) u26 26)⟩,⟨Z2116,(R Z6116 u88 88),Z2116,Z2116⟩,⟨(R u127 Z2847 127),(R Z6805 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3773,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1168,(R (R Z5577 u26 26) u90 90),Z1168,Z1168⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6260,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3018,(R Z6958 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1439,(R (R Z5799 u38 38) u102 102),Z1439,Z1439⟩,⟨Z2454,Z6434,Z2454,Z2454⟩,⟨Z3183,Z7170,Z3183,Z3183⟩⟩,⟨⟨Z689,(R (R Z4972 u26 26) u90 90),Z689,Z689⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5968,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R Z2668 u36 36),(R Z6646 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3317,Z7356,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,Z7459,(R u65 Z20 65)⟩,⟨Z719,(R (R Z5028 u38 38) u102 102),Z719,Z719⟩,⟨Z1911,Z6018,Z1911,Z1911⟩,⟨(R u49 Z2701 49),Z6713,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3641,(R Z7670 u104 104),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1006 84),Z5502,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2159 u44 44),Z6162,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2907 u88 88),Z6883,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3847,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5647,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2340,Z6316,Z2340,Z2340⟩,⟨Z3086,Z7035,Z3086,Z3086⟩⟩,⟨⟨Z579,(R (R Z4870 u38 38) u102 102),Z579,Z579⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5819,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2531 113),Z6492,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u94 Z3222 94),(R Z7213 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3463,(R Z7506 u88 88),(R u1 Z45 1)⟩,⟨(R u79 Z751 79),Z5095,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2003,Z6050,Z2003,Z2003⟩,⟨(R u113 Z2745 113),Z6746,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3697,Z7767,(R u65 Z233 65)⟩,⟨Z1065,(R (R Z5535 u26 26) u90 90),Z1065,Z1065⟩,⟨(R u108 Z2177 108),Z6194,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2946 113),Z6904,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R (R Z5723 u38 38) u102 102),Z1364,Z1364⟩,⟨Z2367,(R Z6362 u88 88),Z2367,Z2367⟩,⟨Z3112,Z7062,Z3112,Z3112⟩⟩,⟨⟨(R u108 Z607 108),Z4887,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1629 u30 30),Z5850,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2570 113),(R Z6574 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3258 127),Z7261,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3534,(R Z7536 u88 88),(R u1 Z92 1)⟩,⟨(R u15 Z768 15),(R (R Z5161 u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2084,Z6092,Z2084,Z2084⟩,⟨Z2806,Z6791,Z2806,Z2806⟩⟩,⟨⟨Z300,Z3756,Z300,Z300⟩,⟨(R (R u22 Z1097 22) u30 30),(R (R Z5561 u26 26) u90 90),(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨(R u108 Z2223 108),Z6230,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2991 u26 26),(R Z6939 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z486,Z4749,Z486,Z486⟩,⟨Z1400,Z5751,Z1400,Z1400⟩,⟨(R Z2398 u102 102),(R Z6394 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3151 127),Z7112,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4918,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1763 u97 97) u102 102),Z5922,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u49 Z2610 49),Z6618,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3274 63),Z7292,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z146,Z3591,(R Z7561 u88 88),Z146⟩,⟨Z934,Z5432,Z934,Z934⟩,⟨(R Z2130 u97 97),Z6124,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2855,Z6828,Z2855,Z2855⟩⟩,⟨⟨Z349,Z3795,Z349,Z349⟩,⟨(R Z1177 u88 88),(R (R Z5585 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,Z6270,Z2295,Z2295⟩,⟨(R u63 Z3035 63),(R Z6975 u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4822 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1465,(R (R Z5803 u38 38) u102 102),Z1465,Z1465⟩,⟨Z2478,Z6446,Z2478,Z2478⟩,⟨Z3191,(R Z7188 u88 88),Z3191,Z3191⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4977 u26 26) u90 90),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5976 u88 88),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6660,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3323,Z7397,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3418,(R Z7489 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z732 15),Z5033,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6026,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2713 49),Z6723,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3649,Z7677,(R u1 Z200 1)⟩,⟨(R u84 Z1016 84),(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u108 Z2165 108),Z6168,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6887 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z408 1),Z3859,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1277,(R (R Z5673 u38 38) u102 102),Z1277,Z1277⟩,⟨Z2345,Z6334,Z2345,Z2345⟩,⟨(R Z3096 u44 44),Z7041,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4874 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z5824,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u49 Z2542 49),(R Z6544 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3237 63),Z7225,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,(R Z7511 u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z755 79),(R (R Z5111 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2025 u104 104),Z6062,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u22 Z2757 22),Z6751,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z244,Z3706,(R Z7830 u104 104),Z244⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5540 u26 26) u90 90),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2181,Z6202,Z2181,Z2181⟩,⟨(R u113 Z2955 113),Z6911,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3883,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,Z5728,Z1371,Z1371⟩,⟨(R Z2374 u38 38),(R Z6370 u88 88),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u108 Z3116 108),Z7080,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z611 108),Z4895,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u94 Z1645 94),Z5866,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2574 113),Z6586,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3262 127),Z7270,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3543,(R Z7540 u88 88),(R u1 Z104 1)⟩,⟨(R u79 Z788 79),Z5166,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2096,Z6100,Z2096,Z2096⟩,⟨(R u63 Z2821 63),(R Z6796 u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3761,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1130,(R (R Z5565 u26 26) u90 90),Z1130,Z1130⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6240 u88 88),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3003,(R Z6947 u88 88),Z3003,Z3003⟩⟩,⟨⟨Z503,Z4763,Z503,Z503⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5791 u38 38) u102 102),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6400 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3162 127),Z7133,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4957 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1785,Z5942,Z1785,Z1785⟩,⟨(R u113 Z2624 113),Z6626,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3294 127),(R Z7310 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3613,(R Z7565 u88 88),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z941 u17 17) u20 20),Z5463,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2135 u97 97),Z6136,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2866,(R Z6856 u104 104),Z2866,Z2866⟩⟩,⟨⟨Z364,Z3813,Z364,Z364⟩,⟨(R u22 Z1185 22),Z5604,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2303,Z6284,Z2303,Z2303⟩,⟨(R u127 Z3050 127),Z6999,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4829 u38 38) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 Z1478 94),(R (R Z5807 u38 38) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2504 u104 104),Z6460,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R Z3201 u30 30),(R Z7195 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z704,(R (R Z5003 u38 38) u102 102),Z704,Z704⟩,⟨(R u100 Z1860 100),Z5990,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u84 Z2682 84),Z6672,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3327,(R (R Z7404 u88 88) u104 104),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3355,(R Z7410 u88 88),(R u1 Z4 1)⟩,⟨Z710,Z5010,Z710,Z710⟩,⟨Z1886,Z6000,Z1886,Z1886⟩,⟨(R u84 Z2688 84),Z6700,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u84 Z175 84),Z3619,Z7646,(R u84 Z175 84)⟩,⟨(R u84 Z952 84),(R (R Z5478 u38 38) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2144,Z6146,Z2144,Z2144⟩,⟨Z2878,Z6870,Z2878,Z2878⟩⟩,⟨⟨Z371,Z3828,Z371,Z371⟩,⟨(R u22 Z1196 22),(R (R Z5619 u38 38) u102 102),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨Z2318,(R Z6294 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3062 127),(R Z7018 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4852,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1493,(R (R Z5812 u38 38) u102 102),Z1493,Z1493⟩,⟨(R u49 Z2515 49),Z6480,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u94 Z3213 94),(R Z7205 u88 88),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,(R Z7498 u88 88),(R u1 Z38 1)⟩,⟨(R u79 Z744 79),Z5044,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1980,Z6036,Z1980,Z1980⟩,⟨(R u113 Z2731 113),Z6731,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3666,(R Z7750 u104 104),(R u1 Z212 1)⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R Z5520 u26 26) u90 90),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2170,(R Z6177 u88 88),Z2170,Z2170⟩,⟨(R u49 Z2921 49),(R Z6894 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3866,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5688,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2352,Z6344,Z2352,Z2352⟩,⟨(R u108 Z3105 108),Z7047,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z599,Z4879,Z599,Z599⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5835,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6558,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3251 127),Z7236,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3498,(R Z7527 u88 88),(R u65 Z70 65)⟩,⟨(R u15 Z761 15),Z5144,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2040,Z6072,Z2040,Z2040⟩,⟨Z2790,Z6761,Z2790,Z2790⟩⟩,⟨⟨Z284,Z3722,Z7851,Z284⟩,⟨(R u22 Z1082 22),(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2204,Z6212,Z2204,Z2204⟩,⟨Z2966,(R Z6918 u88 88),Z2966,Z2966⟩⟩,⟨⟨Z474,Z4738,Z474,Z474⟩,⟨Z1382,Z5736,Z1382,Z1382⟩,⟨Z2384,(R Z6378 u88 88),Z2384,Z2384⟩,⟨(R u63 Z3126 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4901,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z5882,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨Z2594,Z6596,Z2594,Z2594⟩,⟨(R u63 Z3267 63),Z7280,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R (R Z7549 u88 88) u104 104),(R u65 Z126 65)⟩,⟨(R u79 Z794 79),(R (R Z5420 u26 26) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2110,Z6110,Z2110,Z2110⟩,⟨(R u127 Z2840 127),(R Z6802 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3767,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1154,(R (R Z5572 u26 26) u90 90),Z1154,Z1154⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6254,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R Z3015 u90 90),(R Z6955 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4813 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u84 Z1429 84),(R (R Z5796 u38 38) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6422 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3175,Z7159,Z3175,Z3175⟩⟩,⟨⟨Z682,(R (R Z4966 u26 26) u90 90),Z682,Z682⟩,⟨(R u100 Z1797 100),Z5962,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2636 113),(R Z6640 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3299 127),(R Z7318 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3380,Z7431,(R u1 Z12 1)⟩,⟨Z715,(R (R Z5024 u38 38) u102 102),Z715,Z715⟩,⟨(R (R Z1893 u33 33) u38 38),Z6008,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6708,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3635,Z7658,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1000 84),Z5489,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2154,Z6158,Z2154,Z2154⟩,⟨Z2884,Z6880,Z2884,Z2884⟩⟩,⟨⟨(R Z400 u88 88),Z3832,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1207 u20 20),Z5625,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2329,Z6310,Z2329,Z2329⟩,⟨Z3073,Z7031,Z3073,Z3073⟩⟩,⟨⟨Z568,Z4858,Z568,Z568⟩,⟨(R u94 Z1536 94),(R (R Z5816 u38 38) u102 102),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2526 113),Z6487,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3219 94),(R Z7209 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3456,(R Z7503 u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z748 79),Z5054,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1990,Z6044,Z1990,Z1990⟩,⟨(R u113 Z2739 113),Z6740,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,Z7764,(R u65 Z226 65)⟩,⟨Z1037,(R (R Z5529 u26 26) u90 90),Z1037,Z1037⟩,⟨(R u108 Z2174 108),Z6184,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u49 Z2932 49),Z6901,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3875,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1344,(R (R Z5720 u38 38) u102 102),Z1344,Z1344⟩,⟨Z2360,(R Z6352 u88 88),Z2360,Z2360⟩,⟨(R u108 Z3109 108),Z7052,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u108 Z604 108),Z4884,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5847,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),Z6566,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3255 127),Z7254,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3527,(R (R Z7532 u88 88) u104 104),(R u1 Z89 1)⟩,⟨(R u15 Z765 15),(R (R Z5158 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6086,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6777,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3741,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u22 Z1089 22),(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u108 Z2217 108),Z6224,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2988 u26 26),Z6931,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z483 u26 26),Z4744,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1392,Z5748,Z1392,Z1392⟩,⟨(R Z2395 u102 102),(R Z6390 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3138 63),(R Z7093 u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4910,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1752 100),Z5914,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2598 49),(R Z6604 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3271 63),Z7288,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3579,(R Z7554 u88 88),(R u65 Z130 65)⟩,⟨(R u84 Z906 84),(R (R Z5427 u26 26) u90 90),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2119,Z6118,Z2119,Z2119⟩,⟨(R u127 Z2849 127),Z6812,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3774,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1171,(R (R Z5578 u26 26) u90 90),Z1171,Z1171⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6264,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3019 63),Z6970,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4818 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1440 84),(R (R Z5800 u38 38) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2468,Z6436,Z2468,Z2468⟩,⟨Z3185,Z7172,Z3185,Z3185⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4974 u26 26) u90 90),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u100 Z1847 100),Z5970,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6648 u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3318,Z7361,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,Z7467,(R u65 Z21 65)⟩,⟨(R u15 Z727 15),Z5029,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1912,Z6020,Z1912,Z1912⟩,⟨(R u49 Z2706 49),Z6714,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3642,(R Z7671 u104 104),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z1010 84),Z5507,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2162 u44 44),Z6163,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6884,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3848,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5650,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2342,Z6318,Z2342,Z2342⟩,⟨(R Z3092 u44 44),Z7036,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4871 u38 38) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5820,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2534 113),Z6534,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u94 Z3223 94),(R Z7214 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3465,(R Z7508 u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z752 79),(R (R Z5102 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2019,Z6052,Z2019,Z2019⟩,⟨Z2750,Z6747,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z3701,Z7768,(R u65 Z237 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5536 u26 26) u90 90),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u108 Z2178 108),Z6196,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2947 113),Z6905,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R (R Z5724 u38 38) u102 102),Z1366,Z1366⟩,⟨(R Z2369 u38 38),(R Z6364 u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u108 Z3113 108),Z7066,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z608,Z4888,Z608,Z608⟩,⟨(R Z1630 u30 30),Z5851,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2571 113),(R Z6576 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3259 127),Z7263,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3536,(R Z7537 u88 88),(R u1 Z100 1)⟩,⟨(R u79 Z785 79),(R (R Z5162 u38 38) u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2086,Z6094,Z2086,Z2086⟩,⟨(R u63 Z2814 63),Z6792,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3758,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R u22 Z1098 22) u30 30),(R (R Z5562 u26 26) u90 90),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨(R u108 Z2224 108),Z6232,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2992,Z6944,Z2992,Z2992⟩⟩,⟨⟨Z492,(R (R Z4754 u26 26) u90 90),Z492,Z492⟩,⟨Z1401,Z5752,Z1401,Z1401⟩,⟨(R Z2399 u102 102),(R Z6396 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3152 127),Z7116,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4952 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z5926 u104 104),Z1765,Z1765⟩,⟨(R u113 Z2621 113),Z6620,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),(R Z7293 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3593,(R Z7562 u88 88),(R Z162 u20 20)⟩,⟨Z935,(R (R Z5455 u38 38) u102 102),Z935,Z935⟩,⟨(R Z2131 u97 97),Z6130,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2859,Z6842,Z2859,Z2859⟩⟩,⟨⟨Z353,Z3799,Z353,Z353⟩,⟨(R Z1179 u88 88),(R (R Z5599 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2300,Z6272,Z2300,Z2300⟩,⟨(R u63 Z3037 63),Z6979,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4823 u26 26) u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1466,(R (R Z5804 u38 38) u102 102),Z1466,Z1466⟩,⟨(R Z2479 u44 44),Z6454,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3194,Z7190,Z3194,Z3194⟩⟩,⟨⟨(R Z697 u30 30),Z4980,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u100 Z1854 100),Z5980,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2678,Z6664,Z2678,Z2678⟩,⟨Z3324,(R Z7399 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3420,(R Z7491 u88 88),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u15 Z735 15),Z5038,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1922 u97 97) u102 102),Z6028,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u49 Z2717 49),Z6725,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3651,Z7684,(R u1 Z201 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5514 u26 26) u90 90),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u108 Z2166 108),Z6170,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2912,Z6889,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z411 1),Z3860,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1280,(R (R Z5674 u38 38) u102 102),Z1280,Z1280⟩,⟨Z2347,Z6336,Z2347,Z2347⟩,⟨(R Z3097 u44 44),Z7043,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4875 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1553,Z5828,Z1553,Z1553⟩,⟨(R u49 Z2543 49),Z6546,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3247 63),Z7228,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R Z7522 u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z757 79),(R (R Z5112 u26 26) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2027 u104 104),Z6064,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u22 Z2762 22),Z6755,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨Z247,Z3708,(R Z7832 u104 104),Z247⟩,⟨(R Z1075 u81 81),(R (R Z5541 u26 26) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2182,Z6204,Z2182,Z2182⟩,⟨(R u113 Z2956 113),Z6913,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,⟨Z1375,Z5729,Z1375,Z1375⟩,⟨Z2377,(R Z6372 u88 88),Z2377,Z2377⟩,⟨(R u108 Z3117 108),(R Z7082 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z612,Z4897,Z612,Z612⟩,⟨(R u94 Z1648 94),Z5867,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u113 Z2575 113),Z6588,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3263 127),(R Z7274 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3551,(R Z7542 u88 88),(R u65 Z115 65)⟩,⟨(R u79 Z789 79),Z5173,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2104 u33 33),Z6102,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z2826 63),(R Z6797 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3762,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1139,(R (R Z5566 u26 26) u90 90),Z1139,Z1139⟩,⟨(R u108 Z2272 108),Z6242,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3008,(R Z6949 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4799 u26 26) u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u84 Z1425 84),(R (R Z5792 u38 38) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6410,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3163 127),Z7135,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,Z4958,Z669,Z669⟩,⟨(R (R Z1786 u33 33) u36 36),Z5954,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u113 Z2632 113),Z6628,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3295 127),(R Z7311 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3614,(R Z7566 u88 88),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z948 84),(R (R Z5473 u38 38) u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2136,Z6138,Z2136,Z2136⟩,⟨Z2871,(R Z6865 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z365,Z3820,Z365,Z365⟩,⟨(R u22 Z1186 22),Z5605,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2304,Z6286,Z2304,Z2304⟩,⟨(R u127 Z3051 127),Z7000,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4835,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1479 94),(R (R Z5808 u38 38) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2509 49),Z6464,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3203 u30 30),Z7200,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u94 Z705 94),Z5004,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5992,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u100 (R u84 Z2683 84) 100),Z6690,(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3328,(R Z7405 u88 88),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z7424,(R u1 Z5 1)⟩,⟨(R u94 Z711 94),(R (R Z5021 u38 38) u102 102),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1887,(R Z6002 u104 104),Z1887,Z1887⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6702,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3620,Z7648,(R u100 (R u84 Z177 84) 100)⟩,⟨(R Z969 u81 81),(R (R Z5479 u38 38) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2145,Z6148,Z2145,Z2145⟩,⟨Z2880,Z6872,Z2880,Z2880⟩⟩,⟨⟨Z372,Z3829,Z372,Z372⟩,⟨(R u22 Z1197 22),(R (R Z5620 u38 38) u102 102),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2319,(R Z6296 u88 88),Z2319,Z2319⟩,⟨(R u127 Z3063 127),(R Z7020 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z562,Z4855,Z562,Z562⟩,⟨Z1499,(R (R Z5813 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z6482,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3214,(R Z7206 u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3439,(R Z7499 u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z745 79),Z5047,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1983,Z6038,Z1983,Z1983⟩,⟨(R u113 Z2732 113),Z6733,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3668,(R Z7752 u104 104),(R u1 Z213 1)⟩,⟨(R (R u84 Z1022 84) u88 88),(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z2171,(R Z6178 u88 88),Z2171,Z2171⟩,⟨(R u49 Z2926 49),Z6898,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3868,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1287 u81 81),(R (R Z5717 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2354,Z6346,Z2354,Z2354⟩,⟨Z3106,Z7049,Z3106,Z3106⟩⟩,⟨⟨(R u108 Z600 108),Z4880,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5843,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z6560,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3252 127),Z7237,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3500,(R Z7528 u88 88),(R u65 Z71 65)⟩,⟨(R u15 Z762 15),Z5145,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2050,(R Z6076 u104 104),Z2050,Z2050⟩,⟨(R Z2800 u102 102),Z6762,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3724,Z7852,(R Z294 u86 86)⟩,⟨(R u22 Z1083 22),(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2210 u44 44),Z6218,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2977,Z6920,Z2977,Z2977⟩⟩,⟨⟨(R Z480 u26 26),Z4740,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1387,Z5740,Z1387,Z1387⟩,⟨Z2386,(R Z6380 u88 88),Z2386,Z2386⟩,⟨(R u63 Z3127 63),(R Z7089 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4902,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z5886,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R u49 Z2595 49),Z6598,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3268 63),Z7281,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R (R Z7550 u88 88) u104 104),(R u65 Z127 65)⟩,⟨Z810,(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),Z810,Z810⟩,⟨Z2113,Z6112,Z2113,Z2113⟩,⟨(R u127 Z2841 127),(R Z6803 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3769,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1155,(R (R Z5573 u26 26) u90 90),Z1155,Z1155⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6256,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R Z3016 u90 90),(R Z6956 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z511 u90 90),(R (R Z4814 u26 26) u90 90),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u84 Z1437 84),(R (R Z5797 u38 38) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6424 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3177,Z7162,Z3177,Z3177⟩⟩,⟨⟨Z684,(R (R Z4968 u26 26) u90 90),Z684,Z684⟩,⟨(R u100 Z1798 100),Z5964,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2645,(R Z6642 u104 104),Z2645,Z2645⟩,⟨(R u127 Z3300 127),(R Z7319 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3395,Z7432,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u94 Z716 94),(R (R Z5025 u38 38) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6014,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6710,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u84 Z184 84),Z3637,Z7659,(R u84 Z184 84)⟩,⟨(R u84 Z1004 84),Z5490,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2155,Z6160,Z2155,Z2155⟩,⟨Z2886,Z6881,Z2886,Z2886⟩⟩,⟨⟨(R Z401 u104 104),Z3842,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1235,Z5628,Z1235,Z1235⟩,⟨Z2338,Z6312,Z2338,Z2338⟩,⟨Z3080,Z7033,Z3080,Z3080⟩⟩,⟨⟨Z576,(R (R Z4868 u38 38) u102 102),Z576,Z576⟩,⟨(R u94 Z1542 94),Z5817,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2527 113),Z6488,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3220,(R Z7211 u88 88),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3458,(R Z7504 u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z749 79),Z5055,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2001,(R Z6046 u88 88),Z2001,Z2001⟩,⟨(R u113 Z2743 113),Z6742,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3690,Z7765,(R u65 Z227 65)⟩,⟨Z1063,(R (R (R (R Z5533 u26 26) u38 38) u90 90) u102 102),Z1063,Z1063⟩,⟨(R u108 Z2175 108),Z6186,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2940 113),Z6902,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3876,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R (R Z5721 u38 38) u102 102),Z1356,Z1356⟩,⟨Z2361,(R Z6354 u88 88),Z2361,Z2361⟩,⟨Z3110,(R Z7054 u88 88),Z3110,Z3110⟩⟩,⟨⟨Z605,Z4885,Z605,Z605⟩,⟨Z1606,Z5848,Z1606,Z1606⟩,⟨(R u113 Z2568 113),Z6568,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3256 127),Z7255,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3528,(R Z7533 u88 88),(R u1 Z90 1)⟩,⟨(R u15 Z766 15),(R (R Z5159 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6088,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6779 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3745,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u22 Z1092 22),(R (R Z5559 u26 26) u90 90),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u108 Z2218 108),Z6226,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2989 u26 26),(R Z6932 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z484 u26 26),Z4747,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1393,Z5749,Z1393,Z1393⟩,⟨(R Z2396 u102 102),(R Z6392 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3139 63),(R Z7094 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4912 u38 38) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1753 100),Z5915,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2606 49),Z6608,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u63 Z3272 63),Z7290,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z139,Z3585,(R Z7555 u88 88),Z139⟩,⟨(R (R (R Z915 u81 81) u86 86) u90 90),(R (R Z5428 u26 26) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90),(R (R (R Z915 u81 81) u86 86) u90 90)⟩,⟨Z2121,Z6120,Z2121,Z2121⟩,⟨(R u127 Z2850 127),(R Z6822 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3793,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1174,(R (R Z5581 u26 26) u90 90),Z1174,Z1174⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6266 u104 104),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u63 Z3024 63),Z6972,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4819 u26 26) u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1443 u90 90),(R (R Z5801 u38 38) u102 102),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2469,Z6440,Z2469,Z2469⟩,⟨Z3188,(R Z7174 u88 88),Z3188,Z3188⟩⟩,⟨⟨Z693,(R (R Z4975 u26 26) u90 90),Z693,Z693⟩,⟨(R u100 Z1848 100),Z5972,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6652 u104 104),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3319,(R Z7363 u104 104),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,(R Z7472 u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z728 15),Z5030,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6022,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u49 Z2707 49),(R Z6717 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,Z3644,Z7674,Z194⟩,⟨(R u84 Z1011 84),(R (R Z5509 u26 26) u90 90),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u108 Z2163 108),Z6164,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6885,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3854,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1273,(R (R Z5654 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2343,(R Z6322 u104 104),Z2343,Z2343⟩,⟨(R Z3094 u44 44),Z7038,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4872 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5821,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6536,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3224,Z7218,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3467,(R Z7509 u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z753 79),(R (R Z5104 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2022,Z6054,Z2022,Z2022⟩,⟨Z2753,Z6749,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3703,(R Z7780 u104 104),(R u65 Z238 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5538 u26 26) u90 90),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2179,Z6198,Z2179,Z2179⟩,⟨(R u113 Z2952 113),Z6907,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3881,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,Z5725,Z1369,Z1369⟩,⟨(R Z2370 u38 38),(R Z6366 u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u108 Z3114 108),Z7067,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 Z609 108),Z4891,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1631,Z5853,Z1631,Z1631⟩,⟨(R u113 Z2572 113),Z6578,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3260 127),Z7264,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3538,(R Z7538 u88 88),(R u1 Z101 1)⟩,⟨(R u79 Z786 79),(R (R Z5163 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2089,Z6096,Z2089,Z2089⟩,⟨(R u63 Z2815 63),(R Z6793 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3759,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R u22 Z1102 22) u30 30),(R (R Z5563 u26 26) u90 90),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨(R u108 Z2225 108),Z6236,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2997,Z6945,Z2997,Z2997⟩⟩,⟨⟨Z496,Z4757,Z496,Z496⟩,⟨Z1404,(R (R Z5789 u38 38) u102 102),Z1404,Z1404⟩,⟨(R Z2400 u102 102),(R Z6397 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3153 127),Z7117,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4954,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1782,Z5930,Z1782,Z1782⟩,⟨(R u113 Z2622 113),Z6622,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),(R Z7307 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3595,(R Z7563 u88 88),(R Z163 u36 36)⟩,⟨(R (R Z939 u17 17) u20 20),Z5456,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R Z2133 u97 97),Z6132,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2860,Z6847,Z2860,Z2860⟩⟩,⟨⟨Z354,Z3800,Z354,Z354⟩,⟨(R Z1180 u88 88),Z5600,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2301,Z6280,Z2301,Z2301⟩,⟨(R u127 Z3045 127),Z6980,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4825 u26 26) u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1468 u30 30),(R (R Z5805 u38 38) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u108 Z2492 108),Z6456,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3198,Z7193,Z3198,Z3198⟩⟩,⟨⟨Z702,Z4988,Z702,Z702⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5982,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u100 Z2679 100),Z6668,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3325,(R Z7401 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3432,(R (R Z7494 u88 88) u104 104),Z35⟩,⟨(R u15 Z741 15),Z5039,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1923 u97 97),Z6030,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2719 49),Z6727,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3661,Z7685,(R u1 Z206 1)⟩,⟨(R (R u84 Z1018 84) u88 88),(R (R Z5517 u26 26) u90 90),(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z2167,Z6172,Z2167,Z2167⟩,⟨(R u49 Z2914 49),Z6891,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5675 u38 38) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2348,Z6338,Z2348,Z2348⟩,⟨Z3099,Z7044,Z3099,Z3099⟩⟩,⟨⟨Z593,Z4876,Z593,Z593⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5829,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),Z6548,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3248 127),Z7229,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,(R Z7523 u88 88),(R u65 Z67 65)⟩,⟨Z758,Z5116,Z758,Z758⟩,⟨(R Z2028 u104 104),Z6066,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u22 Z2768 22),(R Z6757 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u22 Z261 22),Z3716,Z7839,(R u22 Z261 22)⟩,⟨(R u22 Z1077 22),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2187,(R Z6206 u104 104),Z2187,Z2187⟩,⟨(R u113 Z2958 113),Z6914,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨Z1376,Z5730,Z1376,Z1376⟩,⟨Z2378,(R (R Z6373 u88 88) u104 104),Z2378,Z2378⟩,⟨Z3119,(R Z7083 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z618,Z4898,Z618,Z618⟩,⟨(R Z1657 u88 88),Z5869,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2576 113),Z6590,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3264,(R Z7275 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,(R Z7545 u88 88),(R u65 Z116 65)⟩,⟨(R u79 Z790 79),Z5175,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2105 u33 33),Z6104,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2829,(R Z6798 u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u15 Z320 15),Z3763,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1148,(R (R Z5567 u26 26) u90 90),Z1148,Z1148⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6244,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3012,(R Z6950 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z507,Z4802,Z507,Z507⟩,⟨Z1426,(R (R Z5793 u38 38) u102 102),Z1426,Z1426⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6412,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3164 127),Z7136,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,Z4962,Z671,Z671⟩,⟨(R (R Z1788 u33 33) u36 36),Z5956,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u113 Z2633 113),(R Z6630 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3296 127),(R (R Z7313 u88 88) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3616,Z7576,(R (R Z167 u20 20) u36 36)⟩,⟨(R u84 Z949 84),(R (R Z5474 u38 38) u102 102),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2141,Z6140,Z2141,Z2141⟩,⟨Z2872,(R Z6866 u104 104),Z2872,Z2872⟩⟩,⟨⟨Z366,Z3823,Z366,Z366⟩,⟨Z1190,Z5606,Z1190,Z1190⟩,⟨Z2312,Z6288,Z2312,Z2312⟩,⟨(R u127 Z3056 127),Z7007,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4836,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 Z1480 94),(R (R Z5809 u38 38) u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2510 49),(R Z6468 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3208,Z7201,Z3208,Z3208⟩⟩,⟨⟨(R u94 Z707 94),Z5005,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5994,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2684,Z6692,Z2684,Z2684⟩,⟨Z3351,(R Z7407 u88 88),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,Z7425,(R u1 Z8 1)⟩,⟨(R u94 Z713 94),(R (R Z5022 u38 38) u102 102),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1891,(R Z6004 u104 104),Z1891,Z1891⟩,⟨(R u100 Z2690 100),Z6704,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u84 Z179 84),Z3632,Z7650,(R u84 Z179 84)⟩,⟨(R u84 Z998 84),(R (R Z5480 u38 38) u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2146,Z6154,Z2146,Z2146⟩,⟨Z2881,Z6873,Z2881,Z2881⟩⟩,⟨⟨Z377,Z3830,Z377,Z377⟩,⟨(R u22 Z1198 22),(R (R Z5621 u38 38) u102 102),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2326,Z6298,Z2326,Z2326⟩,⟨Z3068,(R Z7021 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z565,Z4856,Z565,Z565⟩,⟨(R u94 Z1529 94),(R (R Z5814 u38 38) u102 102),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6484,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u94 Z3216 94),(R Z7207 u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R Z7500 u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z746 79),Z5048,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1984,Z6040,Z1984,Z1984⟩,⟨(R u113 Z2733 113),(R Z6734 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3670,Z7755,(R u65 Z221 65)⟩,⟨Z1023,(R (R Z5525 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2172,(R Z6180 u88 88),Z2172,Z2172⟩,⟨(R u49 Z2929 49),Z6899,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3873,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R (R Z5718 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2355,Z6348,Z2355,Z2355⟩,⟨(R u108 Z3107 108),Z7050,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z601 108),Z4881,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5844,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z6562,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3253 127),Z7251,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z87,Z3505,(R Z7529 u88 88),Z87⟩,⟨(R u15 Z763 15),Z5146,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6078,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2801 u86 86),Z6763,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z295 u102 102),Z3733,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1086 22),(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2212 u44 44),Z6220,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2986,Z6923,Z2986,Z2986⟩⟩,⟨⟨Z481,(R (R Z4742 u38 38) u102 102),Z481,Z481⟩,⟨Z1389,Z5744,Z1389,Z1389⟩,⟨Z2390,(R Z6386 u88 88),Z2390,Z2390⟩,⟨(R u63 Z3128 63),(R Z7091 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4906,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1736 u33 33) u36 36),Z5890,(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R u49 Z2596 49),Z6600,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3269 63),Z7282,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3577,(R (R Z7551 u88 88) u104 104),(R u65 Z128 65)⟩,⟨Z864,(R (R Z5423 u26 26) u90 90),Z864,Z864⟩,⟨Z2115,(R Z6114 u88 88),Z2115,Z2115⟩,⟨(R u127 Z2846 127),(R Z6804 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3771,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1167,(R (R Z5574 u26 26) u90 90),Z1167,Z1167⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6258,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R Z3017 u90 90),(R Z6957 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z512,(R (R Z4815 u26 26) u90 90),Z512,Z512⟩,⟨(R u84 Z1438 84),(R (R Z5798 u38 38) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6428,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3182,Z7169,Z3182,Z3182⟩⟩,⟨⟨Z686,(R (R (R (R Z4970 u26 26) u38 38) u90 90) u102 102),Z686,Z686⟩,⟨(R Z1817 u97 97),Z5966,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2647,(R Z6644 u104 104),Z2647,Z2647⟩,⟨Z3316,Z7341,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,Z7433,(R u65 Z19 65)⟩,⟨(R u94 Z717 94),(R (R Z5026 u38 38) u102 102),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6016,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2700,Z6712,Z2700,Z2700⟩⟩,⟨⟨(R u100 Z185 100),Z3639,Z7665,(R u100 Z185 100)⟩,⟨(R u84 Z1005 84),Z5492,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2156,Z6161,Z2156,Z2156⟩,⟨(R Z2906 u104 104),Z6882,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3843,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1248,Z5636,Z1248,Z1248⟩,⟨Z2339,Z6314,Z2339,Z2339⟩,⟨Z3082,Z7034,Z3082,Z3082⟩⟩,⟨⟨Z577,(R (R Z4869 u38 38) u102 102),Z577,Z577⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5818,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2530 113),Z6490,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u94 Z3221 94),(R Z7212 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,(R (R Z7505 u88 88) u104 104),(R u1 Z44 1)⟩,⟨(R u79 Z750 79),(R (R Z5088 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2002,(R Z6048 u88 88),Z2002,Z2002⟩,⟨(R u113 Z2744 113),Z6744,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3691,Z7766,(R u65 Z232 65)⟩,⟨Z1064,(R (R Z5534 u26 26) u90 90),Z1064,Z1064⟩,⟨(R u108 Z2176 108),Z6188,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2943 113),(R Z6903 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3878,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,(R (R Z5722 u38 38) u102 102),Z1363,Z1363⟩,⟨Z2364,(R Z6356 u88 88),Z2364,Z2364⟩,⟨(R u108 Z3111 108),Z7058,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z606 108),Z4886,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1627 u30 30),Z5849,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2569 113),Z6572,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3257 127),Z7256,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R Z7535 u88 88),(R u1 Z91 1)⟩,⟨(R u15 Z767 15),(R (R Z5160 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,Z6090,Z2083,Z2083⟩,⟨(R (R Z2805 u86 86) u102 102),Z6781,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3746,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1095 22),(R (R Z5560 u26 26) u90 90),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 Z2219 108),Z6228,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z2990 u26 26),Z6934,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z485 u26 26),Z4748,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1394,Z5750,Z1394,Z1394⟩,⟨Z2397,(R Z6393 u88 88),Z2397,Z2397⟩,⟨(R u63 Z3140 63),Z7108,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4917,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1754 100),Z5918,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2607 49),Z6616,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3273 63),Z7291,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z141,Z3589,(R Z7556 u88 88),Z141⟩,⟨Z917,(R (R Z5430 u26 26) u90 90),Z917,Z917⟩,⟨Z2125,Z6122,Z2125,Z2125⟩,⟨(R u127 Z2852 127),Z6827,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3794,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1176 u88 88),(R (R Z5583 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2291 108),(R Z6268 u104 104),(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u63 Z3025 63),Z6973,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4820 u26 26) u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1447,(R (R Z5802 u38 38) u102 102),Z1447,Z1447⟩,⟨(R Z2477 u44 44),Z6442,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3189,Z7186,Z3189,Z3189⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4976 u26 26) u90 90),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5974 u88 88),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6658,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3320,Z7387,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,Z7486,(R u65 Z25 65)⟩,⟨(R u15 Z731 15),Z5031,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6024,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u49 Z2712 49),Z6719,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3645,Z7676,(R u1 Z199 1)⟩,⟨(R u84 Z1012 84),(R (R Z5510 u26 26) u90 90),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 Z2164 108),Z6166,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6886,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z406,Z3858,Z406,Z406⟩,⟨Z1274,(R (R Z5672 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2344,Z6328,Z2344,Z2344⟩,⟨(R Z3095 u44 44),(R Z7039 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4873 u38 38) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z5822,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨Z2541,Z6540,Z2541,Z2541⟩,⟨(R u63 Z3233 63),Z7224,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,(R Z7510 u88 88),(R u65 Z64 65)⟩,⟨(R u79 Z754 79),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2024 u104 104),Z6056,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2755,(R Z6750 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z239 65),Z3704,Z7817,(R u65 Z239 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5539 u26 26) u90 90),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2180,Z6200,Z2180,Z2180⟩,⟨(R u113 Z2953 113),(R Z6910 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3882,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,Z5727,Z1370,Z1370⟩,⟨(R Z2373 u38 38),(R Z6368 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3115,(R Z7068 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u108 Z610 108),Z4894,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u94 Z1644 94),Z5863,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2573 113),Z6580,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3261 127),Z7268,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3542,(R (R Z7539 u88 88) u104 104),(R u1 Z103 1)⟩,⟨(R u79 Z787 79),(R (R Z5164 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2095,Z6098,Z2095,Z2095⟩,⟨(R u63 Z2820 63),(R Z6794 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3760,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1129,(R (R Z5564 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2241,(R Z6238 u88 88),Z2241,Z2241⟩,⟨Z3002,(R Z6946 u88 88),Z3002,Z3002⟩⟩,⟨⟨Z498,(R (R Z4759 u38 38) u102 102),Z498,Z498⟩,⟨Z1413,(R (R Z5790 u38 38) u102 102),Z1413,Z1413⟩,⟨Z2401,(R Z6398 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3154 127),Z7131,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4955,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1783,Z5938,Z1783,Z1783⟩,⟨(R u113 Z2623 113),Z6624,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3293 127),(R Z7308 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3596,(R Z7564 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z940 u17 17) u20 20),Z5462,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2134 u97 97),Z6134,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2862,Z6855,Z2862,Z2862⟩⟩,⟨⟨Z360,Z3803,Z360,Z360⟩,⟨(R u22 Z1184 22),Z5601,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2302,Z6282,Z2302,Z2302⟩,⟨(R u127 Z3049 127),Z6981,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4827,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1471 u30 30),(R (R Z5806 u38 38) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u108 Z2499 108),Z6458,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R Z3200 u30 30),Z7194,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u94 Z703 94),Z4999,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5984,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u84 Z2680 84),Z6670,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3326,(R Z7402 u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3433,(R Z7495 u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z742 79),Z5040,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,Z6032,Z1977,Z1977⟩,⟨Z2724,Z6729,Z2724,Z2724⟩⟩,⟨⟨(R u1 Z207 1),Z3663,Z7686,(R u1 Z207 1)⟩,⟨(R (R u84 Z1019 84) u88 88),(R (R Z5518 u26 26) u90 90),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2168,Z6174,Z2168,Z2168⟩,⟨(R u49 Z2917 49),Z6892,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3863,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5676 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2349,Z6340,Z2349,Z2349⟩,⟨(R u108 Z3100 108),Z7045,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z594,Z4877,Z594,Z594⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5830,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),Z6554,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3249 127),(R Z7231 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3495,(R (R Z7524 u88 88) u104 104),(R u65 Z68 65)⟩,⟨(R u15 Z759 15),(R (R Z5139 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2038,Z6068,Z2038,Z2038⟩,⟨(R Z2774 u38 38),Z6758,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3719,Z7842,(R Z269 u38 38)⟩,⟨(R u22 Z1079 22),(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2189,(R Z6208 u104 104),Z2189,Z2189⟩,⟨Z2961,Z6915,Z2961,Z2961⟩⟩,⟨⟨Z470,Z4733,Z470,Z470⟩,⟨Z1377,Z5734,Z1377,Z1377⟩,⟨Z2380,(R (R Z6374 u88 88) u104 104),Z2380,Z2380⟩,⟨Z3124,(R Z7085 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z620 15),Z4899,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1712,Z5870,Z1712,Z1712⟩,⟨(R u113 Z2577 113),Z6592,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3265 63),(R Z7276 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,(R (R Z7546 u88 88) u104 104),(R u65 Z117 65)⟩,⟨(R u79 Z792 79),(R (R Z5418 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2107 u33 33),Z6106,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u127 Z2834 127),(R (R Z6799 u88 88) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3764,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1150,(R (R Z5568 u26 26) u90 90),Z1150,Z1150⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6246,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3013 u90 90),(R Z6951 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z508 u90 90),(R (R Z4804 u38 38) u102 102),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1427,(R (R Z5794 u38 38) u102 102),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6414,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3165 127),(R Z7155 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z678,Z4963,Z678,Z678⟩,⟨(R (R Z1789 u33 33) u36 36),Z5958,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2634 113),(R Z6632 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3297 127),(R Z7316 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3617,Z7591,(R u84 Z173 84)⟩,⟨(R u84 Z950 84),(R (R Z5475 u38 38) u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2142,(R Z6142 u104 104),Z2142,Z2142⟩,⟨Z2873,(R Z6867 u104 104),Z2873,Z2873⟩⟩,⟨⟨Z368,Z3826,Z368,Z368⟩,⟨Z1191,(R (R Z5617 u38 38) u102 102),Z1191,Z1191⟩,⟨Z2313,Z6290,Z2313,Z2313⟩,⟨(R u127 Z3057 127),Z7008,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4850 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 Z1481 94),(R (R Z5810 u38 38) u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2511 49),Z6472,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3210 94),(R Z7202 u88 88),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z708,Z5008,Z708,Z708⟩,⟨Z1871,Z5996,Z1871,Z1871⟩,⟨(R u100 Z2685 100),Z6696,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3352,(R Z7408 u88 88),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37705 ok37705)
