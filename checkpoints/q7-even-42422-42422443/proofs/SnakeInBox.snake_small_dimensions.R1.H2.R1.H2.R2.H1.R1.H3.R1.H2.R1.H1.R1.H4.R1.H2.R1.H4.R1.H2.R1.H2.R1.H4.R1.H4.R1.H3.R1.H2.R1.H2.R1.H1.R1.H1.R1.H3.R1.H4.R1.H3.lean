import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s29946 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 9002857878166480322602) (lf 57349)) (node (lf 6509830161) (lf 1008892084880637976) (lf 6509830161) (lf 6509830161)) (node (lf 1663173) (lf 136351925076026) (lf 1663173) (lf 1663173)) (node (lf 13282160193960349040680) (lf 1044957721713770556) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 756683911430455428) (lf 3457359) (lf 9002920932959310135346) (lf 756683911430455428)) (node (lf 33538124898317) (lf 1135020364117164056) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438020456222141603906) (lf 8265123246295321624660) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 62129856946281) (lf 972892974609006674) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697043081) (lf 3539325) (lf 114908697043081) (lf 114908697043081)) (node (lf 3691405351) (lf 11274649640) (lf 3691405351) (lf 3691405351)) (node (lf 9076798002144061571270) (lf 860290892316508172) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 6272559594774731063308) (lf 7986667575) (lf 7986667575))) (node (node (lf 3959660571) (lf 783705503087034384) (lf 3959660571) (lf 3959660571)) (node (lf 105565801365660) (lf 1008922871206674476) (lf 105565801365660) (lf 105565801365660)) (node (lf 12986944728738332016672) (lf 1004421475300212774) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 16980549869) (lf 945837291111579668) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 873778601320824964) (lf 3408159) (lf 945853783786012720) (lf 873778601320824964)) (node (lf 1867908) (lf 113254932512792) (lf 1867908) (lf 1867908)) (node (lf 1062963874826322060) (lf 9298113881832055013440) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1117024664621449384) (lf 1044942872669577284) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 13624500363) (lf 3211609) (lf 9003074060844199149628) (lf 13624500363)) (node (lf 1071961176664260774) (lf 1135030259721961496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 9298276037806919712880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303419347153) (lf 1062977070374420584) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 82814444134824463330082835) (lf 113254932701208) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8120623129) (lf 116559507521576) (lf 8120623129) (lf 8120623129)) (node (lf 12691900407449987498068) (lf 972854491702034444) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8121032793) (lf 846753699786522636) (lf 8121032793) (lf 8121032793))) (node (node (lf 10477894764999764770828) (lf 9297942718657935556624) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 141300197728417) (lf 7084387489496965791790) (lf 141300197728417) (lf 141300197728417)) (node (lf 1892581) (lf 1004417077522071594) (lf 1892581) (lf 1892581)) (node (lf 2105567) (lf 7674728321559367811092) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3506479) (lf 1044942872669356080) (lf 13221666949)) (node (lf 1035927981531652230) (lf 1080959575597105176) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131405532684431) (lf 119860995244116) (lf 131405532684431) (lf 131405532684431)) (node (lf 68726792478765) (lf 1044957722384859206) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 702640716170477700) (lf 3228003) (lf 9003056057440805912656) (lf 702640716170477700)) (node (lf 35737416605713) (lf 7084369465202851627036) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704738771155) (lf 860280996443275272) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846332147) (lf 9002677715489687502856) (lf 16846332147) (lf 16846332147))) (node (node (lf 5704491029) (lf 1117009263874179107) (lf 5704491029) (lf 5704491029)) (node (lf 103916399648923) (lf 1116988373152940076) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626072694859) (lf 122605479002132) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615675) (lf 8707709956493916209164) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684861581) (lf 9298023783451228373008) (lf 12684861581) (lf 12684861581)) (node (lf 1459221259480481796) (lf 138550143057966) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906709733) (lf 111063492804656) (lf 15906709733) (lf 15906709733)) (node (lf 8658034801) (lf 9002983966861419020308) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 1062963868517138480) (lf 13355901063)) (node (lf 127554691580040) (lf 1080969471201902616) (lf 127554691580040) (lf 127554691580040)) (node (lf 16174948559) (lf 138553498501216) (lf 16174948559) (lf 16174948559)) (node (lf 1957999) (lf 1062960575552520266) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3375473) (lf 1187857) (lf 1187857)) (node (lf 102266796662930) (lf 136349911810076) (lf 102266796662930) (lf 102266796662930)) (node (lf 16443416725) (lf 1044909887320743944) (lf 16443416725) (lf 16443416725)) (node (lf 139104933028083) (lf 1062924286098276360) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 1116971880478343184) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860077) (lf 981890277923356716) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980385949) (lf 1062972117538930708) (lf 16980385949) (lf 16980385949)) (node (lf 14020102025499227619388) (lf 8707908114877520871436) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1826971) (lf 8855419019271705673744) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 108203214782563847118569510) (lf 134148203995184) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3162371) (lf 9002812839971183280166) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 548869) (lf 3490065) (lf 9002947950159027896362) (lf 548869)) (node (lf 15100813469) (lf 92361929850904) (lf 15100813469) (lf 15100813469)) (node (lf 1663117) (lf 113262583201856) (lf 1663117) (lf 1663117)) (node (lf 136905372803303) (lf 1004411581708681284) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1138699) (lf 3244369) (lf 9003074055346641010738) (lf 1138699)) (node (lf 59927477755949) (lf 1117009263874179096) (lf 59927477755949) (lf 59927477755949)) (node (lf 102158438020456222074355730) (lf 9150593983432754987092) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129722499121) (lf 1062964968028889170) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7674566190327676371080) (lf 3506559) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107989974220161190) (lf 7084333443002902364200) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798001593970114710) (lf 882782499154460684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 8559955859918876213260) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 1008885487811002384) (lf 10537361555) (lf 10537361555)) (node (lf 1564735) (lf 1117010363385823276) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 1098969576328912934) (lf 15101272273) (lf 15101272273)) (node (lf 9445872513900345131196) (lf 1098959680723877908) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 1098976173398310960) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 123151745122328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028331806791) (lf 9150593972437638709312) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315742763) (lf 1062972120760156228) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559941) (lf 3391835) (lf 9002956971651933814852) (lf 15944059559941)) (node (lf 35737416622125) (lf 7084306414808068325404) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972369429) (lf 12818571312) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919587536) (lf 1099008059235991647) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161191059) (lf 360483) (lf 14161191059) (lf 14161191059)) (node (lf 335897) (lf 136350717116456) (lf 335897) (lf 335897)) (node (lf 12691900407449987481624) (lf 1044957718492545036) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 141303956283625) (lf 945832893065068556) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10478020867438799912972) (lf 9150404794865009737744) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 140750441922720) (lf 7600923345159537033262) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925351) (lf 1044957720505810986) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 8707745989688981749780) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1543577607) (lf 3326257) (lf 936857579513495600) (lf 1543577607)) (node (lf 57727649128487) (lf 12214255640) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125265038) (lf 138552693194836) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429734148749317144620) (lf 1098987168514957382) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5301723147) (lf 3506535) (lf 9003056061838852423768) (lf 5301723147)) (node (lf 62126769446953) (lf 105563585773596) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916693) (lf 1004400582565707784) (lf 14295916693) (lf 14295916693)) (node (lf 16577880243) (lf 765686706665242632) (lf 16577880243) (lf 16577880243))) (node (node (lf 116558702747794) (lf 702640708586242064) (lf 116558702747794) (lf 116558702747794)) (node (lf 9224227824150620029098) (lf 981884780365135916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696389844702937114) (lf 882786897200971796) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980599027) (lf 8707745985290935238668) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 119856431841296) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 8855446057362144362542) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 122609640030256) (lf 16443613413) (lf 16443613413)) (node (lf 8657969217) (lf 6936741474914936373286) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13745036271621) (lf 3293509) (lf 1098993765584617520) (lf 13745036271621)) (node (lf 90068884532266470469812234) (lf 14227767320) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101206673) (lf 7896161339924160348238) (lf 15101206673) (lf 15101206673)) (node (lf 7449731119) (lf 1099000918181838922) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361882121) (lf 3506545) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089973376620322962) (lf 8855392004271011168284) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48934106587207) (lf 1062972116733624328) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641205973) (lf 7674692286165279014920) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429905047) (lf 85771570872336) (lf 14429905047) (lf 14429905047)) (node (lf 8389140541) (lf 1135012667535654956) (lf 8389140541) (lf 8389140541)) (node (lf 1135030266031145116) (lf 1004396186532397094) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 139105067245805) (lf 6936723450620822208532) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564815) (lf 9150666003643397701648) (lf 1564815) (lf 1564815)) (node (lf 12175256455500754599946) (lf 7896161326730020814902) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638257831) (lf 1004410480989077554) (lf 15638257831) (lf 15638257831)) (node (lf 3227907) (lf 9003056034351061729318) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3326231) (lf 8707908131370195288106) (lf 1106053)) (node (lf 319523) (lf 1008898681950502936) (lf 319523) (lf 319523)) (node (lf 14027366541) (lf 123158187999296) (lf 14027366541) (lf 14027366541)) (node (lf 132506789388457) (lf 936856487451033668) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885902347) (lf 3162451) (lf 8560199080687033729084) (lf 2885902347)) (node (lf 11068532865974057410572) (lf 1117010363385823256) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 133605361361107) (lf 9150566962934502342742) (lf 133605361361107) (lf 133605361361107)) (node (lf 111225898279995991998988336) (lf 1044953867785855064) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 936836693155217544) (lf 85764256006168) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 532535) (lf 7084369471799921393704) (lf 532535) (lf 532535)) (node (lf 48934106603545) (lf 1004411577950584844) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781943) (lf 6936723446222775697420) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 6715398548333900709904) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 1117015860944044076) (lf 516143) (lf 516143)) (node (lf 876645) (lf 860290894329774122) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 7305757411287486660628) (lf 1007735) (lf 1007735)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 1044938474622779440) (lf 9463472261)) (node (lf 127005338443943) (lf 819750793317302296) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929432590) (lf 116562057658446) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 909835989198389318) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887652997286160605194) (lf 3408225) (lf 8707908145663846449220) (lf 9887652997286160605194)) (node (lf 26941189333009) (lf 10469343260) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327403610181) (lf 122610042732607) (lf 64327403610181) (lf 64327403610181)) (node (lf 1990771) (lf 6936606350433440595976) (lf 1990771) (lf 1990771))) (node (node (lf 14161240211) (lf 136352529055788) (lf 14161240211) (lf 14161240211)) (node (lf 8120705065) (lf 9150539916047970631720) (lf 8120705065) (lf 8120705065)) (node (lf 136904298930389) (lf 1098955282677751820) (lf 136904298930389) (lf 136904298930389)) (node (lf 9445854497302812360920) (lf 1098955282677366796) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12684861595) (lf 105562780467216) (lf 12684861595) (lf 12684861595)) (node (lf 680003) (lf 8855301942174068244526) (lf 680003) (lf 680003)) (node (lf 1089999768121016514) (lf 122607492284464) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1958111) (lf 7748569341049868779540) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 1098987168514752560) (lf 4765048839)) (node (lf 3288670217) (lf 864793387331960856) (lf 3288670217) (lf 3288670217)) (node (lf 53331750412305) (lf 136353804124246) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091627) (lf 1004417079669555274) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956871) (lf 3309929) (lf 9731956871) (lf 9731956871)) (node (lf 91882494649641645356941328) (lf 8855301932278463594524) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14564368581) (lf 891817738707189768) (lf 14564368581) (lf 14564368581)) (node (lf 9224480056519836713138) (lf 846751500763267080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 819734300642705424) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 864793387331960876) (lf 1548349) (lf 1548349)) (node (lf 1843419) (lf 1004413777510744084) (lf 1843419) (lf 1843419)) (node (lf 16846315739) (lf 8560226075896518934540) (lf 16846315739) (lf 16846315739))) (node (node (lf 86441664369572614215221262) (lf 138548129792016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 9298276001523035996206) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876165) (lf 127550328922160) (lf 1876165) (lf 1876165)) (node (lf 17249050849) (lf 882796790993518630) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740061023700435124228) (lf 3227975) (lf 1062977062656868400) (lf 9740061023700435124228)) (node (lf 102266259726474) (lf 16107044888) (lf 102266259726474) (lf 102266259726474)) (node (lf 50033618231379) (lf 9150539936938691559502) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194287) (lf 1004421478118785104) (lf 16175194287) (lf 16175194287))) (node (node (lf 44533509398537) (lf 3252619) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094058517) (lf 8265123215508996046876) (lf 4094058517) (lf 4094058517)) (node (lf 47834326425623) (lf 1004384090159480844) (lf 47834326425623) (lf 47834326425623)) (node (lf 1117027414004498644) (lf 7969930263337716285448) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1677893641) (lf 9150287701274697891856) (lf 1677893641) (lf 1677893641)) (node (lf 4094009373) (lf 15033172012) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 860290894061338662) (lf 778327) (lf 778327)) (node (lf 139105067180221) (lf 7969759133148945661972) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 2214830105) (lf 85764859985944) (lf 2214830105) (lf 2214830105)) (node (lf 15772278987) (lf 9150593966940080570422) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 1044957721042681906) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 1044928579018031146) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 882803388063301680) (lf 1138823)) (node (lf 1376388) (lf 100059182366744) (lf 1376388) (lf 1376388)) (node (lf 1941701) (lf 8855365002464456196160) (lf 1941701) (lf 1941701)) (node (lf 9150666052579048063144) (lf 1004418178778546244) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476770955) (lf 3391829) (lf 8560262131081817030716) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 1117012562409111576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056162730178) (lf 9298167939321234718810) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 132507192107217) (lf 1098997064119607384) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5570207763) (lf 105557411520536) (lf 5570207763) (lf 5570207763)) (node (lf 4362526761) (lf 8265006128515753967656) (lf 4362526761) (lf 4362526761)) (node (lf 66526963769429) (lf 936853735249412108) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306077785) (lf 6936741460621285212172) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698373275) (lf 7822203192758487072784) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 7084369475098456277038) (lf 1564847) (lf 1564847)) (node (lf 843811) (lf 891817740988891178) (lf 843811) (lf 843811)) (node (lf 115457138689183988937637950) (lf 7969840197942238478356) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 909834881834975280) (lf 10000375941)) (node (lf 819750800968704134) (lf 927837185984806936) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 114912858267791) (lf 131955220676686) (lf 114912858267791) (lf 114912858267791)) (node (lf 15772246187) (lf 1004417079401119814) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940491) (lf 3514795) (lf 9002956978249003581520) (lf 9731940491)) (node (lf 62125695688721) (lf 7084333436405832597532) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544308436063486623764) (lf 1004379691844468744) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8255332435) (lf 666607514862911496) (lf 8255332435) (lf 8255332435))) (node (node (lf 1946329107) (lf 16107044899) (lf 1946329107) (lf 1946329107)) (node (lf 94905178124558541550665770) (lf 864786790262095916) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136354006221012) (lf 1004396185324437524) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153058410315186392) (lf 7305757406889440149516) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12684894365) (lf 8043645186436697161744) (lf 12684894365) (lf 12684894365)) (node (lf 1728707) (lf 119858445107246) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 107758515421232) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 7969939277134040809492) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 1098989367538040880) (lf 13355786375)) (node (lf 11342766217) (lf 1116994970222805016) (lf 11342766217) (lf 11342766217)) (node (lf 1513262256791076880) (lf 136354072559706) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175177957) (lf 1004421477716131914) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892706443) (lf 3244397) (lf 13892706443) (lf 13892706443)) (node (lf 63225878437907) (lf 117658213859356) (lf 63225878437907) (lf 63225878437907)) (node (lf 119311307415701) (lf 936823495659749384) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389599349) (lf 936823494652854280) (lf 8389599349) (lf 8389599349))) (node (node (lf 5838675991) (lf 927820693310210064) (lf 5838675991) (lf 5838675991)) (node (lf 4094124077) (lf 1135009369000722476) (lf 4094124077) (lf 4094124077)) (node (lf 1843413) (lf 1004421474092253204) (lf 1843413) (lf 1843413)) (node (lf 16846119099) (lf 9002956940865608237068) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 8855391997673941401616) (lf 1564833) (lf 1564833)) (node (lf 963883583311200390) (lf 9150449851752004452406) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274567) (lf 129749620613168) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 972868784883105830) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 92918464454791) (lf 3244363) (lf 9002857882564526833714) (lf 92918464454791)) (node (lf 1053944579064422538) (lf 981897974504865816) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 63228026216531) (lf 9150593980134220103758) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911023) (lf 1062963874087403600) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724190736521) (lf 3375485) (lf 79724190736521) (lf 79724190736521)) (node (lf 958525) (lf 9298239962830412316700) (lf 958525) (lf 958525)) (node (lf 119311441748119) (lf 105012756086796) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147507) (lf 8707836055084459556872) (lf 8121147507) (lf 8121147507))) (node (node (lf 84628054144109948558278664) (lf 92368640737296) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 106115557187741) (lf 954876376337989676) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827031) (lf 1004411579695415334) (lf 1827031) (lf 1827031)) (node (lf 141304224719037) (lf 846758097833033748) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214797329) (lf 864776894657298456) (lf 2214797329) (lf 2214797329)) (node (lf 14027415749) (lf 8855301948771138011194) (lf 14027415749) (lf 14027415749)) (node (lf 66528037642343) (lf 1004413780195098684) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293449) (lf 7231970447087142141994) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 7674728333653995716650) (lf 90117)) (node (lf 6510092321) (lf 1080949679992307736) (lf 6510092321) (lf 6510092321)) (node (lf 15906463941) (lf 138550948364346) (lf 15906463941) (lf 15906463941)) (node (lf 13282196222757368004648) (lf 1062972120223285308) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 92368171745412) (lf 3490127) (lf 9002983983354093436978) (lf 92368171745412)) (node (lf 59927477723179) (lf 981901273039798296) (lf 59927477723179) (lf 59927477723179)) (node (lf 102157552558725185994768402) (lf 8855419056655101018196) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926084186217) (lf 1004421478253002834) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 114909770817677) (lf 3359103) (lf 114909770817677) (lf 114909770817677)) (node (lf 7986405415) (lf 1080956277062205480) (lf 7986405415) (lf 7986405415)) (node (lf 8191327264458147414166) (lf 846753702135431180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130803) (lf 666609713886167052) (lf 16712130803) (lf 16712130803))) (node (node (lf 6107144219) (lf 864770297587662864) (lf 6107144219) (lf 6107144219)) (node (lf 138551351550138) (lf 1080980466318344236) (lf 138551351550138) (lf 138551351550138)) (node (lf 12987084341976450662432) (lf 1044957720237375526) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139104664527037) (lf 972858889278455828) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1089541) (lf 3473695) (lf 972875381952888880) (lf 1089541)) (node (lf 1368103) (lf 116553870049304) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 8043744292016778559552) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 1044957722250641476) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 3227993) (lf 8560226106682844512324) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 1117024657037197336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 122604673818632) (lf 1744981) (lf 1744981)) (node (lf 141303419314385) (lf 1099005865245966440) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10134659219) (lf 136352529055768) (lf 10134659219) (lf 10134659219)) (node (lf 532521) (lf 119858042454056) (lf 532521) (lf 532521)) (node (lf 12691792317210438565912) (lf 1004421473555382284) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 136905775554793) (lf 882782497342357516) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478020867438799962132) (lf 7084369458605781860368) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115624304800) (lf 8855274920576303972398) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925349) (lf 1004418177033715754) (lf 1925349) (lf 1925349)) (node (lf 2105535) (lf 7748515297854340235284) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1613957) (lf 3522863) (lf 1062957271447273520) (lf 1613957)) (node (lf 1384489) (lf 1116988373152940056) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297862) (lf 123159530176596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930605) (lf 1062958376529264710) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3260771) (lf 9003074071839315427408) (lf 1171471)) (node (lf 62126769446957) (lf 100066027552796) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307530389) (lf 105012487651336) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443662547) (lf 747672308155727880) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980732527781374738436) (lf 1008923977362178134) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001394393267) (lf 864791188308672556) (lf 138001394393267) (lf 138001394393267)) (node (lf 50033349713947) (lf 1004400583371014164) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255332443) (lf 9002857861673805905932) (lf 8255332443) (lf 8255332443))) (node (node (lf 6936696433977169445004) (lf 113259361976336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953940565910645915652) (lf 9150512897748741242926) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443580645) (lf 122609103093808) (lf 16443580645) (lf 16443580645)) (node (lf 8658034785) (lf 8707908119275567382548) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 1098992666072973360) (lf 13356032135)) (node (lf 1400875) (lf 1116998268757737496) (lf 1400875) (lf 1400875)) (node (lf 14027448465) (lf 136355548954736) (lf 14027448465) (lf 14027448465)) (node (lf 7584211023) (lf 1062960569982378058) (lf 7584211023) (lf 7584211023))) (node (node (lf 9346855575561) (lf 3408241) (lf 9346855575561) (lf 9346855575561)) (node (lf 133053390700723) (lf 138548935098396) (lf 133053390700723) (lf 133053390700723)) (node (lf 134704470204565) (lf 1044957718224109576) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320661) (lf 1098953083654111240) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429642899) (lf 1134986279256260624) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 1008911876090232876) (lf 68723570860061) (lf 68723570860061)) (node (lf 2072789) (lf 1098983322371915796) (lf 2072789) (lf 2072789)) (node (lf 14020102025499227553852) (lf 9003056020057410568204) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1237135) (lf 9150566924451595370512) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 131953610063926) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040927463) (lf 134155384815664) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 8707709970787567370278) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 90119) (lf 3490067) (lf 8560262121186212380714) (lf 90119)) (node (lf 12953329809) (lf 11274616856) (lf 12953329809) (lf 12953329809)) (node (lf 15906463885) (lf 116561118134336) (lf 15906463885) (lf 15906463885)) (node (lf 132506789404841) (lf 909834889686761540) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1812045835) (lf 3260753) (lf 8560172059089269456956) (lf 1812045835)) (node (lf 59926672416781) (lf 1135023662652096536) (lf 59926672416781) (lf 59926672416781)) (node (lf 120410953392339) (lf 9298167936022699835476) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129454063665) (lf 1062972121699680338) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 936828446616682632) (lf 3539327) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107989974220161174) (lf 95668786282536) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 1004410478438940684) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 8707529812508821061644) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 1080943082922672144) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 1008926169741606956) (lf 532543) (lf 532543)) (node (lf 17248821465) (lf 1099000915765919782) (lf 17248821465) (lf 17248821465)) (node (lf 1056891) (lf 6936777493816350752788) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 882808885621522480) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 131948911886360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535523106831) (lf 9150666030031676768320) (lf 44535523106831) (lf 44535523106831)) (node (lf 7181262891) (lf 1098986074036666436) (lf 7181262891) (lf 7181262891))) (node (node (lf 24740957921293) (lf 3490139) (lf 8560262135479863541828) (lf 24740957921293)) (node (lf 26941189365777) (lf 92369446043676) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135158341) (lf 107764958093380) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731837136) (lf 1099008066416705644) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12013723795) (lf 548908) (lf 12013723795) (lf 12013723795)) (node (lf 991273) (lf 138549740404776) (lf 991273) (lf 991273)) (node (lf 123709622509781) (lf 1062954524816015372) (lf 123709622509781) (lf 123709622509781)) (node (lf 141303956283609) (lf 972854491231944716) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 103914386186389) (lf 7084387473004291375120) (lf 103914386186389) (lf 103914386186389)) (node (lf 565315) (lf 7822284274044454305838) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1062954526829281322) (lf 1990887) (lf 1990887)) (node (lf 2023663) (lf 9002893894868871446548) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 972886377069330480) (lf 2617319431)) (node (lf 2751782921) (lf 954863182198259736) (lf 2751782921) (lf 2751782921)) (node (lf 8781650092016033906830) (lf 119861129461846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314407980) (lf 1099000917913403462) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5301723143) (lf 3178857) (lf 9003074076237361938520) (lf 5301723143)) (node (lf 62125695639569) (lf 7600923335263932383260) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704470319301) (lf 882810539452432392) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315731) (lf 6936741458422261956616) (lf 16846315731) (lf 16846315731))) (node (node (lf 116558232961156) (lf 756683904919994384) (lf 116558232961156) (lf 116558232961156)) (node (lf 9224227824150620029082) (lf 1008906378532012076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14698569931) (lf 1004410478975811604) (lf 14698569931) (lf 14698569931)) (node (lf 16980599019) (lf 8560181039900245147660) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 123154966773776) (lf 221199) (lf 221199)) (node (lf 47834057990151) (lf 9150593962542034059310) (lf 47834057990151) (lf 47834057990151)) (node (lf 1941733) (lf 118760074313776) (lf 1941733) (lf 1941733)) (node (lf 8657838145) (lf 7969759143044550311974) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 22541666230281) (lf 3342661) (lf 1044953867785797680) (lf 22541666230281)) (node (lf 90068884532267569981440010) (lf 14362001432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174948497) (lf 8043735292514105196622) (lf 16174948497) (lf 16174948497)) (node (lf 16175194347) (lf 945870277333106768) (lf 16175194347) (lf 16175194347))) (node (node (lf 44532435656717) (lf 3539313) (lf 44532435656717) (lf 44532435656717)) (node (lf 499763) (lf 9150539909450900865052) (lf 499763) (lf 499763)) (node (lf 65426915254355) (lf 1098953083654496264) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298276040563618513108) (lf 7969840191345168711688) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 963870385950048390) (lf 7822122127965194256400) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738221912093) (lf 13825065004) (lf 35738221912093) (lf 35738221912093)) (node (lf 1826911) (lf 122606686961702) (lf 1826911) (lf 1826911)) (node (lf 16980599029) (lf 9002758786880050085908) (lf 16980599029) (lf 16980599029))) (node (node (lf 1826959) (lf 9298239956233342550032) (lf 1826959) (lf 1826959)) (node (lf 12175328513094792527882) (lf 8265096208204882935862) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911047) (lf 1004411580500721714) (lf 16040911047) (lf 16040911047)) (node (lf 3285391) (lf 846770192460939306) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 9003056036550084984874) (lf 1138821)) (node (lf 352291) (lf 1080956277062172696) (lf 352291) (lf 352291)) (node (lf 1941713) (lf 131954281152576) (lf 1941713) (lf 1941713)) (node (lf 136904835899561) (lf 936856481008582724) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033517067) (lf 3227987) (lf 8560226102284798001212) (lf 5033517067)) (node (lf 1433647) (lf 1135024762163740696) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 9150593984532266614870) (lf 133605361377491) (lf 133605361377491)) (node (lf 111225898279995991730552880) (lf 1044957723592818776) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1204243) (lf 85766403489816) (lf 1204243) (lf 1204243)) (node (lf 450601) (lf 100066832859176) (lf 450601) (lf 450601)) (node (lf 66526963769431) (lf 909832137485139980) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 8560036924712169029644) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 6862972500923845558288) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 1135030259721961516) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 1004406082405629994) (lf 876647) (lf 876647)) (node (lf 1007727) (lf 7453331363877431509012) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10000343173) (lf 3195179) (lf 1062952873400696880) (lf 10000343173)) (node (lf 100616656707719) (lf 837765192095219736) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912858300615) (lf 117661569302606) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726059) (lf 909835982755938374) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887652997285959254020) (lf 3440993) (lf 9003056050843736145988) (lf 9887652997285959254020)) (node (lf 62125695688745) (lf 954848888547016732) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972254741) (lf 127558314950719) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852679251) (lf 7231754255613330292744) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161436819) (lf 12885426211) (lf 14161436819) (lf 14161436819)) (node (lf 8120705049) (lf 8265105207707556298792) (lf 8120705049) (lf 8120705049)) (node (lf 1117015867454570708) (lf 1099000914021089292) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1153058410315284712) (lf 8560090967907697573900) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 103914654638229) (lf 7600923328666862616592) (lf 103914654638229) (lf 103914654638229)) (node (lf 1614019) (lf 9150449847353957941294) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 122608163455024) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 8560226080294565445652) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 945866977925742640) (lf 9597689991)) (node (lf 7046832169) (lf 12482723864) (lf 7046832169) (lf 7046832169)) (node (lf 62127843434513) (lf 138552827412566) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177963) (lf 945866978798223434) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745239183) (lf 3342697) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 9150449837458353291292) (lf 1466419) (lf 1466419)) (node (lf 16443449557) (lf 1004411577682149384) (lf 16443449557) (lf 16443449557)) (node (lf 2007157) (lf 882780298319101960) (lf 2007157) (lf 2007157))) (node (node (lf 1677910035) (lf 837748699420622864) (lf 1677910035) (lf 1677910035)) (node (lf 4362575931) (lf 12482723884) (lf 4362575931) (lf 4362575931)) (node (lf 1794261) (lf 936830092729516052) (lf 1794261) (lf 1794261)) (node (lf 16846315707) (lf 8707800028486463782924) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 8855364976076177129488) (lf 1319067) (lf 1319067)) (node (lf 12027736550504384708614) (lf 7822257256844736544822) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 127558314950704) (lf 1892455) (lf 1892455)) (node (lf 17249050817) (lf 891803990382477350) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9740061028098481635332) (lf 3342663) (lf 1099005860212703280) (lf 9740061028098481635332)) (node (lf 128655344124075) (lf 16643981336) (lf 128655344124075) (lf 128655344124075)) (node (lf 63227757764691) (lf 9150548944137946316878) (lf 63227757764691) (lf 63227757764691)) (node (lf 16040943823) (lf 1044949475577888848) (lf 16040943823) (lf 16040943823))) (node (node (lf 82208726765350394861289480) (lf 3449251) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7852236851) (lf 8855446047466539712540) (lf 7852236851) (lf 7852236851)) (node (lf 103367511432038939215151126) (lf 1004393985764278284) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980628) (lf 8560226073697495678984) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48929945329673) (lf 756683905188560912) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107757) (lf 16107044908) (lf 8389107757) (lf 8389107757)) (node (lf 778319) (lf 1004406082137194534) (lf 778319) (lf 778319)) (node (lf 16980598973) (lf 8560054943508725055508) (lf 16980598973) (lf 16980598973))) (node (node (lf 2214830097) (lf 783712100156669976) (lf 2214830097) (lf 2214830097)) (node (lf 13893197963) (lf 9150666024534118629430) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 1098976173398679602) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 1062942977795948586) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 891810587452260400) (lf 1204359)) (node (lf 1867944) (lf 102258474057752) (lf 1867944) (lf 1867944)) (node (lf 1613965) (lf 8265096213702441074752) (lf 1613965) (lf 1613965)) (node (lf 1080992019110461608) (lf 972885278027612228) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624254603) (lf 3424597) (lf 9002983988851651575868) (lf 13624254603)) (node (lf 131403384971431) (lf 1135026961187029016) (lf 131403384971431) (lf 131403384971431)) (node (lf 8043744303020015894674) (lf 9150666044325327929434) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192074449) (lf 1099000919121363032) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5570224147) (lf 105557613084696) (lf 5570224147) (lf 5570224147)) (node (lf 4362526745) (lf 8855301938875533361192) (lf 4362526745) (lf 4362526745)) (node (lf 53332287332377) (lf 936825694683004940) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121131113) (lf 8560054939110678544396) (lf 8121131113) (lf 8121131113))) (node (node (lf 1286173) (lf 8264925050528321617936) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 100067235512366) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 909832139498405930) (lf 942187) (lf 942187)) (node (lf 2105595) (lf 8560136008302017871892) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1155205) (lf 3457325) (lf 936856480001851440) (lf 1155205)) (node (lf 1035927981531660455) (lf 954858784151683096) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 131405666967695) (lf 136353267253326) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224444023324234301610) (lf 1004418178912763974) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720901) (lf 3539297) (lf 8560262142076933308496) (lf 86321394720901)) (node (lf 35737416605737) (lf 95667980976156) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308436063486509076) (lf 860268901815189512) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7718199347) (lf 6936642379230459625480) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946361877) (lf 16107044931) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550665754) (lf 11677319212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136354476007638) (lf 81368088707092) (lf 136354476007638) (lf 136354476007638)) (node (lf 1153058410180968664) (lf 7453331359479384997900) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 103914386137229) (lf 8265006115321614434320) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 123156980039726) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 122608700391472) (lf 7852630117) (lf 7852630117)) (node (lf 8658067569) (lf 9002956945263654748180) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 945870276460675120) (lf 11208351879)) (node (lf 15637749927) (lf 12885426200) (lf 15637749927) (lf 15637749927)) (node (lf 1513271052884099088) (lf 138553095848026) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16980517101) (lf 1044946177043005514) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745222791) (lf 3309933) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 119857237147676) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704738771093) (lf 1004418174752014344) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121131093) (lf 945830694041813000) (lf 8121131093) (lf 8121131093))) (node (node (lf 3691175955) (lf 954842291477086224) (lf 3691175955) (lf 3691175955)) (node (lf 4094124061) (lf 12885426220) (lf 4094124061) (lf 4094124061)) (node (lf 16980386005) (lf 1044916484390510612) (lf 16980386005) (lf 16980386005)) (node (lf 2072701) (lf 8560262104693537964044) (lf 2072701) (lf 2072701))) (node (node (lf 1826977) (lf 9150539902853831098384) (lf 1826977) (lf 1826977)) (node (lf 1035941177349128326) (lf 113261912113206) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274535) (lf 129757338239024) (lf 7047274535) (lf 7047274535)) (node (lf 17248952545) (lf 1044926379994775590) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 92918464454789) (lf 3260747) (lf 8560172053591711318066) (lf 92918464454789)) (node (lf 33538393350187) (lf 1008919572671741976) (lf 33538393350187) (lf 33538393350187)) (node (lf 50033618214931) (lf 9298167932724164952142) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040714415) (lf 1062963868517261392) (lf 16040714415) (lf 16040714415))) (node (node (lf 114908697059469) (lf 3391869) (lf 114908697059469) (lf 114908697059469)) (node (lf 958485) (lf 9298275991627431346204) (lf 958485) (lf 958485)) (node (lf 135804250415303) (lf 76972189679628) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147447) (lf 8707908112678497615880) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 8855193839290336739344) (lf 1269787) (lf 1269787)) (node (lf 139101174472891) (lf 1008919572671741996) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827023) (lf 1004413778718703654) (lf 1827023) (lf 1827023)) (node (lf 17249050861) (lf 882786895388868628) (lf 17249050861) (lf 17249050861))) (node (node (lf 4362346521) (lf 10469212184) (lf 4362346521) (lf 4362346521)) (node (lf 1712331) (lf 116560715481146) (lf 1712331) (lf 1712331)) (node (lf 66528037642281) (lf 936852082962071612) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326217) (lf 7305757423382114566186) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 7969876238833885413418) (lf 155653)) (node (lf 10805813393) (lf 1116978477548142616) (lf 10805813393) (lf 10805813393)) (node (lf 13624713357) (lf 9150566947541339553850) (lf 13624713357) (lf 13624713357)) (node (lf 13282196226605860044840) (lf 891820491177246788) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 92368641532038) (lf 3178833) (lf 8707908135768241799218) (lf 92368641532038)) (node (lf 59926403964941) (lf 1008922871206674456) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438002440724053245970) (lf 9150566961834990714964) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695761) (lf 1044950569250971730) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817673) (lf 3383707) (lf 114909770817673) (lf 114909770817673)) (node (lf 135801968418983) (lf 1116985074618040360) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571222) (lf 1004406080392364044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 6936642381429482881036) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959644179) (lf 9664036880) (lf 3959644179) (lf 3959644179)) (node (lf 138551150198940) (lf 1117009263874179116) (lf 138551150198940) (lf 138551150198940)) (node (lf 12987084341976450596896) (lf 1062972118746890278) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 16980549821) (lf 1044916484390125588) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 872488965) (lf 3490079) (lf 1044932977064558640) (lf 872488965)) (node (lf 56628540203047) (lf 117653515894808) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535523139655) (lf 8855401031261475225664) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255283307) (lf 1062957277017636932) (lf 8255283307) (lf 8255283307))) (node (node (lf 1155085) (lf 3277145) (lf 8707800059272789360708) (lf 1155085)) (node (lf 1071961176664227982) (lf 1135039055815114776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972369477) (lf 122605479125012) (lf 48933972369477) (lf 48933972369477)) (node (lf 9445818464107210014928) (lf 1099005860212703327) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403094675) (lf 138546786885656) (lf 10403094675) (lf 10403094675)) (node (lf 532505) (lf 123156577386536) (lf 532505) (lf 532505)) (node (lf 103972048137830297584173080) (lf 1044940126306500620) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 136905775554777) (lf 891789696731316236) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10478020867438799962124) (lf 100065222246416) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 140750441922748) (lf 9150422825756193669166) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990885) (lf 1004421475568648234) (lf 1990885) (lf 1990885)) (node (lf 2056439) (lf 7969876226739257507860) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3211569) (lf 1098986069003108400) (lf 1105927)) (node (lf 3288670247) (lf 1135002771930857496) (lf 3288670247) (lf 3288670247)) (node (lf 8191291231262545068174) (lf 131955623329876) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792429613) (lf 1062958370959122502) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3154255887) (lf 3309923) (lf 9002984000946279481426) (lf 3154255887)) (node (lf 62125695672337) (lf 102265050841116) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916741) (lf 122604673695752) (lf 14295916741) (lf 14295916741)) (node (lf 16443662515) (lf 7969741112153366380552) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771907383428) (lf 1080981565829988387) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399583387) (lf 12214255660) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765570287405265141786) (lf 1004406080929234964) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8255332411) (lf 7674728317161321299980) (lf 8255332411) (lf 8255332411))) (node (node (lf 270363) (lf 116557896908816) (lf 270363) (lf 270363)) (node (lf 11953940565910645915652) (lf 8855392014166615818286) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 114362027737136) (lf 15638241477) (lf 15638241477)) (node (lf 8658034753) (lf 9003056024455457079316) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1122313) (lf 3227973) (lf 1044950569250865200) (lf 1122313)) (node (lf 32438747504683) (lf 1135012667535654936) (lf 32438747504683) (lf 32438747504683)) (node (lf 132505178595473) (lf 138554572243056) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584210991) (lf 1062972121162809418) (lf 7584210991) (lf 7584210991))) (node (node (lf 18143082815497) (lf 3457393) (lf 18143082815497) (lf 18143082815497)) (node (lf 133053122240658) (lf 8043708243428550230044) (lf 133053122240658) (lf 133053122240658)) (node (lf 9002984002601856041108) (lf 1062954524547579912) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028069) (lf 8560090965708674318344) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 6420169578360718196752) (lf 12282159239) (lf 12282159239)) (node (lf 4362575917) (lf 1080969471201902636) (lf 4362575917) (lf 4362575917)) (node (lf 1745053) (lf 1098959680724262932) (lf 1745053) (lf 1745053)) (node (lf 14020088513050675347516) (lf 9003074034455920082956) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1564823) (lf 8855446040869469945872) (lf 1564823) (lf 1564823)) (node (lf 50033081278475) (lf 136351656640566) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577798375) (lf 1004406082942500914) (lf 16577798375) (lf 16577798375)) (node (lf 3195139) (lf 7674728331454972461094) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 8707836073776157229098) (lf 155659)) (node (lf 15100813457) (lf 954855485616750616) (lf 15100813457) (lf 15100813457)) (node (lf 1712325) (lf 117660629778496) (lf 1712325) (lf 1712325)) (node (lf 136904835915945) (lf 909834883244310596) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 2885787659) (lf 3293521) (lf 8707746011679214305340) (lf 2885787659)) (node (lf 59927477723149) (lf 981902372551442456) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605092925651) (lf 9150666041026793046100) (lf 133605092925651) (lf 133605092925651)) (node (lf 111225898279995991999184944) (lf 1098993765584724050) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 936836693155233932) (lf 107212047581200) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1107989974220062870) (lf 8855220874082240544808) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332287348821) (lf 891817738975625228) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880247) (lf 9002677717688710758412) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 1116971880478507024) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 1117012562409111596) (lf 516155) (lf 516155)) (node (lf 9445746397715736690848) (lf 105014769352746) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 1056879) (lf 9002812830075578630164) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 909830483788398640) (lf 4630618117)) (node (lf 100617059377319) (lf 136347495268376) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197556239) (lf 9298239982621621616704) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040960235) (lf 1098986069003329604) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887580933094851559428) (lf 3318163) (lf 8707836088069808390212) (lf 9887580933094851559428)) (node (lf 62125695688749) (lf 9150341751067296202780) (lf 62125695688749) (lf 62125695688749)) (node (lf 46734814781461) (lf 122608834625599) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153054011731804368) (lf 5460866824533992112136) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161207443) (lf 1597484) (lf 14161207443) (lf 14161207443)) (node (lf 991257) (lf 7896161319033439420456) (lf 991257) (lf 991257)) (node (lf 136903762043093) (lf 1062926485121916940) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905641238745) (lf 1044912086343614476) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10537361557) (lf 8855274904083629555728) (lf 10537361557) (lf 10537361557)) (node (lf 581699) (lf 7896071250339426730030) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 1062972119015325738) (lf 1892547) (lf 1892547)) (node (lf 2023647) (lf 9002902902068126203924) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 1044943972181000240) (lf 4764803079)) (node (lf 7046766631) (lf 1080963973643681816) (lf 7046766631) (lf 7046766631)) (node (lf 1712209) (lf 123159664394326) (lf 1712209) (lf 1712209)) (node (lf 13429788191944845590572) (lf 936859785985917002) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5301985295) (lf 3211625) (lf 9003074085033454960744) (lf 5301985295)) (node (lf 62126769446929) (lf 7822284264148849655836) (lf 62126769446929) (lf 62126769446929)) (node (lf 117112149942421) (lf 882780300131205128) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315699) (lf 7969759126551875895304) (lf 16846315699) (lf 16846315699))) (node (node (lf 954848892909928580) (lf 79167790186512) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150619963546) (lf 1116992771199516716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16846119123) (lf 1004411578487455764) (lf 16846119123) (lf 16846119123)) (node (lf 16980599003) (lf 8560199054298754662412) (lf 16980599003) (lf 16980599003))) (node (node (lf 778267) (lf 131951059927056) (lf 778267) (lf 778267)) (node (lf 12027736550504854511682) (lf 9150666020136072118318) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547845) (lf 122610042732592) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 801731996492890150) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 79790579942186610048679940) (lf 3162439) (lf 1062968266563715120) (lf 79790579942186610048679940)) (node (lf 102816082649227) (lf 14630469656) (lf 102816082649227) (lf 102816082649227)) (node (lf 1080987069898670224) (lf 8265096221399022469198) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194343) (lf 1004418179583852624) (lf 16175194343) (lf 16175194343))) (node (node (lf 44533509398541) (lf 3539315) (lf 44533509398541) (lf 44533509398541)) (node (lf 417813) (lf 9298113862040845713436) (lf 417813) (lf 417813)) (node (lf 48934106587159) (lf 1099000913752653832) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135043461982863588) (lf 8707709954294892953608) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1677910025) (lf 8264843985735028801552) (lf 1677910025) (lf 1677910025)) (node (lf 68723839311917) (lf 14227767340) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 860285396503117862) (lf 794719) (lf 794719)) (node (lf 139105067245757) (lf 765693303735009300) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8191210140627507527822) (lf 9298275985030361579536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519691862294538) (lf 9150539923744552026166) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911015) (lf 936846585403932722) (lf 16040911015) (lf 16040911015)) (node (lf 3293443) (lf 882798990016774186) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 9003074050948594499626) (lf 1204357)) (node (lf 417827) (lf 1134999473395925016) (lf 417827) (lf 417827)) (node (lf 1712269) (lf 136352327729216) (lf 1712269) (lf 1712269)) (node (lf 136905372803241) (lf 1004417079266902084) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9597722763) (lf 3277139) (lf 8707800054874742849596) (lf 9597722763)) (node (lf 26941189349415) (lf 1008926169741606936) (lf 26941189349415) (lf 26941189349415)) (node (lf 120410953375891) (lf 9298167937122211463254) (lf 120410953375891) (lf 120410953375891)) (node (lf 111225898279994892218925104) (lf 1062968266563772504) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1543675923) (lf 13086588952) (lf 1543675923) (lf 1543675923)) (node (lf 450585) (lf 9150404808059149271080) (lf 450585) (lf 450585)) (node (lf 53332287348761) (lf 909804096918732812) (lf 53332287348761) (lf 53332287348761)) (node (lf 2039929) (lf 8707610877302113878028) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 7084333429808762830864) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 1117024657037197356) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 882810541734133802) (lf 942183) (lf 942183)) (node (lf 1007711) (lf 7674692292762348781588) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1122437) (lf 3244331) (lf 1098981670956531760) (lf 1122437)) (node (lf 127005875314855) (lf 864786790262095896) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405666967755) (lf 119860592590926) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 936857586962661446) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997286160605188) (lf 3473761) (lf 9003074065242245660740) (lf 9887652997286160605188)) (node (lf 35737416622097) (lf 1116978477548273692) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610133) (lf 860264503768612872) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679219) (lf 7969624018563054534664) (lf 7852679219) (lf 7852679219))) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120508441) (lf 9150593959243499175976) (lf 8120508441) (lf 8120508441)) (node (lf 123159866687700) (lf 860278798225293332) (lf 123159866687700) (lf 123159866687700)) (node (lf 1153058410315284696) (lf 9002812825677532119052) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10805813397) (lf 7822284257551779889168) (lf 10805813397) (lf 10805813397)) (node (lf 1630403) (lf 113261375242286) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 107756703440944) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 8707800032884510294036) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 972888576092618800) (lf 10134560903)) (node (lf 57727649128457) (lf 927843783054671896) (lf 57727649128457) (lf 57727649128457)) (node (lf 62128917192721) (lf 123159932829786) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484331) (lf 1004418179181199434) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892722831) (lf 3178861) (lf 13892722831) (lf 13892722831)) (node (lf 3959873587) (lf 113260167282716) (lf 3959873587) (lf 3959873587)) (node (lf 14564368533) (lf 909832137216704520) (lf 14564368533) (lf 14564368533)) (node (lf 68727597867123) (lf 891787497708060680) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1677910023) (lf 864770297587499024) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026797) (lf 954865381221548076) (lf 35738222026797) (lf 35738222026797)) (node (lf 2072795) (lf 1004417076045676564) (lf 2072795) (lf 2072795)) (node (lf 16846250203) (lf 9002947933666353479692) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 9150512881256066826256) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 105565330604086) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449944167) (lf 129749620351024) (lf 7449944167) (lf 7449944167)) (node (lf 17249018097) (lf 909818389160394790) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9740061028098951421958) (lf 3162443) (lf 1099008059235991600) (lf 9740061028098951421958)) (node (lf 128654538793098) (lf 16912449560) (lf 128654538793098) (lf 128654538793098)) (node (lf 63228026200147) (lf 8265123242996786741326) (lf 63228026200147) (lf 63228026200147)) (node (lf 16040943791) (lf 1044949469739343952) (lf 16040943791) (lf 16040943791))) (node (node (lf 82209907429036952849072140) (lf 3187075) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7852154901) (lf 9150593952646429409308) (lf 7852154901) (lf 7852154901)) (node (lf 119311441748167) (lf 860280996711710732) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982748884) (lf 8707800026287440527368) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5972893717) (lf 6420223621556246741008) (lf 5972893717) (lf 5972893717)) (node (lf 8389107741) (lf 16643981356) (lf 8389107741) (lf 8389107741)) (node (lf 1843423) (lf 882796792805621798) (lf 1843423) (lf 1843423)) (node (lf 141304224719085) (lf 9002776801278559600660) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 4362346525) (lf 819740897712504856) (lf 4362346525) (lf 4362346525)) (node (lf 129207314800843) (lf 105565599039546) (lf 129207314800843) (lf 129207314800843)) (node (lf 9076870068535266164902) (lf 1099000916571226162) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227913) (lf 1098971775351783466) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204363) (lf 3522845) (lf 909824986230177840) (lf 1204363)) (node (lf 15302197380) (lf 105557411594264) (lf 15302197380) (lf 15302197380)) (node (lf 15906414733) (lf 8855392024062220468288) (lf 15906414733) (lf 15906414733)) (node (lf 1117020816129425576) (lf 1004421477313478724) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11476787339) (lf 3424599) (lf 8707908141265799938108) (lf 11476787339)) (node (lf 131403384971407) (lf 1080987063388209176) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929188018558074372242) (lf 9150666047623862812768) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347177) (lf 1062977068226936936) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5570256915) (lf 286744) (lf 5570256915) (lf 5570256915)) (node (lf 8120705079) (lf 9150449844055423057960) (lf 8120705079) (lf 8120705079)) (node (lf 66526426865689) (lf 945832893937762316) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131097) (lf 8707628891700623392780) (lf 8121131097) (lf 8121131097))) (node (node (lf 33537050976269) (lf 8855220860888101011472) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575921) (lf 8855256906177794457646) (lf 4362575921) (lf 4362575921)) (node (lf 876611) (lf 936853737262678058) (lf 876611) (lf 876611)) (node (lf 2105591) (lf 8707709960891962720276) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 945863679390810160) (lf 13221601413)) (node (lf 1035923583082487942) (lf 981880382318559256) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131405532717255) (lf 138552290541646) (lf 131405532717255) (lf 131405532717255)) (node (lf 1941613) (lf 1004421477447696454) (lf 1941613) (lf 1941613))) (node (node (lf 9731940485) (lf 3162467) (lf 8707836094666878156880) (lf 9731940485)) (node (lf 26941055115281) (lf 8855220867485170778140) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564368595) (lf 1004384089891045384) (lf 14564368595) (lf 14564368595)) (node (lf 111830139851395719213236274) (lf 8559955857719852957704) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 46731190542357) (lf 1080977167783411747) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 1008901980485435436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136354476007636) (lf 105013292957716) (lf 136354476007636) (lf 136354476007636)) (node (lf 2056315) (lf 7674692288364302270476) (lf 2056315) (lf 2056315))) (node (node (lf 10537312397) (lf 8855301925681393827856) (lf 10537312397) (lf 10537312397)) (node (lf 1459221260487139394) (lf 131953073193006) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315693637) (lf 108864469516336) (lf 7315693637) (lf 7315693637)) (node (lf 8658067553) (lf 8560262109091584475156) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 972891874627551280) (lf 13355835527)) (node (lf 128104447402121) (lf 954868679756480536) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513271053890756624) (lf 131956428636256) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980484325) (lf 1044946171204460618) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706439) (lf 3342701) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 123155772080156) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443416773) (lf 1004421473286946824) (lf 16443416773) (lf 16443416773)) (node (lf 8389566549) (lf 972852292208689160) (lf 8389566549) (lf 8389566549))) (node (node (lf 5838921751) (lf 1008885487810838544) (lf 5838921751) (lf 5838921751)) (node (lf 8389107771) (lf 954868679756480556) (lf 8389107771) (lf 8389107771)) (node (lf 2072801) (lf 1044957719029415956) (lf 2072801) (lf 2072801)) (node (lf 68727329366077) (lf 8707836057283482812428) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269911) (lf 8855401004873196158992) (lf 1269911) (lf 1269911)) (node (lf 1035945575395639430) (lf 116560447045686) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 134148203733040) (lf 7449927719) (lf 7449927719)) (node (lf 17248952513) (lf 1062940778772693030) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 756683911430455428) (lf 3342667) (lf 8707746006181656166450) (lf 756683911430455428)) (node (lf 26941055131661) (lf 1080977167783411736) (lf 26941055131661) (lf 26941055131661)) (node (lf 63227757748243) (lf 8265105231896812109908) (lf 63227757748243) (lf 63227757748243)) (node (lf 8855513644349823500462) (lf 1062972121565462608) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114908697059465) (lf 3416479) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852236821) (lf 783718697226567720) (lf 7852236821) (lf 7852236821)) (node (lf 119311441649815) (lf 122604942131212) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986896983) (lf 9003056017858387312648) (lf 7986896983) (lf 7986896983))) (node (node (lf 1946378259) (lf 9150341744470226436112) (lf 1946378259) (lf 1946378259)) (node (lf 139100906021021) (lf 1080977167783411756) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 1004417077253636134) (lf 1843297) (lf 1843297)) (node (lf 141304224653501) (lf 891794094777827348) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509830169) (lf 927827290380009496) (lf 6509830169) (lf 6509830169)) (node (lf 15906513099) (lf 123157785346106) (lf 15906513099) (lf 15906513099)) (node (lf 13282196226605860044900) (lf 972880879981101116) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178765) (lf 8560136020396645777450) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 286725) (lf 3457297) (lf 9002920928561263624234) (lf 286725)) (node (lf 12953329821) (lf 1134992876326060056) (lf 12953329821) (lf 12953329821)) (node (lf 1941707) (lf 9150666026733141884986) (lf 1941707) (lf 1941707)) (node (lf 13282196226605860028456) (lf 891820484734795844) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 92368641532036) (lf 3211601) (lf 9003056040948131495986) (lf 92368641532036)) (node (lf 33538393350157) (lf 1080980466318344216) (lf 33538393350157) (lf 33538393350157)) (node (lf 102158438020455122562727954) (lf 8855446078252865290324) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129722695729) (lf 1044957723190165586) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 720655664502898824) (lf 3408255) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 855784546461073558) (lf 1134999473395957800) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002144061472918) (lf 882810539720867852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 7969660049559096819724) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 927820693310373904) (lf 6107389979) (lf 6107389979)) (node (lf 138551351550108) (lf 1135023662652096556) (lf 138551351550108) (lf 138551351550108)) (node (lf 106390194929471083827036192) (lf 1098983323579875366) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 16980484285) (lf 1062930883168043028) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 1062947375842476080) (lf 1409359877)) (node (lf 88859811120685952419553314) (lf 119852807585816) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 61028331806795) (lf 8855419045659984740416) (lf 61028331806795) (lf 61028331806795)) (node (lf 7315742795) (lf 1062957271447494724) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559947) (lf 3359067) (lf 7969939303522319876164) (lf 15944059559947)) (node (lf 26941189365801) (lf 1135043453861691416) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327403610195) (lf 122606687084582) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153054011731837160) (lf 1099005867393450088) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013707411) (lf 138546787147800) (lf 12013707411) (lf 12013707411)) (node (lf 991297) (lf 131952670539816) (lf 991297) (lf 991297)) (node (lf 12691900403601495457816) (lf 1044912086343999500) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 136905775456473) (lf 909804095509233676) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10478020865789331144716) (lf 8855256889685120040976) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1153027620231151776) (lf 105564793733166) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876163) (lf 1044940128319766570) (lf 1876163) (lf 1876163)) (node (lf 2056431) (lf 8560172037099036901396) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 909835981346619440) (lf 1006706695)) (node (lf 26940786663433) (lf 864791188308672536) (lf 26940786663433) (lf 26940786663433)) (node (lf 8781650092566125297806) (lf 136353669906516) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314408036) (lf 1062972120894373958) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5301739535) (lf 3342691) (lf 8707908156658962727000) (lf 5301739535)) (node (lf 35737416572945) (lf 7822257242551085383708) (lf 35737416572945) (lf 35737416572945)) (node (lf 16443416787) (lf 860285394489851912) (lf 16443416787) (lf 16443416787)) (node (lf 16577880275) (lf 8560036922513145774088) (lf 16577880275) (lf 16577880275))) (node (node (lf 954848892909928580) (lf 1117024657037197347) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393259) (lf 954863182198259756) (lf 138001394393259) (lf 138001394393259)) (node (lf 12765696389844703002650) (lf 882810540257738772) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8255135803) (lf 8560172032700990390284) (lf 8255135803) (lf 8255135803))) (node (node (lf 778273) (lf 117657408552976) (lf 778273) (lf 778273)) (node (lf 1026937276495052932) (lf 9150548926545760272430) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908965) (lf 122609505796144) (lf 1908965) (lf 1908965)) (node (lf 8657969249) (lf 9003074038853966594068) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13745036271623) (lf 3260741) (lf 1062964968028782640) (lf 13745036271623)) (node (lf 90068884478223274941366282) (lf 13825064984) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079633) (lf 138555109113976) (lf 16175079633) (lf 16175079633)) (node (lf 7449927727) (lf 1098989367538212938) (lf 7449927727) (lf 7449927727))) (node (node (lf 26939175837705) (lf 3482023) (lf 26939175837705) (lf 26939175837705)) (node (lf 133053390676114) (lf 8043735265026314502172) (lf 133053390676114) (lf 133053390676114)) (node (lf 1761367) (lf 1062924286098661384) (lf 1761367) (lf 1761367)) (node (lf 139104933028053) (lf 9002812823478508863496) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429642887) (lf 7084252365015470014480) (lf 14429642887) (lf 14429642887)) (node (lf 4362575901) (lf 1116998268757737516) (lf 4362575901) (lf 4362575901)) (node (lf 2072733) (lf 1099000914557960212) (lf 2072733) (lf 2072733)) (node (lf 14020102025498824900668) (lf 747678905225494548) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1826967) (lf 9150593946049359642640) (lf 1826967) (lf 1826967)) (node (lf 12175328519692063694914) (lf 138550679928886) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 15638257863) (lf 882810542271004722) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 8707836071577133973542) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 9002983978956046925866) (lf 77978150488493595035746308)) (node (lf 15101075617) (lf 963862685005709336) (lf 15101075617) (lf 15101075617)) (node (lf 15906513093) (lf 119859653066816) (lf 15906513093) (lf 15906513093)) (node (lf 136905372803301) (lf 1004413780731969604) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5033271307) (lf 3342673) (lf 8707755018878469062716) (lf 5033271307)) (node (lf 90673421238059478307651596) (lf 1008923970718318616) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 118211795902611) (lf 8265123247394833252438) (lf 118211795902611) (lf 118211795902611)) (node (lf 111225344864161882050265136) (lf 1099000918718709842) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 936836693155233928) (lf 1116999919636250640) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653868811560468630) (lf 9150368779262130241576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 891789698409218060) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781975) (lf 747674507178983436) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 1134986279256424464) (lf 14698127515) (lf 14698127515)) (node (lf 516151) (lf 1080987063388209196) (lf 516151) (lf 516151)) (node (lf 843877) (lf 122606955397162) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 7231970434992514236436) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 936852081955274800) (lf 4630683653)) (node (lf 96218610196615) (lf 138546786959384) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929465358) (lf 9298276011418640646208) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 1099000917779185732) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 9002983993249698086980) (lf 9887652990688889487364)) (node (lf 35737416622121) (lf 864776894657429532) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135158293) (lf 122609640030271) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011597586640) (lf 630578717843881992) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12013756563) (lf 131948911886371) (lf 12013756563) (lf 12013756563)) (node (lf 4362412057) (lf 8265096200508301541416) (lf 4362412057) (lf 4362412057)) (node (lf 136904298930391) (lf 1062972117002059788) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956185305) (lf 1062926485121531916) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 103914386186381) (lf 9150422809263519252496) (lf 103914386186381) (lf 103914386186381)) (node (lf 614467) (lf 8043645202929371578414) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1099000916034355242) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 9002920916466635718676) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764917767) (lf 3506491) (lf 1062958370958917680) (lf 4764917767)) (node (lf 57727112241161) (lf 1116992771199516696) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192783) (lf 131955757547606) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788193594314358828) (lf 936859779543466058) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731956875) (lf 3228009) (lf 9731956875) (lf 9731956875)) (node (lf 91882494582086001678942224) (lf 8265006121918684200988) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134704470319253) (lf 1004410478170505224) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 801715503818473480) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558702747780) (lf 783705503086870544) (lf 116558702747780) (lf 116558702747780)) (node (lf 9224227823600260169882) (lf 1135007169977434156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 909808494965243924) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 7969930265536739541004) (lf 16980598971) (lf 16980598971))) (node (node (lf 188431) (lf 136349106503696) (lf 188431) (lf 188431)) (node (lf 12027664488512300269574) (lf 9298239972726016966702) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2007269) (lf 127556167467056) (lf 2007269) (lf 2007269)) (node (lf 17249050865) (lf 846767993437683750) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9739988966106397196292) (lf 3211591) (lf 1098997064119550000) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 15033171992) (lf 129205167055019) (lf 129205167055019)) (node (lf 1728595) (lf 8855392031758801862734) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 972891875097378896) (lf 16175194319) (lf 16175194319))) (node (node (lf 44532435656713) (lf 3277173) (lf 44532435656713) (lf 44532435656713)) (node (lf 958515) (lf 8265105201110486532124) (lf 958515) (lf 958515)) (node (lf 48934106488855) (lf 666609717040283660) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135043461982863572) (lf 7674728314962298044424) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 48929945346057) (lf 8855139796094808195088) (lf 48929945346057) (lf 48929945346057)) (node (lf 68723839311901) (lf 14630469676) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 1004400584578973734) (lf 778331) (lf 778331)) (node (lf 16980599021) (lf 6936741465019331723284) (lf 16980599021) (lf 16980599021))) (node (node (lf 1318945) (lf 756690501989793816) (lf 1318945) (lf 1318945)) (node (lf 14698537163) (lf 8265105215404137693238) (lf 14698537163) (lf 14698537163)) (node (lf 16577781959) (lf 1044940128856637490) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 972870983906361386) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 846774590507466800) (lf 1597573)) (node (lf 15369314437) (lf 95660598984728) (lf 15369314437) (lf 15369314437)) (node (lf 15906513037) (lf 138551351017536) (lf 15906513037) (lf 15906513037)) (node (lf 1117024664621465828) (lf 945863680263340100) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10403029131) (lf 3342675) (lf 8560235109484052758588) (lf 10403029131)) (node (lf 91277957943850287122169870) (lf 1080983764853276696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605092909203) (lf 9150593986731289870426) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192107241) (lf 1062972122102333528) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422724115) (lf 107214061027352) (lf 3422724115) (lf 3422724115)) (node (lf 991287) (lf 105564391079976) (lf 991287) (lf 991287)) (node (lf 66526426882073) (lf 1004413776973873164) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621122665) (lf 765688905688498188) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698111115) (lf 95667175669776) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 1135043453861691436) (lf 1564855) (lf 1564855)) (node (lf 843843) (lf 1004410480452206634) (lf 843843) (lf 843843)) (node (lf 909407) (lf 7748479269057321205780) (lf 909407) (lf 909407)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 891820483057057840) (lf 13221568645)) (node (lf 100617059360903) (lf 11677319192) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967751) (lf 123159127523406) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250155) (lf 936857580520210502) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720907) (lf 3490145) (lf 9003074068540780544074) (lf 86321394720907)) (node (lf 62126769446959) (lf 1134992876326191132) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327135043605) (lf 630578720997998600) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896979) (lf 8707493781512778776584) (lf 7986896979) (lf 7986896979))) (node (node (lf 1220629) (lf 14362001443) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 9150666016837537234984) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570708) (lf 1004393986301149204) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1121531563521933528) (lf 7231970430594467725324) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 103914654638221) (lf 7896071233846752313360) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 116559910174766) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 107764957872176) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 9002947938064399990804) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 1044946171204288560) (lf 11208302727)) (node (lf 7046766601) (lf 954865381221548056) (lf 7046766601) (lf 7046766601)) (node (lf 1513271053890756686) (lf 131956025983066) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 139104396091621) (lf 972888576562495562) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222795) (lf 3195245) (lf 11745222795) (lf 11745222795)) (node (lf 7718002739) (lf 116558702215196) (lf 7718002739) (lf 7718002739)) (node (lf 134704738771141) (lf 936853734980976648) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867093) (lf 909801896485978120) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691192343) (lf 9663873040) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 1116994970222805036) (lf 35738222026781) (lf 35738222026781)) (node (lf 1794205) (lf 1004418175557320724) (lf 1794205) (lf 1794205)) (node (lf 16846250171) (lf 8560235083095773691916) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 8265096187314162008080) (lf 1319055) (lf 1319055)) (node (lf 1035945575865442498) (lf 8855301946572114755638) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7986815079) (lf 129755190755376) (lf 7986815079) (lf 7986815079)) (node (lf 17249018081) (lf 936839987327270950) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9740061028098951421956) (lf 3195211) (lf 8707709977384637136946) (lf 9740061028098951421956)) (node (lf 128655344099466) (lf 954876376337989656) (lf 128655344099466) (lf 128655344099466)) (node (lf 50033483997203) (lf 9298140911126400680014) (lf 50033483997203) (lf 50033483997203)) (node (lf 16040911055) (lf 1044957723055947856) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907429036952849072136) (lf 3219847) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 499733) (lf 9150666010240467468316) (lf 499733) (lf 499733)) (node (lf 135804250415315) (lf 1004396184787566604) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 9002947931467330224136) (lf 2023543) (lf 2023543))) (node (node (lf 5972893705) (lf 7084306408210998558736) (lf 5972893705) (lf 5972893705)) (node (lf 68723570745373) (lf 16912449580) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827035) (lf 1004410480183771174) (lf 1827035) (lf 1827035)) (node (lf 17249050869) (lf 801722100888240148) (lf 17249050869) (lf 17249050869))) (node (node (lf 6509830173) (lf 837755296490422296) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478159274122) (lf 7822284280641524072506) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 882808887433527356) (lf 1908841) (lf 1908841)) (node (lf 3260681) (lf 9002812842170206535722) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597587) (lf 3359007) (lf 936846584397054000) (lf 1597587)) (node (lf 15302197380) (lf 360472) (lf 15302197380) (lf 15302197380)) (node (lf 1941645) (lf 9150539929242110165056) (lf 1941645) (lf 1941645)) (node (lf 1117024664621465768) (lf 1044942878508122180) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 11476885643) (lf 3490135) (lf 9003056046445689634876) (lf 11476885643)) (node (lf 855780147877691534) (lf 1117015860944044056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 9298276029010826690656) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507057856721) (lf 1062977062656868447) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5570453523) (lf 113254932439064) (lf 5570453523) (lf 5570453523)) (node (lf 3691323417) (lf 9298023796645367906344) (lf 3691323417) (lf 3691323417)) (node (lf 66526963769369) (lf 1004418175020449804) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926621024345) (lf 801717702841729036) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 85835946946058649289785356) (lf 9150368766067990708240) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288176160) (lf 9150404811357684154414) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 106994141370981130044981282) (lf 936842187357421610) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105583) (lf 9002857866071852417044) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1220741) (lf 3457327) (lf 972885277557686320) (lf 1220741)) (node (lf 1035927981128999046) (lf 1008901980485435416) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 113813078204559) (lf 117661971955796) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930667) (lf 1044943978019749958) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10537279629) (lf 3195235) (lf 9002983999846767853648) (lf 10537279629)) (node (lf 62125695672361) (lf 9150368772665060474908) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530437) (lf 1004393985495842824) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577896691) (lf 8707529810309797806088) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704458261) (lf 1080980466318344227) (lf 5704458261) (lf 5704458261)) (node (lf 103916399648939) (lf 1080959575597105196) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 81370236190740) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 8560136003903971360780) (lf 8389615707) (lf 8389615707))) (node (node (lf 12684861589) (lf 9150449830861283524624) (lf 12684861589) (lf 12684861589)) (node (lf 1459212463387459588) (lf 136351119769646) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7852564549) (lf 122608834625584) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 8707836061681529323540) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 1044949469739221040) (lf 11208417415)) (node (lf 15637749897) (lf 1008911876090232856) (lf 15637749897) (lf 15637749897)) (node (lf 15101206735) (lf 136354475212896) (lf 15101206735) (lf 15101206735)) (node (lf 1135039063399416036) (lf 1044957722653294666) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892968591) (lf 3285391) (lf 13892968591) (lf 13892968591)) (node (lf 133603213598867) (lf 131951865233436) (lf 133603213598867) (lf 133603213598867)) (node (lf 14295802005) (lf 1044940126038065160) (lf 14295802005) (lf 14295802005)) (node (lf 112434676557187077582389332) (lf 1044909887320358920) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 84023517546404981246148614) (lf 1080943082922508304) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 33539064438813) (lf 963875879145439276) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843357) (lf 1062930883168428052) (lf 1843357) (lf 1843357)) (node (lf 114852675792889672658419772) (lf 9002983962463372509196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1269903) (lf 8265123208911926280208) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 119858981978166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 134153237332016) (lf 6912794663) (lf 6912794663)) (node (lf 17248821441) (lf 1098969576328527910) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 79174032212100) (lf 3359055) (lf 9002893911361545863218) (lf 79174032212100)) (node (lf 59926672416811) (lf 1117005965339246616) (lf 59926672416811) (lf 59926672416811)) (node (lf 63228026183699) (lf 8855401042256591503444) (lf 63228026183699) (lf 63228026183699)) (node (lf 1974385) (lf 1098992666073096272) (lf 1974385) (lf 1974385))) (node (node (lf 88520417976457) (lf 3506557) (lf 88520417976457) (lf 88520417976457)) (node (lf 1499191) (lf 864783491727196200) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 1004400582834143244) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896951) (lf 9003074032256896827400) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946378251) (lf 9297915697060171284496) (lf 1946378251) (lf 1946378251)) (node (lf 139101174472861) (lf 1117005965339246636) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010280529) (lf 1004418176765280294) (lf 70925010280529) (lf 70925010280529)) (node (lf 17249050813) (lf 936830091722620948) (lf 17249050813) (lf 17249050813))) (node (node (lf 4362346513) (lf 954848888546885656) (lf 4362346513) (lf 4362346513)) (node (lf 14027415693) (lf 131953878499386) (lf 14027415693) (lf 14027415693)) (node (lf 108807751488355205487820840) (lf 1044940129527726140) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195149) (lf 8707709972986590625834) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p29946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47de10383a6a14f194432b85b087bf018c2f983de9f73036c06b80209f4b45c461343c387560f0a7d1c2bd057e26f218fc31f094e12d42588fa2863f0c7c25784ab1f490c7e7dc84b7214d0c6618f83191627282c18d8b1286330cbc18c431f94b62f5418f8b16893b0ee424e51f58732034c88c51db806a476c8f9c5a1043947c62e0861ca3df1f0c28c8c2723db07dc8f5c8bb0346207642f881ca3c3080c8f051e98e9e0d222c3c56d0b0d0f1e01b83c6a3cf17a430e450f8a3a14642878a8ea3cb19b433585b0984f15b40fb8582984b30746128471184d42be2f48618a1533eac85784a921511276367849ca3c741147c484ad20d11276099849ca3c315b43e5858322c20e7a869c3b70c7216c21a5c395069501f601a805700f92a4654890d308e2324a8efc129093d47762bc85750a6d476e02b823ea3b315dc2bc84988be317c42f687b4a3af0ee4094849ca3ab1d3c1a5515b8f9e456a8e9c3b909390c66524831914b547462ec804d0c0601cc8e7c8d10ff322b43fc51cd876a179c1ed510f8bd208ea41ed10f1079472e0628298869b0e541a651c9872a1d3c1a651c78c72028413b51c58f721b643b042a587320a927a0c393040e0e8a78cc5cf04413c5e78b8f1d1e3209fc7a04f1da19e09ec78e4f179e2e3c841418f2e9fff0a1c7ff51c38b72180a8e0c97512ee0adc4bd51bf854246f633c86750b6146ee2748526877f0eac1df51b9842602341344831850a20c28dbcb9113ce02ac57a51b58a2e145462f51b382ee05c478343a98fbe0ea28d8c5b9078546be1858240a35b00fc0a251ab8f4a1e6c39c51a98f761d828d3c3950d821b141a751a5805a0f128d1c213012609a21e2c5bd078920c62de86290756084c046802d04d220c41e24869915a21a241ac5d1106946862e786eca33f00ec10c519d80760882872c4d30ddd203e428880e906b010c10e48078be6439237fc1410345056e22a82010f8e15b43328391018a0cdc45788b5120a239c40f883d1206201c4729199053203d407b86910d26098c2ed804b011a009431485b504d220dc41a88ad11e21fb4460882b001e167c115815b0dfe07443cc817b0e7a0d328cdc7df041e0e9a8ccc66507220ae4062829691c723ec47e88e286ff0dfc8cbc7d3074d465633286430d21464e2b687c708aa16128c8c20b074d463e1d585bd0781440e2dd9102a31b1d243e687b4a3170ed42bd857907bd45ae106916a8b1b1f7c2c641118126099a085c11103ae042a8c4c03f043d16362ba820f0b19461e09984a0a30b00a41e0806f23071fcc43151818b8e08728bfc029078145f62e3917b807608728bcc48f092a31aa8bbc57921d200840c481eca2eb241441e517383b207a408441a18ada16140d09171916245be47e88168e931d2c3a485b0a2db082c8b5c0d3021d45a61c987d90751459e1c983a8a2cb072c07a51638cca0acc34944478af6037c223516190b622de45c88b6a2bf1d1c0c3833aa2bb0e543ab915b8cd61ed28acc577072a1d643da51578d9e04cc172515581a6082c08351438b3e450c32651538bbe01441e945ad813e16b42d48279032200823f9c8f70fe502060808080a2a319c4355514f8376051239dc74f0f691cde39d879d0e6d453601280e9015d452e3f18860a2930cdc17351478b4e16841ed51458b3e450e46a88f5117945063438648a27f189c324513d8c520a14324513b806a01fa89cc243043144de1e0864d2263219446cc8f111b106de0db80ff018120c68988830a26b1c4c0b4830aa267169419f82e690eb21d4898c8f510c144be00c801300fd44b6080807ea25716fc01784b7078944a638981690a09449e0fb81d10b06207c48288ae901b237c406512583a222a447e8820a24721d447a87fca2431c8c39487b4a23f118488ec66f0d55446e0eb81d5054a1eac18651198ce20a920a7c5c7043505260a780150291021e04c80c0810b021c0088084a22f15d42c651158e4e1cbc3da464f80be08fa325c64f0b22192a357d10902891aa6354879f0d5d444e313864ca213049409181ec9053442441444478cf6111a151c399054544462bd867b089543f6004800321f920be2bd84468fdf1fbc41750f7a1ee20c2887c90511c121b647a88748fc71f8c436510d800e00042ed8228a21721b4884c8f51195441e47a8830a20b21bc43b51038eba193244ac0c1003a05123f5c7eb112944060048001119b17641e847e78fce2332437c7e710dd43fe2e88220a1fb189c1f550fb8c9a43e643a90f791ea235214fc399053d43d626c90f0a1e723d441450f187660f1a877c5db0c0543b645a90eb91ce201a874c16302ce0082873c16502c200821d3c393074d4396031823ea1c70de410383a697b3212c48288f8873f0e2c1cf4b15824e0b9237ac07900f60082079c0ab01e51bbe37a85a50ddd2c46588832706220c8c58a4b1196222f641898b1c96230c5c1958b10a1c34384523d0e3065a0c5c52350e3a1c22f6418a8a62a1c30c9c1888325149d3ffe145827d1ffd2a4628d85190a1a2a4286fc35917ed437609386c505c9436e2d582dd0481264e15b82cd1325436686c86890d0a40c286cd0330d16427286bd0d7204e1a2c84250d78d121a1481250d580b6017c0f650d3a1a614642878c8ea1a7325c2868c90a1a30eac25983bea19f0a3414482831e2d) (ReplayFast.packedGroup 6 0x4e492252a18c064a7e3f38862a4f30e5493c529da30a160a94dc1df021d4a6631c882ea52f17bc1ee44e389c643c2910c20324414a56093814aa527173c10d52918b4609d2947c5c723394a3601a88e78b960882471c6430f76238c473528b873e069440d885a846f031c07a418b846e0b6c01041898312062c37a5289817645da943c189031600828cbc20b232d4a168758810a507088c18648e191c21a42936c665018a22bc45a917521d623248cc926d01e9237640288dca503458c8c9527f84b6480a93ec70b0f6949ee334842ea4f31d4c1a592778d921ed293ac20724e71f741d352718cd20a5a937c03f1e3149b61428690a4d700fc11052698f3e0a92933c02d0165499602c807ea4c70dbc3df839ea4c31ef42c25163916a232487588af22ea0b2c062866522c6233412780f6a4bf098c8cc415b8572056a92ec7a706990cf60c087410679496e3198272a4b31efc92a52578fba1ab292ac39f0ec6494e4638854a4a3099419e5215a42a1a428cac7c7232a464a927c7e711ad493614f82a50cea09da925d0ed0b0d45462339150a493439c18652478eb2153a922c17d0345489e0fb8455058a02ac8c99227116a072c87580f4a48711541669220a43f198c90f522d873e48b407a42df8ea6064416f834ea48345bc410523f87ee108291ec76312032074480523b834a472c07a5239a32a16128b2d165034948de2e5821aa46b060c39f8548a44f07dc91352138e82239c332826511c245d44259213052d48ce05f810c8d2b04f40d1468f8d2a1e34347523183ea48be3e4839ea45b202442d483b81a60a8a148c39f052220ec42c522b8f960e7a914c035043d489e8c99225a2e20692911c0d3241548863e5839f22c2161290fc0c7085d48762e1861ca4372324349521983020692475c85d11d5485e01a9180a42b48342c3521383960cf2908c4710a8d483e2c2920d916e23a2905c6710545482633d82a2a40f19a414c51cba1d620628dfc7eb10cd238e4718762a363160c8cac763230b231c458517fa326456e87680f6a26f0e4c1d4512790d2207a88dc4d5029143463f688aea153081c8b34ff180a601540f64fa3801e207a30cc5c10c313c7606380f6952300d410c490b8f7a160a484c4ab1ef5241e7969071050a3fc2482c8c90d21240e33882a091fb04cc36782e691f70294085415b872a056a47bc56d224d23d61d591368a1f143c54848f3873246fa0d0c1f7034123c61d5918491df0c7c85448ed850e3c72473c7bb232903ce0f980f291cb0aec7d148df805246c23a5c74b22b523361c891ca878b0eac1e248b9875645fa088c62b022122b60ec911a91570eb446641b7806206da040c03101010a5e1c8829684d3084c134426b842609aa133c21304cd16162b68584879b0eb41e643d3875a0f4a115c2110455089e108822684530844114429987220a621f5c3af07d50ce61c6833887830eac1e0485f805e43421dec3ab077912161d88484879f0eb41e743d1875a0f42240c3b1090112261d8848889070ec424145458ade15122a4c56f0a9110be2b9842e9017217c405485d90be2172421c85f1085074645c81d0824322e4090481b9172206a441c8b91105214645c88aa901322e4404415f90a2057a424c8511091201642888048ff721443fd400f915a003a446c8ad1119200e45688029193239c472488191ce220241fc8e7107d20ee473883a913723cc44d489d91e62272463c8fd11f522a647e88a8913323f444c484d91fa213241cc8fd107122fe48288be8fdb24143f648a7920a229a43fc90510fd212e482884a918b237c47748a591be2292444c8f1111121e64788878908f23c4423480191e22002450c8f71141221e47b8886908b23dc422482591ea20923f0c8f50fc1224647a88908f33242c3cc48c3920e1e62460c9090f3122fe48187988d7b23b435e45e1919217822cfc8c30b3d22f6460859e904f22fc2cf4825917a167a411c8c70b3d207e462859e83a320940e8481190460742405c82703a11fb640f81d082bf20440af412190160482007c7ed001d1fa63f4800e8fcb1f9400747e18fc2003a40bc1f70ada161445888fd102e06040d188fb0e821d84457890510960bd419dc38d06750cf61c6833c8a8f15bc2a344f38ae213ca218c57308610fa61d783e887db0ebc1f643e7875e0f9a243c3b1090d160e2b685828b0315b42c051db84b2476a8f4c39523d10f1e1d983c680fb096403e43a9841e0ea28eac39523a9477e1dc91dea32708048c951a38c56468a8c3c6cf230d44ae1d5912aa28f01648a3515f871a457a8a9c3ad22a544661cc911885430e64150444b8af6112a1fbc3b707ed11162bd8444888715ec22144498af61122184c39706110c361cb830c861f0e5c1874499877212621a7c395069d0d261ca834889430ee4250449b8772126a1eec3b507b914262bc85088a0f15e428345058af21412183c397060d0c2e1cb830aa1c70e5487143db876a0f6a1ebc3b507ad0f661da83d8893f0ee424f45018af21402281c5790a050e961c983a487470e4c1d1454f8aee153a1efc3b507bd48162e5917aa3b30ee48ec52038b9e46221bfc20706fd44a62bc9128a26b0e5c89a52018b861bb2409c8f3102547fe094814c904320840e851fd805e0f0a44fc8b9113d47ee33886a6a3f308e411d801123e5)) (q (ReplayFast.packedGroup 6 0x8ea6f7c395072e0e64139937304e1379e6f38e1f0b7a3a742df8ea3072a0e4c9c78def05d64cdc6ff4de78b6616e42db8d478442379c01f82ed1a8d4cbe12c932e828f06fc0a352bb85724aec41e88cca7370b3415c8baaa73317243c086eaa72f152c24c5395809a01ca872c78121c94e4e2d786eca72301340b88072a71f0e541cb839905c60b842d59357803609026f3c395072e38ac9ab8de6a71b02340574057a6ee0e5c1cc85d30bb2090402b8cd084f30e541cc8639014209e29c5c6870c014ace9598602a71318a441253878c560faa9c2c0e701d237129c1c5b70e3247429c0c573019a07423f2c86f0fc94dfe4a8831d12a94df63f188aaa6f71ecc3d1844d0d5a07a42248d251a1a344c67c9379884a1a2c4e95377872e0e649bac5f300c609029b9c5a9003209029b8c17700e54dbe2ec83cca6db1a14324536b89ea4da602c83dca6cf023c05953658b1214d29b1c86907854d861cb839907262e641908a34a6bf1b0c375535d80864d6e2e890f0a6b3010c878525b872e0e4c5b3831b169935b61ca839924b534d6235810c96632cc46b68d349b0f16d48a04d6d872a0e5c17682fb1b0e35b49abc6c505c535c62e5919c966349bc6c38397072a2cc46b68d7126ae0e541c98380a6af49bc1cb8395166235b40df8d871ae30bcc6b85355811a02ca99ec04126794d4e2e290f0a6a3170c378534f8d861e04379534d8bb24d2e02683d2a69317648e1534789ea475a9a2c4f50bce0f729a1c6bb023e1212267c4cf268304a40a5533f8b9a135c1e3533d8b9a138a99dc04121e14ce62e683c6a66f1e0c1c153358b8a0f1a999c0350b9e087a998c015043d4cbe1cb839900ae08e295dc66525754cb61ae836917e94cae3e481ff059a48b2994d329265630dc22989caa657115422789c2a653273461c845118b9125e24b8508a4ef1f5430a86a68d9b1b3493b53278e821d8a992c1d7105d4c8e0ee854ea4f7033493d53218fd6167a98fc79d0f561a9a966c73f0f7a07dc930837525994b1e10080c7258e161a98ec04b005201cc8c183bea59f1ef4967531b8fae1cd298cc0cf01a2008298bc1810e820cea11bc20108a208da461c20b22d10cf61bb82650679213642688c2a62b46143b352f3a5e6318a989c44f15bd4c46285851f0a261404535530f83ee060c912d2250b054c36390871d21994c2e5379309a36a313297dd2fb14e54c1e3218766a60b05a428453038e7e48e2980d2ff18a2147c53552ff8a2614545394131826204b40f64a93954e144c54952fd8a36311a97dc51914d14be630886a8a5ef0e540c681eca5eb273c631845318754a6613a867325314bce2278c3aa5e302fc08552ef8cf6037c22452ed939e318c22a8c5ea5d7026497452a1a5420f02974c63304e948ae101922aa5cf317c972c9cf08a230ea470c18d23a9188645f88e08c3f187c2d08620a2cb07cc404881b22c94a060f984550f8e4a02971c0c703e61144970d26125bf43b407a5285a50a03d2868c56d0a2a05648688586a5bb012c11552c98cf64b2296dc63704ed4b6609d81f103454b5e39f8762a5770ae43484af7a576068a1d4caf70752305296ac161060d4b4614f826d21cd3ee616d8fb8a58f10bc471c88111690ea62b288e313d2276c3dd86dd07520de48cd89e70aae278c39f8bf112c10ea64d783a912c1301e16a915e87531d0436e87bb07262fc41d489e697e307f496848e391c60de41d148e38aca238a598c12705c129660b4850691c7459c3db83a307260ea43ad86ef180e238c59892bf25ae2964482831517e129664828a9e91c74b1c96b8a5925aa155c4828c0511c62f2a96ac45525aa322252cca9f08aa296296bcb85145a4b5636e813f037e3e22963c2b9058a2d02598c39307521d6c377923d25a64b543218b310dba41d4963841320c54b1e22a92c696632a241948b30a5ab28b41948b04a5a70b2c1628b04980f32746038aa3191a08043a086dd25a3146c967c583259b46143b05213818e03145e14a5994b2484c52152398f7a48e2965cfb905494b2606f82a4a58f11342298c79258b111c8e39208a32b22bc2c24af795c2273c57b919518c54b0e03f92c18036051295fc2c516e930163a0873f1809472e07b91cb034548f68b391b78f3a1e7c95651958eb648f437791b70aa22dd48ca873f18b1465605586430f7607cc8ca8763030623fc642881b028206a28cac7bb03e6190c0559194a57b24040d251b7a57a322436e91b717223cc4321841f20e94af61628b90a577206c427523d8ab2317a8cad23d03492e3692081a295ef2e3457b8971156a241632182c508aa1ef48c99195116a1e4c4824b8d971a273a958c5b907812e369588b8d18c54ae602585db1f454abe15c8b40971b489c22a875b255e1cfc5c685530dde2e1436e814102923eda957d1931162231c91387bd0ec21b745c292af0aa62e32957d227232622c40fb916f03064abc0d152b792021d8295ac1830a8d4ac6570844d0f7a07dc93088b1118e4ac44f4898d0c861d8c3b3873f0dba278c2a989daa5671f9c41352b1889a07dc93088b122de4ac45ca80ab035204ec55152ab845a0a8414f87ab25554ac69138b74a55f04ec51652ad845a0a94955c1e306194aa62f9806307b9482606f9208a54f0f04952c0af25472014435524584d2012c00788368273) (ReplayFast.packedGroup 6 0x4e7c3d981e90f4607647058cd508221a94660810f1b821ffe3ff8de6998f044411c805711a61054660c1e903b238442e8810f1b8a1ffc8bd48d3884a43f4882910084734cbc598411180ae2cc499781110472234c4e9c9d30052009468349d3999600b465a48d396624cbc9cf93770f661e8c207840322e61ab44698cdf23f232d2469d39f16624ddc0128d18847334ac0128ce48223000c9cf8b3126ee04442088405083a39e47308e9d1c861094880887110f20fac3158def1b550446598939f022200a465d411196624e7c9bb87b303d21e8c7028e1f1c4a102c20b844b1c1638442128cc10d5a1a2c61c4057a73e2cc49bb81110472090c02b89d3265e00ec66088d31996381470f8d4711a21fe466348d396624cbc9cf87b303d21e8c0ec8411083a1a9473c810f1d3a339434580f111a533066db841d1bad274e02b8239048604449cf8b3126ee274c997803b1b9e36f46db8cc30ba21044202804d08fa37146e088cb084a4df24e9c63d00ae08e4088939f16621ecc0f487a303b21a9c99787ff021e37bc2088e1f1b2a1a1c13f8b728fff1ecc3d1939f0c7a1a9c598932f05b21a1c3ff88d30c52189c99b8411080a39340788cd485b34e7c70f82d9080a396a3ffc03b16624cbc3d987a3273e18f4353824326ee16d434388d30ffe192446b87e71a8e1744208847d1c6a03c466847ff87320e4c3f9c2ab05822ec216cc7b316624ddc0f483e108961e8c9cf863d0d4e387c71f8cdf082239cc344842501e2274a02bc239048604449cf8b3126ee1ecc0f487a303b2330499781070d4e015c70f8e3f19be373c74e8d25009a039c14588d30d1239cc1fc8e5b04f3023c05787ff0fe601c202bc7b30f464e7c59886a703d20764997810704860b6402b86290c4e335c67a8d8d04f2370267ac6871951335e67a82791a2532a6598932f11a6039c0768ccb19ae0fe466a48d3872e0e4c4de8311134d0b663d987a3273e1a9c0f481d9020e2cc49bb83991c4a375c7218ce51a56176402680e700e21fd43fd880111a60b643458e7907f2398404780af055a265a16cc397072618144de831d134d015e598932f0486015c16c88d10ff2200c6548d991b6e330c02185d1009a01cc0b881771a7a43d46e54d998b6a2cc4343864904fe0a2c6f78cf499532cc4997937719a236f49d38d0d01ce0a2c9c68d9885b316d45988243273e4ddc6a382d90086174423e8dbd11571a1c145864888fb17641c4c5b50c02180c34387210e36372c9c78dde80af16d4598932f04864ddc1cb839311b6235c40187e705b2015c1c48dbd0bb237fc30143898b6a1a1c145812116624ddc6688d9901ce09e4057808f1c610b662da8cf91a1a1a1c090c5d90c01015e10988d70fce236c40187f911aa1f8c88385b516624cbc121937707120234142935504ce02bc8dc818100ae36f46548cc3075a17640269395104a1f84455860107a605c40b687450dfa11f416c81210cd21a0c46040578b6a090c1cb83930d0e0ad40738bd700ae0c5c2ff4cc182224dec9cf8b3126ee1ecc0f487a303b24cbc6b68d8d020e36546d38cc11b3233d4073840f080611246ce86ad26f2366a9bdc23902224e7c5989377265e4dec70f8e3f19be373c692840f08064e1413e808d1ce6396c9c684250c561ff443683eaa6f74e94201840f16624cbc12193a326f54e96598932f273e332c6db8d471a0e039c13e88d110064e329bdc1e903b2041c9cf8b3126ee4e9465a8d1999f23464078937aa74b1ecc9cf87a30d5a2cc49bb91f9270a01c43f887f50fc620049c6827d1b7a37146e0842511554e8e598932f03d207640839377274a100c9d4840f27454ea665a804d1a194e96665804d1c094e8e3d9939f0f462cc4356932f26ee47e402684191c0947e60f487b3089233446618cd719aa1a2c076842513a54706356810d0d1603b44e94e2ba20a0faa6f3c0f11bcd20de41b880326a908e611c8b309bcf0e641c9825523810446598932f07764e7c5988de70222337c6618057078221844358863220e20143f393a10c021a1c3458ce519ae35b41fe84171982335465a862b012609f405782b904cd04465988397073247e40888b3107764e7c6f388b926ee4e8c7158dbca747044459883bb273e379c45c88630fce21ac402937727464e9c9d28d98a74f37bc59853a5872e0e4c9d28dff0c0d4e9659893770d0e1a2c7218e3507fa105c7188d0d0126039c13e80aea747044459883bb273e379c45c88630fce21ac3fd8399072601342ec80710c020ae41668ba682232cc41dd939f1bce22e443288d910d61fec430910726ee38fc6e78def1b4e013410993a300e2039c0788d251ce6105c1ff8e9d1cb618a413f8111057219229d1cb3127430e5c1cc91f9848647e29cfcb31072e0e6412d910ea73b1b0c8e9538f89ae43c29b9cbd5064230529b0c72d0c2d4cde6ca82791c15496e01483c3230601c28f9c257005221ac43187fb0fce01cc19091c29c5717641cb839310c61f9c8e18dff8e2a43826a3d3771c0a17641218de70c061c6c71585cf1a8d331e3d187af009a4e540388cc71e321cca663c3970726331c92d832106662d0a663c39907260b041559361176508e61cb8399047200446ff4cbba3e6173c110932f007e32ec9c782ed198d47ce3d183970f5e0e4c751c73321c137fe1cb839923e6))) (q (q (ReplayFast.packedGroup 6 0x2a4e43a83c4951701648c54227896e12ac1138d5c9503132c7054a7f8376380253cc5790af6372a4ffd33b1ab913362668e049247010c110480d8aee15ec3c6c0a10c720fda2eec7850ad1152636282e68a1f03b46e9442da5e6317a065c0cb1d2610b426a84d323f113ae00c80c0885b032c74983b38aea15e429a40cb81960ecc71f87ad0a161e8406587390a1d0ece065850b0f421eb492987311aba143c113ce051d0d032e2858e250af215ec06583b309be1374262841b083210046ae8ea715323a1c6948ea11cbe20341d8847b09d200ac04786270b7639041ef83d707b2360c2e9804504223e8a065c5650a16032c7128cb30f4215ac3d682271d4e2a64398873f0f1a17743de8513140a248c0c181f706ea249c74384e509da13ac09b81a3102a229c3f688bf085a1522493c5790aee461c2648df1124b0bd46ae480d8af215dc23c86b51d0e461c6f845dd844e3a9c3d6850b0f421cc4065875b0aea43f2113ce230946032c7128cb30aea15e42b585770af613842638d5d1d0e046427484eb1c820f7c6c1880d10be2184435886710ca43cc40288a511b20dd44928a7b152a14a439f87b9238a23e445f86690bba0cac18b8226924b388c01785790aee15ec4928e5f07f6101c2048e7707ae3a8469485a90b7a0fdc0508da9050a18a49c684550c9124962bd857907be360c10881191c4600bc1d589251a52023c3f0804507b124962bd857907be360c1088e23075638943d887a10aee105420f8e770d4a0f5c75085d30b7a189c412847914f2113c54b480d805e050c406886710bd1e362ba857b14fd032e8dc87b10f4215ec5498d5d0f1a032c2b38925089a1a9449389ff028227f24ffc57514de113c53849278aea15ec5428a77089e2a1a492c0cb0ace1e345498d5d23723a842ba857b1cee0fec20a840d1cbe34a471186270056023c2de8e4307862a144ff8a7710d621940ce880511b2444c32392270cc639ca065c78d152635748dc8a8b0196390c73b8881881a388a3c6ca931aba46e47508e25196615d42b585770af6128c2b18565153624944938a811542281c0c181f72436137426384d31c463a1c749802f078a046427484ed10c203243f68811115e220406584310f1a1612065c575154215ec54087b10f42113422786a51549032606480cb0fc1486e54991f99aba0bec7534a938f4215d42bc87ad23f2158c26a84e115423a4c3988a92a3f338942bb8e051d0e495454d84711515143e71285750af215dc29b8e930a1e486a8dcd1f92372158c92ac567029147e68fc8d5ca4a73a9c71287a10aea1eb47498731096a486e5448513150929fe53d851314fd2a662ba8577152a38943d087ad1d261cc454c51f98832107c7118d292372158c2b387871c8638040ce89fea373104c73b841f03d615d40ed857b15022a84228810d12c51d7e929875ea2e7173c8ce51458026088254cc5131531441600883d8a1fb2a8436c8a9ea1f7459c87050f59c2237c2877c0cd24e13a7629a8e929cf3041c2364e738f8e02b468381f7051639866038584914322844314e5b88d61ab2726c1190d663e8a721c4b7095a3a9c71fce0b1d0d38c63e384552326301e90686928e8f1d1c4268c069c4b15e45354859a43621626f3c7150aea15e428f93089baf38c47128e311bce348c6948d3309621c646eb4e358af215dc35886b31a3e04a42504dd78b7238d46e288d110d2375c1e14e358486172c8c44e319a52379c678802f0b72348c25983c310c61f9c7188def1b8938c63908d229c4b17249354e1f8e2a14da702c5790aee38126f3cde71a51384609391ac9c171b0c8ec4e058252126a6ffc3b9230d379e6f38def848648da6f3cdd70b720f0443187e71b8a377e2ba85790e2a14ea6ebc02f19e2373e2e5926a9b9701641ec4dc58b7215e42bd93491a220f7c8778cf29b831ef43b34dbd8eb206641a64db78f7e1cfc92a47ff8c4e16f43ff4daba6262b526d3c7d50e711cee3e7873a9b3b16e4236867f1b370ef46ccd29f0c0136562dc8d8d8e4209343014d4784aa4e2a69ec051045134ae19f91c69a4b1f5439887ab0d4934668a2936c9a271c642904d0d81d202d2683c08f015d04761d8811d01161f820c7c18f0a9d33e629e87070a6933960478ce499eb176402683d099cb189c1f541118bb2044266fc629050a46e266bc5db25b933562ec860299a31c4c9824847811e189c87d83ea905708a416788471055332e2a591de998f07d49454cc38b921bca660c17300e532ee314864c996b17249a74ca9a386234443483bc966308ac9b1882c93a718a432447ff878611f6898864880db012c0b8806c87130a5459d42d98bb20134300807108a60f42088c04d022108e6342860083b3176402684250fc60f42088c42507a1015e9cf8b3100ae08e40888d25265e009466f411196624cbc02b823913a604440118b3126ee17440ec80251a1a176412b8cf90712233c46c8d990c52189c66b41d99662015c11c89d30ba232d49bb8cd10776044431e8023273e1ecc0f487a303b2041c3538cc327421a1c23e88cf11b236643138ca88473015c11c8029273e32ec59842398472044416c84090ffd0b669cf81e903b2387c208810f05b2373a3ffc239022218f49cf8b3126ee1ecc0f487a303b2332c6638e0519a210443528cc1021e1ffc6de4ccb8c7a) (ReplayFast.packedGroup 6 0x12ac5c149479b8602940f5857903b615dc728810d01da2142493c0cb0b6a109c37c892700824d6a493c627011e0ebc3d887a10c7a1a9c06585b50af20f0470c8ce31b761acc343914111aa21b441283ed127e11c44a246f98c4e023c2cec5750aee21ac4328805124d150e23e823905160a346d981bf0df111f606585b50472109c25184df09aa150c23e828b1b7637346e483c10e321acc01f886710c6086446287e704861b7c32186068a8716d42c9859d0c4e370c7078e590d0e469438c8a7f10c511f611c84df0946032c2da84270a8639546e18e0f07621a1c23e91a48a871eb436987a10472135439884df09461ec431e86a70196109c05281eb0aea076c2bd83af128e1ffc2a186850d0e019473c8dc6928f16d470c8ce31c3a36ec359871922821a1c46a89471049150e04785b507821ffc430886b10ca1a14343886d100a23646e48ce507da341c05991030a86031c0f991ca924f2364059864d033623e63ad85689157176c025824f045121464ec89e108e227723e0ce4707be36123b1c1bf0aea15dc27085dc8df3052411c46d58c6609da213c4c91c0908e66a88239084e35542128d55014a032c3d881eb0f42076c2bd91c11a81109e2138d4b005a032c2dc83c110ca23642098d610c4e22ac6a0447f842a209435d86b51aae131c6b34427881a032c3d887a10af6355421284191ac21a943428c38847335440658d4d1ba6109c6a582390832358211cc57b0af20f7c69b8a79197a012c1278025124e355c108808f075e36a42da862708fe232c11c840d1aa911fe3f0847f1049151e6d484dd09a2359c6ac86b30e324aca213cd511ba615ec2bc8d4d07be34dc108808f075e032c6d485b9005a109c1e088690df235843138547103e1d6c35891d91aae11d436a46f9805a16e41e0886b100a15d42bb86f90ad2066c20980ad1be2355237cc5b9005a0f0443187e71b5215ec2bc83df1a6e1d8c30187150f02359c38c91dd1ab1109e2b184268a8f219446c85b90c4e151c32344279aa200b406585b909460f0c43588051a9a0eec2bd857907be34dc04780a50aea109c6a286f91ac2108414680af0ffe038433f846c8df3218c3f38da9082635543b186f90c011d8e1248d408df31a2c6a044279aa200b406585b909460f0c430886d10d235346e9857b0af20f7c69b8211011e0ebc6d48e01103e0fac21386d59aa2032c2bd85791a9a0f7c69b82111b5200b42dc83c310d20ebc40f86b110ca236443187e70a8e191c2fe86d50e2a46846b345478d0e3502213c74306a2218c3f3886b100a00b42dc808f1b5232942ba85790ad635842098d55084e37bc30186010f821be422988c1117e02b442888f90306151c3b18479089e3252700c02d019616e425183c31ba63534311862707c635842098d5510c6221c2bc857b1be2116c33f865f0b420f5a6f8c0e91c01374e6a68dd31a96032c6f88e0194f232f26f8c02d0b7215ec2bc8d4d07be34dc6d4824f00960f046f3c86121e647cc1154dd394f232f405280cb0f6207ac3d081db0aee103420c8d550212358435280e90d0a27826d4c5790af6176c2ec8d371b3b0f7c6a64d5d88f60f2c3f04d2988a2031c100924b01ed338e2bc857b0bb61764659cd7707be382263cc2551b9931ce02685d90b7215d42bd8d9d01c2496a634c5790af636041ef8e3c971b15e42bd8d8b07be392a57ac5cb0cbd2a961d98e1c953718cc32f4a9984fa350253fc7e70bf913363628227824e0b9a065c4cd044e134c74980cb09c235740b98ce313ff173c47f49d7802a3c6247fc035044122062ba8579189a113c62744cd844e133471185cd13fe1334711822701964ce40b88ce2899b089c2668e4324de357228bc0510bbe0f42266c0cb0aea15e429a8c3f188614547494227899a089c20d8e22899b089c71184cd110223fc74987ad0f421cc428b84011cbd145e53c8e410196145c74384e913ae10942068e7693af15e42bd8de718e5145e06585790af613142068e77084a31c428b8c6891ff15d42bc84d10a69220647f8227110123fe47f8ce31a52089c71184cd019607ac0ed8e77021203a44eb84d109be3a4c0b98d5c93af1ec43d0857513ae113c20c86a513b1249e2bc8577098a249624d91d9003616ac8c548ff844e388c2068ce31a5207ac0ed857b1cee042407489c2899b3a9c2ba8579094613346ae84b51d3915fe3f4850f90f23392266c4a31d4e15d42bc84cd1d0e129c74e42279d4e143c25182268a1f143c0178d5d005a34a475382f914fe15fa287cea705f6143c6ae8ea70db223fc0df8e0105e637c4093803f0aca052a47fc0cb0aea15e40a4911b1d26145c28f85631929143e6ae8ea7124a1acc49385bf0786219c462886b100a218444883ab019632cc3d085750ad61eb42bd86df0a1e3a843ae8e01037e446c7498731235a044c09384851be2056428a821518f22bd406481f103062e322bfc2ef21e9143e6ae873f01961ec43d085750f5a18f4209850f1cee066c0f8818306ea446c0d18e930e62206c47f87630f7615fc3568c9c8a1f107c20984071a5239dc72f808f0a1e02b2493ca99124b3a1c75383b9124e15e42bb83b9230e37c4702892495333a9c2df83c310c222443598481090e04646ae8ea701961e843d687331532145474984d523b92a662ba85771902325c26a871d1d25)) (q (ReplayFast.packedGroup 6 0x11d645e881f11b221a432386d7077910ae2bc85770d661ad46ab8dff1a85109e239841f08e606f40a4842708e6032c3d887a10aea1eb42bd84d509c21cc420a86a508563a3c7418e6d0e3210b2215c47308561eb427087a109aa1cc406587b10af215ec20a86a508ea0f5c2d0926a88eb38e47238e4b1c7a1a1438c8c6288571eb427087a109aa1cc423981bd01961ec423a84f109d23a6c74b84150d4a39c421586850e2e318a215ce971962032c3d887a10aea15dc2bd86a51ce21a1456f8c3918ba315c0c1842b11ed11d600387b10f4215d42bc85770af6314456c8c33189631343e1818303421134352888088e7001c2398cf0837f06fc0a44473819611d469785b5084e347c1d881e70f421eb4239830d19e608442ed824d08f21ccc699871b1c6a11fc26f8d0b1b8a232c41284030c4e33dc4068d1688ff11e469984271a3e00fc23f8bed060233fc093814d037e0be4682447f89564d6c68544798ec6437468282eb19fd11ce2bd857907be344423a8d2f01961ec43d081db0f5a459c67e82530d4e1a1c239825924061ccc699871b166d11ce67e86870bb216d42138d1f076207ac2bc81db0aee32e4083804d1a8e232c3f183d309d211cc691840309aa33dc6128543101a0b0468b8627125e2092239c4271a3e15dc3598d3308f211cc2708c8288eb375c20c8d0a8807084c2da938883c30b941a740078196001c40681e107fa100c6e78d391aaa352c2dc802d078221ac4028a99271a03b46a041e1800e203406584750b6a07846d48d39042618a423f8d5909c6128c25e84d309a2355c6b38d4b076217e2271c80d1a7216d42008d4b005a16741e0447f83c211d400380cb09c6359c285880d1a7218a41098da90b6a0edc340847f098a355c1d887ff0a8d11fe25185790aee352c27283ab234a461c430847f1a851a064068d390b6a10046a5802d0b3a12c41e144e3800e20340f08d39019611d42da84cd1aae138c2008d4b005a12942ce83c289c713346ab83b1101a34e431482850b6a128c26e8d4b234a219446c936d07f63552266c4c71c15078606584750b6a001c40687c1084e078442880cb000e11d43e084cd09c620349378daf0b6a00b41e088630fce00fc406871907f6368434291390c0d138e06584750b6a00b400387c1099a0f0443288d910d6201443091070756078428587a10ad61eb42bb8213011a0a14314926f09c6337c05788f526aa19244128731071a0cdc602818106c607cc34086830bae068c40e879883c3109c2da880d0b361ac40f0802d0782218488387a90d661aec9378df51b5e049c8a48cde8f5316d401683c110ca23644068da3050a4db41fd8e6c899b109c40184cd124e3a0a266c6b324de249c74d41e1884e1ea40f08e190d661aec7178de90ec60d342664803884e16d4406880310a3365c6718e1904260a1431483b11a320fec70a4803901a21446d2880309aa1c548ee48518756109c2da82130c52249c741926f1d3612ac8d28861104a176c2ec8c688b3b18a4142808d005a1672401c5b51b4a1354401926f1b5d20ae94f91c29007109c6d183ab0aea15dc25591a510ce231436f875b0eba15a40df8d928bf31acc89391a489c718a410985b507560f044308865104a23642fc864888fb00948e844758196358401f84750b6616e42db8e2909c63aaa23ac0cb08ea001c4068dad08fa000401680251c5233a41fc8e7d106a090c12c8ddb1b0a09f4076868b052a20aa23ec0cb000e358423e83c11c521f062e8926a88fb218c3f3847d07f239f43e087ff848620d23e0c4750c021a2c6ed447d9ac211f471488630fce11d423b88030c06377c74b4477807e44e223ac5790af6176c2ec87c0875321ac402938c8473196c1c340b38aea15dc2b4819b016500260938144800f08e41d48dcf01961ec43d086a7004a00b4011842708ee001c72a8e1919b629e42068e3b11a639b2003c7ff0b6a00b40048003000e15e47078dbb19c6189c343828b22822354436882507da1acc23c84751c5e138463f47ff89be008c9ad45438af215dc42844779c52137c9ad43a98472109c06587b10f421eb423b85430da61ffc6ed86a71cca3a2c35988db124e3a5c3988719094e0ea471484df081a32343458e7c87531c640478ddb0b6e076c1e1886b10ce218c40288c50fce02bc05986df100603841ba82c70751249e26a83b291b700fc2138e8b0b6e0a1c70181bf044208642e882431c5212ac1e188630fce200c88d8e96900715e42bd871923864d242ed87c08fff373c11c47e9884a145a37cd2a30165150e11c84771b9e11f69378eaa88f716e407392a688ef08e406587b10f4218f4353847d08ee128c26f84e11cd2378c717868705161ffa23bc4270a8611ec23b868724de378a23dc6270b6a15d42bd8dc90516450446d88031a0e0384076846d1cd911de01f84771e32378a23bc627011e0ebc2da85750af215dc14591410df2235446d88d910da200c67283ed1a0e02cc07680e7033615a43ad8477078624fc63f847908f635748a187e90ba6338c022918b081a38e223bc5b50af211c423b8475128a1fa48a180450ba6176c2ec918b171a334c6bc82592405150e21387a10af2076c2bb8e551b8639a43438763074e37e41ce8c2488fb1ec43d0863d0d4e032c11c842708fa150c4938e551b861a1c4a3840d1c1e) (ReplayFast.packedGroup 6 0x50c62642d98fc600bc23f85b909c6044c66e83cb18e60b6473843cb89c631e20a1c1fd0792165c2b587ad262205cc28a85fd19b6328c1e684850cc6113c3e386b70d7222fc8ca40c989c6044c2fb83eb08fe16e401783c310d61fec40788610f4215d42bc87ad0aee15ec5358a6d14ce29bc48e84cd01920464741873925fd03261e583ad0ad6050c06487e103ee060c1f2842919623374741939500de13c412a8451014e4a12214c56b09de13a465791250a890fae27181130af238742a183d3199e05cc53584e9099a38621e9c59d009d0ece36286ec822f00c489640b38f864c3a027c5f7084e0fac0598d8b009e1ac408b87150b9e1bc208bc3b31aee16e423f811307d617dc2fc83c310c61f9c9a481e70f5a0c341898bdc809f11fc1d98d770bee17e42dc83c3022e0fac435880f0aea15dc027814303360f4c2b4404f87d611fc08983b31aee17dc2fc85b90786218c3f3804f1b02477438a832926910f4e3ad847f076635dc2fb85f90b720f0c43080b31b16219446c84a90f0a1e046bd8d731b0a0dc488940b387d611fc1d98d770bee17e42dc83c310ce23141e98d7f009e36042ba85790d6602cc3ad8e1f0dbd02ce2cb83d31afe0ecc6bb85b907d61acc23f85f70bf20f0c43187e710d620140278d810aea15dc17e8d73085235ec2b4819b038233cc04780ad23ba02cc38a85fd058a35aa214c47f02260ecc6bb85f70bf216e41e18861075a165c2bb857b101a35a41098403104a361431185cb08510fae2a38d8508fe044c1d98d770bee17e42dc83c310c20f4c6bf804f1b02134c6c586b3095235ec43687b103d6107c2098cf31afa0bf404784251ae60fac311862b1ad2166415282728b330cfc17a8d6e8a8f0f4c6bf847f02260ecc6bb85f70bf216e41e18861009e36042698d8b0d6612a46bd83ad0b2e189c20188251ad208546b785630aca0bf46b9833f070912a608983ad0b2e20342038d6908063612214d14507ed0ece0278d8109a2013c1d98d8087a7013c6c085790aee0ee48c38d6f07a613042a343d38af215dc1dc91871ade382c2a3404f82261e842ba85790f5a17dc285804f1aee109c23f84a9197e05cc5378a6914d613a497f8d7f09961cc2027c5f7084e17dc2fc85b90226329c1d685970aea15e42b5857b08fe0f0c430886b10ce1f8c448880f114a045c2cc8d7f09d212142418937186631341e986b70e860324027842902761ea2214c14323761c7c0c181f703a21fb446088af085216122ccc5790aee0ee48c384cd0b31045e2bc85770232045c6bf8dff1add1ea608985790bee1ea461f856515b11ea628587a10aea1eb427491b51afe133439845f9805e109a2cccd6f0a8f0bd46c544a9806e11fc089850b0f4215e43d685f70a8e1cc42548c4718a213142748d7e8a8f173426e90f08953362c38c8d8088ff11e42fb84a90946151c71784b508fe38722a3c4a3096e12cc23f8e9a895312a423c84a30226382c70c8d7f0b7200bc2598e830b3a151c66d44a988f2128c25684a91549151e8ee825702e21c548e844a1804e4e4223fc7a10aea15e43d687330a6d11e6251935c8227044c2dc85990b66248a089c11307c7010c87f41138bee109c2fc83e309a61b4c2cc83ab07c6128c250847f11be218c3f3886b101e17dc2138113004e165c2ba85790aee15ec634817314d6299c5378a6d02864bfc28986e70bfa29d422792cc87c717dc21383e326ba200c2cc43e3a6ba17dc21384a108fe166442883ab094211fc46f88630fce0f8c2cb85750af214dc38a91c304aa36fa1f1c5790af644142fb842707c62e342e7881f0f52151c1d884a108fe43c42cc88df10c61f9c44086f10b5611e2440c4a108fe165c38a825723852146634817314d1207e3d48547095a4d642cc43e38f52151c2fb8427095e1ea42a3857b0af20f7c250847f07c609546b547a98af215dc49243e38aea15e41d883e30e2a1c642998c6887c70ed440f86d30af615e41ef87a10f5a17dc1f183b30e610f8e2cb86030af631c42bb8c851282128423f859711962344412886907c6237c6bd84010b3315e42bd8cb28227046408b81130a8e1b3c2cc44a194f21ea2089c5790aee044c08c84a10a8d207e2bc85770d661ad42a391870b311ea66bc87a90b42207612c92288f5317dc5458d790f52109a2cbc5f70ba6176c2ec859708fe2a2c21385db0bb2165c23f8d790f5316742fcc2fb1719167612c93328b2f165c28587a10f5a17dc39c81770b3916662bc857b0bf1165e2fb84270bb2176c40e8b8d18d2134c0b885d90bb620745c6825718d2207c67180290f52163c2cb85990aea15dc2bd8e0b23ba151c38a84ad02320f0c5428a771506218443588630192203c3fd87e7028601cc303818300921f1c47b481f8bb2176c2ba8579103a2e3426b8534903b17dc17d8426900712dc2568b8d1c16151a3d4c5790af632b41ef8ca68e2f04dc213468190ca236432345f99bd60f7c6b7459d8e4229ca2a3c5790af635fc1ef8e3a8a8717dc21344e38aea15e4269853488ff15e42bd8cd307be32fa23cc5790af60f5a23ad0f30fe111ce04c827488571fec439442788e600ec78c84271ace109c21580cb0b6e36a423987b10f42102420d841f082a35446a58d610d4a35541d786270d0a11e4413847514fd11e62bc857b042224f469b84251b39)))) (q (q (q (ReplayFast.packedGroup 6 0x10d67b18f0905ea3cca164c435056e0b2457e443595fe0acc59c422799ae171c2e7897f0f3e1eac23d8733044e2e541968a2a844f171c2e787ab219a169c2d285a30b42367410b889505de0bec8428fc3024e089c98c82e522660d048a7881f25560514010867d040a028c21a810c912b171c2e790cd0f561e7c3998d9d042e169444a8f61131e459c0ea8b15061a09646c08efb01ce0cb44a64b1585de0bec8428b151f85263e6bc8327131d225686688951b2d367610c803f1b2f0bec7e14d9583c6041a23dc47b16e5364e8e7807088f7171c2e7897f0f3e1eac399847b138236165ba8d83864e2d6a6bdc22d21c12706105916688f7171c2e787ab0f3e1ccc4e08d7b22ce075423d8259061a35fe6bb8b450642287a6bbcd7f145935ce2ed8cb088f71e7c2e885cf0b8e35cc4e087ab0e661a2c4928d811aee0fec38d847a9b0335a4516822d1aff0c545a64d7b8b9e171c3d5879f0e661a2c616867b1af24c346bb8d7b1afb1c6c8654d7b8b1211b223dd0b51eca3bfc23d90b69af32d9c166898c93831eac3cf8733138135de38d90c29ae71a2c01d88950b9e105486182fb1f6935be15c8b3a9ad34abc4c64d4788c6043a44ac1bb112934ce00e80c0931f2d9c36c86db131e158c5ae4d0d96760adc5ad4c2d985a0ae415b8982985b2ce4166898095f302fc1c3498f96d20b344c749c196020b2c2fd898c92ff2be46998d0d04fe0a24145879f074a168c3d387ab0b9e171c3c48733213e3cfc7fe809904ea0a6c4bf8d2f185925fe144828b1e7e0e9434482c3058a190c4bf9093138204044924d0d95f234346994d39845a0c32686c79f074a1e9c3d585cf0b8e1e243998d391a1a2d9269cc79f0b9e1eac2e387331a720e941ce8b67065a287269cc3a51a722da41938b969a73173c2e3909f0d1217442d2863f1a8e0b3469c4d47a126427c20a8f3f07f64244047908b005a351c68387fd100a21b443583ed14fe14fc25184ab23be425a6b0c13f156502d60738984816302d400180b09aab00a46aa4d5d85820af458d497f85860b1432182bf12fe464458f4b7d88a22df26abcd5713060b244b94d5785960b3457f4d5580e235468c188b89a9b081405f81069a972c1c165898e9a8f427c8458f9b212600bc895886b082a0fec4028f3f1a0e4242699caf91a66173c2e382f92199351619a8a1c9a87034c14f4d398db22d9a699c5c721392be62e78af90bee1eac3cf87330d0e0e946918d2f864e0c945514d2398560cb45304c2d985a1b646154d1f96362cdc1998a129a230ad459f4d0d864e2e5257cc5cf1a1a1e7c3d38789074a344457c82c306e70dcc60b4d1985f24052688c5f70f561e7c39983a50b4e16943d390a10e36094c688821705de0bec83b8f9d024e089c172881f004206541a6826d1a2e30ac1548bcc9a2f0b0c1568bb29a232cdc1618b1c9a1b17dc3d5879f0b9e1ccc3d38789074a34345accb5b06d22dda5a8c29b0cf90d761ae836906a62d621aecb5106ba2da2686d0a10e362d9c1928a2c9a17074c0ef810688eb00a402588ab08ea01c2682c68b16e533de02c83da99e7471c2104af986e60dc41b28af923ee30b2674c02d19c736641e04cdb886e220266bc68716e5334e01f821888f7023c23d4ccf840a041a65fc2c916b532e61638b64996b006413a4cb3813e09d223dc02d08f532c62dc92a0995f07f48684cad858a49b2653c1ff245923d62de88f480db092c0364ca5805a0f02651c0251a19324e2da8d46990b11449634c7f8cca4aea63cc7bb260d2fc63de8bf0902f0d7440b4c73896224fa469c5e311a510a6100842898e316e48fe473b872a1cea637c5db1b2931a601683c298a316f48894c0587224e025f6c51f25f92e361bb9226970708049214941850a2502575c4c719692b663ee9166903f059440f4aa5849e335a24bc70b092d2a661b193169517130c9a34a8383ea498a540c1f724c129fe1d591a491bf0eac46f404f809e360a53cc1d303be043252ec38314b30e1c0c6834e93c3005c8f249dd8b7222e24a3c5d1233925163438b02928302343148266927f16fc1e14147807e051a49ed109029924de019814a925f1c4c52c49278bc617943da49258b8e0982491c099012a0a8a48ec58511c610c246dc06107b1234e31685c10b6123062b28557093d22062f583da90a301740f6481f84660c32406c80d101f203c07480f11e55203e75a80ed1db9203682e88039de2039c7a747a9858a0b345ad47438bb608a238fc25f242d17e636682e68b3315ec06a81ec8aef07d40ff81fb1291151e2b6857119251516502813f15d5150e2a18141027629722a1c9f9027e2b32278c1f903fa279a277cd710d51138e33985b089531e9c41744298572031422a92df23250fae06384530cc610c21f2c09904ed0f4e0c180c8879707dc0d140c983ee0692003c1130bee138c06483cb07a6348c003847f0f621e842bd85f709ba100420c840d1cb23a5c35283e51ce10f4e1e580c91502044c3d887a10af617dc1e98d1f000e13742008419081a11fc72a8e8b0d4a39b41f2c4250d0a31ba1e9c5f7022603242748579084e11fc26e8c3e8797106c064c5f7084e0f4c06442d9859603da0a1cc3f0a2a310a064c4cd0192044c1f5847f0b7200bc1e188630fce21ac3fd886111221f8c2ba857905b205cc66d84e90232) (ReplayFast.packedGroup 6 0x375c5114e8b9ac2288c0a089f09d0f089c10d4e83a1d2141a28cc51d0a3228a273ec7850ddd39e673c82a91cd139e65d382ab136139de4c682b5168139ce59d82b5130939b60938e6c9ce3196471d4e6d89aa051a734c99705822e9a426c2d5109922ae45585809ccb11bc2a74b038a0e2c0c2804e59813a09d271dc46b0d512c7663386db18912c3e3b089010345089e71d82270cb2171c35442a7961e0aec1538bb2961f2c3c1548b1c9c97392c15d82a7174d392e58582a9162d38ee71d846b044d38ee7258e3b044e26143388e589cbf253c15489549cb326c415489969ca304f40d34e4b9c76089c3388e4b16b60ad459d4e4b85820aac5d34e3f867e09ca71dce3f12ae38ec71f82270c220cb44e785cf1c1d38fe1138e3b0c22394471f4e41827638e271fce410556089c3388a37044e38ec3088e4b1c820aac3388bbb0f3e42a41138e3b0c22390433881f905562aec055813b1c722f0471f8e55865a2efa720c2271c7618447208e51889a19643544e4b8cb2391e23386a89c872d5c0c091eb0b01390650f8e3b0f3e39048548ab09c83089c30886590d52119c5b88e4116ee0cb471f8b749c8304ec0fc879f0f560dd44be80e7065a07245ba850b0e7138fe3728e0e9c7b265c15389789c77089c3388e3b1c7a0af415389969c7b38ec11389790ce20aac5854e3b96022614113867105622cea0e4c13b06ea2a0445988b1102645bc0bc81c9079538e61ba897c9c6b07c43dc851f1b834a746e04e29960a26341588b409c4b1f0c36c8e249c3f0dc470f4e2595020dd498a4e238132493270fc6d9160d387609d813f15d1358609d8d608e8f0e3c3a34e19a3da16124c3c455130d38565098b94930f113c4c348aba2e2032244ac895057f0afc4554e0f8f3e1eac3994e0b855a0b144cf4e09855a0b144c8498f931e381615682c5132d2cf670282c505722cf2702c99b055a2622688d2bf139d151609d8544985b08149194b3f94c20b044af4b0988e213ca426c84d06712c0e0b1849e86bf07dc1af92188fe71f1c2c342278b96089a164c7f3185a262c6888b64855f2c0c58482c916ca0abc59f4e03961a38066868b729bf3059c1204df59bd629c26f8cdf1055a0b0c51a4df194c20aa45204deb8586296a6f1c04d1b2604826efc0bd21cd376e28f8c149baf146c28f8b849ba704bc0f64dc38a7a122c29d4d97919643cc65c4d5782d20c3269ec0f11309345e1d29167040e0e123d4ccd70f5132e62ef8d3c8f531ea45b9447b88f62dca581cb0905922c0a0e2c183257a4b5a0d4c55d070d069e0d381c5035131e60a091ee960f2a048c28c7892fb2a048b881a8915722ac580494b91ca355c5818cb91315205e3de8816886b0f6c06d829e844f089c4a5897d086a1e7c8b381d513821eac2e785c704b21ccc186897f92f60b145f9443592fa252c113897f0f3e1eac2e785c7006a096439990e11a2e10d45834d2f982a0b0c6314d238a7a14ec25e8508960f169c2d287ab115a0c346cb8b0706112f366978dd2969b304c5f1831b14e12cde0c886f48ab7156c0e0838692fb252c113879f169a2c6a4a5c2270f3e348c4e0894b0b8e24943cf87ab0b9e1ccc4be8bf3045a370a509cbcd055627a24bec2c5055a25ec116899f065a253a4bdc97b065a0c5c4a8497b93520c544b0494b8b8e348c3cf89c10f56173c399894b12f60af4509832d166d25ee4bd89e9066a257a4a5c2c5057e25f4196894a9a47348c58d4dd398560c5c5eb4dc39b46370c155832d13d1370e1968bcc9b53259409d894e97e72fcc1968a4d862e29325f9cbf3062a2a8a6d2c957065a273a691c5c71b491fce3f982c3058a0ab44ca4d179a460b0c1568d169b4b173c4928da5045a2c32691cd2305520c9c5e64da58f561e7c7514d179a2e0cb451a4d79866a29826b7c53b0ab214e266bcda91add06be04b81ae92ef07f498149759b4a0b1415682bf12e9239666b88e505860b144bb4b0d9af20b0c1568ba696132c3416182ad057e2c226b4cd69164e0a9c5de4d69855a0afc5854b1b9b76370a586cd6916360aa45864dc580c608f26e1cb270576304a6dfd18300ed36ee15f82c3162d36be5388c630a3e3172455c2c512f1026606b80989053176c45588290c0136b60258d549b530b1416189b0886b077c21a829e9b4b36944bd82a71339369615582bd1619368e4af82ab1481368603084fd07b936764e682ab1779365e6cb81e325a1365e3d987b10f5607b47dc830e9b032fb497d4d7998260aa45de47f38fe626f4154899c9adf27341608c129ad30aec1538bb09abb273415e8b2699af3574472897a997f335c65f4d4b8a3e02ca69cd0bb0d0e42f266bc68b0d123f0a65fcfb50d0e3eca5a6c9c101092c563e181fd0a3e161a275c01109d52c1e0b082e695fb2bf45a6831116cd25ce5ad8325143d06be0d780c08f531ea44c2489596020b2c4c2447b997e2c0221ac345013e4932113cb73044e171c2e7897f0b4a1e7c3d58733160e459c4e081d5086a11ec196894d0572285c18b8d39143111ee6b48a2d062a34e45a644358432467c23d8015007e00d444a8435065625ca583cd830b8e173c3d5879f0e662dd257ec317064e2d0a4c7cd6f1309026604c829e912b3bf475e86d905ea352c772837b05cd10d616580e71ec610d436c82e706f62c1a23dd2d31319)) (q (ReplayFast.packedGroup 6 0x4c2a4b1ceab1d05254e0ea8a189263297c0f88ace85bf1b1416f484d9822213462e491795be0adc55d490f988a0adc5db490d83ee25f244ac5c11dfd19f62d1867c909f16f46aa435f8f661e9c3d8879f06bd213615b8bba8e8f1b148d046fb912a3572278cf5f04fa403a248c05d07b50f4e58582ab1c790e3631a827486c3027c0f6435f8be2090215fc1f71c7109967498240819307bc06482bf04ca0ab451b4265819229c41328e86854f074c94d40c9854e07bc15f8b0d1dfa0322153c32d03de032415f879f04ca270415342df9d42139200fc01f05be479219ecbed18bd0996064846b04c90ce67b9871b1ee9099606482270442467403d810a830f0754498417b8e820d845f840c9857e07bc113818705aa032415582ad12c224344af91e504ca05ec2ae895c82f70dfc4a483710cb605ec4a9818118f2158c4ad42658192061c0f782ab055a257c113890d23ca258415f82d512c609944a48339226e2572132c9630f7219bc4ac857307221e7c33090e324ea254c1a88d170e8209944a886fb10990ce60c381ef01920aac4b087b9055a257c113890d23ca0afc16a81a3178e254a0d1c33d1766213c145881b06bd032615f818703de0b5452180c9147e15740d1855f13e5068e522919b06a2253c0f98559147605042a881a314790326113891703de253c1628a4123ca0b54064837f13e60dc432d817b1466060463c8563147505ee3d3879f06f61e2493986c503a64752064c66f14721f0c2b9891723ca1e7c3308a45019227cc871927514660d4468b8a310df61d1c2ab8a3c819308043378a3908a2031c48b91e50f4e19841bb80ab150225f445788b110fe45bc21783d301920f8451e817b0a9e12440a08a3a85ab397c15582c11469061e15f8ba5226e089c1c682bf174a0cb40f7899f055632cc70a890f23ca27b433789d50f3e13c44f3897121c649d44d783511a2e1d0413289a902ae0b5419c8557109e278c0c38c0493cf0e3415f8ba5065a07bc4cf82ab13da279c3de82271966385448791e5157e276c28d8c27115e212c19e89af178f34444bd4abf83de0aac4f3866f25ca2afa5d9c377067a2f649934abf83de0ddc15589e709e2154c4f18e4105164c0a4cfc2bf19660e345d2832d1c2a267c89b82bf17a207bc5e58bb3157e2f0e1038ad8976719bc5e1845103f202ac7204ba583de2e9415582a913612e9673481ee871b07bc15f838d065a2e7e5cf899f05822eca5cfc2ab055226fa1c6ccb3057e07bc3cf86610f560dfc1968e150cde15742788d77157e267c5e18bcb01560dc409d92130ae6114456c83a503aa0dec5d2838d0302067c40a887f0fda10c40ac815707922f1c5cf913511fa14226bbc32d03de0aac4e74b0b932e0af45854d178f3e344468b48f7830623da688c79f0f560b748b381d5061527864f08220996b09fc78d4cb38cfe0afc0f78b0d0f3e270470281ee97130b144d242bf857e19c45388b89057e37ac0f74c85889e299a15fc2bf0ce2318c15f81ef058630543cf89c11a220afe65982bf0ce20c845f142bf996a19c415f82271dfe321265acb890ce22c6c0f74cb3844e07bc15f8b891b760b0c3388eff06422f54642c22d04c201ec1104b899dfa0afe33881ef057e335a5bfc03b010d0afe33881ef057e263e74b897e857f19c415f8d5d03dd0afe0f782c5057e3a5c4bd42bf857e07ba496cfff1e2d07be1138e9d03de263c7438a1f125a3a9a5abc51b143d24b630a866d0cde19ac7078b570dc624b25abc79f074a1eac39c9169040e07540e98e0f1de214d449687ab0dc21b0c1c28509234e32d41ed492d925a16c25a0c5e30c3528ae10084510b0d07be0f78b74920339cc5ad41ef83de360a0d1c1830e7e068c48091c483df44dc0f78b74944f0754282498f931e2dca512d17b043a00d408541ef83de360a0b2c30b0612059411e4a21869232cc1a54a1983c6043a0f7c79f138207ba498c1e302192456235810a83df3a740f78d831cee2d9a36dc36716b507be4c78e9d044e1e7c3d581ef1c522d045ca8931131a28b45c880c50cd619bc33691e504022dfc2289167074a07541038351156a35dc5bf8391103e0c2c1698ea105ba2d5c0c08fa3171205646578c050f16213c19d41ef96e21b6c3cf83a506a2459c0ea81d303de1f0c4c782270f4e19843d5832d1456253448a866b0cde19b48f28a2108a22894642858707c222bc18b884b14320c2c1698ea105ba153c50d915f144d28962858513144a123428246db8f3e42a428c898f0f3e459c1d281ef06a21b6c5ca898d145a2e145c88ab50cde04f45bf84510b02390c458837b22de2e5c0d380e703911b6e36d832d14511b6e3cf83a506a2459c0e987c30a32263c3d38661065a28ac4a68a2313e219bc0a086db184e47bc51088b30306321444d8a2707c2399425c45198a3228b46eb8b908a3314647478b809f470f6c66846ff83020d6c37f4f4f80720512686c62d0cbd2bde54c836303022bda4c7c98f1a193cce2af81489a1b3a746864eff8bc6185a4c7c98f1dfb1e7c4e044e38cee138a4c7ce9d131d2abe1ba8aae9de3083c8b44e9d9d3a287a772c5050a02059c1ed4e9d9d3a3a9a755c3b9076a1402753c32516b53a8e8ce810a9d430ee436785b09d3b287c7438e9b9d2e0c545a24e97a47a22b611688ac9d2700441104e8f8a32) (ReplayFast.packedGroup 6 0x154462543cd8ae615c41e683cf22a6174c0268d890c36097467551d98ae615bc203841f1cce34c48eac08f07d116461da8d65238a3a3401785730ade15c42b6918f07823aa42c8858f0b723a94203841f1cce34c41f3887710de221c1e684591c9203a42f384f526d233aa8e2c02f095a0efc8df848289bf134487844838ade15c408c8482876b0ed471691c51d4a01062e2804109be43c28e3c68508ad47161da8e2d238a399c8e388850ae615b48e5c4570d1637828e3c5730ade21b41f383e90c4e023c754841d1a6147161da84011c5944062b9856d186d3ece3448de09be7222446743b58ae615bc2b8856d007e3ecc69891c71d4a16e48e28ceb1bc21a2c22b8885110e1f8c436889110c60f04001800522020fa47248e67076a016404d80210252049c7468df30d7612228e2d1c71d4a471412a8de0a38f00fc8c0871f048647146754fb3a38e33ac016803f0ae615b46f080ed08b23ecc443825f10c64ac47524fb3805a15cc2b68fb2a38f00b401f85730ada471407482431f6711644438863231e3ecc75451c5807e00a42b9856d030a4714038804b1b121164443886313ba3a9412d9180a38b15cc2b687f5111211620c2c0f11bc10246883809104d206143f051c18e42181a8dcc7d30749379e2ed804b1bcd46d63e38584a34b1b8437284e2a3430e5c38487b4a2270b0488951958ce2403a8c3c063230d464630786090b61462e3838732a1ab435412051878be60f6a8c2c70f0a0d453e1a392da963b2c7436e86d9188d4526555806b13f5450e00c80d7047e4462363c6cb0d8e1ed28a0c70b0f6a1b2c2845133a39a179c2488063223144b62f4823ea24f1b0435f87b4834b07cc1bb80ab034944962e786f2a2471d3c1a7511383fe44161b6839e86ab07fc1608355073d43fe0669206a1fb170430b50f58e0a1c0c2d850df8faa429c38186e10e654346683912319c9433e3e3820108aa161a03bc7070a0d01d603b800100e926d601e9352933326d44cc50c3924e185a601d32d180542fe3318665176917ae95482a50cf617aa85ec45f25dd3ed60ff839e9807305c1a98c02907b1994348883d05313a3e2d5861696ab3a3c1b2835316a93a3e86f8b5c9d073ed47478e8296b32d641b9c36506e542ee2d58490a16f16842d4865ea12f114c995509587ae0f7402e882e838b07cc1bb80ab0389424e317865ea1231e9c3cd86a6a0ef1e9c3cd90770d4d422e86c902ea10b183c3048748a0ef182c3088748800f001c06550158fae445a807c6151fff1f543564feb95b2075c88c4e618f8e07dc7304fc38bc64d827ddcc6118220dbc56e406d804e01b25a8c5bd194918d631a8b509cef06f473b4bc583f22f12639c02918e5355e3898d569b8b17cc6e2449782c6125a470c37d11c12b1656287f29ce71a5c7394fb98a1214ea1d4c02d07520f0270ace150e3a1c848394fb59d0612c42598f88921323bc18f84b3094a3eea257c4af1212478a7d9c5cb04393e061988a9e9ebf25f41864f4f81a6041a2f6c5ed04753c6e3e3920f0d213bee58b8b290666282a599c51116652d462f68b5095ff2bfc504833316093a9e58b8b0106d62aaa475c8eb245d38e65d98a7091d723ac71c4ea181264e1a23ac24f08e93a763428ee09d1f41bc25b8f829d07411481f84b51ef539de01c84c923fd12be8f184af096e40f2455c1f7115539ce2f185c10c3539a64a982a7021e16642484e65989a14445374e5f8f8e39826f5cb29164a147c5054dbf85360e3251dcedd20da3f6451d903e97af22e40148dbe8d9f1b3c5eb4ba586ae2e945644d1789ea14d25a9cfeb050a40ca140c281219e3fca498cd1712612b163e38c0690b31f2442c923093db238c93d435793da0dac1ab8b5293db2ac41aa8ac4926327b449843cb83060f2a6c0cc111bd6304a19ecd81067a29ba721c50712e138f6796871b1e6138e63e48690921324247c04e29a41a1a3a70ad06b0e3641ba6f5c44f1811377e3e392149baf147c6084dd384061f2c2c3916124551a36464868c9b770fbc2224d958f921a34475922e9b0702e46ef410983aa078c0844d7789aa14f26aecadd0a3e27ea69ccb710a3e287a68bc9ed03f607d45004d118a7a123c29d4cb38e7e4ad260ec50b183932162e483b298f311446044c2791fa33425e5c05104551ee63dc851f0b0522565e58894983b258c4b849b5a73626d460e4bc583f607c44b349b5856a2f124ccc9991369276685f871b217526664ec82b713312f4622a8a7097972f441668bca966f2cdc0104c05824e3d3a5fac2b712c92f5e099849e937f0cb452d496192c226fc196895492c30c94193896097a32f445eb4bf185722ae25f6c03100fd22564d18895134d26a64d4937f06660c844d149a9937e258418d89a897a30ae45cc4bcb856a2e7244ac2b71321082610491168a3b1a5c44a433d9b020cf428e8c42901f459c0ea830c9007203c4014bc788d610825d9cc8514dd2e961ad8bf4966f1ecc3d8812b1ba52c2e0ca8b36957f09641864a45825e1bd251fd0950d0e424a51eca3d0d161a1c77a4a3d9de61a2477d4a3b8b7a36b2519c05f06bd286669c868b0d12431a4f6c20303ee07f44fc49e79fce0a5480649e3841a445a4eac92f12e126be2e18efe933f007417345eb8bd60f5a4bec1d51b2919f62d0867c922f245c5644971a602))) (q (q (ReplayFast.packedGroup 6 0x16c22e8c66f105d137e06a8448890315bc2b6852f18a9115e2df84de87d315bc2b68c54878f310462d86d718b1020e2f2870b0b6100f61f48037007a0f1c0418d091cba1a14746408387d2120401b803d078e1a142db85730ada115c443888d11ae23440418ccd0ba2164c324828b1b7117466498db8810716dc041871b0bf90fa61f483b5093713449ac4481806e00f41e386850ae615b41f18e070b2221c4444845687d300dc01e83c70d0a16dc2b9856d07d21c6422b888b110e223445288d711a217f430385930486191c3ae88351a2612d42518d49037e37da1f4c037007a0f1c70d86851d1a100472b43c78d0a16dc4478e8d1ba2221444387e310c6164489583bd231e22e4255802d196e10246ba403d806e16dc01e83c71c4e374474a85d1096e12ac6af8e89093613d472285910fc60fa44308e63078200b4240449b8252128c2b8856d0936154462645d18b6e389c6e88e950ae215b41de88610fc622442c883cd1c8a3a2427a85b30aa212f463e43c7883e0f1a22cc03b01810fa62b9856f1d090f1e22c803d006e16dc2b9856f080e0f1c74c85d1187e164443887e310f221841e08003005a0fa468a45d1806e16dc25585d1096e142c2b9856d079213d4437867f08ae221c43183c1117200b465b486f806e16dc25585d1096e128c1da886f1d2233bc6b281290b5e126c2aa865e90df00dc25b84a3076a2a2c6a7865f0252155424d45d19a3a3a4472943c7807a101c22c8037078e34247068ce110f621dc3f5886f110e0f342e88e17199a12f46558c4a878f101c22c80370b6e0ef443087e3112216441e68c3f1d3e15c47488e53097a0f1a61fcd0f1d2238ca22cc03d006e107c20385b70ae615b461f8dd11a123834670887b10ee229443788871a2616442e88459096a381c66680e11a9200cc9324c3f9c363484451ce911cad00f620c803c8ba315cc2b68fb2807b106c696803d23a90f1e27a8c3e807b106c696803d0ba23a541da80370ae615b443d88770fd6221c1e68e89097e228a01ec3b509460f1c696803d21e10f1e1da84a3078e339c2b9856d01d21164442886d23ab33842008e628ba30ed42b9856d08321744251841b080234b47318ce110ee221c451c45901d20f1c67345d1883200dc2b9856d1a26228c44485d108ad471e31885b09f6703a422c448187c2120274fc5730ada218c44384570d1633ea748c02d19c221d41e04a8b896212dc2558a8a996f34746b28d0f196e16ac7484d759a2a394c73b8d4e951716bc3188e531c66395c5458d4e99570164655936b09ea16ac6e5849923a6064c00a812d00fe14d41068598810700d402c85db1aea09640414e9985f6373c6a44e91a6d63482746c5730ada471422b8e21910e21da6ecc7d50d49344e2b8856d1a2517463458dd88a4715bc2b685570abe31521dac5d10b96148c2b9856d1c4e38847468885076a115a746c86d238a39762048e0c9c43148c68485c71c42389c342844d1b721aa41458b72980b06ec6024c4b8b22381a447c5730ada471a2d9c56f0ae2312a291c523006e16942d985730ada223c0168dd109be0f0443088630fc621b4443859119c2115c34285cb1d1239147318e950a9613d425e8498911f00dc2d9888f09560f343f588670779223e01b85231cba107c4474e8590e21f8c43c886107d2000c1e0488f806e148c72e85a50b6615cc2b8856d1d0a16446e8888f096e44ac431888708ae1a147448e951c8a13d425e84990aa231f26e8c5710ada12c438c83bd11421482447c5a50b6615cc2b6888f077a218c4438dd09d0b16cc2b9856f0ada21c43f1888910f2218422b83c10d0a000c1f48480911f16942b9856d111e374622b86851d12357c74a8a8b1c89223e2d285b30ae615bc442888710da218c1e0800307d2374444784091ca62a2c7194e5d8b4a16cc2b9856d0b9634b43428457110a221c3f188630b2244ac1de84b109563592670c5730ade4752291c0370a46171c6704dd18812353a6b2cd1d19de343c5458d2099c333842d9802909be3a142d285710ada37446658d5b096e0f0c6b28867097a22947468e909ba315cc2b7854b1cba22e4430886d238a0fa474f808f083e349a291c0370b66148c2e380351ba2128c25b84ab1ab64d047424dd18ae615b41de8863110e115c3448dd09acb15bc6204ccb8992477a447c4a309623a046658e5689bf12ac26f45238b8e172c74f44df878646fc1e644819a5a102473143cd8ade15c43598480878b026c01043b58d1236e20c2c56f0ae212ac35983c5237e120201bc0371d4a223c1298de0806f0f34716818519d600dc1da8d650ae615c42b685c5266a137c25184191d323aa40ba8523114622247d98456911f0f34716818519d600dc2b9856d08323aa434285b508ae223446886070e42174426f8e98830b15cc2b68185076a35940b8888f0ff63784078825100e9472e04a809b105d47162b9856f0c4e0f9a746c1730a4506160c284588b2315cc2b8936e879b0ed46b2802f0ae615b42c88e99079a16cc1e08863110e115c7468ea50b823ecc7544e8d8ada15cc1da8d65005e164474c83cd0b660f044318887239516461da8d650ae215b4259885f10ce22940ba8522879b0ed46b291c51d1a15cc2b785710ada164443088630fc621b444384570cfe476475486851d4a0f3472484f5189a) (ReplayFast.packedGroup 6 0x18b4319883a9317262c5be8b8e9b77168c9c94d9992de0ad455e4d9582c6339a6c6c6c3093d35f63d5879f0e7135e637086e50b6135d60eb82a29acb35f48634d5b8fb21e5a69ac20d0219344e1f8882e947f436451f47438e863efc2588fc68e8712cc25b90ca877b0ef42ed8d9884cf09fc14a86290e86002c1334d0fa4de1cda673c7070a0933363ea83b4996f089c6864c978c66325a656c5b90bb6338a655c79d0f561ab264bc6d504e602741524c9591fa44d2649d06320ba12c481d4c9181a60a92476c65b0f9e47ea140c3511e2e23b41404c8f83de1a9a63ecb01130a01ac50f482b9056277262dc54b0d9d20de41b8cde98b341d479882851fe9312e2ed8d8c987f05dc9ca4c2b8096309e125937097bf131c5ef4845906621141674c238866461a603c60f21e92ff62d585a50c2d2fbe11f910f00b60a8a5efc6c30a96127a577c22d05491936238879325690a0e141864d21ee468a54acc2722692a3e26e935c951b1e148924a8b8af249f2513c5ab0b4a18724a1c0d3040a02fc69a48d7859a114c475414ba212052a28ec25d0a3a0a9244cc38f02ae202a2c1c58309762264458488f818e425a446c66f08c21ab2445c7dd0749222685b861890ef1f744e0486fa33e45523efc77120ed1f4622a8e2923250d86138809d06c11e5e38487388ec30ae433287c7219e115460347598f8e433c22a8cac8ea31b3c66846d79ec21c6c7b246958c1a184c2d84647a54602b231dc5bd0b7216fc86645fd866235e22e6caa3065e30aa2d9c5a90b46185a2b5c92f1b8a355a2a3c709061514be8f286a68a57039c05744a98e5a48720fdc1fb03fe2572249c08d0fc1122e2e3926a89034a9445c444189d24d3221ec7bd1b810fd63ee86a6878b07548b343b78dd21b8c2d843b5a3ca1ab209ec5e707ad00de01b85730ade30d42a8813c832f155463a403d832e00f20f4c0310789063e95e8760827b440401bc3b5027a07a40c780370eee154c37941e9827a15bc0f483b70fbe29b41998c0e876f15b42b781e9065a2a521b1c20b074507a61f4813d0fae15bc62c418f827a0d8c3e887d7006e0edc0f487df031e14ac377418f8ade15c40c78c90876f07a42d9813d06c61f5c0f480370d8644a42b78c5917be0c84536436387d207a601b86c3027a1e7c3cd844d07de110c446882e827b0d8c0f4813d0ada154c621436383d20fa2104c1d715b107a62ac813d0ade1544620418f8ade15c46118333151904f60c7855d0279063e01b84a3031e1c54377419983321d5424e81e8827b063c38a84a3006e1bbc2b7856d0ae204f42aa8c8e83d31d641a5418f831e04f42b8856d151e15c40c7856d027a00dc2a381e915de15bc2ab8c8e83d315c42b686d30f2a07340e3878f03d20edc64a41e98ae215b44a1856f191e15ac3a691a523420c545f7418f8aa216cc09ec56f089a04f40eb818f03d20fa488b852f18b107a6104818f831e04f42aa81e90ad600dc89384a306c6173c3754363831e155401b8795039a071c3c7856d0e0e45642a886d30aae0d8a0c7c13d03c600dc3698795039a071c3c7856d0f561104283818f0a5e29bc2ab855515ba31841dbc375078d063e3d5813d03c6110428485070aa2370a09ec3b7089a223c1db87a7027a0fd424084f5087a1d540c780370da61e540e681c70f1e15b42aa836398c229bc56e836317f912062268dba87eb15441db436386c60f1e95b8694841315bc10443b7827a15bc2408c5904130cb453641e58b861baa0c9c67707aa112209ec0370ade15b42268193027a1eac0f286c30a0a075488b8c5483cb1eac75580370b9e138a09ec193006e15bc2b5856d089a20bc22481e507aa0fd41e3863d076e170c3528c55041211342c684a30ade29b46078adb18ae04f434283331ab631648ef8888876f0edc3a843f5876e17343a843c7880e128c7138e95096612946af91df1d110ee61db85c9238d064e2268193111d079689386c30d7e07942824193876a00dc22681930d861eac75584e2876b173c01b41938f56222c282843d095100de43b8551006d00f60c98020806f15cc2b68c3710ee0f1c01e83b5006e1e5c2b581c70f1e15b42268647077221bc24584931886138c46b84ff07aa17f42d883f5088e20bc5dd81e901aa1ed44e58a2718ba0ae4291855518c21b5c62f87d918223eec6ca8fb50c7a214c31d917524bd289e2b5856d0e961f5463086d718bd235e271844308920fd40f191850b6121be2b8856d1899191e2b8856d11ae21dc01b886f0c8e1b7463e44a983ba078c254854e91af21dc1e3844d1116235c3d587a7087a4c8c28248d7889a21dc46b81e3111d235e22683c7111621dc28287a5111a223e1f7882e911b077c21f854e9117140c28081e30f561122444d0150e0e289a442c55918d521de1f4855907d2157401b856f188215bc36e8c5a8ea30fc42d843c7878e15bc2b6875118a9111622184450f56078c2844751878e1d442b6855518c121be2b8856d0aaa32523a8c7510dba00da3aac199248d1d463a8886f0eaa0f1c2b688850a5a21da442c555191521de43783c70aa614f2437c3c707d11d561e380370ade15b43a88755190214b436c8c968eab154c1e3856d18851d462b8856d078e3132323c5710ada15bc2a98c8e878f15442d980370a5614bc2ae856f0aa20f1a2fec7510eaa)) (q (ReplayFast.packedGroup 6 0x143e78882591d6113363f484250a1e21c2249c0e911e1109e26a853487633994286851b14d50936606851514b508f623985a32339087e32986aa83cf13449ae41db81ce2602089c2611069032e00892c0800f032c26680070b8e1c7c0898cc51b920ec40ed8db10d8a07ac6a082f7004e04641268db319fa1e143a3872d1b9a109c0f387ad061a35ac17182110096309c19f87f10926363a0f5c03f09c24a520edc11301960bb41758d410ec636ca089c7a103b6459c06580070e3e07ac0f387ad02260934083821f0616438439685751ab232f4678823d02ee039c18889508aeb079c3d6830b0196001c38f82ed19fe3324073817108ff25441888954843f001c2e3821f084f096c10d421f81961b140ed80070e3e07ac126810703ce1e848b385c70f621eb418682a521c20b9400a821f0c2a0b22126d173019508f665e81db0f42459c0f585750af233c408380e712c226ec4db89550e5a145466e41138916001a065c7ad03ce032c111830d000e171c38f87b103d61e840ed814f233a041c8b382a521c247ac2bd40cb800e171c0a7926b04b6362c17d8d36809f004411e400781961c5c21382fb049a001c027847f03ce1eb41f18e2f18e221ac3fd811323b62afc54841139ace044c676424d849a1eb43d0873303ce088c1869262849b1eb40f38223061a109c17682f70f42076c126873921f509362e780cb049a088c2698de50e2a49342cb822107c600d46f4882b1991379673e86f10d8a3792936c4d5126d49963908cb0a4c7076c87d4cffa2e633fa926c7ad03ce0c349264dc793ae0b92089c257004e01cc25081129acf371c6b351898b8e096c8c44dc782e233b22bdc2c90aea15ec2368dc6a4bf497c194832314b5497e5058325162d496e0198144a4ab17a430d524998c2492453a525381d21202926c5cf0d8a492e17280150441371e9948dc6a49314546294cdd99ba05c46ac52479bce2772921c5a304412a861928aa08227012c08952418ca619642d8523d8caa197487a4503823212b424245018a02058c281523b81564b823fec7fd26a948e63838734a46707cc055923a81eb080407a522f8f8e1a4a916c0c5128148ae8b781a4a453170c37948518b82197a030c06110a1489605582c1194d4876050863904e9037606e8020a2ff0dac910494188aa08048bf45018a0224bc38582e4908b09f44228940a437383c3535219952a461c6ab52178e7e22fc457890aa42b13248eb4ccd8b621d2c30b46078c6e16c2302c6070b1e1812660c0271981005e00b8ccc9c0f005c7034dc3802e370a74fc0171d3d35e600b8d788c13005c3045213802e4b2a3efc0170fbd301e00b8c068d2b005c34a43b7802e0eda0f4c01703d1020e00b80828a5f005c297403d802e00f21dac0170769483e00b9288a10b005c84250df802e437a87ac01721e946fe00b9248a34b005c8d25191802e464259bc017166d360e00b8d829617005c5854189802e0622271c01709c5234e00b88d2a37b005c98c518d802e46f20c5c0170315429e00b90a691e7005c4795177802e4632874c01722ed1d2600b8748a1cf005c8734e0b802e43a237ac0170de9008600b80208b63005c2d84a139c16284a16fc5a505bd43160fb91be8dff07dc37f4fc3805a0efa6f3c24b1bcd3e8e2e18fc29aa712347d14203832243120fdc20303f500de01b8d529c2700dc7094cd9806e336273ac0371ce937b601b8dec9b3f00dc6cf4d1b806e346a73dc0371cf5393e01b8e4e9cd700dc7354e7f806e39fa71bc0371c6d39be01b8e6e85bf16ac16f41c983ee07220d1c7bd03453e8e2d58fa29c8307c47204b0786ee2c1a3dcc1f10f71483606a882e9bf700dc6fd520790f23a828ffd2df0b09448e891838091af07fc46b4a4586120c1c3ce83c48ecf005c06a839702d21c4c1858599148a025c08647658ece1e2c3b250c585b60d3a484c4f5255123be392872b0f691a6634c86a1224d0c7e18f88ef121243128fec0170ea61d5c8c851f98faa1a9a8fbc1f703ea07cc4dd51f382d21c4c691892ea3df05c40ba8edca3db112c23651eb8faa185439951e58e122afa8f1c709061947760629241034945861bd91b89aa300a46a843cb82760f2a8adc7d313811d661008758816702ac05951138402456a577c0d315dd28ae3de911322c228aa87fc22321fd235e33188d6914322841df51d98e121cd2663c2c10156331a8eac709061123de3de88f6a38f056c22a9162a37f1ef491251a38fb20e928acc5bd1171445e2de82850c9244c445c4d519aa201ca888c7a50f361cd25e5c5df179543167e084ad2189440639990f78f4a1e22484c50b121143c629a8cf90a110b660fc806b05b1433610391688b4f198c6ef40178b4e005c1104b0f82821b7458750b98cde110a84bc0df222141de384830b03aa45a2304c5a10b5618242974ddb9bb6296a163c985058e2d6a7ddc335066229927dad1bf090d3ece23091869ecb4b2444082a49d571dec3b787b49d3f172470342b38566265a74cc79d138138660fb8e189d1b3edc25690b89d0b07dc91c4e5d8f9a1ccc39c86e70a69395e2f7870726d13916316862f0f690abe157894b01923242719c6dd0a3610f2714c5c90d861bca703d1bd0b6218cc1514dd19c3a05045014dc3a50e08140f6810d016e439a6e0c7cd0e712e3e2a5856896fb) (ReplayFast.packedGroup 6 0x172c110825b115625be01a80970f521eb6209810a857b19c441d80d30216342c36a8e070d421eb2081c1031116196c1b941038cf2040c0d1d1b91321040e33c85cb044200d4130822d04620e643d4837316fa43ec5204097a33a35c48b985a30b8e089c0818473057a3e6468c896f012e2e7c38d90a104fe400204bcd7122e646742e385a3020611cc11382bd1f3234642d2803b23363d048dc83a51116030404b879b14260074897834d148e068c17391350a75346613d82891a313e6693b91a305910af68ce81030b8e0d8c7388b0c820746746b88103082a4be2081c103233a089c491803b057a0302081d19d044e248c2e3803b192208b411780211f3239c48ce85a3044e20ec1f2819106c6034c1cc85c722e635c45208fcb020607b40958c2106953f2e51f8fb998260c945384f99a33a0d8c2e38d7106e6498c8ce85a3044e20ec1f28c9106c608b48b98d7106e61d3c3c487cd14813cfe5cc82ab134529961bb8a649e730ab45cc4eeb9dd605dc7cc4f37a11e0a2c79c4d91a11a0a2c79b4cf7a16e3fc22d6c3d919ee13f42d681ec9a03340413e8d909e771bd48de80a2948f291c84f871d2131291e38d872121350aa686182a9148d3bb68c38eb69d9b3cdc13e8ff89d973cfc13e8ffc9d6f3ce413e8ffa8f471e8c3d986a69aeb14ec4b88ecd20163f2c23a9004979b00a42dc8de2933b0964111882f147e461c4e6924d13392f260bb8a70957b34447dc4a41979a0b0c52349eb93520b0452349c3a1ea1cca4cec50f1e76270a4c8c3a324e235d2455c3a3074a075c93441a3979e0294043834d083e3b2c0d180f105560b1455e8ba3179229040c0851f115520a64148eb11e223adc145909d08ea42320d1c1a3055a253c190899092df3ff413f909c834725bc4d689e513d6068c4ce4bcfa3fa3bb41558bcf06ee2af2776c96f06ee27aa765ceed04fe3b2a758ceed05163ac275bcf3f08ea3cda414c289050e3adc7b08f151e9211d623a82ad10513c46788828b1fc5025e04b80c09f933f2413e8f108cf319e48ae52759d9609f475852739c1e49da59fcb3f24ee4382774c0ed01ce3ba2938c5cb153508fe2d0823ea4c71f3c3538227019227843708e0ea4bb0e94929c7d912fd493614580e71dd93cf617391ae8a1f143c0788f3ca18f431c79f4b3f969a2cfc16182c5062a268a59fd24d05862cfa7dfc17702e23efa775cebb02ea3baa926c955058a29827ccc1711f3147f616282ad12ca0ddc4d051db8a1e05c47824d679ace3e728d0c22300ae07b4873893ca3071f343c45115844e467215dc2bb222937a629692a898431e943cd8732831b06343d8c371159106361b6836b15c5062e610836d06d62bb202dc0d3073202ec0c688e10f62062c02d8e0b1bd130866108377159945de0b9885f230601d28aec7ab0f3e089c064862d1a1a35e43994f6580b2461c7b2514193a20b146324b378f4e00c407f807916162cdc1a5447590520b1423a512782d607b215ecf410f510aee15d82bd1361448660582c113893f9e32b87cf0d321da47f35115962e0b044bc510998e61c646accd5910c543ee87a8762a1ab1dd44a850d38bb2338a6c9c295009600a403887f10ff643cc43582290b1e22e2671c5b919c520a602585db04aa00a42dc882899d316e46744829905218041558d929d571a5c7554f3b9e763ce42128f3ca18f1c6c7a150c3974e28dc1998bbe9fe31f6487e49bf937e30527f3c5f10b613d7e6d387370b9243d2755c60b0b821a743d685b09d1f049c0104a2588d628942e38e709cfb11ac32c86532322005a0c7c1830e7e063a4b5c96b027e05044a4496b92b604ec4b546238c462612732c7710f69391630592409c5f1e743d586aa9bd304ac0b54de5a3c60c342f286168c47188c5b54dcd8a5a14243ce87a50f561ebc35589808c4711445b8448784be20d21fbc59b0c46121c29f83f69b9302e40104dc380fe006c9094db39812114c609421f8cd6087a5edc6cd05c90a0e3148282934b26942288bda98f331e44d84db193a230f42288c609b1f0e548fe85789b1706440104d6b8cde2d026b3c17104a22f5a6acc7e70c0914ae012852a93cf3be483690c71fce279c23a49ed93da2a0252cc7d50c2a47ea1a4ca59069135064e089250f3a46747af4d378c2a47ac70787050e06490493b4cffa1a618cc2104cfd84da065492e82a2830f0cfc47e405f8d42061a02dc05f00b607b2678c6b30a0533b6014925299bb13149ae4ccd809a095c0b8802700e533265f0832114dd331689a9374997b19bc230882f088e3962613c09f03d91bae38487328c0f0e4c83b89270d9a181a35fc6eb184e1afc360869b0d4615e2613ce8f0dd5001e0038ccc8d33001c34c48ef800e23ba606c0071c892cce0038eaa965f001c6e1414b800e052a535c00722290d860038360941b001c8a045f9800e17e24c0c00721851b1e00386c692a3001c893493d800e4352493c007234123c6003893c8f6b001c493473b800e1cea366c0070d991ec600392f68263001c09847ad800e49e23d0c0071fe11d2e003874a8be3001c2f84763800e45da38bc00722411abe003915c8b2f001c357457b800e44222bcc0070f6907b600381ec8a1b14342bc8b2f0a2a2cb22bcc51b166514365068a0f0a1a28422bad0f50e690186003806107b500160068005015d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e941a1830a85bf0e0c16e8348853704d4548829a853b04d4437429b967e0b7c41d829b053a0fd409a86fa85370a6c09a8b3f22321bea14dc2df107604d414d83f50df62cfe09a886f05bf04d44ce883b05be1aa24eac7cd124d08fe10c821b002208fa4cec135163520ee41d81350cba086a41dd271107619c420992569297104c2c649438ce20e643ea90f50af120ee09a8023070e20ec4a182ba9077252c0698205017e104c08645018a16275216fc2bb08d62c6a118d1570a0104d609a8231107608249054231826a008c11882df23f61f3c1c142df846204d4011865b070508c611881351076240c116867124462cfa118c1351076240c11682312416077c9118be70b96373c1f1822117aa00541a782e522ae26742d782df063e44825f3c83b241204d44819187045a08c490581e303be19c41cc85cb04422f5400a834f05ca2f6c36487d50fb6348a5eac62f179f1d4c2d84bc7978e319a387ca8b0e1e16c25e6ca75062a2f9a5e3c32d14e920ee41d81350ce200d412c921323ea2e3e00d913a97133e9c38d8faa96fb16bc13b4ae98a7a462c29a49eb83fa38ca41dc135107623b6338925708260fd241dc13511da04d4011883b0ce20e6493b87d50b9618cc87a8579068e0e0a41dcd7b04c119d618b8c5e84f707f44aa4135826a27ac33a883b04f604d44f5867519ae20ee4f580d31076445466749eb806a09641508227044119d609a802313d63a5c130823115d245a40e981d70546089c707918d0cea469c1c24ae992fe291e77e883a93d704d4011838704c208c433a883b19ad26768d38dc68ceb032433a877f9af2383a13dd0cd131d04d609a826104f6034c06d913a826b04d474b82590efe0af634c831505791dfe8b6841522a901d6073807487cb3efc75f81751df10df69868d64868b46cc75681751d6909b62a5878c826b335c01180d304f6267409a837d199e085e1f2919c826b2674069827b0732008c1c0826f026a085c1308231045a0a6c87d90e0845f158c2a1413580460e04136899d01a609ec11085cf044e3244116822f00421dfc083820d13d6158c0118381068a25f419f89a9026a344429a87cd23151dfe011838104da00844d4877f13d71cdc870477f844e16940118381068a0cfc4f58563068e0e643bf85550af213dc24c49eb826a10544a949a98ac605224cec0d3133a09ee01a825904f608824cec0d3004626466a6838692df1dfc2bc492d971e1082455c5cb228a49c41bd86d4905320a47b9827d1e1120a619c871b04fa3c323fccf7104fa3c1a388c7110e1a16c2350c69902762b7c16289688d33255c1628a70850f0a1c36c914085d316bc17446798dc20e1a287c74321590f962d183e485870b0c287461b991a2ba45438c871a96320a287cbe30636304a161c2c306422f5223acc911b85119664b82a0857b2e245f1416b803a05aa143c9cf058a318a12ac34503d909361268c10834725ac1628e1d1ba229a2081c7710efa15e2011c0230346040c12a85c7230245ec009892d04ea16a430d888b1c9509560818023034609547258e8707e9095612a81038046053c081427b844e0a92081c27b034647ec3ee8023020509ee13d80230df6467c548915484f7008c58d4255804635a20d1c023246d040e51282ba812f095467140238206008c04b892d243a0f8c0d1888b178e39e20d1c097020624b401181a30b8e088400982750b520e34586861706c63e620d1c023012e040c496921d07c6068c01a82210b4609d413d8e79178e2c3213dc363225d068e011810303461aa4445846b1cf1068e0818097034609ec7588023125a48741f18d91161a466c7a091b907460e941b181d70f3e1f64509899d08da112c9ba92a9226a38443a3863b218e0a2c9268d6684f7040c0118eab161a3d048dc8363179d068e081809707c620a2081c1030b96088401a8023012e068c34f888b021639e20d1cb0d237233dc1d241038046172c110801325d200d404b83e30486040c76692751d9611d47e481a30cfe222c73c80e1021611945e68eec8347040c04b80230b96088400992e907c63b34765803524ea11d47e48d01002a004458691b907460e94849865f216e074c0ea879d069a16bc79e41038046172c110801325d2373c04b827b050e0bdc7804023812e090c149810303460af42e3871f04b608849358eb125923c440088023239a012c79b8cb9105a1fe42508071249a3c1215ec1a3057a47ec3ea87dd236e438215ec2bd006a096411088ab1a310af604b8261045a0a2492e87a88513455452082c31699068e2e582210026068c12d8a471322068e04b85cb0442004c01a82610462068c15e888b0cfe08b411180231b9e040c1f18243051248247668ecb24ea461c2dc8eb713d6378c38a80e723b64742144c0970b960884009803504c208c40d182bd0ce2222c11682231b9e040c1cc86330daa16c43a982890a1e1a842bc90f513d5143e4458261045a465477489a88513222c1cc8f0505121a6417d8f428513465428789a8834719e40d185cb12de0882081c09705120a1c0818b7d0b8e49ac17b8f0a96fb040c5be8eab9116498c1b94b7d96fa09844558035044234661138c910f512df61ce822d14820e941b1925294832f5418a8a5a8207172c11080130206096c5208a479206446431986d503be3aaa520c1031323) (ReplayFast.packedGroup 6 0x222230cc5c105590f967328618868b187c00f428b803e45f4092c1250916007a139c34505160f92092c125226e008c00f8675024a0e4c46182d504ca16cc06486af0cf20de4139871f04b635042b289530a7a0cf44ce87f88d5f455412e8c908cf304948ad8023070a27043cd801f0cea0b5446185b30416171c38f825b0442185c68581071a8200542d58e5903c119d643b81248c37456c1c244f1a2e2069a1b0c92523390b7e00f82898c224672132c5c121fa42dc3be87711301049600f871f04ca0b54144801f0046042c234812501a6333c309825b1922350c3d5879f0f4e46341c0833f0cf21cd436884bd0a6904960928b0c858732443d5879f0e690a2600f871f003e0494161825b1aae0b7c092828886931d4c3ab869485ab4a3c00f42c384ca007c154c6132339099606481251a5e37d45868c91045a0b0a12ac5e7230908e61ca857903471abc5e7413597aa2a2a092c125017e008c11c8125017e11ac00f86150192008c1a486aa824b245438f801e80bf09541b0401f803e2a44132801f00be049412c80351e3249cc06483f50d4e1e7409a8b9f003e04d489782d5237e0ccc1908f3e80bf008c00f812500be068c064861a80bf049471d812509e21e743ee805f026a068c00f8abf0551186e08086ad24ae1f3c57c44f1824a068c0648e5a8347049400f807b1e3249cc8f587031cf904960d18125026a09f216fc7731be10ab6606865e84fb230c5864125824a068e09a8e050ce9049609a8125226e2c32092c01f05be099409a802310de27043ce825911fe168c2d285cf0db2068c5f98d57148a2afc4b88e3f025613c41738379024a0bec3fc41a3826a008c156861b1aae29144b88e3f03461a1c7ae827d20191b6600f82590a76355c5f9801f04b214ec6ab82ad0c3704d430d8a368ceb04d46ce42df8cea0b7c8ad886e8d432a7409d8af28ceb007c018813500460b240d7912f17da0e4c0db87a085bf007c0188265004601e407f810101f221bc1c9913705be0e1405b8b2f241e25c429d8a1917e50b7e00f886f13821e6c1c982df01f203fc03c803116160d3c0f6812b1b91186e09a83d397360c845df42df826a08f2132d28d003d089e3e786a6840717246dd865e8323197432a8710817306440f6812b069d021e05c8202803f021c1329263010e099409a8023003e1f54353822713c219ac3d38e0f0d8a086c11082610022004c1af827520ee0b7a00fc135003e021c13280c907ea39e2132c135003e09941e9416b803205aa132c0870c3604d420986590fba0ed435685ab019234dc13286c520ed186e09a801f1cf1152633a8be0817b20ec5ed401f810e245405f80871c76021c48a80870cb6021c2a4813525d6008c1c2820b08d639c405c80bd24ae043c00f80d1004115260118239010d10fe3ea921a86931f3c1c3433988d639c475142bd84e209cc0099242854f382437d408790de04d41538087219a1b62043c135054e21bc011808706f60af4162832d142641dc04a89d70a910b166d182c5055a253a0a2cc952251021e4378023070a0af40438d5b20ee025416e85cf09a61bca043c2a7026a284c4379137028a021c153886f026a25d415e83e30672008c1c281251426186c0d187210192098489b8421069247cc29d86a10ff10d261c99187255210fc3898169226a0d241a08579074207b230dc087054e21bc09a82bd07c60ce45099137243a10840a2c44d0c362592092c03f24d638440a285a3003a048c092827506920d3a15ec2a705791b66509832d0d31186e16282ad0c361b644d0433990de021c65b85cb1b9e49c432f909306721f644934339826a284c6dd8829067225961968da28df7269c1558b9c8c370b14156896513422c1c4cd4339858a0ab46d4426584c2172c13242a790de04d4461827f84fe0a1e631832d14e109fe1568e55146d068e0d18cb51ec1068e13e828b2021021e01181c110de0a9c8b98095082a021a04ac7d90dd5021e43782a7026a25fc011919d044e35c44a3803b010e45cc89b80a507260d4450980950aaa158c14d814903461c4c65f8339171214dc30d827f0e8502564bf8135142621bc22c809501364674113882f0076021c8b991372652279c37d9141050e389413f900892ff21bc10582a7026a008c05c80bf017a467c6c189c11a8208d44bf87d3046646846c5838492ff27043ce87d306160e1416d91bc854f251c153495394620ab45268aa2854f04d4153897510de46742d0897f219a254a4bfc2a712fd254e22c801904820982153c86f054e230c6b8841510de0dfc011813513ce158c0df8b3e854f0a9c234844d026a21bc46180bf014a279c5e386fb1c8229cc70f8a708df72eec1568c5c854f04d4011919d0b4611cc2d0886f118602fc1c28d71041600ec1c98953054e043c734893d237a279c37d8b3f97e604d41568cbf027628da37dc0bf017203840118c05029204a41a785590f4a30742848d750a7609fc37d4a4384a209147624a3194860c5c51849e795760ab456f499d868a05c41458ef892df004400c9291044121be09a8b0c90770c141304773969a0c541928f388df7279c856429da6ae0b92101c20300410a6e3b9896e826b04d414d829d0df6488c04246fb826a0a7414d899d148e021214ec29b026a0a74911920b03ae2b6415d429d826a1bec14e899c8693)) (q (ReplayFast.packedGroup 6 0x110e271844286df16bc4f3415782ae2fa20e1c44f0b4d062e0c58b8716ba0dbc55941b983ba070a0d8c1b9036207b22a7c03d0a9d2c4e3428f86961f0e5c09592d48f473de481a82f5202d04ae09587a28beb490433685f48f2f1f5c3cb47318e121cc2586c32d141517ee5808b750bf62dca583c5c9181a1da432f4b058d0e42b2527cf8520e60bd48124399825e04ac1cc82e286270c4c5274a09960a0cb45044aff8f9a1cca57cc6c50de52b0e534813b15ad2afe1928e38956f17a46484ab58b9e1cda0a1c14314d12abe3628cc293af275c554c02f005a3c0a0c8c19114c52a261db8e0e94c707bc5994a4d9b964da433b920c948b0ca45344a31959649ec55c4a258f26496248ac5a90b4624522fec01f16e5173668f85fd0b99287600f8606943342ac7de84b72191284e02c8cda9423162410c426d84da10824f8cdab15b9278e3eb853113c5279e2d2865e93af3c8c0158f7a88cb119477d49a78e2246fa0e1c1d5038526863ea8d8e933f1854939490786d64892357c01f120d06360c686ae933b007c647499b803e361a079c01f01e50a3e00f828e85a3007c16842cf803e0b3a4c7c1f71215035e06b8cfc92ff114c90f4277867e16942d1899f04ed17c611185f092eb07cc8ee43c783e20f1a240c029090125b61ba8b0e92cb18a488b4091842602424a9c36b198d20de14288369287095c8e041ef803e07ba496c6cd16cd191e3238afe922b16bc67f490383024b62472d0e706150b1616288e4866b296c09d8ac8865f0ccc55442a98faa1a5c15442c5858a0cbc19a8c2891cb2c6459a8333142122ae29d8d530a7922261968c1e90ef0c9c1928a8890df0c945394845891a373241dc6c70a0920a62858e4290070c441928a488ff30c6c5f547e997c229bc18d8c108eff19ac336877e8fbf35e439a47a3825e07b20f0cd0711ba44fa0cac01d032a07823b9c7d50e651d4e3a98ae08ebf0a5442247579c161412284c07b0dea382c09885088ea70c5c561474b98ce2b8440b8c008caf1c1c6e046098cae1f3c85387491515015e30a874b0c12015c38746098f9e1e8c304474b8f9e1ab43a986a88c134c7c30492730e9635e202bc22300ae1f3c32b86511fce270a3a9c66d21bd1c4e08280fd03d91c3e94682608e171c3c2bc46fb8faa1822357c6af155e2da236cca1f065a2dd22f6c6710bd91b263648a1c8da32db45ab8b708d9b2ad41b78b968d9328bc1b789f08d5f0da41b38ab68d331d7c1cf4679a2460e1a323c64716ce0cbc516464786623512303cd3916e917c602b85f084e709cc512457b805a191c7e1451d8f7a46c200bc7d51956005c2e4873289df1e8489341099b060422232c32906460cac53143d39c16258c8c2870b2481024e825905d1fb23fbc049905487330e540f643398af604c427243078e664cfc39c4219a3e614ea027c21b0432168402742df866a0cbc56940938c56024c2128e2b0fd10b562128ce51c42116a162cf8114bd0b065898b16857740c4768824f1f9d0a06140801f16a63c5a157d13521c109ce1578339051209ca157c27302021c7c2774273922a4a3413942a7a6e60c6c1998be484e709cc48a427d8b7216d482142738e3e38ea09ac5d30bb617641ed8fd2824b007c62c402394be375c614401f855e0a9c09281350046007c139827d11ca25d43ec916703ae39cc15142ab83f225b2153c2af003e096c15382a1053e1e7c0eb916705550a9e1398023003e096c09a85c1024a0b14164839304ca45a40ea8de5054d0abe011812504e604d445587a8855704d4160427f8c6220ba09ac13504fd0aa63669190851708e41c24135803e096c00f82730d3a0a2c8b381d5026a291418686c91c8904d600f82730d3a0a2c09a916703ae482c30a82aa826b0a2c1578ad9003e008c13981d7223217a40ea85c10c6616c409a86330d2e1a742e082a923e2453c3039142826b007c88c85e9051644dc1c982d504e61a5c34e869f024a185474b851d026a283429d8971100625ea157c27325d209cc00f80130b820882145c12505160aea154c3990d3a17044a187b523e104d61cc86970d3a1a7c2e0913301be4b1409a85ea8517007c30a828b04e61a5c011825b08ca4464481833f03c60c1c870427384e609fe0a7801e84e70aa416f913704e60f8c00f83d3024a09fc12d916903ae0a7c96482af08da33cc00f83d30e5a09fc12d92c9024a0abc236861322d2075c152918d0f4e1eac14f90cd00460cfc1bd86d1097a24b2139c125003e0f4c30982af055249ac38f82730d3112fe2a8923e88d712fc9ae43e587320a941508a6b01ae453a154c01f05520f4e13f82af024a263c16fc2af058304943d4427f855e0494164827f058a45a40ea801f04b6478c153c315054d09fe13f82af803e1c7c15782c10fb64542160c2af0582007c12d8fea85830b04157801f0c2a032429d82df0e264ab216fc01f0c2a4382160c2df003e1844160926b04e50b060928a5b0582255a157c01f0e3e007c12d8615051644dc157853b1aae0aaa1a2c4fb047215e43ef8384855704944bd82ab07a628c2157c01f05be18449358273024a255c1558a368517049473c427d8b822224857877d055e0e4c1f24125803e1c7c145827d22aa11ac0928b1a84fb0d14235827c868b11ac092834488d711ac145801f0ceb1c7c08543e587ca) (ReplayFast.packedGroup 6 0xdb41b58afa85d30cfc1748e3e84f7158c1c341fb83f609ea5b1c1fb16c607e44dd431383e20c4a5b1c1fb04f6297a2c3c7bd0b0d2a7e1b78cc28eaf40ec54f905c891f00742478756846324bc1184b578f0e16345ab498d96c62632385c6550e152d8e00f92af172909ee100827a967f3f7c7b382f51f992cde76980e91e452c465a3831717092abe757824f1e1d15de2bb89f8953f12cc7bf4a879dee3d54073906294ef17c412046f98df232924adca77150e114c4ad4611803e1842133c24904cd12fe39684be8d1b1efc34645ad80b216b205ec7c7238d02de3ce80bc80b702dc02d4a6d80f63cea533c56f242d25d61c88974802f005c354498b81f22cda35fc5c30d7d0a4600f8290812f00a404b4989874a0e8c3cf9324930f262c4c3898908a62dea532c63110a129062e5924a94770dc41b38b62854f07f4153412f85ca0b8c09791c8941b08b46ab4a07857226aa388c79d0e211be601686f893b3276438e8721218128165ea834c937f26fc7c482f7206926fe17c82fb1ef1243e09582e0859b0b345f8473b849e3d9a2f5c90f181515162dc8ca8886b0cb42a243d98f3a1cec94b429fa6ea482414f40db8bd6036c06f83d8853f0a7c8c385a10869258607880ed1d650c3e5ea830f05ba0d3a3bac7690eea2602480c4b72075126624c831e856f305c63282b7178123ce34589cc8903002c2404881a55244a49ba486f97ee0d6c566429fa412461c47990bb053d0d0601f9294861f07741a0830e908b3194630844f187903764bc8b2708aa2c9206cc0d901b906d60da81ad03d920364e88c6508a630f2401c6c723ad1ebe5348b2100d627123a4c3fd23d91cee3d287ab0e151c463d287ab0f5e1c2a1ccc39905c91a0622a8c4286630cc450246498d02192236ac77f23f11a6600c86d48c2b2b742288ad48c23080491d460f8c1e0bec1778f8a8c1f3e7c1769078897f136c9a843ef9fa22f2c81b428b8e921e2210fc01f1201027604e8c2682c3005469940b387de108202ec0b3043e19640b0805d0fb6194c4e185590cb60a2c55791d4851701740b0913704c20c6211cc239051627e211cc36b14c9087e0b08e4700b905860b086150165058602e821f0c1e44dc34b8653180e185418c839723aa478c0b08238843f0174233805d043e185425f821f0c2a45f2059c0b3010512fe3ed86ab0cd6447425f801323010a260f786aa843f0a24307861100ba1f6c233911f043e451425f42898512183e30780b313ce2c446ab85388c1f156402e40b3a26e01760598261246e02cc130805d0faa4c7c305d2930e6518263828b3e8bf3200c52043bf8efe1cea1a2c7bf0d310a2e1b68a0684731f544d085f88167017430786150435024e00f83be810726fc193886e80bb01741308ab280bb020c13980b30d3e1a5c2e0869d1566182c14590e11b0a25846ab8239003e14ec406805d0816024a145c0b30d3e020c13983450516261450f8b75101a0c8429d8d5716890a2e04180b315660d1456c81d50b82222c9358bc30726182c34e86970d3e09cc00f86a30a760a2c5068e4485171a5c29d86090d3a170427d828a8d4720343888956868b17048ce42398c6608e464b40b39566182c54f88450d461a6c36c89250486020c139801f110214f429d8d5721c2222c5e1835124d6275c1a280b2877f28ec7c340b389ce128c00f8553077e255c5398a6f14da02cc4fd434587260d1251dcf6d050a3c0a1dfca3b0fc621841df8ed302e23dea51dca3b02e23b0c8a98ed494773d9c8a98f7c9103007c795906d207e3b747ec802d0b7a012c45c926b14ce21aa422ca9f15662494121808304e628ec29e853b1aae088487080110fba2b64355911d03aa278444088449477203451d8b67803e261251dc80d14752a7e1b08ab294cf1fec5948072934f007c580483b8486053a186cc79182101766ab830d07ba472c008805d134d1a0689883c087631a041d88a5e8d030cb41928c2887630c9c54f431383e62572153c20103ee2522104c5bd0d02463a041c50b0106082412ac26113cd0826285861513cd020e18989711aae0824130860b0d3a170434b869f12e2142c1398607003e09541c98ad91786182493581d503ae2ca4041827f054d095612a80228413142c10443138a16279c1308615062625c46ab90e08627142c4f382610c2a181c28589e704c218545e18925003e49ac59487dd067a09cc88f8563054f007c4fd8a670156255a12ac2a714920c74539420992e20824189408384aa16c4041883a82870ec40a1405d87ba04f402e8d1287df0fbc2b44b2996521c425abc55f070d2d4e8c3830c91b73b741258fd88e2347bc7c145ef8f6a16c2186cd5707ae236c2f7830c84731c4411c4b3f8e0e0f72533c95713f629bc53392e314e92cd62f48bee8413355c88c820916212cce3888308914322842934b2f8b8e4952594c17702ea3ae258bc5cf22f52a9e3218aa68f7329c43218a748d1b007c882451d8c8607f43e1801f0f720ddc71a851d116a1c6c3c9868c8c9f1c1458b4077900e193c03b4b1b8e521c8c3b189512451279e559929313cd2c661948a1e95672acc5864a098cca377a195ca0906520cac5164b0d961a2ca258bc70324812ace194832b14e5279e0a787368b4f04ac173456b84161f641d340239bb6008a189c9711bd615ac194832b0625))) (q (q (ReplayFast.packedGroup 6 0x3e2404b8fc504f3171c300413da46e3e240f78d71027a267c0218d6304b609e47ba863324e21c2c2f28a6284f33dac7c48ec11e1a039c12880b51b263eaa09ecfc5133e3b047c48251003e02d47d5813d1e1a039c2dc8278827b02d47d5899f1d823f142dc8f8904a22774435886310921f9c20b8fb70d1603c4168860506662f5a05ac40d05aa3f047db80b50e3e3b0441a813d1f8e05dc556413d8e3e3b0459a813c85ab02d42e2849a816b02d44cf8ec0843b095c390817723a102d605a8f88827b3f040218bc8816b02d4786821d01e204f210ecfc5016a3c3420e8fc70d0e007c5f88043139904f62088fb6816b3f1405280e7016a3f1c207806500863edc08588f2816b1a1c2da80e7004a029400f8065008607847d783f902162732021c67f133e3b0405a8fc71f12007c10e8f0d004a039c0218fc50d5216d404b8fab07f207847d74043816a3f1c7c4801f043a3c344cf8ec101ce010c7d585bd027a09e62408d54827b3e244cf82511d81010e4cf8ec11f12087478680e7004a007c05a8fc70086179c9ae840d1c5e100426281e71f5e43442118ee50279010e4cf8ec11f5a01340218f89043a3c340738025003e0b547db83f907b209e47d742d5933e3b047d68f89043a3c3407380b51f8e19fc16a84011f5d0f661219180843b106c05a8fc7043a3ebc3138f89003e267c760867f1f5600a4324421d816a08741ff86a8843b00ec2e3840507b2087205acf89003e267c7608273016a34f47db40b5816a105c78640b5933e3b0413980b4933f2a447c481ef003e09647b5899f1eea0a841c4499f9f12301c0f7801f0e3e309c5b9928d07ea267c353821f236e2bf2613cf890e3e3f14343928d1f8d301e12c81ef003e1c7c7e28273192238045b9915b0d0e49c47e34b6584b22a4259ac6891f112cce1fd9096955b3edc032825b1f123dac00f81ef01e225340858c9125d6285c14a8f74816b3e2400f80b48fcb01343f2934c951703a46d646c1971e49b21edc5c900c617cc1ee84fb07b64ddc3958c0d0b621b043628a8b0cf633124d7c1bd02c246b2141c5bd05051ee62de8d50865f0cbc55640978052025a3bacad1059a259a006c5c9001a1dd2289c5c1216e144c30b47b3935e170c36189e08c331ecc3cf87ab0d2e1862397c2730f72287a393d0191ef60bd482245138e5e1c9c30c438f871e0e2c5a1443d83ee144c21e4a218a363e9437f44e5863e1394623416b82d602724bdc7d923b1227e1118d568feb1fd4400c3e307b11fd62e0821a8d3344b434c8b348c77091c427460184b64952279c5c326c10f960ce8ab0873b187c8f3805c86bb1e0c101425d9be6116a0e8c25d1521047644f81d1023a13ca133c70915fd01d61f1907f00ea3cd46b8919f251e422431d8243210e0d74773825920523f8400f86870bb632b430088cb119e441c87988d9221a099c89f8293180d0d761f1907f00ea3cd46b89089251e30a4843407587c641fc1ae802d00ea1c7c2e3814f0916096c773822104863e347f080132052007c0f780e700da45dc3fa9083100202bc9c6808f1fee420431c827516660f94648897a80eb0f8c83f802d210e28847738257073a27747c6886b02e21fec03a90289443421c1f1907f005a2a449468259048640a48448fe10d0e32b21cec3e320fe373c613908886bb0d74814801f0746468c1d281d50f3a0c2c6bf435da0f20d74814801f03de0e7417b8f8d0916373c669908721121a1c5b2931f24ee4ab457e435da05241e400f839d05ee3e342458dcf24d6421c84485a30d0e2d94848926314420d724a2c253128930a60148c27812e40a2324c5bd0c91025e34385b5003e025c2c98648983f007c6824c07a10248747fb4bf78b6a1804927913c97e309cc5b94bef8c52189c8034945803e25125bec0bf16f917be2e1872d09a617bc0f24beb807e130a46ec08f18a2237493348899aae371454a487794d221dc44442278f12089a145c7cd0c1a184c1454b038f3a43da2f7c7770ed625442f74499960612625f3c27323ce021402e4bdba10a42423b4d35511ba32ea328c7dd23f500363e785c30ed2194434b90d50bdd000e359800d000612ac7da83c297ab060c90842c983de49dc1644bcf9b6626c21a1c3430709193e399864f0d492afe55f8d8096fb2a4408544c389864d02171c4c302910b8617082e3003a2df23efc3090d8a16c232ac7cd247a19543ef4a9d864a2a725cfc2731b0209cc55f470b8b8243ec87e43d984b6097c02e4019979e35b45cf870b02062f5431992e91cb200641ec844a97ab036c84b4bcf8cf645141c64b9f8c6632f454d46bf8e5a1afa570cb73130a11545b84ad39862114c4e245fb98fa17ec76f4a05986e03345dd477d9aba2b82038c071239e335231bc63704e90a762d085a505391dc685b8a9b14091b363668c2f06ee2b4a385c77d0ee21c2a5cec01f1afd2e6e20684e4972f3c542ed8f60972b16ec2da90728f4f007c36c422b8bb608aa3c4c79f0f4e1e225c4c33f121d28fe51f908a970b1cdc6e086f296f7007c5b6473b9f0a1cec75c47518ea244d25b4cc611ba6305a583c72d0c3d2c1656e8dd31591293631d8a4d216616ec8584a4d8b6a16dc85a47b1960a42aa36dc7b10db62ac223dc01f08f51ec61b287b083d304040f48a4c95f71e943cd8b068c37186c1c046cd8d9a) (ReplayFast.packedGroup 6 0x144e1c98512801b0e4c0064599872617ba2cbc3930d7d15e61c98b888ab70e4c48745398726200a0dac3930369147e1c9851e8a130e4c2d3433987260ce2095c393025506c61c981b0855b0e4c15644f187262bea154c3930551040e1c9810289df0e4c28444e587261c4a02fc39300bd12061c984ee85370e4c14d40b7872602da132c39304c911de1c985ac80c30e4c03040078726001a22ec39311dd116e1c98c0c82970e4c0a54403872629aa1fbc3930d8d0f7e1c98950878f0e4c2cc438b872623c219bc3930f6904c61c98130860b0e4c3d042f5872646ba178c3930ec50b9e1c990e885b70e4c38b42cf8726165a165c3930af107b61c981ec85770e4c3e7874d0f69079651381e484a7094c5b94187830e2712159c01f1676261415c8b7284db0d6c001425381562b7a097c12f23d1094677081711f0d092617882f30085068e3d281a2848b11b40f0c5591e65077e3ee8480839314b43a840ed82760dd40e4898f01da13c20ddc01505b623920c3cad701562db2099c4151d5d03c609d8e18816b276c64684551911028612180b505960aca045c2431522022c128808b0142091476340a184a6022e045825704963f6a045c24301164a4c771408b84863b7c41a8ed308ee1cec25b9139002a00ec5578def1dc229fc04588650b361ac435a86b311b23b3c76d82e7066e20c476481870576025e146910281173b7c23b873b227200ec55782431d8620d476984b70756176c53f886108063b2410d82f51d9e09dc17e82ba80fb1b1437689e124ed01be1c985c10e521c8c3068c0d1af20ab2001c00307c63e3a001c0031d7601bc0ef807c80df3de40018ebb1ed201bc7cd808b1f2200d402c81df00fd022e2ed81bb1f3a1a1c124801f026604841498295119e3dbc46c857d1f2618e42398ce91e0901be001871f1d75000e0dd8f9d1ef2000c04b8f9a80073de416781bb1f3a16f445c886b100a000c78280e70a56002c128884e8007000c20a8f94800b012c31d400383763e742de88b910ca236443588491ef21a2407880031e0a45f412181e0800706ec7ce8029059e3de43d686271f2618a47b780f10b7a22e443188870d12116c211878d0a7e028443288d90c9611743de8625089a21ac402886111220eec052852b00de328c002826d01163e5c00183c707ed0b3e00f8f78847b096c85741e1803e06ec7ce82cf227e274c149830483bf3de40f7801f03763e741f18f8f0b7a077c7ca80e1047a3aec38f8101152209647cd8f05048632447b48687005a1d7c0f083059ede48747c9423d9ef20f8c7c781bb1f3a025c7cd825103763e7413980e1109e012c13c8f6883bf09cc0dd8f9d1ef2007c3448b7283773de42098f9503be09cc20f86750375077e20f8f0508263e547bc80ed16cd06ee60f8f9a8267365c090409d87260272068c38b07222eaa067c39322e603ec01d91bd019e034406981e303ae077c139928f128e46744d585a1127a04cc30d8393235e1e748b38e0081f726ac069803b237a049c06881e303ae077c1c9919d0b4224f48d785470609033e06980cf03be007c01d91bd13562a1c07d91730cfa251c11e81330376301433c8e9911c904ce1ef80cf03c6075c099854711ca0c163ce9167010504ce09982db060a33442ad85391c2a13922adc8c304ce0e0a29cc1e30a722af489b855a87bf03541ef91350c370b6c05f861a95fb418c556c2fb1efd299e82f85d9209119f61c981d703be24f42d0919c81f726ac543801f01f203ec33e902f14ce3b42543c25b22f9299e819903121b2095c1f19173205640d4014918f0e36356233ec1d713560e8c33e4a63a0ea0bec7c3467d872600ec8de80d501a6078c0eb81df04e6467c8b9919d04b6168433e893d0106151c61089d505b6300a4d5c0f906c2467a2bfc08f0c4e4ae22bbc3af011e15fa1cbc3f9089507c60f88bc50aed0e4e1cb83930bf1267e1ad89aa93031ed439c490b8e36095c66a40c981920fd2479cf2f01d24182415c0e701e23d4a405ca8701d203c4798415782b2055a3e2c7f51ffd1f0e8a48968877b16e41de4071809a01c2037c0e9004a1fec402806f001645323d6c6890c91113e2278b148e1707f432181c2824746b470881230a8d0b1e00f82c716011b261778f768d57365489482e48cab1fd47af405b840a016a001c5bf000515f62de913e824316e40904395805230aa05cc3950171123e00a848e83f72d8c2be81fa862707dc189430f8b4a0c3a300c25b029d02f610080bc8a3f170c58d40b78f5602da28ec51f0a3913163de8a66847308e43644191872e064214cc8af22ea22ec1c8880b05320544941449b96a624ba10fc21f04e6380a240c6ad0fea1aaa0e4c1c901ce390213ac1fd0a36242a04ec09d04e910b6130923683e307c40f981f512a910760558290882f19744c087b50ca910169468d710f590f6627d80da846b436c2d8823505c90b561398e39064a0cb46c088c308590b4676f80e920bd0ac65378bd112ad093e12787c30f8a3042127cc5f0f963052123cc1108aa304a09ed13b04c102d64e68bbd05622c9a021c13d1f8e02d47d58043133e3b0412382d11ed5091e4cf8ec1049e091c7c4424f816a3eac09e8fc7133e3b041278fc50b8e012c2de8d551f12039c8ce8f0c849f012c2de89dd049e176c4308d51105643cc1908aa485a3)) (q (ReplayFast.packedGroup 6 0x138c38885b10b32179c28342c3800a0b6c73586c3037a001c2b8856d063639d426384072732393c38a872d19c239bc43d84b305850c6e0de85b9000e101c7488e4e85b7001c0de84ad0906224c3f5887910ce29fc73d8ce1080e393a0dec1bd0ae615bc16d845f0aa230d216dc5230ade15b462a85530ada0f8c04b8d49042f2b740a08c42837b06f470941d18ade15b456e855115b506f6547800481ff00fc2674097a4de0012003c005000e49bc677400781fe342401780070946025a0c2c5b9078503fe00384a3000a132c68e8483112621e407f8d151a3647142078d2c81ff0fe468d40079a36001c2068d08800f03fc68d8005095a00bc2598d1d1a421b0c2c481851a4e170c2cb872d0ed61ddc299833709ee001a0c2cd1b0b72104c1fd8d2d042e34520a3c62f05b503fe07f8d09005e025e68d83fb1a2a104c04b8d2c81ff103468d400581fe1034002409795264712002c0ff012e0c6c002841507f634b46848d150c4e471443d886d0fd6218446a912b19de06141e68d1d0992051a0c2c097063634b400284a3095634740a3c129028e340c1bc910281ff025c0028d1b01fe061473581bd1c2612dc73b8036837b025c20d8d1a830b12ac0c240ff812e346c07f81858836384a07fc0971a360c6c73d800501fe336401485bb030a0f0a07fc0971a36001418d8e7b01fe00dc895818590c221b48e284091c9d03fe04b8d1b007606f44d780fb01fe0b3a04bc097000a0c6c73d81851cd60c8c73784bd073607449ae8e1283a3061473583231cde12f4052856f077612dc0e883cf8a9631021cdc097000a0c6c73d81851cd60c8c73784bd0b7615cc01b82e31bf60a343ae88471c9e316c1798dec864716ec1918e13005a12c41e18867114a12c42b8856d079d0c8e0c28cdd1cd50b8e0948146830b061470982e30802393a171c1851c2615cc672887b0fd611e41e64185805a06120cbc45f1109025e04b839b0ae615bc2b681970ac615942a9855919322bc463a846108c60fdc5c541978ae615bc0cb855108be31aa0cbc5730ade15b46368c8108c215546438c8b0c862e0204bc19707360014171832307fe1034094809707f6383204bc4a30ae6189c672886d11aa051c04b8df687ff0c8c1ff84b5081a35221ffc40d1c350c8e2dd84b107f6228a171c40d05c600b425881851d010b8e70d84a71c2d065e002839b0b7611e41ff81970ae60fec7068847003e36e20cbc3ff000a0e6c2dd8573005a061425b819707f60b8c6a78847003e34fa0cbc589032e0c8c2b385730ade15b41fd84630aaa394c4ef8af10156211a191c5890ada3182171c3ff09464d9427c85891aee0c8c17141978ae615bc2b6819718f50c8e2c4856d036a104421d83230f9a3182208c5730ade15b42ab8c7487ff1b7400243f78c8602ac4f2439b86360e6c2068e2687370c6c016839b1d2a001425885710ada24fc43388a5079f1c74290439b805a00142df831b0ade15b474884571cc63a242c4854b18a902ee05d918e864713541fb8539199613dc2a682ca8637106418d84131c250c6e19180050b7e3a4418d841f1b9e33ba1bcc01f19f50c8e18d84071b9e353a18dc005083e101c20c841303a10b0e0ba88a50a49074668d8e4f1c2616fc25b81a999c221d463440bba2961642040c19b1c2100160028ea9082639fa002cde1010239fc0e88e67086618f42b9856d000a33ac509871f1d4a30dc34380bb1871001673f808103a2399c1fc8e2d035234c40738005184636220d4c1d10352399a0e8ce7f0c4e378400f81d11c5a104469891c5011e21f4436880511aa14ac4cd8ceb090e3a920e8cde1003e47140e8886d0d0e218475291590e3e33aa0e8d1c521f215f2040ce49058633ac0e887e310c20c6c2438e2d01022d44698431b858633ac0e887e311960c6c6c485df1d4a37842da808b27150c6e1618b6519d507462b891530b2236240e88ea481030b0c6758e7f0ae615c408089af00860c6c43087e3079e454c2c880451b123a9412d8080863700bc8c742c38ae615c402683cf0fc621848ac831b1a620b0c73f431b8ae615c402683cf0fc6218443888791cfe00946728e67231e0fe471642c3882238b210bc3c110ea47120d4c3ff1cfd035e2b285570ea214d205dc7db0d4d02664cf89668073007c8bf403380722c841918032807300cc5db803913fe45cc7a788ad00b500e65db8033073600e4161805a807300e405d839b22d609648b580d31a6a324471180990352262a01cc4690071016e10b8311149500e602d844d07360b0c01c80d70da2007c91042c3941a08b443b85350585035e01c8dd3003e2d1c18d8a228177034c6a6825901a60e6c64887ab0f3e02ec38f873310ed02ee66780bb124a088202dc35100b60de4312405b87362d5421a835101ae016c312c36506d22e1a02dc20501a6016c4708ccf02561bd221ac36706ca2ac21bccc91080a1e2210bc31b17b900e63fc8a8480672edc605820b01a600cc46182168067052c0198039020d085e6058a690c4a085c54889c10f3e096464842178416034c0838a4706c610d41bc82168c4b18945bd855d067a18ee29e8f828c4b1bbc58e80428c370d6c48145ef803e190c78d433b83020cea2d6d15f0676060457345a7956207d40f989828b37010c38d8f8487270e4c4c044178726105a0b5c39302d5) (ReplayFast.packedGroup 6 0x1fec6f38ccd1fae412495482fb05ee418c81786c50f0a0fc489284c70a5a1aaa243d31d1fad120e17782f9203e39b4817412783a23dfc0938483094624da241ca9116ca3f5c2ed82430e36151481d41d183a22a4223dc4ad26ba40ea23cc5c708af179c1634449a72a412221dc5270867139c954442585da407a175c2eb107e0a5a0e8c2591fae097c82f813703a22bf42e786c50e8e1bc43c084d309ba09f421941d183a21092219d05d026e40ec3ab802f0309074621586c509a62a340e8902e88570bec831442584be27fc39b441b94e6020c18a913717ca355c4b844178e9211220c2cc4b253e0612208c9c51886302c5c18c44881f170416341918f021e1c20781910cba49ac4df440f8f0e46e42fc44018ef61e04200855d0ac6107c209867515d11006139877b0ede1e0420084170e6d10063c3919701050ffe2a180028347068c56140f98dea03e409543f9817a433a1fbc2f905ee010a0f6c4cb26b906ce00f81ef2396261a0d5c1ab036607b21f8cf7f05f60bb48318747203d0fa62d485a3058d0d260a4800286872adc163433788060cdc163432b819e043a18cc6cd12590b1e30e88010c2d0b0e1a48402849f093c144c801029d093e3388fff0faa104c8fd4077925e01da11fc68310860b0a11dce2b19e907ee2798801095105960888425240e21c2050c16503f602844d341fb803e0caa0dcc01f143d0596163827308f5035e121814f04860592050c2430142022c11f81ef01421f64384809520ee468c493828921520d0a050c1b901ae1f640fd80a104f24b220fdc4610f8a447a0dcc0d70cf619bc050c0a101ae090c54880d50416351a06bcdef0fb2090c06b86fb1076022c35391fb047619ac04a90770b9e35e41db8af8834704fc0a089fa81af37bc1218a91003e1f644e0913701ae31f49948ef5128a053c7794165847e022a06bc9c1226e11b203ec4b72081005e83a871b20e1004e0098bc30105004e5e183e90faa004c00b85ab0b5e169432a89c30d8a17e406b8546802f0fa400b841300270fa43ea86a723f610fc0b280130b9e23fc110824f04c1004e37d83e9087e1f54353866b263e1aa420a81651786159c0fd87df00fa151c93582210372004c6df81a283f70fa42e7843e82cb2f0c1f4856707e21f5491b931f0df610fc8fd86a7063219ac0b283b703f50fc65e1846486673eec50a8333163d0fa61f48bc3100211921f4c7d52152200492f43d382b22c221e2c76b0eee0b2a1dec8010d510ed61a491aa86e712746ab915686bf2db405589c4829b00fc892856702990c5e599846c8523105413982910b8e3bfa148c71f12fa1e7c13989c104f2478c2fc424f80220d7a06bcda10abe035a118c80122f907ee3629124839b1ba4297416792e214046fc882880c3014c2254023900201842e586070d52007c226816700460d9491083b082cf01842d0850b1002172c98f89710d521184772833d0c0e007c1f185cf094619fc121865107ea073428082310a0e28cc0b341cd8b9620043548461228e461c492416789921c9c52783bd167d018618b880100c21aa42309187027b200413981cd0279018618b833d12e2142c139863d0ca6196c3888607091e0ed401181fb00c212341b9824f11820a443be80ab1b49018613988010a0a059c09e85f3080e01821dac6530e221f741da83c50a090ed63ee8801091a104c1da43178a1620044b883d30a02088401f8607003e2ca4539831714910f4e139912f006a0f4c98f89628767119c19e41b78f0a0eca030c1dd03aa078c0db806083470e0c0d18a5c83d720ac47941b788c217420d7c25f07d100c6018912f035e06dc0f543e9a67e170c3968be6879f1cb47d185b317fa16621e6c6e50dc246344ea42cd859a2fd21cdc4e501fa0414585850886ff18544b44299a1da433a002c00505310476002811c86f300143104323800a25d218dc00511310c16002882085d7001440842db800a1fb2161c0050f310abe00288be85131de43b682ca848b3dfc5338ed920924d2c21584a083d70c145f641d185d60bdc80f81eb1efd073602c8260838f172c70341bd97b6249a0d4c65b2651043608680d505a906760a4856106fe0abc29b41978a161cdc19e41479ea21a1c7a9412d83de495c3fa82888177241c0e58952812f13049ce400786da0c32002c00722e6001201bc8d30b8643f40a385b0800f025c0968551000e04b401b85730ade065a003c007025a00dc2b9856f08be157c5724007825a00dc00287950ae615bc0e681c70f1e001c3c2845f12da31da003c037025a162405d81bd000e06746a78ce110da104c4308b511abd06760de8007033a12cc6fe412d8ade15b462a852303a2154c2b68c430aaa1e540e681c70f1e15b44b68c60817702ec0968557029104b6270800481770fa401b845f08d2119c122409787f600de05d8097006d02ee0de82c31cf616f400282db1cd6001c2b784c7017639bc25981a9079e393a05dc2c31cf604b473a80bb1c6e001416d8e6b098e06f436183bb09ea4e5c21040bb800e06f401680ba825b001416d8e6b098e001c0de82c31cf616f4361802d0b8604b42598e6f0e5a4d7c3ad876b0eee1e1419b8dfb0b620674146876911ba367c31c8e4e825b00142e182db1cd6131c00381bd058639ec2de86c30ae615bc0d48e4f17be4e5c096917907e2)))) (q (q (q (ReplayFast.packedGroup 6 0xe86207858d06c60e8c4c4806f03ae11ac74f82b2871b1f6425a43898fb215d2156c73700023854976406f88d64ca400f89d916e900362e18801001a05cc391872905590036400806f00190cc64fc833113dd0b363ea86a50cda19ac544417b8dba05ea15ace9d1dbd051e51e80e7028d081e2d185af0c62110a08cc775059a366208bc99317460ad44d640618fb2462a015c71f00561cdc89b837d00c2432450e907280c31c7c39b9137008a3854837806122b6130c303864318cd01865b2804508d64b247ef85db0e3e022c03083e3208901869328c6318be273c5df802d0851011634385fc805700d489b802b06c6468c1d183a500fe07543ce80591a4500ae89b871f16ca00d41be802b003e07bc5b984750d121a1c8608fe9008a404c90e84d100fe01842364045803e0e22015d13716ca1c7c01a837d1fbe084408b820b0742081c03f912f171e00c42358ae9235a011479884232592010c015838d024a2b8400083fb097a416483481190aed0e3690e838d00c1045e5b28fdf04221c7c83985db06fa2e5489b803522d2459c29e853b0f3e128c2738d5708ea045c90e848120b2058c27c83af0c4e0ba483480750d764c849a1411796ca44dc54891690a76355c38f907306fa134c03c84cf024a045c000868517e5133e5b29137099d134e5b28d5722d200c40928d7e890302742d188fe86fb2d9401a907503de11d410f9075003e2d941be91370902134646184cf8a76355c6bf4481a0ea1c7c0f783f516ca00d423a82b288372c2c05c848086fb432c5b2871f06fa1cdc20d41ab88d2181a065c1ab0195131e2008b02898709cc6d744c19d7a039c78443f787ee183a25fcaa3154e28b225ad0f50e7112a64669245052d0e4e5ea87910725129e27284f926c912967818f31096e3c8a03ed07300fa3e12250c6e30dd227821ebce0f07ad126605081ef201e1e9a1f2c28d07c908c66b88231082a1aa21e9c6e723050eee22683ba872714441e9412d8fba04b2086c44d021907260e4892e85c71c141c941bb89920b8a00ec01d037503ee07d89ae847b171c11e4497952217ea247c4a309310c3e2d5830e875b0eb43f2448d8b72366a0f4c05903d1121e4b08b3689074144177901a88f7289447543838c222a040e5922b11610dae1bb81f70c8617bc3c98e84851f0dac055828e82cb3c9c79681651e490e061c18567070106162dc818482b7056c8c9446b88da4ca400041d18fae1baa0d7c7530a9206bc0e8444983f6087a21dc01f131910ae28787431f5212d485a442590020212164c2c90141108621081910ad1100e306851e87e30524102814a87af1f54327401b803611b21ddc4df05a90e5e6298c4d186628ac4e343958e1246fa15dc3af024d09163438ebe8457158c01941fb83ca02840f78aef17390796461801f12e50746529832d180106be40b8bc682e72ff4900414d85aa4ca2094c1af160d018602c8060803703641cb400180364d7400040978d8a1e14379401b812e418c26e800180021c7c0944001825200047bf903b005e006c3ab809720c6417482f85b9030a16747eb41298002006c3ab8483003641740008f7f1db205cc3ab903b08f6025c9499062812f2ab4000c7c1012e418c0008ed90036417481d8c9318e60fc4435905f0ff60e54247409780023b646e79061003641749018243012e417c93f8fd702ee012c99e87b92075025e04b848c824f00942da857e812f000400d905d07760fc425184a5012e416a000c01b20ba1c7c82f81272406090c12c8fd7025240ec63788cb21e60534000822b05fe0c0486e901e829b006c82e8127240609647eb871f20be04a481d8c6f11a221a46e7918f20c104a699e81278e3e417c83182ef203e0f8c093401b88562fac21584bd1efe006c0e88425093a13d482484e71db205c4013824308761fc412287e304b6454c7eb409782521b0c0a6401b885611ac21584870946025c00d81e520c640ec25b8f7f007e121c81d842b0946025c00d81e520c612dc2618f7e83cb1cb40fd81e51b1a0aec30f401b8856100c24384a3012e006c00a8129092e3dfc1eb83e926a640ec25b90630f661662201c42b090e128c25043d7812e1cb4224401b8bce13d49a283d70036474c2d286cb144e35ac2014097890e128c215809709ea128624e84a1084a3dfa04bc4a120be074476c844904ae025a224cf7f090e418c2248900812f12840e8842b0b9e09142739331012d12865f5842a890f074476c84870856171c8bd84bd02161eba243c1d120be20d41f8444988d610ae0e88449094610ac83184d70b9e0fc482f872d073a074476c84490856418c26d8f7f02e2128c26b83f120be40ec23dc24304b6121a215c6d30892128c0e8847b07e2417c215848b1efd11ee26884498892418c23d8f7f007e0bbc94a901e891f46247eb447b8856112682d844924de11ec7bf448da67a40ea224c4491efe4cf4246872d097e1b140ce448d83a2120e1f8905e8893112439693510d8a1092224c1d120be4d741f8443b88923b620e8c43b1efe109421d81d11efd10ee38f905f24de418c24184d90875120e38f926f20c6417c9ae843b824e0bbc80f419d833a1bba1f8ced920760fc47bf848d11be379c7eb88630fce219c45285b90906242c38d905d209205dc21d448da4de418a1f8c425026e40ec76c88df10d6) (ReplayFast.packedGroup 6 0x19948778541047d017e38f904113fe411423480fd020a40fc38c8737032e40fc82182730672158c2b284bf02ea46b47bd403380421c7c234840504e6007c0fd8b7300661ec40cf860680671c7c08280fd152201ec4ff8463037a07ec010840508d209cc0f28d6f043211241d1805f02c60ba40158033008a0bbc83e403385de41ea010c17f0e3e041407e8a9100f601e44ff8405149a11a4070802d0066007c0fd80ad02420f0c4358805015e02c4044819b004209c431b812b16160d2c2728e0b26ca14ec461827a824302b401981fb034102b6139803302fe1c7c08280fd152201ec03c89ff07f610145268469015a128c39b812102e610aa090ca9100f603f41f840ad83f6007c016827301c20f0c4358805015e02c4044819b004218dc09883390a9e15a48ad85ea806705fc016871f13fe0fec2028a4d08d21134070818707862184435886d100a00cc090906b20e2415c0478ce51a0e02b470a8737032e130c2b186630c86398464f412182fe00cc016846313fe2a4403c82430e3e2d9470a8135196100ce0bf802d13fe101438f8a4d030e0f0c43187e710d6201408280fd152201ec1fd846308d2090c226827301c2142c01985630aca13540de816b00860df4828905920e60f940908d070c8600ac5b441bd9eca11da0b5c9ff006613542b2816b1422230c13d89be835b3e149a48f7c82d71c7c4ff8033097a1354202817f005a29340c383c310c222440b587151ade139c0d68cf10b3506b638d906482d71c7c08280fd152201ec03c89ff006613542b284050ac605fc0168a4d030e0f0c43187e7048605ac87083a30af2293c9a4848282d7230c296816b004204ac0c6827b0f4500ce0bf802d13fe101438f8a4d030e0f0c43187e710ce23144358805020a03f4548807b08c611a4121844d04e603840198c450a7a14d467c809f0526199438a88c308ee13bc6688089015e02b40cd8931037a06b42f7864306ee11ec60d41bda0a24d2483941ad8dbe1ac435986b5073240820c3c0fd152201ec4ff84a3030e027c1f884ae813f2a4407e81050262129c04f86f4830f128c07e8a9100f627fc1f88e8282ff04040bf81ad030e3c8a0d6c17f094611a420281010e3e09cc00f86d1035a3d740228f5a835b07ec0bf81a1894611a429e819f9186087a0c3c4a313fe2a4403d810101fa04142528f31071606b425884ab1e56129c794417f88c627fc54880790486040438f8b6502fe007c0cf8f2282ff2d945488463080a27fc03c824302021c7c1398b73030e05fc0cfcf2d1c7a04d42a2417f8e3e0404202827316e6061c1d58b651522041407e807b13fe0fec526846308d2090c0fd819f1ec63c4c7a68f610422189c0d0850b08ee3d2c02885df037a230c42685eb0ac6159426a84bd056e2ac47848f570eba4314017817f1c9906f610c8d7e83431cdc3038f5a833f011436b8b970a89061e7918f470d0e3d220bcc4690679045e08b8ba1140e045c5fc41738946007c0228519143105663ec87d302e5055e0ab89f9062227d20abc325062a2b02006c00d246d05160a2904b20da3f6476e9023207e01442ef85bd00520c0459841459486236a094d1a505e1026e04d845881ef03dc40083ce81ef0f8c094872d0b860e72078ceef02e23e8204bc69f0d361f3c40081bd049e1c7c887840d00b900168668ad7226e4334534829f138a001462181490276311404b80f1148a1432078c09708aa1f1c53490cf116622d440990eb01ee0b64596815902f2051407380f0828b028407a40f78396073c0bc80e30341025e22a8a69012e2edc8d18e9702ae03dc28a90cf116622c4409916f02f203c41a8801f01ce24340cf818107420dec5c340f18a6a3e0a04bc24308aa1f1c53487150722199415c80c501e2210447488cd2332025c348922f0c5216d42ed80f70a2a32bc3ac817f030209a430187e7106503de18a8be881e3031415c8455116e2024867817701ed025e0a282b90cca1f64466822323c647540ea83a701e2025a0a2c53512f503c630985351ab5001689b8c43234627146228455226e29a4866829f06a200141bd80f1028a3a2c5c38187057d05166229137219a27141a88a69053e00141bd80f1171a3122078caed120a2ac2002cad706a2311438387d901e2051454a91350a162d4c16990cf115e212c5fd818106761cf43c982cb0cf62edc15c80c5000903c653483a106a2311422a87c714d2060407843a1862a2f4a1c4c20123fd081e1038af486bb2d6c5bb8db716dd0ab65648ae31b6e2b6a155c9a517c10a9e5d2874f03190a7e18982a705550a2e2e28456825b1f3414591008047279c946802280df2dc45bb8a1f12ee2dba011c0230fba1f4c09685cb129642dc32f840f053e0d74209841f02160ab4236806f01be0aca14fc12d00461f4c3ee90b7081e09542e5865f0c622a6c1b7879f12960d8c1d183a103a6075c3b88749053e0514954412d8fb2008e8b381d71382172c4a580230712110c316865308b61d2474986088047459c0eb89c1074a172c4a580230b5216bc316865307d2116c2368e070e92095403183dd09fe2202011c41313820e942e5894b08ea04b4118802324d61a8a23ac7870cbd11b6318862d0ca60fa4417835d00dd110e8b381d71382172c4a583890b5216bc318862d0ca6381c41782b308d50e261c6800d0711)) (q (ReplayFast.packedGroup 6 0x411408088730ff633349378f7a82031a148218ed3022233d481c842308a6102c085932912ae05c40f08f7a80e33b4c12b807119aa102c46581d9207101c67918ed3090e01c207ec06f0faa1ab4655866d0cd61dcc1db80130292068c7bd40f1a216145a069c0d30042042c69a8b6525920b52007c15302aa003a037c06f0892041c037c06f01e20282037c7a900de0282078c06f043e093c3d3406f81e21e9c4458351219a3bc402b87dd1002007c24c8a1f16e22ac44ce8b77089a18f472089eb00de154c1af40bf817e4492078c01f05663a6c50f40c3853606c42b440bf8d8643c204ec021021500ce6108194804300cc92f80210ace030c05f809d00661134078850b01f903c60108567018602fc04e8033089a03c407ec6db1ba503c60108463006611a407885630202050a078c97109364382061c463004200cc23480c307621f34078853519f2041407e8102820b11a406180f10a6a00cc1d88463004209cc08287e916a648646ab81c90c6a1e146de4105818603c4010846900660ec467c85350f9a118c081c2cb0e9e48643f440f1804211a401983b10f9a279c08087e90e121cd40788e5c82031f3432b923901e30a4420140bf88d202fc0198c10817f00cc52d80210ace041408180f1017e07f404e80210eb600cc209844d236a22cc457889b22ea21fc080812106a20a9c1ac837123060f4c4ea8acd0da646941e6854309762b2c05c8ab914620a0c877412180421554080844d03fa041407881030e120274010803308d2048488d812b02620a6c3308ac50bee2bfa098c021006608bc001412b8dce17741ff4121804200cc23481210dce17740a483fe82431c243e68734820311340fe8105236a22d446487c701e2040c01087cd013a142c28d81010e6217dc34986650455041613980331825040e0198082820300cc3738c0a81e300cc2fc40c38ac6008205fc03316b502760198448804300cc224803308d2030c08080f11822118c04e8205006609cc05f8c130066190c52d803308d207f4010850b049a126c2fc4021806600842268f4f017103c6192810106ca113491080f0820300cc4b940c3806625cc019818d08d224c4081810108c604140618aa0820b11a41398a9c8203040c0808469089a00cc0c684631ba6142c924849b1799040e0198469182200cc1398c13020a00cc2268102820b00cc139810515a1030e3218120813b305c019c09d004204ac130822313821e748ad820b082a25f468583c7118611a48c388290186041c1968032820f007c46186d8818706e44e087b722b6082c010810701864554226827314e228dc397883c825704ac4618b0c8257027404582430042467c8aa804e813b230c139861f0b8e082c20983e308d20084139836313820a445fe83e9058e456c1a1879d0f3605642f385e9233a35044be8d0b105202742458221002a0b941a783850aca155c691848f028a007c5884101889a0402090c469089a23ac3318c36820b11345648b5b02070dac60b410186da488207ec2911c1d03c62348a6e817328240e18ba880e3095c0128070815b17942f18103216d011600080a1015a096405c8045214a007c50f8dcf01e102e6056800104b60282058ca1708522532056c001014202b400080a1008a1c3c85240ad9002097c2e380b1251e02b448a90a50322197a058ceef0b8e3f9400081ef20060a8414a919d0002007c7a2867503b502b6022825f1dde171c9478f45015a49ac7d040458c7a000485186a9008902b609b800101ce007c0528065021603c44a640a392fe238c8c9409fa0e60bec7c240798c020c2202fc0c50572250201ec2fb0d91008601e850b13fe1c7c39b803d035600f428580fd020a01e40cd8a9100f60b3c4ff8469067a2e6c251897108c6007c01081010e3e02c45b283e311ce455c59f89d70d5e061402f4079807a01e404f84690ef9027e03c803d0aca05e203cc03d0a1627fc38f8736807b027c4ff871f0e6e2a4403d80fd020a00f426a814a807b00f42b2809f13fe1c7c39b803d0a5a03f40108c211522230c082807904ce2bfc263841b070101e61fd810501fa2a4446189ff0e3e308405c812b004204040568a6d0ab607748f2403d813e11a44ff871f0e6e2a44461802100f201ec08080fd020a2ba43e680a30ad20fec05c803d025629b2051c53500422a4403c807b020203f4082818905ce0fec05140b993fe0e1c1fb40b196a62a4403c892f226a05a4455839a815f1d2c62f409f8f4e027a056c0211522040407e8105161602e4536409f8042020c523915b08c611a44ff844d0e3e09cc0198e150a76027c5de8a711872317458a8321115e02b45f1409f88d227fc38f84630106456c0198e150a7627043db8021148e113404f8b711776281463086431992227c41e409f88c600840418a47217e11a44ff871f22b600cc70a853b013e287c59d8b6b089e0c844578b45015b45d487f8d56813f11a44ff871f1c2a14f40108101089a027c0fe81f70aca27ea04fcddf158a18f438d8124806709cc5ba8c6314e630ec62f870b18cd00861f18463080a098c4ff8a9100f201ec12180fd020a1c7c52683fb02fe008401990452086410481c8b65026a017c0de80ad207a12f404f40ada06e1c6c7e88211011e189c1d78db50d66208c45e88270fde21e43f383ef19720fb467285ff0606) (ReplayFast.packedGroup 6 0x431440a881910361914320850b114e43ac91a8cb307c211bc3598447177a031419180f302a2046c276804502de121462788970fd61114673850502be167c1e48c630dee089433387190bc101160aa8a708077156462e89cd0402154c62b856318ca1134930856511622b7c8b78183034a2dca019c007217a105a018c087006246742d285a1233e0f8c9478d71010e00ec4d7823122e6011405881c1070e030404d8b7f070a44dc0448415000200cc02384a30a7a3a0a023d137016a154c0234033812a00ca023d1370486027c5268a630d0a011c0218f7b1d72166c69d848d221227a464e8c9b194217542eb80ef0989011e34282fb208a3b8c6ee8ff517de0eac638802902e2084c104886110c6354402487e7008e1a845018a97128623da067c2fb20e902d66228005013e02d4342801681630d840e081ef003e2dcc0528387018213ac89b8923167a090404a843b065a02c2022d19d0b4a0f8c9478d71010e00ec4d7823122e6159c06080cf082a00042fe80870ace15540b0919d0b4a0f8c9478d71135e45cc02285630002127c00f8cbf0222358453440cf8ace15540b0844d0ac6127c2ae81b3095e298c6228685013d021e067808722b617e2043c0cf22b60084015810b0076033c8ce919f06c20e042d1822d04661d3c2398086819f00ac010810b080a033c09a802b132104d6202802b0042082c195807a822b317456f90c518c90436010802b25e103e635b86b9055d034e94984c715fd02ce010802b11f5027610882ba80f70274015c06f0042000407c82d501aa0434015871f004209cc616807b0f561e7c70791a50ce619dc18383b7016501ee4ff807a81672a7c059407b81f20b54010920d00560eec72b871f18422bfc07c82d507e6008406a8c2d021a29e40158a91118601ec38f827301a6239c94c838705020d345b98ba5147d043601580f900de1c7c010800105aa0434204920c821b45cc70740f98056008410689e3202a157c2ae9137031a446c08a402b81d62a44098802b07761e7c4e08082805704c416a80d5004200ac041820b021a1d9c9548b0f03d100ae098808305aa082c38f810d004227043cf920d239603e403d82731e32102c0158bf305de435a086c20b226e0432098c021020104ae01085c7233a19d2090c06f2061043e13b822081930484118800704e60214400931f225e00d40878b65027a307403f8243171e19fc04180c9178646b41f180550247275c691904b207e434c8354121800e09cc042880113fe10fa08ac1a3070e000a087c467021d044674684ab096e3ec2024c049022a1f82087c273084a01e2083c33105be0cba082c39105d503f6964846a81b720040038e4680f31aa4003c103089a036c00384072171001e03c87f5020611346558da7000e03ae89b8082800f01e43fa8103089a32ac6d380db04e618f40d4862325ce36c4011801f1c2a0c3400386d301d624bc4b8801307620e5c21e837e81d709cc08180790fea11346558da725ce008c186831d055501e611880130cb6040c03c9137031a09cc31e8551020a03ac07e410580de25a44d889d1139207d46db40fda26e01bc0c683871e4101e608280790206113406d806f0cb6142c139863d080e42e41bf86231b620ddc07e830d23ee1a348f0885b10aa30dc4e588091072031c05580f302ca0a3a07ec103089a036c20390b900f20f8c32d8ad903aa348c1eb80fd1c5243c2075c18d00de03ac15680ab06b9041603c8103089a32aa03cc65910021a5c34e8337152220d43d288010d2e194c32c805d073a0aa44d080790d31040e209810180de0002003c0071b61036e91b880101b6461c38740db81b62d9406d81011521036e06d880104c2172c935846101b6040c95488010cde196c7ff8105226a1d1c03789be820b4dd420384468207036c400866f0cb6118492b8013070d036e06d8dc50832017206dc10307b2036c96484fd07aa201c1858461258a0b749204007800e188a081c9e70206172c40e813c8207040c3fa8cab0b9609846d3926b230e19bc0ef806f165229cc1938a5a8207279c7d981018fea1c3a07ec44d01fa461c081805d0a5a372a07ec1050a62040407e810704e6158c6d841078ac62112080c1050a6204042b289f08203041429882730aca0dfa07ec1050a6201bc07e86d30e561b8c374872506ea040413982cd0bea49044f083130c7a17c439e834503be0c3207ec531020e19fc5d980fd0cfe230c99441078a62142c03783d7265231744c788bb10ba2a0c4618c12820b040c0828559029904166ec84a11a49040e39b91ab0dc6040c3ea82e32481040e2ac8101a652230c55f40fd864a360207dc0fb0fc62184465918f209e4d2483840fb81f6463c43187e701fa3f6c9a48fd281fb145c6b9904c81f7413c28b8fdc81e306b47be80f11ecd01c6045826100ba0372028c0450e2a01bc82090370bb201c4548825904863f4402880fb1e4603f413e90430c061a145fb84cd11963fb481c90f304520a4c90e40fda51a01c207dc06f2082011407d86851ae2410a07dc06f206e01c454882591fa2014412180fd2082176402287150c0a232c3f190f307a20fbc21182ff029a3bc45a6407181fa01bc81b9041008a3b4c0388a7102e23dec08080fb135e043c461820502462d32080c10b090e2732038ced30e2a1a1482180710b6e))) (q (q (ReplayFast.packedGroup 6 0x2032069c02101b9032e010896a8183008444a40bf80424bd205ac02112bd02ce0108982816300844ca40af80422562052c0211365027e01089c4813700844d8409780422742043c02112ad0216010898480ff00844de407b8042253a02cc02112b9015601089a280a700844b3405180422522023c02112a9011601089b6806b00844dd402b93720086043810d008e00ac1b180350042014404180d50e121f3402287331cba1b940c98128808b0114309860d02521004096404786c617e2015c3630bf2014c0238363005600841398055216e0dbc041810923c601ec02c809480f700841398a650c32483202cc021013e137c9068de907721cda02ac053008a108c0238363048604c404187150256048486c813101c20974302405386c600d4028cb9f0261011e1b1818c808b01ec8be80210056042c0228a0b006a0114592804504e62c9c0238aab014a279c28587c700a601449878b210aa62c8a029c0451602011c555835106ee3a9c8cb8b2a80a31f1c7d28e50808f00845be4045821a00ac02380870242095c022404786a2011c2b580d30319011e1a8805106c6011a028c351232e1192023c03504e6191c18c82c50b9a041c11c851d066500d601580210216021c8cd8083025645cc0e885f880370144037802b019200d403f805300b2021412f8243225e2d940238715072a026c23584230bf21f6486680550036025c0d1809f07f6112a04fc6730cee2a2200dc0510056032401a807f00b2021412f8b8f00361eac183409b805600d48978b65008e0e5489b85f8808f00ac5b280c900de03ac07e8085008e01946d2809b065a317c9168bbe813729bc9168a3680ab00d4015807f00a6015496180cb1e810146015806f01920144075800105620cb497640518056021412f803500fe01641f1806f0192090c5c7912f16ca1c541ca80510bf244dc86691a308d6496c01888e708462aa407d409781e23dea035c1191332045c0a0826c80af023c9b3819b0c4e2184432886d11b20fb4628853f11f1011e009803a808b01bc76840398072004c9494039800e0a243e7899d226e001c21f822700f203242068563037e14f45948e8314d100760808467003a1f7485480130072011458c8039002604c44f3850b00de04040238add12d21f0c3de8d2908c22b52023c0130072011409880470652255a023c01300720114098808500de0404055838314de01ac0994045826225e45558b2507062c0201cc0130202001c01c8b2b15661c2404b83bf0ca2222472e403982020ca453a8013000e2acc04b86d4803b497c009c039003a004c041401d900201e4233801d008e0112024d0430eba4112023c801000e42443ee865115b203240e9826114ee00444b78221053a0d3a00ec045178620043ee800707ea19b4337931f0ca2004c121867f00de2d4c00e888b15b2203c0b391ad03aa0f8c0188122808b2f0c400800707ea19b43378079089a4c7c3ee8651002601bc0578045103e486456c880f0a76075470a874705e901165e18013100201e422681ae8073004c400806f0ace01e42338563076605240d1863a8027012400392770cc20ef4226880101b6011c01c87d5111a011402b8a591a6e35f4369850b002609cc33f806f031a2c146e98b69150647dc4e58a05186e310c3df885710b6214c42a8ca70282226c4049175118e12ec78e829712ca1d9204ac1490346000a024c007100210fc40087d5000e1b8c0e64047807220043ea888d00ae09cc1868c1104e6015c4d8820100de20043ea888d1812305c9308045115e45d487780c50f7a0e240238ac916b62d6414293030aae303a023c27300ae26c410080450cd2031460b8935126601bc0cd89ed15024b8c1c18817011e22bc45888b5015245d48b790eb21de3c7431584a9031a04e201cc8010faa223402b82730ace155401c8c0f061a2b240c1804504e6015c4d880c50ace2b240378b5b009248ca01cc05704e6159c40087d5111a01bc01c8add06fe012491040399002001c01c844d0efe376201cc273008a00e406280468073272c01c8984808f015c0378555008e012404a922116e102560c1806f246501262b386da808f315401c8b6e808b19fc02b800714b21f544008273132e2e9c0228bc10ace2aec4468bb50aba2eec2288048808b19fc01d800714b2015c5d387bf04e6265c0ff880100de01e42268369073e216c45b8a3708ce2eec02382750089015e3ea8801000e015c8b481d5041e01e498f83f50df60324707873908c219ac1db8261230e02fa023c03b04e6001c52c899704021f544008047157601245d3888b00ae34dc1a88bc10da64c7c39c873f0a164b3a024c03b000e296401c8b3a808f004c01d4045976e154c5dc403b94e2011489b8a71008a31740238adf14e20124632916117fe060401d8c4506520c54510861b06b62c9c5f1878b102a3a5c4258b7324a22ef2024ca71007631140238275116245bc56f8a71050e00ec62283751ca2230c12989cc808f29c4143803b188a159c6328fb90fb2438c5b9817b17fd00ee538803b008b0c94609403b8aa6315c01d81830aca2b7a01dc5590076158c022804700560084085836306a2070408a40479186130a022c0b30077154c62b856515be060c01d855918ba2734100856318ca1ef42518939127604049948b7304a60ddc0d281c5031e) (ReplayFast.packedGroup 6 0x2dca022c75b0da6159c01c805b0dca1b84271918d13c2011c028802b147600d608a89f1006a0c945674035922e04fc2c088b3115e22d444d887f21d612ec1928acb15a22ae405c8a31046e1d6446e402b80a2011c37086e500b627848c684e30cc200e42b386d300e200ac19280528057045409f8367006a01fc6c08099016202943e38581062a033445988af00aa247444d887f079212e4217846f07c21d5466880450055014602386e10dca016c4f0918d09c6198401c86e70ace1b4c3ad805f0196014403d80af016a0d6c066806f0aba38e402c80dd0b021f1c6ef88af0b0645d443f90ef050610ba02fc55d008e1b84372805b13c2463427186610ace1c5471c80a71402280c4f989fd040216043e3805f08521d8406282b9123a458c01291d10b6a377a053c0470dc21b9402d89e1231a138c3c2835b014e29ec48f8921147229540698a7c814f0d9c37086e500b627843c280a723462982053c3710dc21b9402d918d142e1c5402d8661008e1b8437289e109c638e453782b9018e07cc3e38e3100be10a49408ddf123a16d423e40478aba029c1ad837106ce159c03880f10dc21b9402d89e1231a138c3c28d810156011c53040ab814e0d9c03880390a363042023ca5f008e28d448c891b14a21f1c05e40a780e2142c2b386e70dc21b9402d89e1231a138c3c28039122e029c2ae89f1015602cc4fc89111226014450089f306ca056c06d40b38a362b72055ca030a362bca053c9e104862d043d58b8480e31e148d1405b8f0a016c3e683a480b7159c21a86e50ed61f3416590f50e0e249c3c0878500721b843738567174a04bc131863904de0664086805b06e2055a02dcab116720e3c05980fd16862d7c5b080c502ba060c18281051152193201cc6e701be01c43e6892700b61b9c01c8c0a80e31b9c01c8c0b00e21b9c2b380a70292032c001c7850005029e07080710dce1b8437289e1188a00e48c685eb2462216c5db80d109c6198436980a7015645941928108815702ac5bc40a7a462214c8ba91990426233406281f510b6206c09c8883101221743e4845311ae223c78e897f07d6216405d86290152029c1d780d5075a12a437e874505ae03e435e40e18dce159c56b40718dce00e42b38071086a2b3205ec0bd0b0901c637386e10dca27841b3837100e1037e3a786e70072159c07080df10dd038637385670eda0d2437380390ace1574075884b10a61d3c3b682170202032c07087cb06aa0c9451140eb8dce03ac01cc039000903ae3a6874f0eda1cf437385670292040406f80ea8203052409140eb8006038417685ac81c3295c09d8ac681bf0d4c1b38ac681b7159c06d851b24420d4c1b389f681b7159c1ab8dd2800f001c13240ad800e02b206cc0070d4d0356108812681a71d641fc40bf8c3e038204fc0651015026e386830e8107115414c80f480e300145ae40618042018422f802280c304040308070808b11c4022407180e2026c006809f181614c4041409f801a0c9c1928a690a6229ca04dc00701360c940904071894601c40c68387012901c62af80228043001c0818071017e053489b8327004101c60818007029a064400685310abe078454f81a30076035402186dd01d500de872800d80e2003401b848b07ee008c2098b5680e3008c89b800d0e6e020a006c00d00c344dc011400d801a159c36d800d0ace03c493789ff0f06001c31e80031dd60cd44fd8a1f010e00ec3e4841c801b001c101800d1afa008c3eb83df0ab2330a01bc02300e200dc3cb8191190a156403040718aba001c1b78a4080c3157c4a580370f2e154420c81490d9e0c7c43b4037806e1c24006931a806f0fa4003855d10a100ce22a9113219d008e0038191216e01842898a6506de01c40888033013e11342e0813503c6103c30c909519ce0484069841f0046155c46091df01b62ca2011c007032242dc030851314ca0dbc01b8071022200cc04f844d0b8204d40f1840f0c324254673812101a60f8c0118421092a036406f803f1d05037e0c5810a81a7132438f8b28813f04cc038c191000e018442886330a26008c701920902610186003819106de42dc01980d300e2028409591872552027c0308e0301be071a04fd187000e17241ed8a9b00464824701407180360644069800700e2172468684f108ba044454d920900660954575888080e304cc00d80d30e6e0f8c003803300e224246f4809f1b9e12ba04fc03b0d02027a069c0330322001c85b80d3092210e40378001023600cc0698007032242dc248843900de0004196812081a700cc069812b230e064420985cb026b001c32f8d0d04fd034e0c8800706de42dc0e380a1000e00cc6e2808b01a604ce20980008067001c019801f0222064420982068067001c0798b730c7a01bc0428b71022208040198f1b0cca2cea04dc247013504c603781108257006c13040338cf6037c0194129997e3e1458980008247150c4378002804300845e7406b804201aa019c0210065048601082b080e30084038411b80424bb208cc02108fd045e01086c0822b008414f400580420012088c02108d5043601082c88217008420841098042256a083c021062d03f601085a68133008404c40fb80421eba079c02115c103c601081f081df00844d740eb80422b4a070c021092d0376010831281b700845c740d58042)) (q (ReplayFast.packedGroup 6 0xb47578f1f1e4a08542ec934d104a139c35886b50d76449490a8f58805b21ac402802d00ad004601d8010805f0dec01a401f80062c0200cc2b90cca210447488cd007e1a4a00ac003002900463458010801b3b4c0178fd107f6027481c4003801a000c030400d803e002400180410c86004a001c5670ac6068c2b389a9001a00ac01b800d0086000a006c01f003226fc1f1803d0062003401c80928087007c004828d22e63c0a020ca7500820c9460b4041808244dc6304041978e010c866804115c5011690480168087305c1928a748083004c04b8b7706e2489a01fc5f7044604aa01dc19100c100be045800104c200bc41a803b240a2c5c0778009056a04a4342817120823f6c03e931c8077098441a802f000210b40048685208216f476f8f2d15163f6a009c013007500160098004805f004c593402980262dca013c013020d008600980f2802b004c05f40118d0a0022006c0070032008c2e5800d004226fc01e91370072239c91b8381241223fc0088015005e1c3a003c71f003a0b4c4df80310072053c12d8029004e0024011800d007e14c4003403f807e001a013c9d7003218f417d8f7b1d72024c78180271ed900fe009800518160c94534402989460dcc257402796a2219446c886b100a218488385bb0752337c9aa8cbb01ca2bda00ec03d003326fc00c8027003a00a4004802311ce172c91b800d00424a3489b8011002a1c3c9048381005f02dc11a858b08b500a600e82d3004e0d441f19045003241cc2dc804300623fd4314863d208a00bc79881250052023447a86490df21d0454c8bd92351007600e8042805341140178f311062050441b4027808600e400ec2ed00e900660a7871f1dc60f8c82280430486096c4df83611fbe05c4176804b00ea007400c87b90011006682c871f1dc6171c02180230042108c00c8ff51d4221f43fd806d08be027a00ec71f1dc63f7c02585c7003a002401180ad0c6244dc69583810b620ff404d809f0231007677187b92089005e00981108013002400d8ee08013009c00b803f003a1c5400490710e4200a40ce906c802f00740048016807f009c1a08029803a002483880270e42005c26d906c803b009c0778f2f004a00fc00490711baa0f8c821827d13ba21844338863220e23143f38257248e32c49a486051fba164c2ca85d70baa413c031801d20ea010481383411d1e00a425180891fe61b7c3dd804501d231fc1bc874104d501161a084a3010215ea020c01d05de41d2014c01d20ea009c01f810f05f240ca00ed26f004d0026013803f003a0d042b28008803b004c01485f704f23f74125801d209e11e481391d506020bbc83a80f720da05dc52440298082009e009801b1dc2009c1218257049641c45978fdc804f00a48368f8700363b840b8802703ce410c027886110d6218c44887fb0fce4e54039904f00960bec7ee90750b9e03dc83889092552419c27384ad2686140c17b90270b2a40cc02291c28053006c7708f87004e01447ee8c2b0ff621ac01481130026006c7708f87004e01447ee8c2b0ff621ac01487f7114a011c82781710bee0a2c01d8087009a1c5425187d10a5101460098047209e014413c8f87208612cc00d8ee102e2009c838872108662282028c047209e006c2858f871dc205c430090710e424aa453987070e6e4d7439c84cb0fb244a42fc404d810e006c77089b5081a07aa023c0130792006c2858f871dc205c40289071009a410c01484b3008e0bb443382430496409c4528fdd0bd208f438a80772376419c24e85531bfd01363ff801300a241c400d8ee1009a0f242858f8702e233043f887e300a64d2c8a985d31fba096c11e8077141d014e7c384e709d2419c0678f8709961274176902680a33e1c00d8ee102e2009c10e8257272a4e0c13e87f120ea1f8c22081ed20cd013e8218f87005e44ac83a80f720e209f41e0402990be410a00ec01320e2013482180291baa019400e90750b7e35446aa83c103f221843f190f3008e09440b680ef1e5e03a4071803b04f21a3c7ee88e90422454c5e587010239011e8218029003a41d42df83c110d61fec61f401d809a00a407b906d02ee30fc6a887f10ff6163c3f1886b2696217c2748f8701fe419a009c01d00260a2402388ed08c90076144801d11da011e0648013106a013c02e401d8faa0a2406c828900f211340098047003a0b02023c28900f21134009808b003a17b2022c715036d00e619f82e1057a09dc10d8e97070100ce0158736801f1994062839104021fcc019875914121d8404188af1176019c034917523322334314808d001e024401c87fc801f0c6c16d8aa5001e20b201cc0c5030205f42544035806a00ac0c8812c806b157401a85670056008c8c1874f0ac601bc0f3809502922a44124803901f612bc47e81a31eed00e677182fd1d7100d6015800d2222460a015c02b0f0a1b9c2b3809480571574038802b00a2159c08a8039027e011c37086e500b627848c684e30cc21e1437386d30e2a1d6c01a836706e20d6c6c080450b0222cc457889d113621fc4538329062a12ec25c846f00a62ec45d08b991752028c1f583e107921d546688baf07262eb2029c46f0b0222bc43f8149018a014c15c806b01823064218927b07920f8466887551849014e0628581116a43ac4579175119a03d40548d731cbe) (q (ReplayFast.packedGroup 5 0xfc0018001000a1f1c005800e800b000c0148a288003004c001803f000245a40eb8005000e07bc15c802d006a00340048a2e801b000c18a8b4f001318040194007800600140008009145e00ac019848b000d00260068005802600fc00180090f8e433455880010a16002c8678035116245bc0088a2f0ac600bc00286ff1435004601f87d9074a0d44001831507962d3c2aa8b488013000c01f8013000228a45c9802b062a2d2c010897b006a0ae401e4001800600fc0008009001f00d46bf40098026000c00080090f76181c005400980062dc2000c03f0026000c00087bb0eb643343ec91a322d22ac41c281d7076a003c22a8a81116e006400481ef00220b2c01287030d2a2ad41c640098002006c0048003143d003e01f800f006a00ea007c013000628a400082b9001b006c004cb290916343a000c0030db200fc00180130002003c01a803b0402142c22a8587116245bc00d875b004643348d1916915620e141a8803103ae00240f780ed058600b401b814714d237a40134009807e468c3ad8385007e468c00080170012003401c834708ba007201dc00314520c545a5400f8a16004c00182b9001d00a61968b9080432e4c01d8b4a801f00a40108b71125224ac0078a1e807b000401e403f800625ca01ec0f7000d00ee0158266806f05040d384c101ce0912004c0450011009e0138008806b3a5c004402d854a0022012c26f001100461518008801b19ec004400b88aa433c45b80188013000c59d400787c6001a000c06f091600342c48117002200ec004800109aa03bc0054011801a16240088000801b00340008025002300440094025804603bc00680010036122c26a800900173cb4168800b26ba4102005c0ef1e5a006c76f80030b7a33b4005849306523552006c4d5081a03bc00d80230012122c001800d20823cb42de8037005a0fec82b400d89aa1034077801b0046002413e801707f6108c00683ab006e21843f18025006a00fa012c0230012006c07784d5081a09f41fd800d006e219446c88610756005c2118341000610dc21c8025007a109c27d84fd018606d42b4875b078a314482c901d05e640b201ec89110da004c29f8555008218fc1f3901d20a6085435d811f104a12242ed84e725523f52012c4d51a2d003600b8423004609f426a834101de006c004848b000640e47698f23203200f46728847004a21f443d875b100a1fac9b3819b0ad214fc006903d037603fc024902a801b006c35d811f001a10cc244403f9dae33d4823403da0723b4c79190370c4e023c11d403796a222e4757403580460024313834101de006c001886110ca1f8c46c8c510eb6) (ReplayFast.packedGroup 1 0x9137007d000600180850002028400a803f003e02843ec80d70e12279c01e860a8003000c00086070026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29946 : (runProg 6 (evenMask 217) (s29946,get4 s29946 0) p29946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h36 h76 h82 h86 h88 h90 h100 h102 h110
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29946 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,Z7443,(R u1 Z3 1)⟩,⟨(R u15 Z767 15),(R Z4917 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R (R Z5670 u36 36) u100 100),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R Z2670 u36 36),Z6524,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z190 u100 100),Z3684,Z7611,(R Z190 u100 100)⟩,⟨Z1084,(R Z5035 u76 76),Z1084,Z1084⟩,⟨Z2104,Z5843,Z2104,Z2104⟩,⟨Z2860,Z6655,Z2860,Z2860⟩⟩,⟨⟨Z392,Z3879,Z392,Z392⟩,⟨(R u28 Z1343 28),(R (R (R Z5198 u36 36) u86 86) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2236,Z6058,Z2236,Z2236⟩,⟨(R u63 Z3037 63),Z6886,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4784 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5399 u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R Z2476 u46 46),Z6276,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u110 Z3220 110),(R Z7089 u88 88),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3462,(R Z7495 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R Z4944 u76 76) u86 86),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1973 102),Z5737,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R Z2699 u100 100),Z6559,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3726,Z7732,(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),(R Z5053 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z5872,Z2135,Z2135⟩,⟨Z2899,Z6704,Z2899,Z2899⟩⟩,⟨⟨Z429,(R Z4091 u76 76),Z429,Z429⟩,⟨(R u28 Z1404 28),(R (R Z5270 u36 36) u100 100),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2263 u36 36),Z6083,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u28 Z3091 28),(R Z6948 u88 88),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z693 u46 46),Z4812,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1648,Z5443,Z1648,Z1648⟩,⟨(R u113 Z2525 113),Z6324,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3251 127),Z7130,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3542,(R Z7528 u88 88),(R u65 Z70 65)⟩,⟨(R Z969 u81 81),(R Z4963 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2022,(R (R Z5769 u36 36) u100 100),Z2022,Z2022⟩,⟨Z2762,Z6592,Z2762,Z2762⟩⟩,⟨⟨(R Z294 u86 86),Z3769,Z7831,(R Z294 u86 86)⟩,⟨Z1196,Z5116,Z1196,Z1196⟩,⟨Z2165,Z5970,Z2165,Z2165⟩,⟨(R u113 Z2943 113),Z6747,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4665,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1479,(R Z5325 u86 86),Z1479,Z1479⟩,⟨Z2312,(R Z6116 u88 88),Z2312,Z2312⟩,⟨(R u63 Z3128 63),Z6990,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u110 Z717 110),Z4858,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5472 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2568 113),(R Z6370 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3269 63),Z7166,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R Z7550 u88 88),(R u65 Z129 65)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5009 u76 76),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u102 Z2059 102),(R (R Z5785 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2806,Z6622,Z2806,Z2806⟩⟩,⟨⟨Z353,Z3826,Z353,Z353⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5155 u36 36) u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u110 Z2181 110),Z6019,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z2992,(R Z6804 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),(R Z4749 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1509,(R Z5368 u86 86),Z1509,Z1509⟩,⟨(R u110 Z2390 110),Z6164,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R Z3200 u46 46),Z7034,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z750 79),Z4895,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R (R Z5613 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2619,(R Z6399 u88 88),Z2619,Z2619⟩,⟨Z3317,Z7331,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3397,Z7473,(R u1 Z7 1)⟩,⟨(R u79 Z788 79),(R (R Z4921 u76 76) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R (R Z5709 u36 36) u100 100),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z2678,Z6536,Z2678,Z2678⟩⟩,⟨⟨Z194,Z3691,Z7632,Z194⟩,⟨Z1091,(R Z5040 u76 76),Z1091,Z1091⟩,⟨Z2109,Z5848,Z2109,Z2109⟩,⟨Z2875,Z6667,Z2875,Z2875⟩⟩,⟨⟨Z401,Z3885,Z401,Z401⟩,⟨(R Z1389 u92 92),Z5211,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2241,Z6063,Z2241,Z2241⟩,⟨(R u127 Z3051 127),Z6898,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4795 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1553,(R Z5406 u86 86),Z1553,Z1553⟩,⟨(R u110 Z2491 110),Z6291,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3225,(R Z7094 u88 88),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,(R Z7500 u88 88),(R u1 Z39 1)⟩,⟨Z940,(R (R Z4948 u76 76) u86 86),Z940,Z940⟩,⟨Z1983,Z5748,Z1983,Z1983⟩,⟨(R u49 Z2707 49),Z6564,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z258,Z3735,Z7758,Z258⟩,⟨Z1184,Z5062,Z1184,Z1184⟩,⟨Z2140,(R Z5899 u88 88),Z2140,Z2140⟩,⟨(R Z2908 u88 88),Z6711,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4273 u36 36) u86 86) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 (R u26 Z1408 26) 28),(R (R Z5275 u36 36) u100 100),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨(R Z2268 u36 36),Z6092,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3108,(R Z6953 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R Z697 u46 46),Z4836,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5456,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2530 113),Z6340,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),Z7135,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3551,(R Z7532 u88 88),(R u1 Z90 1)⟩,⟨Z977,(R (R (R Z4981 u36 36) u76 76) u100 100),Z977,Z977⟩,⟨Z2028,(R (R Z5773 u36 36) u100 100),Z2028,Z2028⟩,⟨(R Z2776 u38 38),Z6599,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3791,Z7847,(R u15 Z315 15)⟩,⟨Z1200,(R (R Z5138 u36 36) u100 100),Z1200,Z1200⟩,⟨(R u110 Z2169 110),Z5980,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u113 Z2953 113),(R Z6779 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4733 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1495,(R Z5347 u86 86),Z1495,Z1495⟩,⟨(R Z2319 u46 46),Z6131,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3151 127),Z6999,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4863 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,Z5503,Z1765,Z1765⟩,⟨(R u113 Z2572 113),(R Z6380 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3273 63),Z7296,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z152,Z3639,(R Z7556 u88 88),Z152⟩,⟨Z1048,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1048,Z1048⟩,⟨(R u102 Z2071 102),Z5817,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z2826 63),Z6628,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z366,Z3831,Z366,Z366⟩,⟨(R Z1287 u81 81),Z5175,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2191,Z6024,Z2191,Z2191⟩,⟨Z3005,Z6832,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4758 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u26 Z1513 26),(R Z5372 u86 86),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u110 Z2397 110),Z6236,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3208,Z7057,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z754 79),Z4901,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1893 u38 38),Z5632,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2624 113),Z6412,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3321,Z7396,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3430,Z7486,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4933 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1963 102),(R (R Z5713 u36 36) u100 100),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2686,Z6542,Z2686,Z2686⟩⟩,⟨⟨(R u1 Z211 1),Z3697,Z7709,(R u1 Z211 1)⟩,⟨(R Z1102 u18 18),(R Z5045 u76 76),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2115,Z5855,Z2115,Z2115⟩,⟨Z2883,Z6679,Z2883,Z2883⟩⟩,⟨⟨(R Z405 u88 88),(R Z4049 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u28 (R u26 Z1395 26) 28),Z5236,(R u28 (R u26 Z1395 26) 28),(R u28 (R u26 Z1395 26) 28)⟩,⟨Z2246,Z6068,Z2246,Z2246⟩,⟨(R u127 Z3062 127),Z6921,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4800,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5413 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2510 49),Z6306,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),Z7119,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,(R Z7519 u88 88),(R u65 Z62 65)⟩,⟨Z950,(R Z4953 u76 76),Z950,Z950⟩,⟨Z2002,(R (R Z5761 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u113 Z2732 113),Z6570,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3759,Z7766,(R Z271 u38 38)⟩,⟨Z1188,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1188,Z1188⟩,⟨Z2150,Z5934,Z2150,Z2150⟩,⟨Z2912,Z6720,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z450 65),(R Z4308 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u28 Z1412 28),Z5296,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2280,Z6099,Z2280,Z2280⟩,⟨Z3118,(R Z6958 u88 88),Z3118,Z3118⟩⟩,⟨⟨(R u110 Z707 110),(R (R Z4849 u36 36) u100 100),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5461,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6352 u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3260 127),Z7152,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,(R Z7538 u88 88),(R u1 Z104 1)⟩,⟨(R u28 Z987 28),(R Z4991 u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2039,(R (R Z5777 u36 36) u100 100),Z2039,Z2039⟩,⟨Z2781,Z6604,Z2781,Z2781⟩⟩,⟨⟨(R u79 Z331 79),Z3799,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1208,Z5145,Z1208,Z1208⟩,⟨(R u110 Z2173 110),Z5994,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z2961,(R Z6795 u88 88),Z2961,Z2961⟩⟩,⟨⟨Z512,(R Z4738 u76 76),Z512,Z512⟩,⟨Z1500,(R Z5352 u86 86),Z1500,Z1500⟩,⟨(R u110 (R u102 Z2376 102) 110),Z6140,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u127 Z3162 127),Z7019,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4867 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),Z5508,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6391 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3293 127),(R Z7310 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3645,(R Z7564 u88 88),(R Z164 u36 36)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z5018 u36 36) u76 76) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2084,Z5821,Z2084,Z2084⟩,⟨(R u127 Z2841 127),Z6636,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z372,Z3854,Z372,Z372⟩,⟨(R u26 Z1294 26),Z5183,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2204,Z6032,Z2204,Z2204⟩,⟨(R Z3015 u90 90),Z6864,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u28 Z579 28),Z4766,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u26 Z1517 26),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6250,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3212,Z7077,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4905 u76 76) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1900 102),Z5648,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2635 113),Z6440,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3351,(R Z7408 u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,(R Z7491 u88 88),(R u65 Z24 65)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R Z4939 u76 76) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5729,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨Z2695,Z6548,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z226 65),Z3708,Z7724,(R u65 Z226 65)⟩,⟨Z1154,(R Z5049 u76 76),Z1154,Z1154⟩,⟨Z2130,Z5865,Z2130,Z2130⟩,⟨Z2888,Z6687,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z415 1),(R Z4077 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u28 Z1399 28),Z5264,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2254,Z6074,Z2254,Z2254⟩,⟨Z3085,Z6935,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z660 79),Z4806,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5432,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2517 49),Z6314,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3247 63),Z7123,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,(R Z7523 u88 88),(R u65 Z66 65)⟩,⟨(R Z964 u81 81),(R Z4958 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2010,(R (R Z5765 u36 36) u100 100),Z2010,Z2010⟩,⟨(R u113 Z2745 113),Z6576,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3763,Z7822,(R u102 Z277 102)⟩,⟨Z1192,Z5091,Z1192,Z1192⟩,⟨(R Z2159 u46 46),Z5956,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u49 Z2929 49),(R Z6734 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u26 Z465 26),(R (R Z4577 u36 36) u100 100),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1469,(R Z5316 u86 86),Z1469,Z1469⟩,⟨(R (R Z2292 u76 76) u100 100),Z6112,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R Z3122 u92 92),Z6983,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u110 Z713 110),Z4854,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5468 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6363 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),Z7158,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R Z7545 u88 88),(R u65 Z118 65)⟩,⟨(R u82 Z999 82),(R Z5000 u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5781 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u102 Z2791 102),Z6612,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z341 79),Z3813,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1254,(R (R Z5151 u36 36) u100 100),Z1254,Z1254⟩,⟨Z2177,Z6003,Z2177,Z2177⟩,⟨(R u26 Z2978 26),(R Z6799 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4743 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u26 Z1505 26),(R Z5362 u86 86),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u110 (R u102 Z2385 102) 110),Z6152,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u127 Z3166 127),Z7026,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4886,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1813 u100 100),Z5606,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2597 49),(R Z6395 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3297 127),(R Z7315 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z173,Z3665,Z7587,Z173⟩,⟨(R Z1075 u81 81),(R Z5031 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2095,Z5833,Z2095,Z2095⟩,⟨(R u127 Z2850 127),Z6646,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z380,Z3873,Z380,Z380⟩,⟨(R u28 (R u26 Z1301 26) 28),Z5191,(R u28 (R u26 Z1301 26) 28),(R u28 (R u26 Z1301 26) 28)⟩,⟨Z2219,(R Z6046 u88 88),Z2219,Z2219⟩,⟨(R u63 Z3019 63),Z6876,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z587,(R (R Z4774 u36 36) u100 100),Z587,Z587⟩,⟨Z1529,(R Z5390 u86 86),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6260,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3216,(R Z7084 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z763 15),(R Z4910 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1951 102),Z5660,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2652,Z6504,Z2652,Z2652⟩,⟨Z3357,Z7434,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,Z7446,(R u1 Z4 1)⟩,⟨(R u15 Z768 15),(R Z4918 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1956 102),(R (R Z5671 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2671 u36 36),Z6528,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3686,Z7626,(R (R Z191 u76 76) u100 100)⟩,⟨Z1085,(R Z5037 u76 76),Z1085,Z1085⟩,⟨Z2105,Z5844,Z2105,Z2105⟩,⟨Z2870,Z6656,Z2870,Z2870⟩⟩,⟨⟨Z394,Z3880,Z394,Z394⟩,⟨(R u28 Z1350 28),(R Z5205 u86 86),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2237,Z6059,Z2237,Z2237⟩,⟨(R u127 Z3045 127),(R Z6887 u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4788 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5400 u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R Z2477 u46 46),Z6284,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨Z3221,(R Z7090 u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z35,Z3464,(R Z7496 u88 88),Z35⟩,⟨Z917,(R (R Z4945 u76 76) u86 86),Z917,Z917⟩,⟨Z1977,Z5738,Z1977,Z1977⟩,⟨Z2700,Z6560,Z2700,Z2700⟩⟩,⟨⟨Z244,Z3727,Z7751,Z244⟩,⟨(R Z1179 u88 88),(R Z5054 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,Z5874,Z2136,Z2136⟩,⟨Z2902,Z6706,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z434 65),(R Z4116 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 (R u26 Z1405 26) 28),(R (R Z5272 u36 36) u100 100),(R u28 (R u26 Z1405 26) 28),(R u28 (R u26 Z1405 26) 28)⟩,⟨(R Z2264 u36 36),Z6084,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3099,(R Z6949 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R Z694 u46 46),Z4827,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5451,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2526 113),Z6328,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3252 127),Z7131,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3543,(R Z7529 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z970,(R Z4964 u76 76),Z970,Z970⟩,⟨Z2024,(R (R Z5770 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2768,Z6594,Z2768,Z2768⟩⟩,⟨⟨Z300,Z3771,Z7832,Z300⟩,⟨Z1197,(R (R Z5117 u36 36) u100 100),Z1197,Z1197⟩,⟨Z2166,(R Z5974 u88 88),Z2166,Z2166⟩,⟨(R u113 Z2946 113),(R Z6765 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z481,Z4680,Z481,Z481⟩,⟨Z1480,(R Z5341 u86 86),Z1480,Z1480⟩,⟨Z2313,Z6120,Z2313,Z2313⟩,⟨(R u63 Z3136 63),Z6991,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z718,(R (R Z4860 u36 36) u100 100),Z718,Z718⟩,⟨(R Z1736 u36 36),Z5486,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2569 113),(R Z6372 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3270 63),Z7170,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R Z7551 u88 88),(R u65 Z130 65)⟩,⟨Z1023,(R Z5010 u76 76),Z1023,Z1023⟩,⟨(R u102 Z2060 102),(R (R Z5786 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u63 Z2814 63),Z6623,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z354,Z3827,Z354,Z354⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5156 u36 36) u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2182,Z6020,Z2182,Z2182⟩,⟨Z2994,(R Z6805 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z551 79),(R Z4750 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,(R Z5369 u86 86),Z1510,Z1510⟩,⟨(R u110 (R u102 Z2391 102) 110),Z6166,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R Z3201 u46 46),Z7035,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z751 79),Z4896,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,(R (R Z5614 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u113 Z2621 113),(R Z6400 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3318,Z7351,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3408,Z7480,(R u1 Z8 1)⟩,⟨(R u79 Z792 79),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1960 102),(R (R Z5710 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2680,Z6538,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z199 1),Z3692,Z7694,(R u1 Z199 1)⟩,⟨Z1092,(R Z5041 u76 76),Z1092,Z1092⟩,⟨Z2110,Z5849,Z2110,Z2110⟩,⟨Z2878,Z6668,Z2878,Z2878⟩⟩,⟨⟨(R Z402 u88 88),Z3886,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1390 u92 92),(R (R Z5212 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2242,Z6064,Z2242,Z2242⟩,⟨(R u127 Z3056 127),Z6899,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4796 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5408 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u110 Z2492 110),Z6292,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R u63 Z3232 63),Z7096,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R Z7512 u88 88),(R u1 Z40 1)⟩,⟨Z941,(R (R Z4949 u76 76) u86 86),Z941,Z941⟩,⟨Z1984,Z5750,Z1984,Z1984⟩,⟨(R u49 Z2719 49),Z6566,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z261,Z3739,Z7760,Z261⟩,⟨Z1185,(R (R Z5063 u36 36) u100 100),Z1185,Z1185⟩,⟨Z2144,Z5915,Z2144,Z2144⟩,⟨(R Z2909 u88 88),Z6712,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4275 u36 36) u86 86) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 (R u26 Z1409 26) 28),(R (R Z5276 u36 36) u100 100),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2269,Z6094,Z2269,Z2269⟩,⟨Z3109,(R Z6954 u88 88),Z3109,Z3109⟩⟩,⟨⟨Z703,Z4838,Z703,Z703⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5457,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),Z6342,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3257 127),Z7136,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R Z7534 u88 88),(R u1 Z91 1)⟩,⟨(R u28 Z978 28),(R Z4984 u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2029,(R (R Z5774 u36 36) u100 100),Z2029,Z2029⟩,⟨(R Z2777 u38 38),Z6600,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3793,Z7848,(R u15 Z318 15)⟩,⟨Z1201,Z5140,Z1201,Z1201⟩,⟨Z2170,Z5990,Z2170,Z2170⟩,⟨(R u113 Z2955 113),Z6782,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4734 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1496,(R Z5348 u86 86),Z1496,Z1496⟩,⟨(R u110 Z2326 110),Z6132,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3152 127),Z7006,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4864 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1783,Z5504,Z1783,Z1783⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6382 u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3274 63),Z7302,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z158,Z3641,(R Z7558 u88 88),Z158⟩,⟨Z1049,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1049,Z1049⟩,⟨(R u102 Z2072 102),Z5818,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u127 Z2834 127),Z6631,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z368,Z3832,Z368,Z368⟩,⟨(R u28 (R u26 Z1289 26) 28),Z5176,(R u28 (R u26 Z1289 26) 28),(R u28 (R u26 Z1289 26) 28)⟩,⟨Z2192,Z6027,Z2192,Z2192⟩,⟨Z3012,Z6834,Z3012,Z3012⟩⟩,⟨⟨(R Z562 u76 76),Z4761,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1514,(R (R (R Z5374 u36 36) u86 86) u100 100),Z1514,Z1514⟩,⟨Z2401,(R Z6240 u88 88),Z2401,Z2401⟩,⟨(R u110 Z3209 110),Z7067,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z755 79),Z4902,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1894 u38 38),Z5634,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2632 113),Z6416,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3324,(R Z7400 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,Z7487,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4934 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u110 (R u102 Z1964 102) 110),(R (R Z5714 u36 36) u100 100),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨Z2688,Z6543,Z2688,Z2688⟩⟩,⟨⟨(R u1 Z213 1),Z3701,Z7715,(R u1 Z213 1)⟩,⟨Z1129,(R Z5046 u76 76),Z1129,Z1129⟩,⟨Z2121,Z5858,Z2121,Z2121⟩,⟨Z2884,Z6680,Z2884,Z2884⟩⟩,⟨⟨Z406,(R Z4051 u76 76),Z406,Z406⟩,⟨(R u28 (R u26 Z1396 26) 28),(R (R Z5237 u36 36) u100 100),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨Z2248,Z6070,Z2248,Z2248⟩,⟨(R u127 Z3063 127),Z6929,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4801,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5414 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),Z6308,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3238 63),Z7120,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,(R Z7520 u88 88),(R u65 Z63 65)⟩,⟨Z951,(R Z4954 u76 76),Z951,Z951⟩,⟨Z2004,(R (R Z5762 u36 36) u100 100),Z2004,Z2004⟩,⟨(R u113 Z2733 113),Z6571,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3760,Z7767,(R Z272 u38 38)⟩,⟨Z1189,(R Z5081 u86 86),Z1189,Z1189⟩,⟨Z2151,Z5942,Z2151,Z2151⟩,⟨(R u49 Z2920 49),Z6721,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4513 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 Z1413 28),Z5299,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2289 u100 100),Z6100,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3119 u92 92),Z6968,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z709,Z4851,Z709,Z709⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5462,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,(R Z6360 u88 88),Z2541,Z2541⟩,⟨(R u127 Z3261 127),Z7155,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,(R Z7540 u88 88),(R u65 Z115 65)⟩,⟨(R u28 Z988 28),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2040,(R (R Z5778 u36 36) u100 100),Z2040,Z2040⟩,⟨(R u102 Z2782 102),Z6607,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3800,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1235,Z5146,Z1235,Z1235⟩,⟨(R u110 Z2174 110),Z5996,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨Z2965,(R Z6796 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z513 15),(R Z4739 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u26 Z1501 26),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u110 (R u102 Z2379 102) 110),Z6143,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u127 Z3163 127),Z7020,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4880,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),Z5591,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2594,(R Z6392 u88 88),Z2594,Z2594⟩,⟨(R u127 Z3294 127),(R Z7311 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3651,(R Z7565 u88 88),(R Z165 u36 36)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R (R Z5019 u36 36) u76 76) u100 100),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2086,Z5826,Z2086,Z2086⟩,⟨(R u127 Z2846 127),Z6642,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z374,Z3861,Z374,Z374⟩,⟨(R u26 Z1295 26),Z5187,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2212,Z6040,Z2212,Z2212⟩,⟨(R Z3016 u90 90),Z6866,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z580,(R Z4768 u86 86),Z580,Z580⟩,⟨(R u26 Z1518 26),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6252,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u110 Z3213 110),Z7079,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4906 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1901 102),Z5650,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2636 113),Z6447,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,(R Z7409 u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R Z7492 u88 88),(R u65 Z25 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R Z4940 u76 76) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5734,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R Z2696 u100 100),Z6551,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3710,Z7726,(R u65 Z227 65)⟩,⟨Z1168,(R Z5050 u76 76),Z1168,Z1168⟩,⟨Z2131,Z5866,Z2131,Z2131⟩,⟨Z2891,Z6688,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z421 1),(R Z4079 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u28 Z1400 28),Z5265,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2255,Z6075,Z2255,Z2255⟩,⟨(R u28 Z3086 28),Z6943,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z671,Z4809,Z671,Z671⟩,⟨Z1606,(R (R Z5433 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2518 49),Z6318,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3248 127),Z7125,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3531,(R Z7524 u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z965 u81 81),(R Z4959 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2013,(R (R Z5766 u36 36) u100 100),Z2013,Z2013⟩,⟨Z2750,Z6580,Z2750,Z2750⟩⟩,⟨⟨Z284,Z3764,Z7824,Z284⟩,⟨Z1193,(R (R Z5092 u36 36) u100 100),Z1193,Z1193⟩,⟨(R Z2162 u46 46),Z5958,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u49 Z2932 49),Z6737,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4579 u36 36) u100 100),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨Z1470,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1470,Z1470⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6113 u88 88),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R Z3123 u92 92),Z6984,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z714,Z4855,Z714,Z714⟩,⟨Z1712,(R (R Z5469 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u49 Z2546 49),(R Z6364 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3266 63),Z7162,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R Z7546 u88 88),(R u65 Z126 65)⟩,⟨(R u82 Z1000 82),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5782 u36 36) u100 100),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),Z6618,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3816,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,(R (R Z5152 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2178,Z6008,Z2178,Z2178⟩,⟨(R u26 Z2981 26),(R Z6800 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4744 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1506 26),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u110 Z2386 110),Z6159,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨Z3177,Z7028,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z746 79),Z4887,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1814 u100 100),(R (R Z5609 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2598 49),(R Z6396 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3298 127),(R Z7317 u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z179,Z3666,Z7594,Z179⟩,⟨Z1078,(R Z5032 u76 76),Z1078,Z1078⟩,⟨Z2096,Z5834,Z2096,Z2096⟩,⟨(R u127 Z2852 127),Z6647,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z383,Z3874,Z383,Z383⟩,⟨(R u28 (R u26 Z1304 26) 28),Z5192,(R u28 (R u26 Z1304 26) 28),(R u28 (R u26 Z1304 26) 28)⟩,⟨Z2223,(R Z6047 u88 88),Z2223,Z2223⟩,⟨(R u63 Z3025 63),Z6881,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z618,Z4781,Z618,Z618⟩,⟨Z1530,(R Z5393 u86 86),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6264,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u110 Z3217 110),(R Z7085 u88 88),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R Z5665 u36 36) u100 100),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2665,Z6507,Z2665,Z2665⟩,⟨Z3359,Z7435,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,Z7448,(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R Z4919 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1957 102),Z5700,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2672 u36 36),Z6534,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3689,Z7630,(R (R Z192 u76 76) u100 100)⟩,⟨Z1086,(R Z5038 u76 76),Z1086,Z1086⟩,⟨Z2107,Z5845,Z2107,Z2107⟩,⟨Z2871,Z6663,Z2871,Z2871⟩⟩,⟨⟨Z397,Z3881,Z397,Z397⟩,⟨Z1382,(R Z5206 u86 86),Z1382,Z1382⟩,⟨Z2238,Z6060,Z2238,Z2238⟩,⟨(R u127 Z3049 127),Z6890,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5401 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R Z2478 u46 46),Z6288,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u110 Z3222 110),(R Z7092 u88 88),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R Z7498 u88 88),(R u1 Z36 1)⟩,⟨Z935,(R (R Z4946 u76 76) u86 86),Z935,Z935⟩,⟨Z1978,Z5740,Z1978,Z1978⟩,⟨(R u49 Z2705 49),Z6562,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z247,Z3729,Z7752,Z247⟩,⟨(R Z1180 u88 88),(R Z5055 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2138,Z5882,Z2138,Z2138⟩,⟨Z2906,Z6707,Z2906,Z2906⟩⟩,⟨⟨(R u65 Z437 65),(R Z4117 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 (R u26 Z1406 26) 28),(R (R Z5273 u36 36) u100 100),(R u28 (R u26 Z1406 26) 28),(R u28 (R u26 Z1406 26) 28)⟩,⟨Z2265,Z6090,Z2265,Z2265⟩,⟨Z3100,(R Z6950 u88 88),Z3100,Z3100⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4828 u36 36) u100 100),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5452,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2527 113),Z6332,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3253 127),Z7132,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3546,(R Z7530 u88 88),Z88⟩,⟨(R u28 Z975 28),(R Z4965 u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2025,(R (R Z5771 u36 36) u100 100),Z2025,Z2025⟩,⟨Z2771,Z6595,Z2771,Z2771⟩⟩,⟨⟨(R u15 Z308 15),Z3773,Z7836,(R u15 Z308 15)⟩,⟨Z1198,(R (R Z5128 u36 36) u100 100),Z1198,Z1198⟩,⟨(R u110 Z2167 110),(R Z5976 u88 88),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u113 Z2947 113),Z6774,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4681,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1481,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1481,Z1481⟩,⟨(R Z2317 u46 46),Z6128,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3137 63),Z6994,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4861 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1737 u38 38),Z5491,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2570 113),(R Z6374 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3271 63),Z7171,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z141,Z3635,(R Z7554 u88 88),Z141⟩,⟨Z1025,(R Z5011 u76 76),Z1025,Z1025⟩,⟨Z2066,(R (R Z5787 u36 36) u100 100),Z2066,Z2066⟩,⟨(R u63 Z2815 63),Z6624,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z364,Z3829,Z364,Z364⟩,⟨(R (R Z1285 u81 81) u90 90),Z5167,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2186,Z6022,Z2186,Z2186⟩,⟨Z3002,Z6815,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),Z4753,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1511 26),(R Z5370 u86 86),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u110 (R u102 Z2392 102) 110),Z6167,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨(R Z3202 u46 46),Z7036,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u79 Z752 79),Z4898,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1886,(R (R Z5615 u36 36) u100 100),Z1886,Z1886⟩,⟨(R u113 Z2622 113),Z6408,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3319,Z7355,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7481,(R u1 Z12 1)⟩,⟨(R u79 Z793 79),(R Z4930 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R (R Z5711 u36 36) u100 100),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨Z2682,Z6539,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z200 1),Z3694,Z7695,(R u1 Z200 1)⟩,⟨Z1096,(R Z5042 u76 76),Z1096,Z1096⟩,⟨Z2112,Z5850,Z2112,Z2112⟩,⟨Z2881,Z6671,Z2881,Z2881⟩⟩,⟨⟨(R Z403 u88 88),(R Z3976 u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1392 u92 92),Z5219,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2243,Z6066,Z2243,Z2243⟩,⟨(R u127 Z3057 127),Z6900,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4797 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5410 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2505,(R Z6294 u88 88),Z2505,Z2505⟩,⟨(R u63 Z3234 63),Z7106,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R Z7514 u88 88),(R u1 Z42 1)⟩,⟨Z948,(R (R Z4950 u76 76) u86 86),Z948,Z948⟩,⟨Z1993,Z5751,Z1993,Z1993⟩,⟨(R u113 Z2727 113),Z6567,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3756,Z7761,(R Z269 u38 38)⟩,⟨Z1186,Z5071,Z1186,Z1186⟩,⟨Z2145,Z5918,Z2145,Z2145⟩,⟨(R Z2910 u88 88),Z6713,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 (R u26 Z1410 26) 28),Z5292,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2271,Z6095,Z2271,Z2271⟩,⟨Z3111,(R Z6956 u88 88),Z3111,Z3111⟩⟩,⟨⟨(R u110 Z704 110),Z4846,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5458,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),Z6344,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3258 127),Z7144,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R Z7536 u88 88),(R u1 Z92 1)⟩,⟨(R u28 Z979 28),(R Z4988 u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2030,(R (R Z5775 u36 36) u100 100),Z2030,Z2030⟩,⟨(R Z2778 u38 38),Z6602,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3794,Z7852,(R u15 Z320 15)⟩,⟨Z1202,Z5141,Z1202,Z1202⟩,⟨Z2171,Z5991,Z2171,Z2171⟩,⟨(R u113 Z2956 113),Z6788,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4735 u76 76) u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1497,(R Z5350 u86 86),Z1497,Z1497⟩,⟨(R u110 Z2327 110),Z6136,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3153 127),Z7013,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4865 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1786 u36 36),Z5506,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2575 113),(R Z6384 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),(R Z7307 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z162,Z3642,(R Z7559 u88 88),Z162⟩,⟨Z1063,(R (R (R Z5016 u36 36) u76 76) u100 100),Z1063,Z1063⟩,⟨(R Z2081 u100 100),Z5819,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 Z2837 127),Z6632,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z369,Z3841,Z369,Z369⟩,⟨(R u28 (R u26 Z1291 26) 28),Z5177,(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨Z2193,Z6028,Z2193,Z2193⟩,⟨(R Z3013 u90 90),Z6837,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u28 Z573 28),Z4764,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1515,(R (R (R Z5375 u36 36) u86 86) u100 100),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6242,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3210,(R Z7068 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z757 79),Z4903,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1896 u38 38),Z5636,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2633 113),Z6423,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3325,(R Z7401 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,Z7488,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4936 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R (R Z5715 u36 36) u100 100),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨Z2691,Z6544,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z221 65),Z3703,Z7716,(R u65 Z221 65)⟩,⟨Z1130,(R Z5047 u76 76),Z1130,Z1130⟩,⟨Z2122,Z5859,Z2122,Z2122⟩,⟨Z2885,Z6683,Z2885,Z2885⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4060 u76 76) u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 (R u26 Z1397 26) 28),Z5245,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2249,Z6071,Z2249,Z2249⟩,⟨Z3071,Z6930,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z658 79),Z4802,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5415 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),Z6310,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3239 63),Z7121,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3521,(R Z7521 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨Z952,(R Z4955 u76 76),Z952,Z952⟩,⟨Z2006,(R (R Z5763 u36 36) u100 100),Z2006,Z2006⟩,⟨(R u113 Z2739 113),Z6574,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3761,Z7768,(R Z273 u38 38)⟩,⟨Z1190,(R Z5086 u86 86),Z1190,Z1190⟩,⟨Z2152,Z5954,Z2152,Z2152⟩,⟨(R u49 Z2921 49),Z6726,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z455,(R (R Z4515 u36 36) u100 100),Z455,Z455⟩,⟨(R u28 Z1414 28),Z5308,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6106,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R Z3120 u92 92),Z6970,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u110 Z710 110),Z4852,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5465 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),(R Z6361 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),Z7156,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,(R Z7541 u88 88),(R u65 Z116 65)⟩,⟨Z989,(R Z4994 u76 76),Z989,Z989⟩,⟨Z2050,(R (R Z5779 u36 36) u100 100),Z2050,Z2050⟩,⟨(R u102 Z2787 102),Z6608,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3810,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1236 26),(R (R Z5149 u36 36) u100 100),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u110 Z2175 110),Z5998,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z2966,(R Z6797 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z517 15),(R Z4740 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1502,(R Z5356 u86 86),Z1502,Z1502⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6144,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3164 127),Z7021,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4881,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,(R (R Z5598 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u49 Z2595 49),(R Z6393 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3295 127),(R Z7312 u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3661,(R Z7566 u88 88),(R Z166 u36 36)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z5020 u36 36) u76 76) u100 100),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2089,Z5828,Z2089,Z2089⟩,⟨(R u127 Z2847 127),Z6643,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z377,Z3866,Z377,Z377⟩,⟨(R u26 Z1298 26),Z5188,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2217,Z6042,Z2217,Z2217⟩,⟨(R Z3017 u90 90),Z6867,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u28 Z581 28),Z4769,(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R u26 Z1519 26),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6255,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3214,Z7081,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z761 15),(R Z4908 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1911,(R (R Z5653 u36 36) u100 100),Z1911,Z1911⟩,⟨Z2645,Z6448,Z2645,Z2645⟩,⟨Z3353,(R Z7410 u88 88),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3458,(R Z7493 u88 88),(R u65 Z28 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R Z4941 u76 76) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1969 102),Z5735,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2697 u100 100),Z6552,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,Z7730,(R u65 Z232 65)⟩,⟨Z1171,(R Z5051 u76 76),Z1171,Z1171⟩,⟨Z2133,Z5869,Z2133,Z2133⟩,⟨Z2896,Z6702,Z2896,Z2896⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4081 u36 36) u76 76) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u28 Z1401 28),Z5266,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2258,Z6079,Z2258,Z2258⟩,⟨(R u28 Z3087 28),Z6944,(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨Z688,Z4810,Z688,Z688⟩,⟨(R u28 Z1617 28),Z5440,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u49 Z2519 49),Z6322,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3249 127),Z7126,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,(R Z7525 u88 88),(R u65 Z68 65)⟩,⟨(R Z966 u81 81),(R Z4961 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2015,(R (R Z5767 u36 36) u100 100),Z2015,Z2015⟩,⟨Z2753,Z6584,Z2753,Z2753⟩⟩,⟨⟨(R u102 Z286 102),Z3765,Z7825,(R u102 Z286 102)⟩,⟨Z1194,Z5099,Z1194,Z1194⟩,⟨(R u110 Z2163 110),Z5960,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z2935,Z6745,Z2935,Z2935⟩⟩,⟨⟨Z472,Z4637,Z472,Z472⟩,⟨Z1471,(R Z5323 u86 86),Z1471,Z1471⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6114 u88 88),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3124,Z6985,Z3124,Z3124⟩⟩,⟨⟨(R u110 Z715 110),Z4856,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5470 u36 36) u100 100),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2547 49),(R Z6366 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3267 63),Z7164,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R Z7547 u88 88),(R u65 Z127 65)⟩,⟨Z1006,(R Z5005 u76 76),Z1006,Z1006⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5783 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u102 Z2796 102),Z6619,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3817,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,(R (R Z5153 u36 36) u100 100),Z1274,Z1274⟩,⟨(R u110 Z2179 110),Z6012,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u26 Z2984 26),(R Z6801 u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4747 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1507 26),(R Z5366 u86 86),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u110 (R u102 Z2388 102) 110),Z6160,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3195,Z7029,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z747 79),Z4891,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1815 u100 100),(R (R Z5610 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2607 49),(R Z6397 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3299 127),(R Z7318 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3670,Z7595,(R Z188 u76 76)⟩,⟨Z1079,(R Z5033 u76 76),Z1079,Z1079⟩,⟨Z2099,Z5839,Z2099,Z2099⟩,⟨Z2855,Z6648,Z2855,Z2855⟩⟩,⟨⟨Z386,Z3875,Z386,Z386⟩,⟨(R u26 Z1307 26),(R Z5193 u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2224,(R Z6048 u88 88),Z2224,Z2224⟩,⟨(R u63 Z3030 63),Z6882,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4782,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1536,(R Z5394 u86 86),Z1536,Z1536⟩,⟨Z2454,Z6268,Z2454,Z2454⟩,⟨Z3218,(R Z7086 u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z765 15),(R Z4913 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1953 102),(R (R Z5668 u36 36) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R Z2668 u36 36),Z6515,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3372,Z7441,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3395,Z7467,(R u1 Z6 1)⟩,⟨(R u79 Z787 79),(R Z4920 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5705,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R Z2673 u36 36),Z6535,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3690,Z7631,(R (R Z193 u76 76) u100 100)⟩,⟨Z1090,(R Z5039 u76 76),Z1090,Z1090⟩,⟨Z2108,Z5847,Z2108,Z2108⟩,⟨Z2872,Z6664,Z2872,Z2872⟩⟩,⟨⟨(R Z400 u88 88),Z3882,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1388 u92 92),(R Z5207 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2240,Z6062,Z2240,Z2240⟩,⟨(R u127 Z3050 127),Z6896,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4791 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5402 u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2479,Z6290,Z2479,Z2479⟩,⟨(R u110 Z3223 110),(R Z7093 u88 88),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,(R Z7499 u88 88),(R u1 Z37 1)⟩,⟨Z939,(R (R Z4947 u76 76) u86 86),Z939,Z939⟩,⟨Z1980,Z5744,Z1980,Z1980⟩,⟨(R u49 Z2706 49),Z6563,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z249,Z3733,Z7754,Z249⟩,⟨Z1183,(R Z5056 u76 76),Z1183,Z1183⟩,⟨Z2139,Z5890,Z2139,Z2139⟩,⟨(R Z2907 u88 88),Z6708,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4119 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 (R u26 Z1407 26) 28),(R (R Z5274 u36 36) u100 100),(R u28 (R u26 Z1407 26) 28),(R u28 (R u26 Z1407 26) 28)⟩,⟨(R Z2266 u36 36),Z6091,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3105,(R Z6951 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z696 u46 46),Z4835,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1656 u88 88),(R (R Z5454 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2528 113),Z6338,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3254 127),Z7134,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,(R Z7531 u88 88),(R u1 Z89 1)⟩,⟨Z976,(R Z4980 u76 76),Z976,Z976⟩,⟨Z2027,(R (R Z5772 u36 36) u100 100),Z2027,Z2027⟩,⟨(R Z2774 u38 38),Z6596,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,Z7846,(R u15 Z309 15)⟩,⟨Z1199,Z5131,Z1199,Z1199⟩,⟨(R u110 Z2168 110),Z5978,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u113 Z2952 113),Z6776,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z507 u76 76),Z4721,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1482,(R Z5345 u86 86),Z1482,Z1482⟩,⟨(R Z2318 u46 46),Z6130,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3140 63),Z6998,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4862 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1762 u100 100),Z5497,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6376 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3272 63),Z7172,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z146,Z3637,(R Z7555 u88 88),Z146⟩,⟨Z1046,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1046,Z1046⟩,⟨(R u102 Z2070 102),(R (R Z5788 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u63 Z2824 63),Z6627,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z365,Z3830,Z365,Z365⟩,⟨(R (R Z1286 u81 81) u90 90),Z5173,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2189,Z6023,Z2189,Z2189⟩,⟨Z3003,Z6817,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z556 79),Z4757,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u26 Z1512 26),(R Z5371 u86 86),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u110 (R u102 Z2394 102) 110),Z6168,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R Z3203 u46 46),(R Z7054 u88 88),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z753 79),Z4899,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1892 u38 38),(R (R Z5616 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2623 113),Z6410,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3320,Z7390,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,Z7482,(R u1 Z18 1)⟩,⟨(R u79 Z794 79),(R Z4931 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1962 102),(R (R Z5712 u36 36) u100 100),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2684,Z6540,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z201 1),Z3696,Z7703,(R u1 Z201 1)⟩,⟨Z1100,(R Z5043 u76 76),Z1100,Z1100⟩,⟨Z2113,Z5853,Z2113,Z2113⟩,⟨Z2882,Z6672,Z2882,Z2882⟩⟩,⟨⟨(R Z404 u88 88),Z4044,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1393,Z5220,Z1393,Z1393⟩,⟨Z2245,Z6067,Z2245,Z2245⟩,⟨(R u127 Z3061 127),(R Z6918 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4798 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5412 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6296 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),Z7118,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,(R Z7515 u88 88),(R u1 Z44 1)⟩,⟨Z949,(R (R Z4951 u76 76) u86 86),Z949,Z949⟩,⟨Z2001,Z5752,Z2001,Z2001⟩,⟨(R u113 Z2731 113),Z6568,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3758,Z7762,(R Z270 u38 38)⟩,⟨Z1187,(R Z5077 u86 86),Z1187,Z1187⟩,⟨Z2146,Z5930,Z2146,Z2146⟩,⟨(R Z2911 u88 88),(R Z6717 u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4301 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1411 28),Z5294,(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2274,Z6096,Z2274,Z2274⟩,⟨Z3114,(R Z6957 u88 88),Z3114,Z3114⟩⟩,⟨⟨Z705,Z4847,Z705,Z705⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5459,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z6348,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),Z7151,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,(R Z7537 u88 88),(R u1 Z103 1)⟩,⟨Z980,(R Z4989 u76 76),Z980,Z980⟩,⟨Z2038,(R (R Z5776 u36 36) u100 100),Z2038,Z2038⟩,⟨(R Z2779 u38 38),Z6603,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3795,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1205,Z5144,Z1205,Z1205⟩,⟨Z2172,Z5992,Z2172,Z2172⟩,⟨(R u113 Z2958 113),(R Z6793 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4736 u76 76),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1499,(R Z5351 u86 86),Z1499,Z1499⟩,⟨Z2347,Z6139,Z2347,Z2347⟩,⟨(R u127 Z3154 127),Z7017,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4866 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),Z5507,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6390 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3292 127),(R Z7309 u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3644,(R Z7560 u88 88),(R Z163 u36 36)⟩,⟨Z1064,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1064,Z1064⟩,⟨Z2083,Z5820,Z2083,Z2083⟩,⟨(R u127 Z2840 127),Z6635,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z371,Z3847,Z371,Z371⟩,⟨(R u28 (R u26 Z1292 26) 28),Z5179,(R u28 (R u26 Z1292 26) 28),(R u28 (R u26 Z1292 26) 28)⟩,⟨Z2198,Z6031,Z2198,Z2198⟩,⟨(R Z3014 u90 90),Z6841,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z574,Z4765,Z574,Z574⟩,⟨Z1516,(R (R (R Z5377 u36 36) u86 86) u100 100),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6244,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u110 Z3211 110),Z7071,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z758,(R Z4904 u76 76),Z758,Z758⟩,⟨(R u102 Z1899 102),Z5639,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2634 113),Z6438,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3328,(R Z7406 u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R Z7490 u88 88),(R u65 Z23 65)⟩,⟨(R u82 Z906 82),(R (R Z4937 u76 76) u86 86),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u102 Z1966 102),(R (R Z5716 u36 36) u100 100),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R Z2694 u100 100),Z6547,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3706,Z7720,(R u65 Z225 65)⟩,⟨Z1153,(R Z5048 u76 76),Z1153,Z1153⟩,⟨Z2125,Z5864,Z2125,Z2125⟩,⟨Z2886,Z6684,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z414 1),(R Z4064 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R (R Z5258 u36 36) u100 100),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2252,Z6072,Z2252,Z2252⟩,⟨Z3082,(R Z6932 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4803 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5417 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2516 49),Z6312,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3244 63),Z7122,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R Z7522 u88 88),(R u65 Z65 65)⟩,⟨Z960,(R (R (R Z4956 u36 36) u76 76) u100 100),Z960,Z960⟩,⟨Z2009,(R (R Z5764 u36 36) u100 100),Z2009,Z2009⟩,⟨(R u113 Z2744 113),Z6575,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z275,Z3762,Z7817,Z275⟩,⟨Z1191,(R Z5087 u86 86),Z1191,Z1191⟩,⟨Z2156,Z5955,Z2156,Z2156⟩,⟨(R u49 Z2926 49),Z6729,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z459,(R (R Z4565 u36 36) u100 100),Z459,Z459⟩,⟨Z1447,Z5310,Z1447,Z1447⟩,⟨(R Z2291 u76 76),Z6108,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R Z3121 u92 92),Z6982,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z711,Z4853,Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5466 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6362 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,Z7157,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R Z7543 u88 88),(R u65 Z117 65)⟩,⟨(R u28 Z990 28),(R Z4995 u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5780 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2790,Z6611,Z2790,Z2790⟩⟩,⟨⟨(R u79 Z340 79),Z3811,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1242 26),(R (R Z5150 u36 36) u100 100),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2176,Z6002,Z2176,Z2176⟩,⟨Z2977,(R Z6798 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,(R Z5361 u86 86),Z1503,Z1503⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6148,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3165 127),Z7024,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4885,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1812 u100 100),Z5605,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2596 49),(R Z6394 u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3296 127),(R Z7313 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3663,Z7586,(R Z167 u36 36)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5029 u76 76),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2090,Z5831,Z2090,Z2090⟩,⟨(R u127 Z2849 127),Z6644,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z378,Z3868,Z378,Z378⟩,⟨(R u28 (R u26 Z1300 26) 28),Z5190,(R u28 (R u26 Z1300 26) 28),(R u28 (R u26 Z1300 26) 28)⟩,⟨Z2218,Z6044,Z2218,Z2218⟩,⟨Z3018,Z6868,Z3018,Z3018⟩⟩,⟨⟨(R u28 Z585 28),Z4773,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1520,(R (R (R Z5381 u36 36) u86 86) u100 100),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6256,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 Z3215 110),(R Z7082 u88 88),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4909 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1923,Z5656,Z1923,Z1923⟩,⟨Z2647,Z6495,Z2647,Z2647⟩,⟨Z3355,Z7422,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3460,(R Z7494 u88 88),(R u65 Z32 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5736,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R Z2698 u100 100),Z6558,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z237 65),Z3722,Z7731,(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R Z5052 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,Z5871,Z2134,Z2134⟩,⟨Z2897,Z6703,Z2897,Z2897⟩⟩,⟨⟨(R u1 Z426 1),(R Z4089 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u28 Z1402 28),Z5267,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2261,Z6080,Z2261,Z2261⟩,⟨Z3088,(R Z6946 u88 88),Z3088,Z3088⟩⟩,⟨⟨Z692,Z4811,Z692,Z692⟩,⟨Z1630,Z5441,Z1630,Z1630⟩,⟨(R u49 Z2524 49),Z6323,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3250 127),Z7127,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3540,(R Z7526 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z967 u81 81),(R Z4962 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2016,(R (R Z5768 u36 36) u100 100),Z2016,Z2016⟩,⟨Z2755,Z6590,Z2755,Z2755⟩⟩,⟨⟨(R u102 Z288 102),Z3767,Z7826,(R u102 Z288 102)⟩,⟨Z1195,Z5100,Z1195,Z1195⟩,⟨Z2164,Z5968,Z2164,Z2164⟩,⟨(R u113 Z2940 113),Z6746,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4661,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1478,(R Z5324 u86 86),Z1478,Z1478⟩,⟨Z2295,(R Z6115 u88 88),Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z6989,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u110 Z716 110),Z4857,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5471 u36 36) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2549 49),(R Z6368 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),Z7165,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R Z7549 u88 88),(R u65 Z128 65)⟩,⟨(R u82 Z1012 82),(R Z5008 u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 Z2058 102),(R (R Z5784 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2801 u86 86),Z6620,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z346 79),Z3823,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1280,(R (R Z5154 u36 36) u100 100),Z1280,Z1280⟩,⟨(R u110 Z2180 110),Z6018,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z2986,(R Z6803 u88 88),Z2986,Z2986⟩⟩,⟨⟨Z536,(R Z4748 u76 76),Z536,Z536⟩,⟨Z1508,(R Z5367 u86 86),Z1508,Z1508⟩,⟨(R u110 (R u102 Z2389 102) 110),Z6163,(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3199,Z7030,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z748 79),Z4894,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R (R Z5612 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2610 49),(R Z6398 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3300 127),(R Z7319 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3680,Z7596,(R (R Z189 u76 76) u100 100)⟩,⟨Z1080,(R Z5034 u76 76),Z1080,Z1080⟩,⟨Z2102,Z5840,Z2102,Z2102⟩,⟨Z2859,Z6651,Z2859,Z2859⟩⟩,⟨⟨Z390,Z3878,Z390,Z390⟩,⟨Z1341,(R Z5197 u86 86),Z1341,Z1341⟩,⟨Z2229,Z6052,Z2229,Z2229⟩,⟨(R u63 Z3031 63),Z6883,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4783,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1542,(R Z5395 u86 86),Z1542,Z1542⟩,⟨Z2471,Z6272,Z2471,Z2471⟩,⟨(R u110 Z3219 110),(R Z7088 u88 88),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4914 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1954 102),(R (R Z5669 u36 36) u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2669,Z6522,Z2669,Z2669⟩,⟨Z3373,Z7442,Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29946 ok29946)
