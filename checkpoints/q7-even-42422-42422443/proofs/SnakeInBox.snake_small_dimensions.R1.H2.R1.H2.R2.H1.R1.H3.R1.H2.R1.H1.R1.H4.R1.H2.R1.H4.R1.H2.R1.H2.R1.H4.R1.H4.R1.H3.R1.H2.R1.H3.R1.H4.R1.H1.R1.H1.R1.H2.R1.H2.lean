import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s29040 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227987) (lf 8707908153360427843666) (lf 57349)) (node (lf 999887088542466190) (lf 83567984410648) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 51132458688525) (lf 1135017065582264392) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577896691) (lf 8707601874500905631764) (lf 16577896691) (lf 16577896691))) (node (node (lf 9740205143287027277828) (lf 3359103) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 7315365901) (lf 85769423536156) (lf 7315365901) (lf 7315365901)) (node (lf 1108007568553853078) (lf 1117012562409291866) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315186360) (lf 8117333094534983532580) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12013707411) (lf 981884785264377910) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119897) (lf 1008906378532012078) (lf 66524279119897) (lf 66524279119897)) (node (lf 1585337444088922204) (lf 8117197971152999383048) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056431) (lf 8707745999584586399782) (lf 2056431) (lf 2056431))) (node (node (lf 6107389979) (lf 136347495333904) (lf 6107389979) (lf 6107389979)) (node (lf 1728707) (lf 136347495530548) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 6567806579146423091212) (lf 1908841) (lf 1908841)) (node (lf 3195173) (lf 115461069619256) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3293533) (lf 1335435) (lf 1335435)) (node (lf 352291) (lf 837753098675372056) (lf 352291) (lf 352291)) (node (lf 16040714383) (lf 113255335444556) (lf 16040714383) (lf 16040714383)) (node (lf 112434676557187077582258228) (lf 7305712375291212873748) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 13624254603) (lf 138549404860432) (lf 13624254603) (lf 13624254603)) (node (lf 837769598262853778) (lf 837755297698627612) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407790235) (lf 990873288258060308) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 8560118002699601379364) (lf 16846119099) (lf 16846119099))) (node (node (lf 46732801187861) (lf 136350381572208) (lf 46732801187861) (lf 46732801187861)) (node (lf 67623924883483) (lf 113254932774958) (lf 67623924883483) (lf 67623924883483)) (node (lf 106994141370981130044981282) (lf 7231889363602151653384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 103365502009386) (lf 3162371) (lf 3162371))) (node (node (lf 51131384569877) (lf 109958679560208) (lf 51131384569877) (lf 51131384569877)) (node (lf 98530627489893313900199942) (lf 123152819290164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742763) (lf 6936804511016068513804) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 8707755018878469062716) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 12416508069) (lf 1008889885857775640) (lf 12416508069) (lf 12416508069)) (node (lf 102157552558725185994768402) (lf 1117012562409111628) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896951) (lf 107762072190996) (lf 7986896951) (lf 7986896951))) (node (node (lf 81000833945388945089052676) (lf 89620667269148) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 33538930286613) (lf 927827290783072284) (lf 33538930286613) (lf 33538930286613)) (node (lf 68725718605853) (lf 12617244732) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 8560172045895129923620) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10268893331) (lf 1116976278524854288) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 1008923970718318638) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 9002956938666584981512) (lf 7047258181) (lf 7047258181)) (node (lf 3326217) (lf 8707854088174666743850) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682645) (lf 123152819290128) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259987013) (lf 100063075008566) (lf 57729259987013) (lf 57729259987013)) (node (lf 8389533805) (lf 7453367388276404027404) (lf 8389533805) (lf 8389533805)) (node (lf 3522875) (lf 8707773037675025088580) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3342709) (lf 11208302727) (lf 11208302727)) (node (lf 7181033515) (lf 1008889886931681304) (lf 7181033515) (lf 7181033515)) (node (lf 51132995510293) (lf 981902372551442516) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943288) (lf 134150351650836) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 9346855575561) (lf 123156241842222) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 9298167905236374257692) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 1062960569982378058) (lf 139103053766813) (lf 139103053766813)) (node (lf 9335178535360133824700) (lf 129753378816036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 84122774184073) (lf 102258474074128) (lf 84122774184073) (lf 84122774184073)) (node (lf 516155) (lf 102260219002932) (lf 516155) (lf 516155)) (node (lf 16443547813) (lf 6272631652368769122316) (lf 16443547813) (lf 16443547813)) (node (lf 3473689) (lf 127555295051826) (lf 3473689) (lf 3473689))) (node (node (lf 778273) (lf 9150287705672744402968) (lf 778273) (lf 778273)) (node (lf 50033081294923) (lf 1008908577555513402) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943823) (lf 134149814779916) (lf 16040943823) (lf 16040943823)) (node (lf 3162443) (lf 115462009143366) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548869) (lf 3391829) (lf 134155183489116) (lf 548869)) (node (lf 6509830173) (lf 1008889885857579032) (lf 6509830173) (lf 6509830173)) (node (lf 59928551661581) (lf 109958679658568) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880275) (lf 91269397528596) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268778629) (lf 3506559) (lf 10268778629) (lf 10268778629)) (node (lf 61026049810471) (lf 900805692213329948) (lf 61026049810471) (lf 61026049810471)) (node (lf 67626206978123) (lf 1135043453861691504) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 6789203550022498926628) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 102265520816186) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 102259682132014) (lf 16711622839) (lf 16711622839)) (node (lf 1585337444088922144) (lf 7231790284410349322248) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067577) (lf 134151559610406) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698127515) (lf 100061195714576) (lf 14698127515) (lf 14698127515)) (node (lf 97926090784102505085681668) (lf 1008919572671742004) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282160193960349040712) (lf 93467883945996) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162407) (lf 134152767569976) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 837753101091291160) (lf 1400995) (lf 1400995)) (node (lf 1687752) (lf 1135020364117164108) (lf 1687752) (lf 1687752)) (node (lf 139104933028083) (lf 9002812830075578630164) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624369291) (lf 89620398637080) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 900805693018800156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 990882084351082532) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 7305757420083579682852) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86321931657349) (lf 83565970915344) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916399648939) (lf 136347495530542) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876163) (lf 8707628889501600137224) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 9002857878166480322602) (lf 3252619) (lf 3252619))) (node (node (lf 85837127663781805736280084) (lf 119852807847952) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393167559) (lf 138546787516468) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 101164465455116) (lf 16846266603) (lf 16846266603)) (node (lf 3424565) (lf 8707809062073997606972) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 15637733513) (lf 927825093638864920) (lf 15637733513) (lf 15637733513)) (node (lf 1089990970954113218) (lf 1135030259721961548) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 9002893894868871446548) (lf 16712130775) (lf 16712130775))) (node (node (lf 10470137994) (lf 1116982328255512604) (lf 10470137994) (lf 10470137994)) (node (lf 64325255864341) (lf 927827292662120476) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725987057741) (lf 891820484734795844) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224719037) (lf 8560181053094384680996) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159251) (lf 819740897712504848) (lf 12282159251) (lf 12282159251)) (node (lf 4094124061) (lf 123152819290158) (lf 4094124061) (lf 4094124061)) (node (lf 7315693605) (lf 134149546344456) (lf 7315693605) (lf 7315693605)) (node (lf 3440913) (lf 101167015591986) (lf 3440913) (lf 3440913))) (node (node (lf 121506572181645) (lf 138546787516432) (lf 121506572181645) (lf 121506572181645)) (node (lf 1477237857281687560) (lf 1116992771199991862) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 138554371817700) (lf 8707745985290935238668) (lf 138554371817700) (lf 138554371817700)) (node (lf 3195205) (lf 8560235113882099269700) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 128654337392778) (lf 1134990677303492632) (lf 128654337392778) (lf 128654337392778)) (node (lf 12544308438262509879316) (lf 123152819290196) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710125199416) (lf 9003056024455457079316) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1224996691971784716) (lf 136347495456814) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 100617327796375) (lf 100059182432302) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520860) (lf 15570108511) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056879) (lf 9003001990056021557284) (lf 1056879) (lf 1056879))) (node (node (lf 101715631349909) (lf 123151745138704) (lf 101715631349909) (lf 101715631349909)) (node (lf 1548449) (lf 1116994970222805044) (lf 1548449) (lf 1548449)) (node (lf 7047274535) (lf 7231862344203410636812) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 103366441533496) (lf 3391773) (lf 3391773))) (node (node (lf 188431) (lf 837753097467314200) (lf 188431) (lf 188431)) (node (lf 99740291233316286277107722) (lf 8265123232001670463546) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132323242088) (lf 9003074034455920082956) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293515) (lf 120959835799626) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 9003074078436385194076) (lf 1106053)) (node (lf 10805813401) (lf 7379517368183718068248) (lf 10805813401) (lf 10805813401)) (node (lf 1695823) (lf 8265105225299742343240) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 6936741465019331723284) (lf 16309182643) (lf 16309182643))) (node (node (lf 900803497552822404) (lf 10939170832) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 32439284441139) (lf 981870486713958428) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 990866691188293640) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 97867541135396) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 1135009371618508858) (lf 1220629) (lf 1220629)) (node (lf 1515673) (lf 102262098051118) (lf 1515673) (lf 1515673)) (node (lf 843877) (lf 6936714436824497684488) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 8707664936990316838954) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698111115) (lf 1135007169977434128) (lf 14698111115) (lf 14698111115)) (node (lf 125907571875973) (lf 119852807913524) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712016103) (lf 6789203536828359393292) (lf 16712016103) (lf 16712016103)) (node (lf 3309867) (lf 9003074058645175894072) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 125355399856260) (lf 900803493995544600) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728595) (lf 7516880972) (lf 1728595) (lf 1728595)) (node (lf 138555110105330) (lf 8707691946493453205524) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1140957195) (lf 89620399128600) (lf 1140957195) (lf 1140957195)) (node (lf 64325255864371) (lf 927827290380402716) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555817037) (lf 11946156082) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658288700) (lf 8560136017098110894116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 83572884127876) (lf 900803493189845008) (lf 83572884127876) (lf 83572884127876)) (node (lf 138001394393259) (lf 1117005965339246638) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 8707709954294892953608) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 8560172049193664806954) (lf 3318163) (lf 3318163))) (node (node (lf 86322065875085) (lf 981897974504865808) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023109831) (lf 900819986669961270) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 9002839847275296391180) (lf 16040943787) (lf 16040943787)) (node (lf 3506487) (lf 134153036005436) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 13221798021) (lf 13221798021)) (node (lf 15637880997) (lf 1134990677303263256) (lf 15637880997) (lf 15637880997)) (node (lf 8929206034056095482002) (lf 963883575726997582) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 8707773011286746021908) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973579) (lf 102265520603182) (lf 1140973579) (lf 1140973579)) (node (lf 64324987297813) (lf 1116978477548601372) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995575837) (lf 1044942872669577284) (lf 51132995575837) (lf 51132995575837)) (node (lf 139104664527069) (lf 8117477209723059650596) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429905047) (lf 927827290380009488) (lf 14429905047) (lf 14429905047)) (node (lf 8389107765) (lf 138546787516462) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 6567707499954620760076) (lf 15906709733) (lf 15906709733)) (node (lf 3522835) (lf 9002839868166017318962) (lf 3522835) (lf 3522835))) (node (node (lf 8117288054694580748428) (lf 6715317487938654404632) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15638012103) (lf 900822185693216826) (lf 15638012103) (lf 15638012103)) (node (lf 138554371817700) (lf 111060070252556) (lf 138554371817700) (lf 138554371817700)) (node (lf 3342661) (lf 129755526299716) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 2885984269) (lf 837755296490569756) (lf 2885984269) (lf 2885984269)) (node (lf 12618104422856248573974) (lf 138546787516500) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956283625) (lf 8707610890496253411364) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1543675923) (lf 100066497314868) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675685277862) (lf 119852807651374) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 778331) (lf 1062977062656868447) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 6936741474914936373286) (lf 1007711) (lf 1007711))) (node (node (lf 828750302635278484) (lf 100059182432272) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 140750106329248) (lf 1117002666804314164) (lf 140750106329248) (lf 140750106329248)) (node (lf 15638257863) (lf 8117306059743079727116) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 107764488110136) (lf 3522845) (lf 3522845))) (node (node (lf 86441664369572614215221262) (lf 83568521232408) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 1116994970223247418) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200723048) (lf 6936714443421567451156) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3490125) (lf 8707854105766852788298) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 15100813465) (lf 8043600154838469885976) (lf 15100813465) (lf 15100813465)) (node (lf 16040714443) (lf 9298167929425630068808) (lf 16040714443) (lf 16040714443)) (node (lf 68727597867093) (lf 9002776801278559600660) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5033517067) (lf 10939432976) (lf 5033517067) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 1134992876326256668) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139083) (lf 882782499154460684) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 9002812838871671652388) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190542357) (lf 123156241842252) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 963880277192015918) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 8560027915313891016712) (lf 942187) (lf 942187)) (node (lf 2105597) (lf 101166478721066) (lf 2105597) (lf 2105597))) (node (node (lf 15944730714125) (lf 1116994970222805008) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 1008923970718318644) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016073) (lf 97865930522636) (lf 16712016073) (lf 16712016073)) (node (lf 3408175) (lf 8560172059089269456956) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 2483200005) (lf 2483200005)) (node (lf 12282290311) (lf 927825091357147160) (lf 12282290311) (lf 12282290311)) (node (lf 63227623530515) (lf 1008923970718318668) (lf 63227623530515) (lf 63227623530515)) (node (lf 2023543) (lf 8707709960891962720276) (lf 2023543) (lf 2023543))) (node (node (lf 1946296333) (lf 89620667023388) (lf 1946296333) (lf 1946296333)) (node (lf 29140480991253) (lf 1008892084881031196) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718605909) (lf 12348809272) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067245805) (lf 7453367401470543560740) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3691192343) (lf 963853888912556048) (lf 3691192343) (lf 3691192343)) (node (lf 1126003273486450858) (lf 123151745450030) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8929278100447367282850) (lf 9002893888271801679880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 8707809052178392956970) (lf 3383707) (lf 3383707))) (node (node (lf 121506572230797) (lf 138546787287056) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486430125394151096454) (lf 100061195894838) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 8117414146134136815628) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359035) (lf 108864805060676) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3424627) (lf 4764803079) (lf 4764803079)) (node (lf 15637880969) (lf 8265123213309972791320) (lf 15637880969) (lf 15637880969)) (node (lf 64327135158341) (lf 8043744299713359953998) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 9002956945263654748180) (lf 2039929) (lf 2039929))) (node (node (lf 5301985295) (lf 5637521443) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 8265123215508996046876) (lf 31339772796967) (lf 31339772796967)) (node (lf 105180088500219139439820828) (lf 1062958370959122502) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 9445872513900345131228) (lf 8707809048879858073636) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31337759285257) (lf 85769423388688) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980091067) (lf 100063074762804) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 81373255860236) (lf 16443613413) (lf 16443613413)) (node (lf 3326229) (lf 9002857882564526833714) (lf 3326229) (lf 3326229))) (node (node (lf 8117414157133615890572) (lf 702645110390882328) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128106595131529) (lf 927843783054819386) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211047) (lf 115458116829196) (lf 7584211047) (lf 7584211047)) (node (lf 3293511) (lf 9003002007648207601732) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (node (lf 7315218445) (lf 85767544487964) (lf 7315218445) (lf 7315218445)) (node (lf 135804116066455) (lf 1135024762163953750) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284712) (lf 7231889378995314442276) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570453523) (lf 123156241842228) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 138546787024942) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 6936606350433440595976) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 7231970444888118886438) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 5637570576) (lf 1269787) (lf 1269787)) (node (lf 680003) (lf 117653516156980) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 6936723446222775697420) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 108863999754296) (lf 3473695) (lf 3473695))) (node (node (lf 1269911) (lf 1116976278525034520) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 981894675969966152) (lf 51132458688581) (lf 51132458688581)) (node (lf 7852679219) (lf 7748371182666264117268) (lf 7852679219) (lf 7852679219)) (node (lf 3490127) (lf 127557442535506) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 90117) (lf 3277139) (lf 9003056058540317540434) (lf 90117)) (node (lf 1318945) (lf 927825091356950552) (lf 1318945) (lf 1318945)) (node (lf 59928551710733) (lf 7896134315027861192776) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846332147) (lf 9002749779680795328532) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268778631) (lf 3383707) (lf 10268778631) (lf 10268778631)) (node (lf 1351139264657915916) (lf 1116978477548290076) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 9076798001593970114710) (lf 1117015860944175200) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180968632) (lf 8560054952304818077732) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14161191059) (lf 100066497790006) (lf 14161191059) (lf 14161191059)) (node (lf 1405189058262892568) (lf 100063074762798) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1585320401457348640) (lf 8707493781512778776584) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2023663) (lf 9002893904764476096550) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 138546787024912) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 138546787221556) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 6789167508031340363788) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260709) (lf 120958627840056) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 417827) (lf 837753099212242968) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 963883575726948428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434528969722038816768052) (lf 97866467393556) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11476787339) (lf 83565971005464) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376620322978) (lf 837755298235498524) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956933029675210) (lf 1062930883168428052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 8707691955289546227748) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840614172431630340) (lf 138549404860528) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94902964506261946789871642) (lf 5637767214) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892581) (lf 7305676339897124077576) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 8117414162626811232298) (lf 3187075) (lf 3187075))) (node (node (lf 51131384569869) (lf 1117002666804314128) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217785703672605851654) (lf 1117015860944044084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255266891) (lf 7231952416195958210572) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 8117477222917199183932) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 1515687) (lf 83570400526360) (lf 1515687) (lf 1515687)) (node (lf 102158438002440724053245970) (lf 1135026961187029068) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986667575) (lf 8117450179329202356244) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771370446980) (lf 89620667334684) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325524332597) (lf 7896134290838605381660) (lf 64325524332597) (lf 64325524332597)) (node (lf 53332555767885) (lf 990895278490615868) (lf 53332555767885) (lf 53332555767885)) (node (lf 139105067049149) (lf 8707745998485074772004) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10268893319) (lf 1134990677302771728) (lf 10268893319) (lf 10268893319)) (node (lf 4094124085) (lf 117655261069358) (lf 4094124085) (lf 4094124085)) (node (lf 7047258149) (lf 120955406614536) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 9003001993354556440618) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 1117015860944044048) (lf 103914654638221) (lf 103914654638221)) (node (lf 40136939708425) (lf 1135007169977679926) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194637) (lf 107761535320076) (lf 7584194637) (lf 7584194637)) (node (lf 3350935) (lf 9002920942854914785348) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532267569981440010) (lf 9150593950447406153752) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 64327672045589) (lf 1008923970718318676) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515448) (lf 8707854076080038838292) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18143082815497) (lf 10939662382) (lf 18143082815497) (lf 18143082815497)) (node (lf 101717107957911) (lf 1116978477548830748) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218653) (lf 14093639762) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872510601273245884) (lf 134151425392676) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 101715094462613) (lf 109955994992656) (lf 101715094462613) (lf 101715094462613)) (node (lf 516151) (lf 981886979388424244) (lf 516151) (lf 516151)) (node (lf 15369543845) (lf 6567779557548658819084) (lf 15369543845) (lf 15369543845)) (node (lf 3490073) (lf 129754318340146) (lf 3490073) (lf 3490073))) (node (node (lf 221207) (lf 9297861658262689251352) (lf 221207) (lf 221207)) (node (lf 99740291233317385855918146) (lf 102262098264122) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911055) (lf 8707854071681992327180) (lf 16040911055) (lf 16040911055)) (node (lf 3195211) (lf 127556637229126) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155655) (lf 3424597) (lf 129757942218856) (lf 155655)) (node (lf 2214797329) (lf 83570400329752) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468941) (lf 1117002666804412488) (lf 59929625468941) (lf 59929625468941)) (node (lf 16577880243) (lf 9002758786880050085908) (lf 16577880243) (lf 16577880243))) (node (node (lf 110511187370117) (lf 3539327) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142328850567594852366) (lf 85767007666204) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398212635) (lf 666607518017028104) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 6936777502612443775012) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 1008908582051905594) (lf 14161240211) (lf 14161240211)) (node (lf 12416639129) (lf 102260219002926) (lf 12416639129) (lf 12416639129)) (node (lf 17248821469) (lf 7748299118475156291592) (lf 17248821469) (lf 17248821469)) (node (lf 8658067569) (lf 6789203553321033809962) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627475) (lf 1008906378532012048) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 113257214492724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757368004680) (lf 8117333081340843999244) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211559) (lf 8707854095871248138296) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 9150422813661565763608) (lf 1466531) (lf 1466531)) (node (lf 1835214) (lf 117653516222540) (lf 1835214) (lf 1835214)) (node (lf 139104933028069) (lf 6936804515414115024916) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624500363) (lf 837753097467224088) (lf 13624500363) (lf 13624500363)) (node (lf 33538930286643) (lf 900805694897848348) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956382669815962) (lf 11140849702) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 7453331372673524531236) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 702645114753925252) (lf 83566373568528) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103916399648923) (lf 138546787221550) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876131) (lf 97865662087176) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 7305793452179133595690) (lf 3260675) (lf 3260675))) (node (node (lf 85837127663781805736280076) (lf 123151745384464) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007486189767) (lf 1135043453861691444) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726091) (lf 8117396131735627300876) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 120958896275516) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 13221601413) (lf 13221601413)) (node (lf 1515685) (lf 1008889885857841176) (lf 1515685) (lf 1515685)) (node (lf 981902380672499858) (lf 136347495825484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 108861583835156) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771370446980) (lf 1134996726765027356) (lf 85771370446980) (lf 85771370446980)) (node (lf 33538661720085) (lf 981870486714220572) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555702301) (lf 909834883244310596) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304224653533) (lf 8707755005684329529380) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14429642899) (lf 837755296490422288) (lf 14429642899) (lf 14429642899)) (node (lf 8389107771) (lf 1117015860944044078) (lf 8389107771) (lf 8389107771)) (node (lf 7852564549) (lf 8707908112678497615880) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 8117396152626348228658) (lf 3457297) (lf 3457297))) (node (node (lf 121508719730837) (lf 1135043453861691408) (lf 121508719730837) (lf 121508719730837)) (node (lf 1477237857281671176) (lf 1135007169977909302) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 138554371817700) (lf 9002893890470824935436) (lf 138554371817700) (lf 138554371817700)) (node (lf 3227973) (lf 9002956971651933814852) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355901063) (lf 3506553) (lf 13355901063) (lf 13355901063)) (node (lf 1053944578863022218) (lf 9298275989428408090648) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12544308438262509764628) (lf 1117015860944044116) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 136905775554793) (lf 6272640672762163413028) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1224996691971784712) (lf 138546786975779) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418983) (lf 5100699694) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944732) (lf 15838576735) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056863) (lf 8707908128071660404772) (lf 1056863) (lf 1056863))) (node (node (lf 101715094446217) (lf 7516569616) (lf 101715094446217) (lf 101715094446217)) (node (lf 2105533) (lf 109956263641140) (lf 2105533) (lf 2105533)) (node (lf 6912794663) (lf 7305649320498383061004) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 8707709980683172020280) (lf 3440925) (lf 3440925))) (node (node (lf 778263) (lf 900803493190025240) (lf 778263) (lf 778263)) (node (lf 99740291233317385788735498) (lf 9150566947541339553850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 6272631656766815633428) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342667) (lf 127556905664586) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 9003074085033454960744) (lf 1138821)) (node (lf 1319069) (lf 819738700165857304) (lf 1319069) (lf 1319069)) (node (lf 12322920488879339945998) (lf 8265123239698251857992) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2007157) (lf 7231889370199221420052) (lf 2007157) (lf 2007157))) (node (node (lf 1138699) (lf 100066497314832) (lf 1138699) (lf 1138699)) (node (lf 30240126951443) (lf 1008892084880834588) (lf 30240126951443) (lf 30240126951443)) (node (lf 121510733439179) (lf 1044909887320743944) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 8117369123332002562084) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139004465171) (lf 109956800512035) (lf 29139004465171) (lf 29139004465171)) (node (lf 2039993) (lf 1116994970222805038) (lf 2039993) (lf 2039993)) (node (lf 942181) (lf 7231862342004387381256) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 9002812842170206535722) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 102260219002896) (lf 14698373275) (lf 14698373275)) (node (lf 125357748953282) (lf 123151745450036) (lf 125357748953282) (lf 125357748953282)) (node (lf 15638257865) (lf 6936777489418304241676) (lf 15638257865) (lf 15638257865)) (node (lf 3326251) (lf 7453367414664683094076) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 900803495874592792) (lf 1368103) (lf 1368103)) (node (lf 50033618231379) (lf 136347495596108) (lf 50033618231379) (lf 50033618231379)) (node (lf 136355885498596) (lf 9002839851673342902292) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 42332338626571) (lf 83570400452632) (lf 42332338626571) (lf 42332338626571)) (node (lf 33538661834789) (lf 85767544733724) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725987057755) (lf 882806688410271800) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 8707709969688055742500) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85771907383428) (lf 83567984181264) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 1135020364117164078) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 7748515291257270468616) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 8707746001783609655338) (lf 3326211) (lf 3326211))) (node (node (lf 103914386186389) (lf 123151745450000) (lf 103914386186389) (lf 103914386186389)) (node (lf 118211393151111) (lf 900819988549009462) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 7231970430594467725324) (lf 16846250187) (lf 16846250187)) (node (lf 3522871) (lf 8707854098070271393852) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1515657) (lf 963853890657894424) (lf 1515657) (lf 1515657)) (node (lf 51132995625029) (lf 981897974504915022) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 115458653700116) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140973575) (lf 109962102112302) (lf 1140973575) (lf 1140973575)) (node (lf 93091568025198314593337364) (lf 1134992876326518812) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718556701) (lf 1062957271447494724) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104664527037) (lf 8707773020082839044132) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7896026202252887867526) (lf 85767544340496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 68723570810909) (lf 1135043453861691438) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443580645) (lf 6936642381429482881036) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 103366038880306) (lf 3178773) (lf 3178773))) (node (node (lf 8117414157133615939732) (lf 7379400274593406222360) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13490512009) (lf 900822187572265018) (lf 13490512009) (lf 13490512009)) (node (lf 16913375460) (lf 8117477196528920117260) (lf 16913375460) (lf 16913375460)) (node (lf 3162439) (lf 134153572876356) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852209159) (lf 3375485) (lf 40133852209159) (lf 40133852209159)) (node (lf 7315218469) (lf 900805692213280796) (lf 7315218469) (lf 7315218469)) (node (lf 135804116164807) (lf 1135043453861691476) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283577) (lf 6567806592340562624548) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1812111379) (lf 102265520603188) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675685277846) (lf 123151745187886) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 778327) (lf 5460866824533992112136) (lf 778327) (lf 778327)) (node (lf 974959) (lf 7231889380094826070054) (lf 974959) (lf 974959))) (node (node (lf 828746454143238280) (lf 102258474123280) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 565315) (lf 1135017065582231604) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 8560027917512914272268) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 8117450199120411656248) (lf 3359007) (lf 3359007))) (node (node (lf 1319067) (lf 981868287690653720) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 9298276008120105762874) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200706664) (lf 7231862348601457147924) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3359055) (lf 8707908148962381332554) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3178845) (lf 1138823) (lf 1138823)) (node (lf 1843361) (lf 819738702581776408) (lf 1843361) (lf 1843361)) (node (lf 13893197967) (lf 1117002666804641864) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867061) (lf 6789203541226405904404) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9597722763) (lf 119857706909712) (lf 9597722763) (lf 9597722763)) (node (lf 92487031319405306755432466) (lf 819740899189112860) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733373595) (lf 9396019212) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 6936804524210208047140) (lf 16846315707) (lf 16846315707))) (node (node (lf 46732801155093) (lf 10939662420) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064487979) (lf 109958679560238) (lf 33539064487979) (lf 33539064487979)) (node (lf 876579) (lf 8707601867903835865096) (lf 876579) (lf 876579)) (node (lf 17249018081) (lf 8707691958588081111082) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129505521677) (lf 1135009369000722448) (lf 51129505521677) (lf 51129505521677)) (node (lf 125357547602052) (lf 1008926169741606964) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117020816129425608) (lf 8117369110137863028748) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440943) (lf 8707746011679214305340) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 83568521478168) (lf 15503646887) (lf 15503646887)) (node (lf 63227757748243) (lf 1135024762163740748) (lf 63227757748243) (lf 63227757748243)) (node (lf 8121147507) (lf 9002857866071852417044) (lf 8121147507) (lf 8121147507))) (node (node (lf 42333143965709) (lf 89620667072540) (lf 42333143965709) (lf 42333143965709)) (node (lf 64324987412517) (lf 85769423781916) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398294557) (lf 14966784056) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 7748515306650433257508) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838675991) (lf 981868287690473488) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486450842) (lf 7516880942) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876069) (lf 108860778528776) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 120957688315946) (lf 3178761) (lf 3178761))) (node (node (lf 121508719730843) (lf 981902372551442448) (lf 121508719730843) (lf 121508719730843)) (node (lf 8486466154191170060422) (lf 1008906378532192310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 8560136003903971360780) (lf 1941613) (lf 1941613)) (node (lf 3391803) (lf 8707755023276515573828) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3178869) (lf 4765048839) (lf 4765048839)) (node (lf 1044936279761125512) (lf 981868289167409176) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 46734814781461) (lf 8265105228598277226574) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393833) (lf 120956211920916) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706443) (lf 10939433006) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796951) (lf 9150566931048665137180) (lf 31339772796951) (lf 31339772796951)) (node (lf 105181121531399715726983196) (lf 945866978798223434) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9445872513900345131196) (lf 9002956954059747770404) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10330320810210796666888) (lf 1116978477548142608) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 139100906021021) (lf 1116992771199516724) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676933) (lf 8117234002149041668108) (lf 15906676933) (lf 15906676933)) (node (lf 3375385) (lf 7453367409167124955186) (lf 3375385) (lf 3375385))) (node (node (lf 270363) (lf 8043483061248158040088) (lf 270363) (lf 270363)) (node (lf 15638012041) (lf 102260219150394) (lf 15638012041) (lf 15638012041)) (node (lf 7584211023) (lf 120955675049996) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 8707908145663846449220) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205138888510980100) (lf 3473789) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4093943821) (lf 963856087935991836) (lf 4093943821) (lf 4093943821)) (node (lf 1108007568553951430) (lf 1008926170815397978) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812360888) (lf 7305676355290286866468) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 82814444134824463330082835) (lf 10939662388) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772813337) (lf 900819985864507438) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827031) (lf 7305541231908302716936) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 8707709970787567370278) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 119852807651344) (lf 3959660571) (lf 3959660571)) (node (lf 1614019) (lf 119852807847988) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 7231871351402665394188) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 111063023042616) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 1134990677302951960) (lf 1269903) (lf 1269903)) (node (lf 59928551710789) (lf 1008916274136842312) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255332435) (lf 90169885884436) (lf 8255332435) (lf 8255332435)) (node (lf 3539279) (lf 129756465823826) (lf 3539279) (lf 3539279)))))) (node (node (node (node (node (lf 155653) (lf 3293523) (lf 127558113624156) (lf 155653)) (node (lf 2214830105) (lf 83568521281560) (lf 2214830105) (lf 2214830105)) (node (lf 59929625468997) (lf 981894675970031688) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662547) (lf 7231871355800711905300) (lf 16443662547) (lf 16443662547))) (node (node (lf 110511187370119) (lf 3441023) (lf 110511187370119) (lf 110511187370119)) (node (lf 1351139265865924620) (lf 1134992876326207516) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1794139) (lf 1135030259722092640) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 8707628904894762926116) (lf 2056315) (lf 2056315))) (node (node (lf 12013723795) (lf 1135007172595253302) (lf 12013723795) (lf 12013723795)) (node (lf 1515703) (lf 1116992771199516718) (lf 1515703) (lf 1515703)) (node (lf 12987084341976450695200) (lf 9002641686692668473352) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 9002956955159259398182) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 900819985864507408) (lf 10537361547) (lf 10537361547)) (node (lf 46734412161093) (lf 113255335444532) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642341) (lf 6936741460621285212172) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309861) (lf 127555697705016) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 1351843) (lf 8043618169236979400728) (lf 1351843) (lf 1351843)) (node (lf 15101190345) (lf 981897974504865868) (lf 15101190345) (lf 15101190345)) (node (lf 112434676543674628493180980) (lf 8560090972305744085012) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13624270987) (lf 89620398587928) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 8264979100320919928860) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191345281055680184474) (lf 882795693293994020) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 9002839860469435924516) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 83418980840616371454885892) (lf 1135043456478969976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94905178124558541550665754) (lf 123151745384494) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 93467615510536) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 8560136020396645777450) (lf 3195139) (lf 3195139))) (node (node (lf 85835946946058649289785356) (lf 1135017065582231568) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 98531217821732469624815622) (lf 1135030259721961524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181262891) (lf 7305739392490930634764) (lf 7181262891) (lf 7181262891)) (node (lf 3309875) (lf 8707773033276978577468) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 1368201) (lf 1116976278525280280) (lf 1368201) (lf 1368201)) (node (lf 102158438020455122562727954) (lf 123152819290188) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130803) (lf 8560172037099036901396) (lf 16712130803) (lf 16712130803))) (node (node (lf 85771370446980) (lf 1008892084880695324) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339638464533) (lf 8043708243428550230044) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725987057749) (lf 1062952873400721468) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719085) (lf 9002893903664964468772) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282175639) (lf 85764994203664) (lf 12282175639) (lf 12282175639)) (node (lf 33539064504349) (lf 1135024762163740718) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852630117) (lf 127552476479496) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 9003074050948594499626) (lf 3375377) (lf 3375377))) (node (node (lf 121506840682637) (lf 1135030259721961488) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259986953) (lf 963870383332311094) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389501005) (lf 8117450174931155845132) (lf 8389501005) (lf 8389501005)) (node (lf 3547567) (lf 115461874925636) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (node (lf 102266058326154) (lf 9298167903037351002136) (lf 102266058326154) (lf 102266058326154)) (node (lf 64327135043605) (lf 1008926169741606996) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872496543863466164280) (lf 9003001981259928535060) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10035172900632860393480) (lf 136347495284771) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 1134992876326748188) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553499295962) (lf 1062964968028889170) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056891) (lf 8560280132286187012132) (lf 1056891) (lf 1056891))) (node (node (lf 101715094462601) (lf 5100650512) (lf 101715094462601) (lf 101715094462601)) (node (lf 516143) (lf 1008908577555300404) (lf 516143) (lf 516143)) (node (lf 9003074085041038983332) (lf 6789140486433576091660) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522841) (lf 134152364916786) (lf 3522841) (lf 3522841))) (node (node (lf 221199) (lf 83566373748760) (lf 221199) (lf 221199)) (node (lf 99739700883462732043010058) (lf 1116994970223018042) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407344877774) (lf 9003001976861882023948) (lf 131407344877774) (lf 131407344877774)) (node (lf 3244363) (lf 129755660517446) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 134155988795496) (lf 155659)) (node (lf 6509830169) (lf 1116976278525083672) (lf 6509830169) (lf 6509830169)) (node (lf 12249124504285601153036) (lf 1135017065582329928) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846315731) (lf 6567806583544469602324) (lf 16846315731) (lf 16846315731))) (node (node (lf 13490004101) (lf 89620666875920) (lf 13490004101) (lf 13490004101)) (node (lf 11142328850567594819598) (lf 927827290380206108) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357961290) (lf 891787499385962504) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255332411) (lf 7305712384087305895972) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161436819) (lf 102265521045562) (lf 14161436819) (lf 14161436819)) (node (lf 16711622839) (lf 981886979388424238) (lf 16711622839) (lf 16711622839)) (node (lf 15101304993) (lf 9002677715489687502856) (lf 15101304993) (lf 15101304993)) (node (lf 8658067553) (lf 6936777505910978658346) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111123) (lf 100063074762768) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115941660810297348) (lf 1117005965339246644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196226605860044872) (lf 8707628891700623392780) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3326247) (lf 9003002001051137835064) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 9297996766251510611992) (lf 1351717) (lf 1351717)) (node (lf 15034073288) (lf 119852807913548) (lf 15034073288) (lf 15034073288)) (node (lf 1135043461982863588) (lf 101165002326036) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7453250302387237781643) (lf 837759151089598488) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 9150485866255372320796) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810525) (lf 11409285162) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419804) (lf 103365099356196) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 702645114753925252) (lf 819738698689216528) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 138001394393267) (lf 113255335444526) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 101164197019656) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 7453367404769078444074) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663780156267462668) (lf 136347495530512) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 113812943986823) (lf 8264979114614571089974) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726059) (lf 8560117989505461846028) (lf 15906726059) (lf 15906726059)) (node (lf 3408183) (lf 127555966140476) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 11074183301) (lf 11074183301)) (node (lf 1351817) (lf 83570400591896) (lf 1351817) (lf 1351817)) (node (lf 1089988771729391762) (lf 138546787516492) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 111060607123476) (lf 16577880279) (lf 16577880279))) (node (node (lf 10470137988) (lf 10939170862) (lf 10470137988) (lf 10470137988)) (node (lf 64325524299813) (lf 1008892084881096732) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057693) (lf 13154115652) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653501) (lf 9002902910864219226148) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12282159239) (lf 900805692213133328) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860061) (lf 1135030259721961518) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 6051198665889813790732) (lf 7852564517) (lf 7852564517)) (node (lf 3490065) (lf 8560118010396182773810) (lf 3490065) (lf 3490065))) (node (node (lf 121508719730829) (lf 702645107840745496) (lf 121508719730829) (lf 121508719730829)) (node (lf 13490512069) (lf 9298276005921082507318) (lf 13490512069) (lf 13490512069)) (node (lf 15906717924) (lf 108861046964236) (lf 15906717924) (lf 15906717924)) (node (lf 3260741) (lf 120959433146436) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 85765397004316) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 1135030259721961556) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 6936723459416915230756) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1224996691971768328) (lf 138549404860462) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968320663) (lf 113254932578350) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553499295900) (lf 16375513183) (lf 138553499295900) (lf 138553499295900)) (node (lf 1007735) (lf 9003056033251550101540) (lf 1007735) (lf 1007735))) (node (node (lf 6789122479188201341064) (lf 136347495284752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515681) (lf 109956800512052) (lf 1515681) (lf 1515681)) (node (lf 16040927463) (lf 7453223273088327909388) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 9002857885863061717048) (lf 3473693) (lf 3473693))) (node (node (lf 516111) (lf 83567984361496) (lf 516111) (lf 516111)) (node (lf 129207314800843) (lf 9150593969139103825978) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662171752) (lf 6567779561946705330196) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3391821) (lf 129755928952906) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 15100813469) (lf 819738700702728216) (lf 15100813469) (lf 15100813469)) (node (lf 12322920488879339913230) (lf 981894677446475848) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867123) (lf 93468420816916) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5033271307) (lf 102265520603152) (lf 5033271307) (lf 5033271307)) (node (lf 63225610018867) (lf 85769423585308) (lf 63225610018867) (lf 63225610018867)) (node (lf 138003542139091) (lf 1062924286098661384) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 8560090981101837107236) (lf 16980599003) (lf 16980599003))) (node (node (lf 46731190509587) (lf 1117002666804314147) (lf 46731190509587) (lf 46731190509587)) (node (lf 16711622809) (lf 1135009369000722478) (lf 16711622809) (lf 16711622809)) (node (lf 876647) (lf 7305649318299359805448) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 6936804527508742930474) (lf 17249050873) (lf 17249050873))) (node (node (lf 8043618171440365453450) (lf 1008908577555300368) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 109964384813188) (lf 7516880948) (lf 109964384813188) (lf 109964384813188)) (node (lf 16712016101) (lf 7231925394598193938444) (lf 16712016101) (lf 16712016101)) (node (lf 3391789) (lf 107764756545596) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 9150485864056349065240) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63228026200147) (lf 138546787287116) (lf 63228026200147) (lf 63228026200147)) (node (lf 138554908754148) (lf 103364025614356) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 42333143932939) (lf 1116982327987077144) (lf 42333143932939) (lf 42333143932939)) (node (lf 33538661834773) (lf 963856087936237596) (lf 33538661834773) (lf 33538661834773)) (node (lf 53332555816989) (lf 909828286174543928) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852565098911132447113276) (lf 9002857874867945439268) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85772108734596) (lf 927825091356721168) (lf 85772108734596) (lf 85772108734596)) (node (lf 138001260109995) (lf 117653516222510) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 107761266884616) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 9002893906963499352106) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230805) (lf 7516880912) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489772093634) (lf 9150485880549023481910) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 7453331359479384997900) (lf 16846250155) (lf 16846250155)) (node (lf 3211577) (lf 8707908141265799938108) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (node (lf 1908921) (lf 9150548914451132366872) (lf 1908921) (lf 1908921)) (node (lf 64327672045651) (lf 1008919572671791182) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 8117513229723985657876) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154255887) (lf 10939367470) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025196665124454420) (lf 8043744272225569259548) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 68725718491165) (lf 13288333382) (lf 68725718491165) (lf 68725718491165)) (node (lf 139104664395965) (lf 115459727441956) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1253401) (lf 963856087935844368) (lf 1253401) (lf 1253401)) (node (lf 8389107741) (lf 100060658843700) (lf 8389107741) (lf 8389107741)) (node (lf 15638241477) (lf 7231790286609372577804) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 8560136024794692288562) (lf 3277077) (lf 3277077))) (node (node (lf 8117414157133615939724) (lf 702645109854011416) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15638012101) (lf 9150485882748046737466) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 8707773006888699510796) (lf 1957999) (lf 1957999)) (node (lf 3211591) (lf 8560280149878373056580) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13745036271621) (lf 3391869) (lf 13745036271621) (lf 13745036271621)) (node (lf 4093992973) (lf 85767007617052) (lf 4093992973) (lf 4093992973)) (node (lf 118211661586583) (lf 8265123247394833252438) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238713) (lf 6789167521225479897124) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422724115) (lf 5637570595) (lf 3422724115) (lf 3422724115)) (node (lf 1107986675685179542) (lf 7516618798) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778319) (lf 6051162634893771505672) (lf 778319) (lf 778319)) (node (lf 909407) (lf 8707628905994274553894) (lf 909407) (lf 909407))) (node (node (lf 828750302635278472) (lf 5100699664) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 581699) (lf 113254932774964) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 8707601870102859120652) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 8707746009480191049784) (lf 3408159) (lf 3408159))) (node (node (lf 1319063) (lf 1008889885857529880) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 109956800544840) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 7305649324896429572116) (lf 1990771) (lf 1990771)) (node (lf 3408207) (lf 9003074068540780544074) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3244381) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 9150404799263056248856) (lf 303139) (lf 303139)) (node (lf 16040714439) (lf 1135017065582559304) (lf 16040714439) (lf 16040714439)) (node (lf 66528305913909) (lf 6936777493816350752788) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10403029131) (lf 10939662352) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319406406267060242) (lf 8264961085922410414108) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 138003407855819) (lf 882786897200971796) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 101166076067876) (lf 16846250203) (lf 16846250203))) (node (node (lf 29139004465157) (lf 119857707090010) (lf 29139004465157) (lf 29139004465157)) (node (lf 33539064422427) (lf 1117002666804314158) (lf 33539064422427) (lf 33539064422427)) (node (lf 942147) (lf 9002749773083725561864) (lf 942147) (lf 942147)) (node (lf 2105593) (lf 9002839863767970807850) (lf 2105593) (lf 2105593))) (node (node (lf 33537050976269) (lf 109956263641104) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 119854284357684) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 8707664920497642422284) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 9002893916859104002108) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981061849222) (lf 963853888912982040) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63228026183699) (lf 1008926169741606988) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 7453367392674450538516) (lf 8121147479) (lf 8121147479))) (node (node (lf 5167521805) (lf 819744752848519196) (lf 5167521805) (lf 5167521805)) (node (lf 64324987412501) (lf 1116978477548535836) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605901) (lf 882808887433527356) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245757) (lf 107763145932836) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3691175955) (lf 1008889885857349648) (lf 3691175955) (lf 3691175955)) (node (lf 1126003273486385306) (lf 136347495596078) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 7315726437) (lf 8707754990291166740488) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 129753781469226) (lf 3211529) (lf 3211529))) (node (node (lf 88521223348365) (lf 1135024762163740688) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 100063074943030) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722712141) (lf 8707709956493916209164) (lf 62129722712141) (lf 62129722712141)) (node (lf 3440955) (lf 111063828348996) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597689991) (lf 3277173) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 9150566928849641881624) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 1117005965339525198) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 127553281785876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 117658683621422) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 9298140883638609985564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218715) (lf 13556768842) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345000124) (lf 120957285662756) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10330428900450345598996) (lf 1134992876326060048) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16980091037) (lf 900822184887795764) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 8707529812508821061644) (lf 15906676901) (lf 15906676901)) (node (lf 3408153) (lf 107764085456946) (lf 3408153) (lf 3408153))) (node (node (lf 270359) (lf 8264843990133075312664) (lf 270359) (lf 270359)) (node (lf 1044945627757707400) (lf 963872580610654266) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 127552744914956) (lf 7584210991) (lf 7584210991)) (node (lf 3424585) (lf 9003056050843736145988) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9740205143286557491204) (lf 3506557) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7315365925) (lf 981870486713909276) (lf 7315365925) (lf 7315365925)) (node (lf 999917328870719638) (lf 9150593986731289870426) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284664) (lf 7453250307880231714852) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10134659219) (lf 138549404860468) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136309) (lf 100060658843694) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827023) (lf 7453115184498247565320) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 7748515307749944885286) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 123151745187856) (lf 6107144219) (lf 6107144219)) (node (lf 1630403) (lf 123151745384500) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 7305658327697637818380) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 8117477220718175928376) (lf 3522847) (lf 3522847))) (node (node (lf 1826971) (lf 837753097467363352) (lf 1826971) (lf 1826971)) (node (lf 42336231399437) (lf 109958679593032) (lf 42336231399437) (lf 42336231399437)) (node (lf 7718199347) (lf 8117306064141126238228) (lf 7718199347) (lf 7718199347)) (node (lf 3162451) (lf 134154512400466) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 286725) (lf 3342675) (lf 129757136912476) (lf 286725)) (node (lf 2214830097) (lf 981868287690702872) (lf 2214830097) (lf 2214830097)) (node (lf 51132458639373) (lf 1008916274136907848) (lf 51132458639373) (lf 51132458639373)) (node (lf 16443662515) (lf 7748380189865518874644) (lf 16443662515) (lf 16443662515))) (node (node (lf 13490004103) (lf 3473791) (lf 13490004103) (lf 13490004103)) (node (lf 1351139265865875468) (lf 837755296490618908) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 51133398278219) (lf 9298276029010826690656) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615731) (lf 9002776810074652622884) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161207443) (lf 102265520750650) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 1135007169977434158) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450695200) (lf 6051198663690790535176) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153058960071049438) (lf 129753513033766) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 12550643867) (lf 100060658843664) (lf 12550643867) (lf 12550643867)) (node (lf 97926681115943860034904130) (lf 981897974504865844) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 66528037642313) (lf 7231889365801174908940) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326245) (lf 129754720993336) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 8264979098121896673304) (lf 1368227) (lf 1368227)) (node (lf 15034073288) (lf 1008919572671742028) (lf 15034073288) (lf 15034073288)) (node (lf 112434676557187076642734132) (lf 8707664924895688933396) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11476885643) (lf 83567380381720) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 900805692481929244) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675162) (lf 11006631972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 7231970443788607258660) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86321931657363) (lf 702645106632753168) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550600218) (lf 7516815406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 8560054936911655288840) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 8707709972986590625834) (lf 3219847) (lf 3219847))) (node (node (lf 85837127537679366701088780) (lf 5637767184) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217821735768159698950) (lf 136347495825460) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 7453313345080875483148) (lf 16040960235) (lf 16040960235)) (node (lf 3391797) (lf 115461338054716) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 10000375941) (lf 10000375941)) (node (lf 1908903) (lf 1134990677303197720) (lf 1908903) (lf 1908903)) (node (lf 102158438020456222074355730) (lf 1117015860944044108) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 8707745989688981749780) (lf 16712130791) (lf 16712130791))) (node (node (lf 9463480452) (lf 89620667564060) (lf 9463480452) (lf 9463480452)) (node (lf 64325255864357) (lf 8265069172313467502620) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555767837) (lf 1062952873400983612) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224719069) (lf 108862657576996) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429659287) (lf 85765396856848) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860085) (lf 1117012562409111598) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693637) (lf 129751499767816) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 6936804531906789441586) (lf 3408145) (lf 3408145))) (node (node (lf 103914386137229) (lf 136347495825424) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259970569) (lf 9298167919530025418806) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630988) (lf 8560172032700990390284) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3178821) (lf 8117513256112264724548) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (node (lf 128655344099490) (lf 1116976278525575192) (lf 128655344099490) (lf 128655344099490)) (node (lf 12544308438262509879364) (lf 1135026961187029076) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710259417144) (lf 8707908119275567382548) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1224988445433233416) (lf 136350381572142) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135802102669479) (lf 9298275991627431346204) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160135155868) (lf 14764728412) (lf 123160135155868) (lf 123160135155868)) (node (lf 1056887) (lf 8707854084876131860516) (lf 1056887) (lf 1056887))) (node (node (lf 88520954912905) (lf 5637521424) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548473) (lf 102262098051124) (lf 1548473) (lf 1548473)) (node (lf 7047274567) (lf 6936714439023520940044) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 7231970454783723536440) (lf 3375389) (lf 3375389))) (node (node (lf 778267) (lf 819738698689396760) (lf 778267) (lf 778267)) (node (lf 99740291179273090748661770) (lf 1135009369000935482) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 70926084186217) (lf 8707908114877520871436) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260747) (lf 8707908146763358076998) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 134156257230956) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 1134990677303001112) (lf 6509830161) (lf 6509830161)) (node (lf 12249124504285601103884) (lf 8043744296414825070664) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846315699) (lf 6789167512429386874900) (lf 16846315699) (lf 16846315699))) (node (node (lf 13490135177) (lf 10939121680) (lf 13490135177) (lf 13490135177)) (node (lf 1466419) (lf 85767544537116) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 9127583752) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 7453286336677250744356) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 1116994973108994106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 1008908577555300398) (lf 136901614297241) (lf 136901614297241)) (node (lf 1153045214564941984) (lf 6272631650169745866760) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034801) (lf 8117369126630537445418) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550627467) (lf 1116992771199516688) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 1135020364117164084) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196226605860028488) (lf 9002776796880513089548) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3244331) (lf 8707908139066776682552) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 900803493458673688) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1835208) (lf 123151745450060) (lf 1835208) (lf 1835208)) (node (lf 1135043461982863588) (lf 8560117993903508357140) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1155085) (lf 83570400190488) (lf 1155085) (lf 1155085)) (node (lf 31339638579221) (lf 9298059818845317169180) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332555817045) (lf 1062942977796333610) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419772) (lf 8117414159328276348964) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85772108734610) (lf 837753097467133968) (lf 85772108734610) (lf 85772108734610)) (node (lf 103916399583387) (lf 113257214492718) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 103363220307976) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 107763548586026) (lf 3293443) (lf 3293443))) (node (node (lf 85837127663781805736230924) (lf 963883575726948368) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127008023060679) (lf 900819986133090358) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 8707691942095406694412) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 129754989428796) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 13221666949) (lf 13221666949)) (node (lf 1908901) (lf 1116976278525345816) (lf 1908901) (lf 1908901)) (node (lf 1089990970752647314) (lf 1135043453861691468) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 8117477200926966628372) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 100066497314862) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 85769423847452) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725718556749) (lf 990899676537126980) (lf 68725718556749) (lf 68725718556749)) (node (lf 141304224522429) (lf 111061680865316) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14429642887) (lf 85767007469584) (lf 14429642887) (lf 14429642887)) (node (lf 4094074909) (lf 136347495825454) (lf 4094074909) (lf 4094074909)) (node (lf 6778560549) (lf 6272559594774731063308) (lf 6778560549) (lf 6778560549)) (node (lf 3522833) (lf 8707691962986127622194) (lf 3522833) (lf 3522833))) (node (node (lf 6936696433977169445004) (lf 702645108243398680) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 110514274869385) (lf 900822185156345914) (lf 110514274869385) (lf 110514274869385)) (node (lf 16913375466) (lf 8707754992490189996044) (lf 16913375466) (lf 16913375466)) (node (lf 3293509) (lf 127556503011396) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4093992997) (lf 819740897712652316) (lf 4093992997) (lf 4093992997)) (node (lf 12618104422856248672278) (lf 136347495825492) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905775456441) (lf 91270471270436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 138546787147822) (lf 1204243) (lf 1204243)) (node (lf 828762948696850582) (lf 5637570606) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 794719) (lf 1062970465587028060) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 9003074047650059616292) (lf 1007727) (lf 1007727))) (node (node (lf 720660063086346376) (lf 138546786975760) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2105529) (lf 109958679560244) (lf 2105529) (lf 2105529)) (node (lf 16577798375) (lf 90169349013516) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 7453367412465659838520) (lf 3490077) (lf 3490077))) (node (node (lf 778255) (lf 927825091356901400) (lf 778255) (lf 778255)) (node (lf 120410416439435) (lf 9298167921729048674362) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723052) (lf 6789140490831622602772) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3457357) (lf 134153975529546) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 1319065) (lf 7896026202248525037592) (lf 1319065) (lf 1319065)) (node (lf 13893198023) (lf 1008916275210747976) (lf 13893198023) (lf 13893198023)) (node (lf 68727329415253) (lf 8707628896098669903892) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5033385995) (lf 10939367440) (lf 5033385995) (lf 5033385995)) (node (lf 63225878437907) (lf 1116978477548339228) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733439131) (lf 765688908842614796) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980598971) (lf 8707664933691781955620) (lf 16980598971) (lf 16980598971))) (node (node (lf 29139004497941) (lf 1117002666804314179) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 109956800512046) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 90169080578056) (lf 942183) (lf 942183)) (node (lf 17249050849) (lf 7231952432688632627242) (lf 17249050849) (lf 17249050849))) (node (node (lf 1286173) (lf 102262098051088) (lf 1286173) (lf 1286173)) (node (lf 1026930679425286276) (lf 138546787287092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241481) (lf 7453286323483111211020) (lf 15638241481) (lf 15638241481)) (node (lf 3359023) (lf 8117450201319434911804) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 9298059816646293913624) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 50033483997203) (lf 981902372551442508) (lf 50033483997203) (lf 50033483997203)) (node (lf 138555110105316) (lf 8560136008302017871892) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1140957189) (lf 1134996726496591896) (lf 1140957189) (lf 1140957189)) (node (lf 64325524299827) (lf 981870486714155036) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398294605) (lf 12348547128) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792886373586534460) (lf 7305793448880598712356) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1237015) (lf 83568521052176) (lf 1237015) (lf 1237015)) (node (lf 846779546229620890) (lf 119852807913518) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990819) (lf 8707745983091911983112) (lf 1990819) (lf 1990819)) (node (lf 3482023) (lf 8560181056392919564330) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186381) (lf 136347495596048) (lf 103914386186381) (lf 103914386186381)) (node (lf 7896134315035445444742) (lf 9298059833138968330294) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 103363488743436) (lf 15772246187) (lf 15772246187)) (node (lf 3277113) (lf 9003074060844199149628) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3539313) (lf 2617319431) (lf 2617319431)) (node (lf 1908873) (lf 9298122867041077215256) (lf 1908873) (lf 1908873)) (node (lf 51132995624981) (lf 1135020364117213262) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 8560235087493820203028) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301739535) (lf 113260637044782) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 8265105201110486532124) (lf 1499191) (lf 1499191)) (node (lf 105181121531399715726983244) (lf 1044943972181205062) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139104127525053) (lf 8117513238520078680100) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 13745439023113) (lf 1008892084880637968) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 1008906378532012084) (lf 12685107357) (lf 12685107357)) (node (lf 15638241445) (lf 7453151215494289850380) (lf 15638241445) (lf 15638241445)) (node (lf 3293461) (lf 8707709977384637136946) (lf 3293461) (lf 3293461))) (node (node (lf 8117414155484147122316) (lf 7600761203478323494936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490495625) (lf 9298059835337991585850) (lf 13490495625) (lf 13490495625)) (node (lf 7584211051) (lf 9002920912068589207564) (lf 7584211051) (lf 7584211051)) (node (lf 3227975) (lf 8707854102468317904964) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133315338245) (lf 3416479) (lf 40133315338245) (lf 40133315338245)) (node (lf 7315365931) (lf 927827290380156956) (lf 7315365931) (lf 7315365931)) (node (lf 135804116164759) (lf 9298167937122211463254) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303956185273) (lf 6936741473815424745508) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570207763) (lf 119857706909748) (lf 5570207763) (lf 5570207763)) (node (lf 1107986125593821334) (lf 136347495333934) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843423) (lf 6272523563778688778248) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 101166210285606) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 828750302635262088) (lf 113254932578320) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 614467) (lf 5637767220) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 9002749775282748817420) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 9002893914660080746552) (lf 3440927) (lf 3440927))) (node (node (lf 1319055) (lf 83570400280600) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 963880277192048712) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 7453223277486374420500) (lf 7852679251) (lf 7852679251)) (node (lf 3457359) (lf 120960372670546) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204363) (lf 3277149) (lf 1204363) (lf 1204363)) (node (lf 319523) (lf 9297978751853001097240) (lf 319523) (lf 319523)) (node (lf 13893165199) (lf 9298276015816687157320) (lf 13893165199) (lf 13893165199)) (node (lf 68727329169461) (lf 7231925398996240449556) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11476770955) (lf 136350381572112) (lf 11476770955) (lf 11476770955)) (node (lf 102816619585683) (lf 819740901605031964) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410684874907) (lf 9932890132) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 8117396144929766834212) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190509573) (lf 1135026963804553306) (lf 46731190509573) (lf 46731190509573)) (node (lf 32439015923739) (lf 1135017065582231598) (lf 32439015923739) (lf 32439015923739)) (node (lf 942115) (lf 6936741458422261956616) (lf 942115) (lf 942115)) (node (lf 2105569) (lf 7231970447087142141994) (lf 2105569) (lf 2105569))) (node (node (lf 51129237020685) (lf 109956800512016) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 1117012562409111604) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742795) (lf 9002812825677532119052) (lf 7315742795) (lf 7315742795)) (node (lf 3506479) (lf 108864268189756) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 1368229) (lf 981868287690899480) (lf 1368229) (lf 1368229)) (node (lf 102158438020456222141603906) (lf 119854284357708) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 7748515297854340235284) (lf 8121147447) (lf 8121147447))) (node (node (lf 5167620109) (lf 837759151358033948) (lf 5167620109) (lf 5167620109)) (node (lf 33538930286629) (lf 1134992876326453276) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398229021) (lf 945859282216828988) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067180253) (lf 8117450188125295378468) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 5838921751) (lf 83570400100368) (lf 5838921751) (lf 5838921751)) (node (lf 1126002723126591642) (lf 138546787287086) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852597349) (lf 115457848393736) (lf 7852597349) (lf 7852597349)) (node (lf 3293449) (lf 134151828045866) (lf 3293449) (lf 3293449))) (node (node (lf 103914654638229) (lf 1008926169741606928) (lf 103914654638229) (lf 103914654638229)) (node (lf 1646665) (lf 1008906378532257846) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 9002857861673805905932) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506491) (lf 8117477227315245695044) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3309941) (lf 10134560903) (lf 10134560903)) (node (lf 3959808043) (lf 9298140881439586730008) (lf 3959808043) (lf 3959808043)) (node (lf 64327672045637) (lf 9298276019115222040654) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515496) (lf 129752305074196) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 113259295359110) (lf 119857706909742) (lf 113259295359110) (lf 113259295359110)) (node (lf 93696104730989123407757334) (lf 9150593952646429409308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890977949) (lf 990902975072010314) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513899808129212) (lf 127554355527716) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10330428900450345598984) (lf 3490037776) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138551150198940) (lf 102259682132020) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443547845) (lf 6125057699778824273932) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 108863597101106) (lf 3424537) (lf 3424537))) (node (node (lf 270351) (lf 702645112269930520) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 1008908577555447866) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 129751768203276) (lf 7449731119) (lf 7449731119)) (node (lf 3457353) (lf 9003074065242245660740) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205143287027277830) (lf 3539325) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7315169293) (lf 1008892084880785436) (lf 7315169293) (lf 7315169293)) (node (lf 1108007568553951382) (lf 9298167939321234718810) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 93469494558756) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10403094675) (lf 837769597188259894) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136281) (lf 100061195714606) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843297) (lf 76974940848136) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 107763280150566) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 7516618768) (lf 3959644179) (lf 3959644179)) (node (lf 1663171) (lf 7516815412) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 91268860657676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178789) (lf 8707773031077955321912) (lf 3178789) (lf 3178789))) (node (node (lf 1237135) (lf 900803493190074392) (lf 1237135) (lf 1237135)) (node (lf 59929625469003) (lf 1117002666804346952) (lf 59929625469003) (lf 59929625469003)) (node (lf 111830139851395719213236274) (lf 8560027921910960783380) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3195219) (lf 9003002015344788996178) (lf 3195219) (lf 3195219)))))))
set_option maxRecDepth 524288 in
private def p29040 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e2429d852b0a4e32ec11782d1059a0aec7168f691e920a9c194832b1e3208041388167037e03f46d4508b843e416c7c4853b0a5614942b1855b1d3a3e1c117827304d709f415d826b1e3101560318f7900aa00748488f71211642562b18e9ca117007402a80631ef242447b8855b2115424e1398f18a1231e1439887cf0efe1c8c3e9856706ea416c7c4853b0a52149c1e083a5071a11b422c844d1f01423e292852b04d142363548624a0b7416c2b08e9d0ab2422e7c3852b0a4a09cc844c2691e3109ae1358f6906523d2223ac3bf08e9421e1fd8409210b3dec0508da8a107011c062508187ea41fe20884171ef2159c02c83a29007200c231845d20fb3e0c2498f809007200c42e8ea70c4a1a9c7c1507b84fe3a7283cc56920ef08fc77b50678caa054417950638a56149c830c329054d11d623a8f7b0a3702ac0508f191b5209e41388f870aba3a7223ac4751f0a155c2a8902e88eb418423a87cf0e621e143e387230fc20dcc29d85230126008c00d801319760f041e38f791a5a0ee41dd841101b60f9c28d85a50b3e3c647c380a70aba156474e8f890122051c117820105a2059c7165061997600dc01d80311b5238b46968f67813a3d9a23ac4751f12416e2ac8561205f3e1c8268e9c88eb0dcc29d838f0a4e008c00f8cbb1e02117c22c8e2d1f063e04227819108ea3de41e1902f1a5a3d9c6d444758046149c00f844f03221134291801b002632ec1dc847501b608040e08132a05f0f0c8178d2ca0ab3e04249844ea0a71f8443787c6a09b09cc13f8f19013e36a21cac02300260e52817c1910036004c0488cbb02ce058410080a31e3209c47cec24d1d393d9e00d801301363cb40484f3586e63c04716801f002632ec1c3838b08be00dc0188f831b5234b40e4809b025a3cb60b3816104013c062a5803b08ca0e3a779c45d01ee0492755c65502a211fa753c48509263e041bc85f701ee1112741c87510ee1d1a73ec7831bef21243aa4df58cd619c43834d7b80960e5a3b1c667026b1d8c417886a825f04d400a812e8fc7027c06147d586fe16dc05583f48737027c13440fd825601de00f80c2801303fc07e8200800f01dc06a80090faa001c1bd8029073600bc2ad8ee08fab001c018802f1d79001e830904d006208940148231049614ec2b0855d1fbe3dd432e8f010ad2001c2c5878ba0a61e22004c0d500ee035c6bd878b1d063a9c73e853d005e00b401480c7014237dc82d8df50ace418c3e987d50e461c9c41f87e30b12170c0044e7d8f163a0c753802f0052033406381c9038e027c050802920b20f347558ecf1cfa0022755c7e30e4e1f548318ec69cfb39f41ff8eaf04ee3a0273ece7d04ee3aaa741c78b005e00b40148ef31d06412c6ff4e839de61e2c017802906f6033406381c7013e1b8c2aa839a8dc73ac413b8e828dc31b8437c86e29df308ac8174ef38f163a9e018802f005a37cc01480cd018e071c04f878d9d4e09dc73c478b8f1a41843c540098012000c82a478b9de600c40168029018e027c0508e3d1e5a419c29e8009000615a400387890f161c8c393883f0fc616242e183e69de700a4821856100623bcc01480cd018e071c04f8f9d04ee3cd2779c0310052092c06680c7038e027c7b38ef3047e3be27b3c53d0ad2001c3c48723107e162c32e8f6704ee3c5a3c6d06120ed1cd639a878c8fb3208c3ec5077805a00c483b824f1c8941de0188029019a031c0e3809f049e3e64835c2771e6135ee83580d520c235ea83ac883109540fe43787e09af701dc018802b1af640fa839c7230fa5001e00380010ad208d2838c7d320a721bc41f4d7ba0a635ea3f7c8530fdd41be00f8132a0db156c1cd506b805600bc6b75069828e0802833c23f1c093c0611f8f009de709dc11f8ef29e5b16842cf8f2ca0cb1cb44015063801200042b383a2a0c300a482b505f8e4e21026bdc23f1af5417639387d4a0b70f3482cc37b0729415e2b19042a0ab167c1f350538002001c2b482350f121c8c41f8031005600a41258da3208614ec2b0858b0cba372a828c37b073140fe0158031005240fa827c37b0735412e2aa904aa09b00c48268029208541362ab85630aba3f6a825c37b07aa0e5a824c37b0abe0e6a823c10102651fa639887e8a08b21bc3c4478f90c61e3a821c225046141062b4858aa07f089411885570ac6371a81ec0ed207720ac3a5c8530e95174e0a5814f004d173e2e985250b9d40e60a68149004d40de0a18141004d40d634a8189094d40ce06a80ea8e73171405e840c83db07b40f2868b064e1acc3dc888310e51cde2ee871309e203541078507104a20ac39c8737102a1d2c428849101d2100c2f7463782020a92072c0b901c918c631b85270c6140c61138264a05f040430382a4a05b40b47b983fd1ef940b620084071edd40ae108814502e940a68148f7f08123dba814c40307fa3dd2810c4091f25407e1e083c71a75407680f90212039409e6c98d67057636fa810d0211d6a0ab47ac501fa03e0b0c15582bf1d31409637c9023830e0cea810c2b1058e3a2a80ed01d203f407c15b82cd1d11407e75282b31ea1407674d8f4705763db280dc06500d2080280cc04b0735405e023813299e7405c679802b005e3532679d0171a0e00d46795017805a00cc01c8cf4a02b40546ef8407200d405620484051bb5) (ReplayFast.packedGroup 6 0x20bc4164729828a085c18381748e4f1a3c0c08324872f013c1cb47238c22043415241d98c0214e4323863283af075c0f981d88aaf150c117439580f6032e3c0809390e21cf202ac0cb0f0a1cc43e7805501263da202ac0551f0a155c74e855104fa3e1a049c0551f0a15547b885570aa23e1c83d8da9072a0fec2028f7b1f06073484380551f0a155c2a88f8720f636a40498d2d0d0700fc062439580aa3e142aa8f710aae154c2a88f8720f636a41b98e9d007a3e2429d8f011c5a011c0e3908f0265024e02a8f850aaa3dc41b985571d3a00f42a98f890a52149404983c30729146e080826b808e071c09940cb80aa3e142aa8f710aae3a7401e821d0aa63e242a88f870a7614ac292822f04e6413413540558a363a7402a855b01963e1a23ac19709d5032e295852504e64134844405580aa34b428d8e9d043a11d482d8f890a7614ac29380cb045e0b4416682bb1c5a3da47a48101054e0ca478c82711b5219fe02381c70199032e02a8d2d1ee20f1c82d847501963dec1bb8f890a761e1439887cf07160e341fe83f908ca36a47c18e2d0c2b011c0e480cc8a37015469685631ee20f1c23a80cb1ef60ddc29d855d1f0e0fec1c587cb0e52211c2cf86150a36171a30ac53b20b63e2402a8d2d08ea032c7bd855d1f0e158c7b883c706ee0fec1c587c70e4620cc3e48727108241dc10f8569214a18542c5451d8d061bec33f451b8a3a15747c380551a5a158c7b883c708ea032c7bd83770a760fec1c587c70e4620cc3c4905b1f1214ac293823f0a363bdc2c18057046e429416b85f921460a947a4451d843e41da28dc53b00aa34b423a80cb1ef60ddc2b18f71078e15747c383fb07161f24393884120f2162a23ac031005e42547b840cb8a3614a429280cb06ea0e567bc841707e9032e28d80551a5a416c7c4853b0a5214941ca8f710ac6156c74e8f8707ea09fc6d4804b08ea0874117827d05a2032c7b481c71c5911d63bf87230fa641fc20b83c51ef10e5682d8f890a36015469683c701261f1c39187d30a52149484040938a7614a4292838d08be116483e83f680ab015404983951ee1024e82d8f890e5a17dc7c0851d0a320154049801f0a7614a429388031f06117c8308475070e1f1c39187e10eaa36a405090631ef51d564018f8300aa41841c187551d4d200e82d8f890e5a17dc7c08055003e14a429388031ef6028482a84931b52114401b846d20b63e242fb8f810926147428b853b0a5214941f88411082e3de41e0838d073e32ee83987c6900701540098cbb1b52027c78c880307f63e1c2ae8e9d04de03340e68f689007015482d8f890e5a17dc7c0851d0a32024c00f853b0a52149c23a88030f8e1c8c3f0906387d212142274ea7a0b6160412685649977416c7c4872d0bf23d2402a801f07fa1d547c38cbb04f23c6265dd06305023da2396c0550e5a3e1c2ad8f7119763a9c78c809f01564282830c40707f24212753ccbb0e5a3e1c2ae8e9d0ab63dc402a8ea704de3da282ac5290a4e116482a4ea79d4e36a42038f831e6b1b5c2e74ea7802602847bd80cd07f207347c14cbb8e5a3e1c2ad8f7106e6157474e821d00aa416c7c4853b08ea200c3e3872310661d546d480a1013e3dec78c85a521351d5629d905b1f1201542ad8f7108ea200c3e787310f0a157474e821d212e007c29585270eaa3c64117827b05763da48308f488eab15741388e9c8e5b015482d8f890a761cb474e85631ee2421c23a88030f8e1c8c3aa8f7b0156028478c82791b51200e1b9838b006e36a404e8f348eab167c02a872d1d3a158c7b8908706e6024c00f801b0a761f8441983e70822200c7bc85670a4208843aa8f191ed2027c1408da8900714a429183d307711d5611082231e32418c7a4472d8b76015482d8581045a15941cac3d70729015682d8f890a7614ac294852500aa093474e821d19761d547b8855b008a3e1c0138ea71c5a00e485182451dee15a4845877f0f061c8c3968833100642961bb859f0a41200e4018f7aa14717dc2fc8f81021a3d2284fc6a708c61892401c80307ed3a9e1268e9d20b63e2402a8cbb0eaa3dc4022855b1d4e3e1a84dc5210ad2091477b4ea784fe36a413e90991ed132ee295852905a20aec7168f49008204040134755a136416c7c485290a4a427c3bf87230ffa1d5401f80411b5238b41fe840708ca3dec7c18ea707ed1d5684f87850e621f3c3c1872d0eaa093474e803d06e6015482d8f890a7614ac294802701de32ec7168465071a048c1df8155012142866d483fd1ef532ee07787850e621f3c3bf87230ffa0dcc82d8f890a7604040818f491f0217e422c8443071a11b465d509f849a3a7401e821d0a7608ba84ec03f018d426e1268e9d007a0dcc10e905b1f1214ec84d80411c5a0b4478087cf0e621e14117509b849a3a7401e821d00aa416c7c4853b0a5614a4013908f0f9e1cc43c2822f05a20aec71681011e91423e1b98f01071e38b422c81031f0132ee2948523077e0f041dd8f7880ab004402a90971f0e423c7b48cbb0ac63dc401b803b1b5238b484cc1c7018532ee02a8e9d006a36a484b8f87211e32ec7b450978aba156c74e803d1ee1423e84782771e31424619782009f3b218c423405580aa42447ce4cbb80be01740088cbb0186070c0db8200a123018477b821f00be017400e801120b6)) (q (ReplayFast.packedGroup 6 0x416a3c4c4f10f11155e10e85568f8b0dfc401439b84520e6a145c3650515098e110826287d70ddc1f5439f86ea0e7a1d2c37507490b7e1b182de846f087c11b4235843e08d2146c36505190f9e1bb83e6845f0874117429d84460a7214dc22305350e2e1b9838a870f0dcc1c3438f86e60e3a221c37908850e861ba83a087470dd41d143a786ea0e9a21fc379087d111e1bc844688830de4220449189e21242209c4f508251236278848c8ee71f143b940fb8f8a03ea3e0c7c50f811ece3e287b28f431f143d047658f8a1d923a7c7c50e9d07c641781f08edf20bc3b747f1905e1fc23fcc82f0ff11f0e41788188e9b20bc3a6400f8f86003a3c3c7c30f0d1d0e3e187428e831f0c3a0472f90461cba410c82310412016411880490a3214c42847f790a61fda3efc8530fbd1e76429879c8bff21a42ff480b90d2202a3d4c8690f51204643488108fbb21a43ee485990ee21d240bc877102d202643b88088fdb21dc3f647bb90ee1eea3d3c8770f4d1e5643b8794906f220c41b473391061cca40ac88310292036441880c8fe7220c3f947b991061ee23d5c8830f552126424885c903f212440f47b790921eda40ec86310391f9643187e48f6b21c43da477d90de1df2390c86f0e411ff643787fc8def221c37b483d91161bda41dc8890ded20e644286f6906f220437b45ff90b217fa290c8390a4120d641b8520906720d4290477d906614823bdc83d0a411de641d852083e31dec0f847778ef207c23b9c77d03e11d463bb81f08e671dcc0f840fb8ea203ea007c733001d1cbe397800e8e571cac00747258e4a003a390c721001d43c6027904e86470d84191432586c20c92193c361064d123e278848e88df13cc237447189e611c220ac4f508290f961bb83e487d30ddc1f443e386ee0f8a222c3790889437627785048a0313bc280450389de140a836c22921b90dee1bd906c87330dec1cc50bf89ee42fa80cc37b2031428627d90a0a17b0e0485e50ef841e141a82ac37f20a91cf61bf873c8e4f0d84393482d86fe20b21cbc37b072d35ee1bd8d7aa06b138481a442389fa108a132c22904c909a6114826884cf08a413344a389f2128a1c9c37b07250fce1bf83f287e30dfc1f84637845618da224c381089108f6113823ca063028c81842a184560a82152c22b054911461c0845088970e0422543bb86fa0eea241c4fb0905120627d848088ff13ec23f42a984560aa2151c22b05450a9e11582a684db08a413643bd86fa0ef21dcc37d07710ed61be83b4876f0df41db43f586fe0fd21fbc37f07ed113e1c0844e88f713ec23d447d89f611f2287c4f70a1d12ae27c84aa894f13e425344a589f21292254c4f9095143661be90d8a1a70c3c8694eab89f63aaa391c22b0e45412e025904aa1db013c82450eb8aa618ba874c1cb025d439e0ae90e590521d7e434875e8eeb1dd40f84e079c0e3c22871c03b07194386297862e902720bc40947af90d21eba86fc06504013c0e3e7885e9c0b381478150dd814609a286dc21902e90186030806d07b94366036857d0779435e11586970d220aa286acea71ffd0e361b9838ca1a7192c0a282f29dff3bfc22e84591c813bfe72984651f893bf634a84e10db911361c0844c9c0f3bfc2328e089c0b381470384651df9381622e84591c093f1e22e8fc69f93119422e8fc8a1a31c442638fff041220c40d487718f8a1dc2867c1810d1e10cc24750cd8d2e0ce2865c0b90fc2069a76bced71d7637cc22b8ebe8a1313bc2844399808a0e62864c14505dd431e414886790d2219a7ffc4ef0412131c2824dd787f610246eb4fd99cca3f6422d8ffe9e0b1bec37f86d8889b18442264f039c163c1422d8f02889b043422650c587ba105c1de50c3808e1f8a860c4f704321c5c28750bf8432143a3c9c7c30f2542f6081844ea1773b542298ebc8af715ec2bb87068533088c14c50b98702040c22650b78d2e0cea6a1cd4308ae34fa76bced71bf2114c6fe4ed788c2116c76b50b58e320dc283ac3810899210e2b380590b161cfe03e884310461cfa3cbd0750f2d42ce06a828ca163148411b8735107942be34b833ca15b061c0ea50ab89c610ba118c2250ac208c2854c5410b150e261b98388a14f267405c8aa69f73429c7e783c51f71429e1e383c31fc5374e4e180b915bd37166d481591ab137066e08dd31b8a0fec6f14dd39b82374c1fc8dc89bab0f1c2a0838c9ba70ffc6e0cdd51ba610146e050a5809a04aa851c6ff0df21a02850c14708fd3f5e20083fd1fad426e01b9094a12f07cc0fc816ea117089484550958a8e0e3a3e7c8230f9d423e0f981f902e91d5e4118756a117012411850898ab21b4c31750878daa18c23acc7c30eb1421609081a8a1031c7c10d8370a0ff1c6436f507d8bba0d9406a828aa0f71c2c34485bf097a1acc2f7907990ea21dc42650638bba17042f7450789de1c4c2834677819a1c54383466f8cde19dc38347a390de1e8a0bbc5c10b8631220b9c17303ea05da16ec36305b9418604987c8a0b700c41c5505581420fca826c8830f2d3c062778507034e3a9e413876990ee1da2423c2171083051c0ba40cd8d261a4429c40c98192004c066482d81420fd2401c5b307ea0fc401086990a711f860f280e88fa71a5427086de8f1305f424847558bba17c239ec0a107ed1cc62d585cc8e5b) (ReplayFast.packedGroup 6 0x1a84253509f8e1a427a8fec71b0cf947ee38d91f6a3f305ec3458324a3ef085428751f5841e2e8a8f9c13b0c7a11ba3dec7af0f7947c62a7838c90ff0d3443f51ef905220ac43388510cce1bcc2f451ed8bb617ba885c20902fa12d488551cd841247327dfc2ff1f7d068e17f81390c7e0b7a0bbc177190a171462241a18342068c6ac51eb8b821ada8a8c1510905278e25989e29fe318f43314fbf827245420c1c183039d042e6e0885d1f7e10247f841078216041c1004fed9fda377c1fe8fd0a02b40547e6518987ae46228f4c0410259479e26484cb09862b4a8a8c711041a45428f2c1e302b5478e0c38200a3c3061c19e498180f226028eec25f23b9468e09f91a2a3bf46bc80e51dd85223c328edc09f23b1464e8c9838aa3b316b4134517986b645e28ebc187216d47563038632a3a705f425d9084a3a307ec836833ca39f1a3c3cc51cd82f61a3c25a8327233206aa8e5c2070e1602ec5ad4b71906e2dc23f0c2070e9a1dbc3f04887910e472681d80e8a38f1cac83284448eef1ddc0745147841e451c07550f5a1ea069282dc4ef0276416c28451c580ae08da0afc07902bd470e2da826ca383045c10281a8a37f082444351bd8d121aca8ddd199035146e60208090a36f035487d886e8fef1fdc41551b585de193c15351b385221c9a8d8c4c5041a427a8d7c101054146b60a88480a357051c24051a9898a447284fd0dd213e1ac28d3c2dd0f6620f20f6c25f03d942ce38690b28f33097c83e8799064d469612f907ca347190c16e51a1803a04aa3aec75d0349467e38582070b82467605c8dd4a3371dc40d551998ede1efa3ccc7bb0f3121fe0bd868b10fe06aa88ec5c12239465e82f883282ff05fc19251958dde1aca8c9c58b2323417c3e4437b80960dea8c7c0411fae009a8c6cfb11c6a11947ca518ba13e43728c4c04520b1461e2bc83baa30b05140b851838a4a14c4319518180861574821517f84ba0cf28b2c5530c6544fe81d91629757205c4134ba7860e42025d1c0d701d12e362b086329703452c1c64b5b8b7e45a257bc80d104a142254bc7970bdd28360c18185004d260609c815e8dd306240ea43df9746260489f8a0d130245945d18a97174e2bdc3858bab09c61ba45c08981017a03a43a287f307be2e342128b5aa2fb181485c4af793022e9c5c080bd0b8645a457b47778e961dda3fac8170fe92dc642585ee96b72d6c5b84a0d841628348bdc31121012d6e4c0913f21020c4417c8305141a2d6c03c813902be45340755179830e42ba8b5c20f0a112e8e5d18ba70e2626041078af70ff745dc28447a18bba03543fd87f30e9e1e84425916aa2ef177406a8825105641343a5885122d741f48b580e88e6f06043478736a2eb1bec37f86dea2e71934383517187c2177e2ef84128c17182c383516f8bbe0a2a8b6c213215945ae13c85eea2cf013482151618b16417c3c04b698d3e0cf254bcaf7174e260454b8207170202ec06a80e90e8a413483e825d0e921ebc8b58bab22ce44fc84082f90b864514188830522d22da45068b5b0dce433409c9160a2d72e045d385bf0d46260454b80bb227e03242e783551b7945a606a85dd1ba9459e4c08a9717022e8c5d382070176132c877882b0e9603a48b2c0d515ed458e06a80e8a2c30a3c16e515f8e1a43728aec25d20f9456e2d68266a0d3157c8284b9f89f641a21efc41307be0f845cf869522491f7e3ef882aa2b304a40938026a2ab097c193513fa27e0d745d391551755455e03c80eaa20b44142f75155a27e0d041ab8b6922062bda8a9c20f00f2454628490e502bd44fe5d38981152e081c89f8a9706b22bdc5b4914f817245128a6c75f0e91452e3c387d0a29301e40769147a07614228a2c0d504be03a48a1d07d228341343a244918d1e0f84248513f952e2eac4c08af7174e44f610380b901aa1774385913b8b82375289cc4cd222544de35084aaa26b04640ae5113841202e48779113105607943a580e8a267149c15247758ed21dd243fc6b30ee31dc443f51319b1209fc79e512f835644b687980e8a257051417a51298e1a13242e290b28fc31f840d551278ab60e4a892c1890951448e2ed8412a24315f41dd511f8d121242889c20922254476385911d21dd440e345886f0bba097c425904d0f72440c14541ed8d161acc0f68873209a0a2a2f9c1930d4212a22f6c5f30dd217b288ec82710562164428911b8d66446637785eea22f1cb428451158baa108a889d0ef1d4e06aa888c72d0f3d443e3a580eaa21b05ec0d5510b83563a9c86e51098d2a12a2883c0bf0b860a1a3aec7690eb9441687e8508a207079419351018866123a87fd0dd21fb1cb442a50fb911603aa87cc7f30e8943de2ef828ca1eb03b4879c74b0ed9433e83287cca19741e435950c583fe05d2859d0dd0d66427e42c8826a13743bc84ad03b01d5418e3e78778a0b71ccc412503d841e02f481e90dc9faf017402f82009e031cbc3bc483b83e220ea6eac0e90bde222e3a7885691130ea424048878e1a133486e48858f8220c2441c10d0c220a9a440c011003a04ca43bc207219521d61bf90c48e6f12c439b4843878a210a438c2091e011416388850490df1c2c83148698a8a427a072c20701c9218e27890ce90bb100c7eb48538812426a417c0311ba9208e1b290b290330dcc84a480386e6))) (q (q (ReplayFast.packedGroup 6 0x40489991669de746448544ecf8c3a31c2015c02b108513f600f812a89ef13dc27e842a9227156436989129d970404095477d878e200a245c3c724bd10f6303928283371c8421e877c81c72af425a8c468183101c01b819b01c60302244c48b091220ea754c71322093a3e87e85ee9d1b04041534e7b8ab21b4c2e54df78ac2010c821472ba0ca1caa6b5d0c70ccd357e5be8a8b096a2dea67ec3fd071d33ee0808a5f8c0e0a9a4f1c5612115276e08081308cb7196c4ed8a59099a297a4edc4b509822992489c6070c6923d606c916e900f1c4c8778805a1fa17c2400c10121491eee081844a8f4b15748b3477b8e1a1ada3acc71709c647da3abcad309662b2a3a9c6a103260cf239ac06d22411cbe27784c50c321414352d0c70cc5196e4ed89e313b9188e8c885888bf709c469445bd8bf617f419245a1a4ca0a9a290c6950945121e2d685d088eb16b42e644458b560fd21c8c5b707ed01ce025804500a2013c2af855b072215540398199088a11746f0444583321174771819904fe1174807419983323562221c4e509da0e8e0c484aa80e71494009929100e606646ae8d4d04e609a46a742e18ad2015c11a41998332397a16fc329054d066613f8dfa82af0d6c15340b5812a167c94a40738a4a14ec2918029002a004c008929700e6345c2fb80f706f2087416880b51a06055c221844508da12141dd83f719f633f42b3859f090e148468088491bee189477986a308e9055e168926b100d02d613f8d4680e717dc07b85270a76148c6af8073016a0b44117877f0f0a1e0c3fe8757109211147798625090a065c0cf86a309d6048e13f9006816b17dc07b85250a76148c1bc8ee102ae088c15e81230eae20147798759078a01645fa80b50e5d055e292852302ae1ffc400905d0fca06642018e8f07ea105c2088e8d0537159c1e28059074506662918bf5078a3a341dc928d08223a3c04a859f07cd055e221844508da12141dd83f71d1a42c4747412382461d4c3fe923c8247217c2fb86230cb6197477086250d4a0b8407b83791de6048c0cc81571d9e419474887a504460a6414d831905be15a429085a104da39fa16fc2df0f5a1eec13c832685c30b3c846819d10be1d5c77940738a4614ec6b585f701ee149c292837900e60b3c16482a5054e0b843ed8807108a110c222846d090a0eec1fb87350ace0f1402c83a30b12244c5fa83e10ef616f476947359d523b2c19482791cf50b8616b8735250a23d41708ea31d3609e41948e7491eb39c413c8e6d065239aa3acc44308da0eec76340738a4614ec6b580f70a4a0de491e88070eb23bcc091929d00e62ddc47a80b5001d4a7605f8bf4a47b17dc07b8ecf88861114236848507760fdc7708ecf1d8e42c620183c517e935ae2fb80f705a208bc3bf87850ffa1d5c13f84431de611b405f83bb17ea0f147f24d5f8bee03dc1bc923d2162357c117877f0f0a1e0c3fe8757109211147798625090a065c35184c12539357e1bc85f72162357c2fb80f7100e110c23683bb1ad60f145b64d5f86f217dc85880f70eb21cd409181591aca357c152529f8d2e1b6a6afc2d705c2357c942c569238942c616882cf05920a941538d751ace359416b82e10652357c6b0821f0ad2015c2d090b0a47b48f415e82d11ac548f62fb8ddf1ade366491e822f250a1e143c184850eae2124779862510d2065c351929d89d6376a94bd2971bc14a6e2b383c50b154a5e94b900ea53309fc68e529784fe3b8a94ac40307cd4a4e17082a4a523402c76f827f1bb948f6168923d100d4a3e204838aa2a319548a8528d8a4a148c20b83b92517006c1fa52898c0a124c85e425982de09640b852878a9e00f4117528581f217f422252838da2156431a521d8ab24872927c525249d4a06081921ea4ff1c843a9527d87a2166a93dc1970191490601f9240a4f3007c00a80c6a4ef15442cd508d88ba17dc846527580ae01f2939c20b0e1e45a2938c65d0c4549be2c0823300e2096a936c015003a024203bc01500ed49ae3c38556a4d3181483a5267845e452c1c552658a6209b2931c1c901894986018838d20c201ea92fc0310fa21f243a0905f00fa0bfc854524584ce4914132525d8f5e1d42928c55924a1496e291852d0b99496609d8ff1026b04d40ae482d8b5620b292bc5590da218b290ac03d242a08ba92ac65d07bd494e01c8159019549462e4924f8a6218ba926c011003a04c290ac78120be4852925c03f014207340624b81970208ba8cbd1970b15445e29683f48f63445c3d85249847a004482751618a8645842ab52478afa01b411e52458a5a006c11e52438b561cf2920c091247f006c062523d8f0e08ba1cfc567073d48ee249873ca473018c1dd52378abe48d61eb8398a467157c80c52318f3e1d34075522f87aa0e4a916c555072548ae0868611055148a62d585c8a44f181c15152258aba422a911c04d046148863029164a43f072480b521d8c0a1b4431a521b813e09921d2c3c50ace01641d252198abe0e6290bc08f02e939f601c81231cfa08ba90ac3c10ace42a2909c5710775484612b8680a41f040c09843d987b215541cc520d8c0a42f2905c5dd0bdd182e307860aa4131a2c35952078176081c0d552058c7a197a2efc0d90bbd480e017854d058e032e03e80cb045d4806106815d0ebe20a428451ff8326) (ReplayFast.packedGroup 6 0x4dce0349372a7133eb47ca83c71a5d4e1e2d8826ca6a7154c9a95385856a3d429c1cf6d1c560af47a35319a632048452746698c3a1ac4528437d86fa19a25f5c17d02f62faa9c0c4d5098230f2967c547259d4dce38087050dfa4dca9bfc5af07e94df604e809b04014dee02580c2a1231c149b4906d21214de62d88268a6ef0a448d15375814e08029b9c57b04794dc64ee812114114dbe1e38cfe81fb011c07e536d8cba40228d8c68b069646c29b5c2ff15d14da62d88266a6cf04ec31e936586024d42977c17b0c3a048416992ef03494d8e02f8152a65302fc99453618b82170c5c1535f8c324d6289ac20522692216318900e864708240bd8fb9110a0c8a9aec0490fc54bae09c863f25d54d6e29785310bc94d6609c863f02694b0619c92c106754bee0c782688ea34bec3a841a989a606a2842c17b068a42129abc5a70b954d56113822b05e14bf62d8839aa3f3081486e8829104e1d7c3b492fd02b946ee8fc834d02f646ea9a9c56d0b354a9e2d385cc8bc7178c95350e5a1ca056a963cfa5258e3e6a9a8c11b0c3a04d29a7c04702590e0618b86fd0e064d2a1bec38106fa11ea9a6c22b0702184429c534b8b321a029a4c2cf1dc54d1e15e8e909d931a3c0c0848e8dcf3b241e18ec08cd3174c24046658cd21b9c33246a58e22187426186a4a68b18fc96882911ad621940ee87ab0fed4d0e1ad86daa683102c6e1531389024c4c23d533f983e303430e8b72a67b313c30e8b82892312443fa9170a67712ac0fc8482a673046c08c8a6ca66f083409c90e68d63186430d8a0483531ac43b881a8a6674ccc59e93358c3e0f7a999c61b0c322bba985c0bf26151a963528500a6630e14207532f823206b2996c4e122494cae37686ac826b04d43315329869e1c2430d93278b8a13540d687710d6d4c9638883510b8a186c26486b6a6471c4428453219052202c234518b803e007406f50e7a1ce140a17bc15105ed1dee8c5877aa63f04fc237531da63e4c7454a531f822e04645ca531d82362b3a3edc3090cf501ee3ed807aa6370d64153531982aa045c95553178e1a131486e5315886611ba989c14b089d443605f84cb22194c461f0840c8e4b04e43fb409381261c92987c28f0fed4436104834922194c3625484a3031a41d20d1c71103451d7608b875c834708340d14fb98e2614223d8c7130a011d76102875d02b9068e3d881a29a6b3ee469a4eb7878e0f1475b530b822e06b2984c56722c14c1e01e838ea05340a46d78da307f6369a982c56b074d4c0e1fd8818a603064c0c5844ea337045c6ae4fe782a20bd26e7cde71b920f046e74d4b9a963f6c1e18fe69fe73fcc6f383fd1fb53f960be919b2379076e6a38fd107863f920d7c121035b06b40ed81aea5ff05ec868c12121a14bf60f181a8a5f71ebc3fb52f980020e2a4c7c98f25f224ac17e892ca5f30bfc1808970931f263c1ef82fb12812f265e483df16b20bfc5054bc997920c0417e8a1a97932f2417d8a66a5c302749704ed39d8635d41fe8ed2a5ef30c42e08c34a5eb1c446b552f38b82170c600498183260cfa3b1c63f0ec62602978c057259d1e2e2b482e10f1616225e2c13b02722f12767c61b1d9d407e31f872e9a6b351480f8d34a5df1ea43b552ed841a18fc09c87110a1220a4975c75f0f5e219c3fb815d057a198a974c5c3017e3572973c7090c36198a41dc63f027220ea972c71125c70834284523f802248fa970c1b701854b7e1fd88029feb004c7fa4d1d9a3a0f0c76652dd9a2e3af41e18ec68fbf1f7c284402d805a344a96dc15d03c6069296cc1cd01914b5e004812a9f770f141e38fbaa5ab197480752d3820e11426b5cd6b0a114b4631f8666a59f00c403d92cda0c2200a965c867109d36d642885e89b6736d41fd8db2a5934b2475c84031ad14b2620483fb1ad94b1e1fe8dbca4ff027c0634125a4fe04927fac01b01213f7e7ef8ff507fa37a2962c10505494b0e03183b88c47188c1c552c1814e09a282dc20d20b545261059148a4e314fc938472f8e121cba90ac5412429494e1629252a3d71c2c8f551b18e1a46c24c0c20b1301440e1a59102a54b083c95250b1807242c267ec03719f946462a09190a2e303648b844918302124295fc355227114162778504a55b053495651f9869a47e281ac2191081214e1b98852905f0dcc41744f989f240d23bec5410ef94af602681cb02654aee0048132a35b19548d652b98ada15bc38347f78c7e0b7220ad0dd0fee105295bc01f002a071406252b580d60eda959c1f903ea0742958c57507714abe38184fb029e1204033c06704014ab611c82f49f473e8c71182b31bf53e8e16582b51d2108d62b482349f2f182c1534f939f2610141fd8fa29f273e5c1ff8f92a557278408d8ad0a5532d2c06a89c285a70a4416952a78bc214e2952c0d5239243ba951c5c10e1617ba950c0d70bb6105294ec21b0e3e143a94bc0a909360fda94ac09f04d949ae37e87010db1497e38a8678a47b12c487751f384260dc257bc711041a2bdc8f951918782438a8b7c30702e139f607b8e7ca267181c3175121838e430a3abc757159942c6162822e8fb30ca41af478585361f643c2505780a2415a852c1c721053e760e3812e8b8f1f2c7ce85c6a11b011c0984b81807a2e023edc7410fb5032e017805701950e1e7798386a117)) (q (ReplayFast.packedGroup 6 0x50ee29685250b353cce50681ce9b93023c0b94d619ac23ccc76182711b9150e60048041257604c40da8f2c9ff7397c7e8845b1ff550de5598c35099a30ba14cc56905b2162c41f90450f4608dc0058298a7a301449e85435813e4272a19c5510b951dee386877aa5cf24b4497829112551fde17e82910c7e1a2c3fb886525cd1fde3d587b90fed50c635786ef0bd550be03c815a8eef03543bb481786b242da407c64908f5064640b880e831b06440c653ff807e4ffa09ac119026950b6324871d0d0150ae0a3821102dd0dfea09837f095150a608b8b928b9315642e45427861247caa12d4130a720fb4254542389e62ad2a10c1930d420ceaa0fc315042e0dc2a0ecce508b6334a444c649111150362af839286ff0dfc2ac940c831b0634013541ba81e339aa0cd04d22b91d8e17f8762a82f07fc241541583f612aa89bc193226d504e34c869d0a71433e2a590ce89fb004c27e400389ea13c4001541188be339a646c39f1919503e2318c9ea81b16ac29c540b806e4ff4a04d0530715169627a84f1013216941f5501b87c6406c26b5407a72232c2a02c6490cf132f613e8cbca807028402380c6a803028406343e585a2499a001c7d720e61f943e383e500060e2a9fec4f509e24ff226bc4f109de135a867c459071a433c27884f30bee10fa9ffc0a1004d206627884f308b217dc9ff881889af1a9c26b53ffa19e10fa1f1c4f509e2167c1f1439f89ea13cc1cf53fd812a0f921c4c03b08b60e249fdd0cf23894fe60cf84d8a38b13c427980f70881406e81f881a9e63040c013475180b20e82245c59f07d103ce2b480570f8e122c82291c481e303cc07880f50ea13cae314862b0bc53ade3258706872302ac1c84dcd802e00840634d9ba03608f268ccf2b1e620f146904d159b8637341e08ddc9a2735c415d8d9a8dcf344c75b86e69a27346468983c11a29470e19891c2a67f182c1514e63a67e4cd45b6861b1815391e7318e4707f2394299ac61926694fde30686090e0d4fd661a8b770c3630ca9f9c4070ef91c9e1488726a7e308141038932a7df180c30087068357081c1aa80b903554fb62b08634a7d71a2425c86aca33b081c8ce50f781b243da333c6f30ccd4fa632386450a714f9e26f90bea7cb3e047c484591ee14f8e0a282190c96434c187817119f647f29f0c30f22550a4e14982dc82bf082c0af53df8e2645aa9eec3ef08454f6e38a86d8a7b31c3c8b588291056219c428865f0de617c29ebcf491f120aec74e40818c92120203fc081000201fa9eac04b0aaa41429e9c5790e0d4f462b19050a79f1c6c28753cd8bba4e6a9e5c30b20554b2e2c385dd259648129e4c5dd051a1e5c9cdc70f27354f1e0a2816ca78b154c2cd852f22c94f0e3028448a78314bc2cd53bf8b0e199a734ce691fb94b2e96585f09fcb081c1aa80b91fc94ef60279058a77716cc1f853b9a0ce220c755539d8e1e4e729dbc8f50bbe1fe43cf4e7d8a9e116c73e53a183ca104a996d2cb0cbd4ac62d893b89a13153c684412d839204b2392c2ff0e49499e0178556a3af1a549964fe78caa3f9a872c35b23ad1226278848883370de40cd4da59b5a36941e08da29f734e847dc4fe9883a4ac273cc27f1ce936f67e68ddb07fa3fa2620c20d21c9038e0718c409b0f17946de4d619ac209fc13c8e789ac3361c1398d688bcb35842f250e78b5e0fc26b0c28104ee09f46b045e58bca359c1398d848bcb09fc873456d8ada1792898c3a9235920762ad83988f9720743e55003897e132c6324edb8a9e00f49334e69a006116c7344df99bf23b6c7014df988b211946fc4fdba2623f6a747d3b727691ec63898e8f0f6143fe38990ff0bdd4ee62bb85e4a76f39d413c8d64a76b3a8c6d782711e35439e13c82811ced33de8738cf6a26344c473f82791add439e13c827f1a1d3f6e79e8ddf04e23b826a0c575083a179269cc20d21cd34ce6db8ead04e23c82686c55b254d342e2a58eec9a13151c2a08eea8a93150c2a4854f1fb5117622e8d091a161164686445d88ba119422d8d4088bb34e422e8d329db7116c76d412d808e04b29d9c5f70c493aee75d8df308ba3b1267bccf704e633d22fdcd030bf6346a1cac057072944c61399130a763152429e8edea75f37ec0ac8e9c872b00bc1ca822ea75b3b0c799826f1f354eae81b8174a75309bc7d753a79fa2403c22c8ffaa72318449c853a5807234229d1c549045d4e863898804a73f12d4616535985fe4d62882c713220936ee6dd827f1d6136f66de8f2704e23aca225c107089544162e19104a73b3ee42c38804a737161c2f84e559caa116472150fda1fa17b29ccc20d1d514bee2b49160a3a7433497d90b6a33309c476e4727868a1c9c8cc91d2a72f187c84f4fc183f207fc05690369b8316bc20c83f08f830d8431f82fd052220f43d987c10fef1fdc0f1832490bb1864262909e82173704085885d0816101c7e053959106454202dc05b046d4e4e26f9124a6e738ac7a382b91d35437e42c86ac8e0b1c149b990df047935ae388863d1ad54e46086844ea71f137436c530580b64c1299dc03f01214b6e30d861d13710eb6102811725b501be1d6806ea3771c04381933a8fbf0a448dd40359bf600d46ac43c98fbe0f229c6c03d00723902096c103025947e608b91f8a7170ff472353198c0e0a92955d3192555) (ReplayFast.packedGroup 6 0x1ad2705c35911da233411582291e1e22e429b80250a56005c46d86350266048430f8367045638a41138e0b2192233c16c8e32a9b7064ca6d54e780aa413ca2046b78d6e1b9435a51c78232046c545411d86ae1d4a089c113023a471aa72c33b066e16d41cd54e3830e3c3c19e860f0df20a9418291f2a9c3282c2e08a0e8b8f028484145158a2a171aa6fc5690a86162aa6ec4bb09a6131c63f54db845608a4350833ea9b312ac252869509d903b600c81ff01b603740ba80ed02e1535e2a5838ca1273a748498f86a7430c548915111841e45a2842d1110a0510ce32184328647097c148832299ef131c84245fb99ee17ea3dac7b50f013cde1e38f36a6971c6c9a552cd8c960bd27efc35723e53ece10b83071f653f0e10b8fb38e320d641b84fa580624b327cdd02d1b55375e7ef8dd71f86100c6e54f939f263e947cd83f91f654c7e1df842e8127024c03e47638e1e161c3b1530b8e1e513a965c20f264602f489f443388664c7a88fc8250a0141c6838929a9f7b1c3c9654f43869e4c2a70ccdeb1c1a0aec70c4f0f86ae3ef23fdcf0f05763d0a3fcc20f0ff51f0e3fc87c307c24e8488f50dfa1be209a98dd31b2169535610881cf29a707e40b854d1862e3722a67c359283d53361899080a99702ec95254c98c9619f2a63cea51e3a09c46d854c581aa467aa61c1fd0e0d52fe13f8eac9bb337646e1549784fe36a27f6c64b05e13ef60c383369f3f3e7c1e08fac888f13cc27884469ba3003c3f583ea9b7b0b341658e6081e73fb40798fbd0806370a294cdbd0a523ef42008dc28a673d2415d8f8881e70fec079452987f2101c6e840f388123742011c0f30ef9006600c80230a6609a4a4b94bf1fb5006629480192085530636a8634a5bf151c96f52cda59a01f22b5c6ff0df219f202dc56b00b552fe29485330b993bfe77f8fd31cc2116c7fe54bd8cf652ee37f86daa97302f407351058bba4412a5bc4af0a0952d610780e8a96721f43968500a963083c8e4d1c921b907b61a581eca95f12b435954ada8a2485aa55c20f21fd1dd609c83630eea4702a54c5c12411529e3888500a94b030c891c21306ba42d2749cee91d260ac474f4d139a2637923fad1230fea1e228fac28123e9528e2568502a943048430f81a8a79f08649e7549f841e03aca4ec74b10564f7a7fbcff71f9a1164804549b828e11f2a4cd14111e9525e0118019018d46161668e90861f0c3c8c254958b7e43fa964c21123c53b4e9648ed2a92715642e64f779d8a3ddc1628e489c7338e475982d11f6d5246a4882cd242d5246a488e03056e37b2a48c2b5059e3a62a47c707093a5172222c4170889523618390c8a9170c1c7f343c98e26161c1e44acb8962132c2618acaa913133410490b2a90f15e432492388b4f169c2d487068ef7187c3bd54859cc237ec15d8e22a9070b1c15f8fb08ef713143bd5481a63a277c0908a0aa8ff1c54340547d9d7a3b5422d8dfa9d8718142274d098e061bf434045498a923424761853d1d8151ee314862b0a7151e676f865d1dc54b5696a900aa8931c74a24547785f62c12a3ac14b08fd4a7e38c929ea8e71b549f654719cbe11948074dd99bb211646f0546f84d20994a36c5b5067551ae0e3934ea8d3488c28e4e959bfe0ad474a546780760e2aa32c5410ad2188a5c0c54f1701172636885c880e741640398392a8c7051c324847ea8c3170c26590fea647083c99145f98d5a41e42f542998bf20ac414c42f78caa0bda779c3c71de61df29e3c217278d288e2c38a22887701641bc90730e4210ec1d2545f8afa090c833823ca56b105c95a45b7815616dc134545da7ee113aa2dc0a508360fcaa2cc52f0a4e166a946c49927754146946841720a2004400991170771515e20b83b8a8ab157c31a54538c0a124c227545185760b341688e1ca42f485c15c82cb1eb1485e71d82b31c510c2e10c81450616485a9f0c64b27c14efe31e93bea4bb04e492e8724a89f081c05d9168a89b0d4c30d86b6a83f1c74a0f5395a72a419a931c5250a6218d2917c555245d465e2b49196a2e7011c050926289f713ec8b9544b899242ca9a2c60b05513cc6268908494a329ac26a89e0865711e41de41df86560aa2076c0411e61039e07381df01d9288e38993448ee70d8c09c8772901343742358809104d07760ee8a4c93b31bb419241dd926e07744ec80b913e2288c52592a5099628ea511c9f1126e07744ec80b92896293c10383132102453c8b18a230e9a0d6442a886f14a1512e51d8937149a07744ec870f0172081c2e1916913e141fe34b907ea61f184c8f550fd86a24472794d0fd21dd28567db82791e511fde1a387f683bb28ec4f8944b14a224dc52680bd0b821c2c881920b16b6288c427884b03ba083c0c383570f5e4134525907d2102097417c830506260cdc50a930f149d509e38e9426a897512c49b54038312475c27081d328060752a25c35d042642d4526944b0626293aa25c70f13e21774a25907d209a212c2f785c31475512e12e825f22f2288a9bac26501464dd2918c0d50bba48c441154498612511e3258680900b1774389880527bd1fee38987faa29f081c8a753f58c3e29aa99ed3f5266a4cf2a22c5910b2a14e26c6cd7504de3632a21c2811ac9342e2a08d0aa8833dc47c0845b1c5950fe2e185c518e150f62e185c51911)))) (q (q (q (ReplayFast.packedGroup 6 0x5c09580c30c5e07f2095c28921021e741158229063e433401282250042005c06180b91b26359c188812b11e60ae46a9462f84be18ba3bac2090a0d0a263ba822b04520c7c86681fd0042089c00b825f117e242c3ce87f504e209cc06188951af20354144890d0e2646723fac79d03fa097c0108017018a08ac1128229063e433445f88731acd1e761158229063e433441b4775845608a418f90cd0f3a242c1158229063e43340fe82250042005c06188950bca1dd448647b3857238423cec22b04520c7c8668021002e030c317888d106e08a46c280bd11811dd62ee8713152e41f2317c22b04520d247868d8501722334449829111210c7e0fe822b0a5614d411488cd11420c7c481862f1e1e23fc2e585c10696097c793462f91420c7c46688bd044a14ac01085350452005c2e580c306aa361a18fc31f114218bc3ba88fa8c5f0c7c29b822b044a14ac01085350452005c80e862f0e3a47cc1b881f3066e172c06187f51b0d1dd60fe822b045222443ba86f906721e6688188f28eeb420447c91f3257e22ea18fc8a103fa0d9418883130eea177438588b111220f7c45480d50c7e082c45a883b11e61a2c3cc81e70dee20f43ce87b320fa0c7c392479983fa177406a820b10761e64479483b83fa0d94115822929b60ce419b883b11ed22d645088b506aa22ea45ac22b045222d2458c311062614ac29b862f045600941128229002e22c4a48812b116b3c3c3fa48b191420c44189852b0a6e18bc3ba822b0a6a08a44588f0f116a186c2e585c11f6d22d60fe822b0452477448748b18456009411280170256485c30d9451119222d408b8df08eeb23ec44e81fd01aa08ac11488b11242082c3fb890d29b63c3c19b891d118e05e427884c106a61dd2450c8cd1142241445c8311116e248a45cc8b90a6e08ac112852b0c5e407447e48cd8456089c18288cb85e20bbc37d81f506e122de45b820b117224940fe80d5119a232c48848cd8e1e07f42ee8365045608a4a6d8339066e247c41dc68502f213c441d48cb916e22e449281fd04be41f43cd87af0e4a0a4447e48b9845600941138229002e0c4c38e941f23e60dc47f688b711fa232c09581f3120a045c19b82fb0fea38aa452c17b29411ba610986e8911f22fc439c0b91129218e10b90b4906f20dc1a1834f117d20de479834911751fd63fa88f3069623f23fac351068624423dec14701011eb670082af1d2d0b76112822705b91e9e37c91f68ed7082c387883a83230644431475d87c21fd216ec31705a7166412d41fd919a1dac3ae88cf13b2229441b88e705fe1ef416e81fd11a20a443fb872511da1eb41ae87a71172045c169476b8eba233c4ec88a5106e239c17f87bd03fa234411582250452233414887f71e8e3a2c78688ed0ed609c446f8d9306da008400b9403018520de3ae88cf0f7a08ac0108227002e1c74189888f106e47cc45c80c3017235e46d082d91b2520de3ae88cf13b2229441b82fb119920de11283130eba233c0fe88d10456233414888db1d111d7618289d9114a08ac11382f711ba04ec3de81fd11a200941128229002e3fb417888e70c7220dc4769123117204ac466817b022e0c046f7875d04e2383a41bc8e70f7a0b740fe88d10d161c244718d9d13b2229427982dd03fa23441b0887910fa21cc433872d106e197c2ed858711ae234c972842511c12766115822713b2523446749d993b223326cec70b0b821aba4ecc9d9062a507c0fe88d105220b741158225004214d4114801711c6236c74c8e731cf63a5c2e0827911da52946b148db91c60b74115852b004214d4114801711b60b147058d9d0b9639ec8918f13018609c46cf4e0b8456008411482730b8209fc70688ed1b02448c8414d9d845600841148e271e2209c48528d9c91b708ac29a82291ea23c2c73d88da93b31ef416e81fd11a214dc11582250452239c18888cd05220bf47a88f471e163a2484488db84e63d3a16ec2dd0f7b07f4468834311990b7646682dd11da186c4738313119a0b74476861b11ce07f4468822b044a14ac29a82271fda233c14888e30b9617047a782c71d2d0b7646682dd1172184c38c835d22463bf446f876b83fa23441898311060a239c45288cf052246cc3de872485bb23343b588a505ba239c0cb8025044a005c18081170256235446d83671be1236e115836728a1235611582251c360aec6f7476b85ba239c0cb81fd11a208ac1128021044e08a400b88cd0622432446782fd05223a2478582710186364216ec22b044a233416e82d1057a045c1648e89062a229216ec8cd032e07f4468822b004a0894113801702660b7418a93e1119e0a446f682c71c350b7646d88cd03fa234445282dd040a3cc446a42dd8ece1ee43b587af119a07f4468817b032e009400b88a50256382c17c8309119e04e414889d905b9382e11582271fda233c46682fb0522045c70d46b58e1652a20fec22b04523c3c45c85370a56233435a90cd066e0ce447681f303f607f437c835306e2382c70c8635242f08ac11292171d69386600b831125ad382e45c88cd06a608ac0128225002e186c4738315114a04ac08b94511be11ad6466822b04523c3c45c94db11be05f4012801706820d6447684c10d12382c452812b2382045c3b7887d11da233429b822b044a14ac11488db0c6a187c70c8e0304e6) (ReplayFast.packedGroup 6 0x29c10047db8c961f6a796c213030e0d5c0e74f2ba5e62ff42e28c1c9e3b0c5c0b94f1387ea0fcc2d984a69e23156493185ca9e1b19243404f0b87a6120275bc35916c93a669d78d1689ef4f04316406789ee019a2bac4f70ae93a5e27b933e9d1f13dc96b45a789ee169a73dc4f7291d39de27b945c9ce713dc9644e2989ee4dd270cc4f72689384627b9438889713dc2254e0f89ee3e5a706c4f726f9382e27b93f69beb13dc9f74d9b89ee366a6e6c4f71d6d36c627b92ba9b3f13dc7964d9189ee4ae2305c4f70c15361627b91e2820f13dc08348c189ee23026c0c4f71fad15ee27b857a8cdf13dc337467789ee19da6a9c4f71be9342e27b8f66801313dc004470789ee1c1a100c4f7040133de08c9358992f0844959817096b70c44891492189ee4fdc969491f91a219f248dc4f703624b5a484c4f700ce0ee247ec71b28090b7e30382de91f700bc8b048f78a5e18ca479c02f23e24184017927491e3007c13648d5802a08c245dc011234122c615280152085227602081328a9f4a1c2a7914b260d226e06b85db2275225e17c9122912b04ec9004891896a133462147998f32131c9cf4799956e12bc559431f8a62149c2e642db8e1a454a0fecde904e23d120c9d0710749009647b814b08f900860c986a10ea60cec2db8723226d005e01288910f3200940fe8365025608ac01082270452005c06a88fd06b20d7418f88f31176030c0bd8207017222546c08c9706ce07c46c1813705b60bbc478489583fa097c09583410f3e1efc443c28b0dde45523ccc799110d223e2e2820f28951e663cc802511f51e6601281fd111e22543cc83570255225601288ba911f44f40fe488782560d040fe8897113a177483d889b29b622523d9c0b9110d14de6b28db105763642012c921004a04ac115822506ce14dc1ae87b31ea23a945ad82b91236247a3d9c921045608943d9891b11aa0af41688e888f6714ac29a85cb116114de0958367124200941128021002e030c29b835916b61ecc44789091ac92d6e1128229298d14de01080170186009449085370a5614d42e58b5b1f2209e46d84b5b8a5614d42e58021002e030c458c921121222c23d9c7b30a6d2a5e1688e1a94471c2c2df920a941b212c82691a493b3192433e4921825614ac29a89d906ba172c6e6892093b314ac0108535002e030c2e68921845608941148921058e0ac46b189239ce609e474b4921804a0894490892304e2249613c8eee924700941158d9f004a089415782ad1c06246c6bb4921845608941148f13055a3a1a48dc12b0042005c84c4909804a14dc095822b0042005c13882bb05a2364484c88d48a6f08ac11282291e1639d415d8f1c804b14ac29b80250c65230e17e8a229133211c324921085131c4c2f84025804a248c21740258a6e14ac31a892105121664095853704560094112852b002e1b24098904f06260d641ae86810c9241d444c8ed729ce0ab41628e22913307f448d88991212453c46148f981aa23e2491d29d124304ac29b852b2981247e11582250256380c71482ad06ce38ca48ec4cb299506ae3b481aa922343cc8b14895a2062252487c5530c69019e0358066898313047f2490d81761f82283c4c90a0d242e92183f70b661b7a483cf0d1d1609cc7ab49059d6a0af4745490381ba009a480c17d069e481a47fc20f10b9229634588a491f3083c84d48f788f646b432682a491db1a5436d47c3897a176c3e148e78e1616fc8de48e3841251822c7c4c929291636105807921f64e6a288c58f0a2216322bac57527a506460c8843280330064a3d48e1803251121bfc01906fd237e00c93fe91bb0064a1248db8032504a0c6c0190319235e00c8f3291a7006450648d180324fa2467c0191e55233600c93aa919300647e045e38032178a463c01922b1230600c918e8cef006433b41d980320762066c019019922fe00c9038917b006481b45d38032174a013c019004d14e600c85389173161c90248b7897a176c2df870b0d121f0c43e86ac916b137c94e48b1844a08a474747c186aa1f02456c70b16b522a61048cf68d6b0d2c35a48a18682524244fc06d28bd224e38793be85270ff4a05413d827a0a4a195c5790655077e08481de911b153c6854873860e4f1a41ec3cd20a120ee17e92ee906f0bf497547c1817e4c9a3cec5b121211c1626890028aef15dc382406f81ba01ba317c30125d90c7e0fe825f11e504ae3ce862f03fa08ac114812b119a240c8ee88fa82571f04095831f0426500c3ce862f03fa08ac11488cd04be3c343fa8901052223da3fac181239d1f0618f812b224607f444e85dd06261f04387889e8f831e74095831f0426500c44d868f09e2448c3178313119a227c44987c111211e761158229063e433448688950256448c17c830506260c4447f890f115a23cc09c863f0e1e082c9a889088c5f04ac1158229063e43340fe91230c5e225448680d50bba0c4c188890f115a1c3c10589070ed702f42e18dd48c5f0d0c095831f0426500c89181fd06ca224447d88f701aa177427881810d1e0c4c188830507be22a43b588f085bb1c4c8884289811e0b72095c12b045622ec114831f219a22fc3ce82890c5e1ece12f81fc8c5f08ac11282291e1a1ecc73b4289804a005c099412b825608ac114831f219a07f40108017112a030c317412b8042)) (q (ReplayFast.packedGroup 6 0x35ba6b4cd6d1d723afc2008d689d730fe41fe8d709adb35b475c84071da14ce60fa81ce99ef081467b48a5868e2292076c1f701d94976384925c91af04ac46b489189962242473c4bd11cd22e638788b89fff1c3c99c4fc18bc23f027a3c7191e8d20763888ffe86570f5c40e406b80d60caa6e8c3771ba14d7e38585f8826b081409a525d85fe4d7a8f7c70f23dd147e1a994a086c70d8c92e443b8a3e10ea078c36301e120ee1a2883aa6eb0d5ca7151c18e1251327e6c2cb059a38ca70ace1508ca3cfa7e5cfcd1fa6118c72048bf82f64702179c2f326aa22fa329c653044e0bba22bc45726ea3f2aa05d0b909554dbea058a449efb0fec7be4f3d9e7a08027d1cfa31c6a3ab415c8f529fb31b8447684e68fef2d345808b4b15e61fdc587456f8a6216d42b787069f8f3f649b78fc71c7d479e27f91e7286d51860838e76a86f50dc26284c7157d437e38690df21b9517e324947ea6d74dac38353a981520fca8eecdf522c9466634a87069e4b1c0436f4f238aea4e7a740cd7104ea3a02757c27b04de362a6dcc01f01523c926c4cf231b7209c47574d339a6646646c4826f1add466613a827b1cfd3c562ac8f149e7b063481b4f259b024772565c799187a30bc25d8ab88f332b2c3cc4f159bea18b214ec0f905390ebe32883ae9deb3cec8cc8dda8dc71b8c13e86e304e63c92742ce851a353bc60238db095bb12bc56e43bd80d6051c1de4e719dea39c2735ce6b04e609f47784e859e7a34a26c6cf151d3609cc7b54d1f8a5a0ef2687cd1f1a1e09dc6884d1f84e609f468f4d879b0e363413a827b1d0941866b790611b6d360e6c182771b41438629190e09e7b09bc6984e6da7523cf2735ce6b04ee39b278dcf1b04de3daa77acef504de3beaa2ec8bd004e00240b854518b6a099a828cfaf20a23b82a25c27b1b5d408613e827f1b4136ce8108db2a88b09949648e28a043100c81053b5a76a0a0413a8f1aa76b3dac13c8f149cf34ed4a2282791cf151166b282731b0550e67c394971d3950960a38656a82b2ffc30d8c008adf15bc32b54138d8216a42e8540b948e28843fb8a12a7a7082c4ab46538ca60bca888d11127a60c04a3b53d3a7a627e2a02c4730e0d4ffe053826ca7ef15442e653398e221c24642469fa672273409089e48d370cfc34d869ea7df3bfc0ee4e7d82b239f22dcc0a10b714fa638186fd0cf90cbe1978e28a7a70bf44f343318b6a0cc29e3c10521112606350898082a7070c0a952c980364b22198c33104cd4f067059074a77f099413380130a4a410a9d7cddd0cba37829d5c0b915291f6e38e87daa4230ea4908539f80ce0eea9c5c57b1b351b3e36186ce9e9f07dc836852d1b350af67528e89057a37ba718cea31e9e38c29bec7151b9900963918024a6eb118471f536f9c7e11947ec536b89f6194429c5351899a2a2a5abca0905fe2d5a9a3cb73146e0bec5db5041a90a41049a38ee2a68b11946f043af875e15fa3bdc20d0ef51cbe10788ff0dda1cba93fc04924fd42ce26290b2832719740c9469f8d3e14e299fc12f042e36c296bc52d25ad485e90b8d46a64f371467f4dcb9b9619746e353079c16394608390748d9f1b3c3834d57a71639426aacd551aba0fec6ab4c6b98d631cc2668ad0a5e72b9c2628adea5df11942318fcc877315d41dc46538ca6193c29c4d7d8ad235f250bc63f142d054e93c80c702a638322d9c5b30e0d4bb6824851c988331049715271909249c27a7c2b91e9d4baea388fd0a5af14c432b46738cda19cc38352d39a2e3b7c1e38ebca593007c0a95211a53a10aa197c32f04013eee98e948103b93cde36086cd0e0d352e9088d2e918f01ac4634d3d8146037a69bcf691f5a19747d84d278422073a691cd4b1f7634dc1e08d3c9a3334646938f371a45349e1e083c31a4d4aee05f80bd12994ae66ee936f1b850a6632e853f05314a4e36e86ff0afe033278bd0af054e0bba709ce1302b23c5a93ac09f29ca0992914d46929a1485e0ac8e5ea423056471a4d259a4a056470a52078c160bac2d38538a403536427351f183f607dc0e9467b8dfe1be433d41b9838a06e410051e3809649fa8eec15304013db61088b9e9c573db41688e2aa39f108c21551bd8ab617328d9cdf50a71188e2a08622a3430b2475a518f9c1a031a8c3c57b047945664698200a2a70404013514ba296454c4958121124d454e08c811b128d452e49b8979022e254a89dc0cd0db144461ef936b13c943eea4c9032a1e7063425350e3858a0b24771509ba59a0bd42b7859aa13302a40528d9ea1230b447d850898c160a92838c8db0951418613e905184f6377a820d48505a23d2615c8f649dcf0ae41628f48831f3a046b882791dcd062e0c7818b004d40e633e86450549231e23c9186818b011c0b081671c1a231c06281b11b0140de05483f6a00715449144fe586b216dc3a94fd7828a0802216c0db08592416a5689051be13f061f6869d282a108a463c0171c1a011c46380c49f2f1c5c26e850e9ecf11cc24a84970e0e019c7f44f578c32134c35b46118432051c0b8406980d20194100410d821a18449494f51878e2e02242c53f2081114624284509d1f3f9c2264e658a96438a72cc01f026139560d882009c9301047474e3f9caa392472c845f1c7d392622984551c91395672a8e649e8f1a5c1ac86dc9e67) (ReplayFast.packedGroup 6 0x39ca037c5cf22460c1403743ab9d5e3622037c5cf063e01bc31b90e522b61e9469943339a820f741d5948f0cad01be03785cf0496448a037c5cf03ae138c19991851be2084c0e7824304a63f14037855b254e3d72037cfc700a64bcc037842a9be3448c2e744858cba12126f7c45927650b3e1678b5996b237bc8d08df09bdf0b0c1608e02859f38ac7e68ea5059e37ba9ddc08b010a009a81bc6fb206d4e0e505933913c94e0656f84bf18f938ee1e8842295b7132c2588ada96b30b1415f82c71c752ba6574933916b14dae123806180c208f270ece1d270517a638785e8a0630f5c8185349a18a473e0268db0a1230f5412d4fe99fd236f49a48dfa98ff4e0463f4f9f9f3e357a7f4ce3521223ab27cfc4b109962a427aecf5d085d3d7e4a384cb12f93d761e691ce911b3e7c7ca41bf837e06cc6c0454d8a9a2234762853f1d810e1e2a083869eb7018c1e98fe891bf005c03b88de9a5734ac7ae83c31ebd36566ca84011eb531fe62484bf18fd1e5e905879720f94c2e37790fea603398415a8f64a5e7084c46b4c6b98d64bcc26384d3190d4a5e75f8b7f26722baa75fc3df15e62a4c5d08b7d261625f2331c7110cc5341e7058ebe8f3346344508b6c8e0b00c401d8d06896f1e6425b8704a31f0c3411e518583f607dc0e750bb883e0f726a0cd4107b942b62129490a05b40b47544ff79ffe1c343898c889207036c4814d418b4e35043834fdd820a38627e4d0bb1db93df694b8f7c9dab3b5422c8ee2838307040da82009cb3004c72c4ebfa17a1254a028ebe9ea702b42e9460f8c1e47822a6c88d0a9a150c7ee4e9785423a5c151810508424d6a75fce0b2171115622a8ff69597403422f8fce88ab2b2c22f845495973afc7e947058f321c14565460d84223d4a268c75327220ce419b860d260112de56584b709a22b62252c189094912e657084b915b10eae1d583dc9f633f245bb43ab875610aa0b7c637054a05040b74f5383ae42b4746477786ca1dda15bc0bb01cd0ace7a982b3056e4612159cf6505663b8a7a9cfb11ea60aec75650378dfe1c0c9b54fc58b5640da22ac4551f893cf62d5841b1e793f265778a8f172a2e4c48e89789cd315d429c4e57837a463a722d22304b523c67348fc91cae116472243358b6a0cd44788e18a68b236c255473f80ae15a439f4f59935602e455c47b3841e1eca70ecf5905920ac470e4f599c760abc7ac528b819a1b6a484c0670402242406d80269e67028c79950a780ee405a841ce0d210542564c085b7226d3e2e95d90a6876f00549e043b5876a0edc296928a9eff2cfc12f8be69ee734b47b98f709a33007406f81048dcf348c68c82730dcd3df620d820082a70324063801b02a53a1603c820f212a4b8a687cd0f1d093de62d7873c9eeb4d146ac478ba5961e2a7b9c3c31ef13dbe8f087532775386e85787532751188e15b82cf1c35145628a8f6f080a3df228acf751f160fe47bf438b871614543114ed9840e24f273ac20f0412249a6d0ced908b638026c6cda11cea363239fc73f0b113dbe7b983ff1edd11267058448a1d737d48754fa79f623e5422c8fa6a8f71b442e75443a88642023dac3030f6a08baa25d44b017e02f44a9544b956602e44d354439e6a4a729dac4771ca1418696c929c9d3704141524d139d364182463c8c708451fee6898e9304e21fea922c013026508a61148676a4570dac1988706a18b07dc86251958ae24e7a878c52321e140c687881729e43364429c4f1ba3b234ca736cf1b1cda09f41398f209e3751ec7704e8783ea42d2492cd77124a3a1a73ac27704fa39d2747c5b10b6a354a6d7ce8f2455360e9da8d831b5d368678d8ea28c4f189c6d0944b1d4540861b58369066249149b490310e0e0bb419746279b424084a2145eb86aa1c2c2e080bf09aa06b43b6876f10a221f48ca85ea8c43189c28986208983170438584c0a92b448c3185491a1b20f72a47c3a9085552362ac831f0c6552161388f3ea9073b9c7165481855a0b1c7b2547b9cfe09dc75646778ce219ac33b54778c061aec48746778cee37d4487546986a251a495154718b8217b2a34c6ef1b39511e1a885c11b3a41e42f653398bba3aa2932c10906793a6ea418ead05863b8a715ce2b1d35418674e8f69059a3e22828c105054d3ed60648f6b8e3a47ca6d0cda11d3609fc7b54adda9ba131456e4e419c82394c2298e5a9bcf09ec6f34dbb9b763ed275dd05124ca41826fccdf91d751c163828acca4cb0a04a5f4d878a9a404a2f2c5e51b0d40b62ee85db14ed2416090811b13a9228645089049d6335b47584fc783f24ce271fc2a726b6383a231c0090261115e7e38e3f08c6115a7cdc71b0e2e18c27a6c71b288d38be2f184229b4f40b47cd926507f2369a6abce2f1d420ae47a64d559aaa355c20184091c79172e2ac85a70d72172aa26c5af07e150de98c81058212041410053998b5e0fda9bfc5c90da2493a961ca3116da045c55451998e3246622d9d35b1be916be2d785b28f8b4dfc3e24e378b9e1c5471b8678a4cb40b46d15117882e445c9614ffd8e2a1b723e2c7c50e0d3d566ed819d1cb50cce27081d685530ccc93282a89da33f3c72e84652019052e240847b0296514a75fc4531ff93ae62ee93989c6f156436285a70b9935b66b682cb056638926b6cf55057238da019c0350066))) (q (q (ReplayFast.packedGroup 6 0x15848d946d99c8e393c72183ff1c791a4627984f1186d19ee36c86910cf52d764bc8aef17222e543fa8b608f971f2c1c7467b8cf61b62348c6930d222382463c31322451b7627086950e320d7436e455d83fe231a043c55b010e39a42ae86bfa53a10ba2aec087060a094c1b6836716be156c7349147019215742ac85510a4e14942e785ad0d7e04bc3bf92c10f3322846ca879916ba0d245444b5f8622021ea218087085d2cc691c8f3a8953120423e86fb0dfe12a473b4087a886021a3fdcdab1bca0b1c6b846c1840e02e487a46ab8bb61774598452b990e467c56f4087810e173a23bce131a41021e2ac85510a3a451c064855b0aba149c29185bb1dfa10ac03786cd1e8e456c1b49293025e021c1ee90bb2422105c20e905123a61aaa043c55d010e023423b84b71de911de360852b0a4e063487984a90836106479e8e5108ee3cda355c51d0d561fec2948f2f15d6097c5af47fb80aa3afca3c82c729091aae1ef87fb1e9e35a46d382ad0d553d3e5948c4b188e3d3c99c5293811e1ca49b5825a95b741d422a40e395b6038a8a3c55b1be239a47aa4f158da23c52880c17d22010b6e386914705b5443e41581e9221d451e0f4914686430c8483e52738276057a2c6c0d50bba1632937c64b2695499637e870306261a0292ac5ab292547be3ac812e9e373c6c75d51c3a6aa0bc430385388f03470c3c050eb9aa643aa6a7cd4f1aba09cc6a65015a3de4052924cf711db63a72792c6fd1e49481e9098f3aa3df47bc9a08fd0a07740ec07351ef880e10146ef51df8ae20f44a2b454f88c210142a75023820e514a803c4df23ed3eae041908e9e5f3cbc2a78e7e9eab173c6cbc759085d043e0fd810e9b2b4e2495c827b25a5069e10380bb034d1aae6ca840707f2365a2dac26904ca16d481142e78e0e0b9c8c341a18b7e403c3559006833f067c0d08f54833f38d46db819f1f55476e37992f4a3b350fc97b4c4fa87a313c2e08c4a95b72b6c9c051d3a60e3bfa8d0c569046d195e23985790c12195a8c2cb95172e16fc5bb518196e62dbc2df8b6aa2db1bf438086da9dab3b5475e51538dda19828a1d06d28da38a2897c51d28fe18d288bc90f0d76354a2bac575077512860958565251502a605484a129853fde2ee8ff6a0df161c3324ff784124e72036c22700da009a7e6c55f072d3f162988e8c9e23004c8374d1185023442250c4a107ed23de29188f69d631b4c7884eafa4b649da74dc1051d353a967588ea51d5d3ac65c1935116f93a6e74d935b21113a5616492549adb35b474a8eb09f7f126c9d44d1f8036347a7d8cdb31bae0b347694db39b664b1a2e5c6ff0df2172a7cfd3d7290251e279dc73504b53abe54c84cb1749357e7cf8eaf1abd3b7679d8fab04de3b726c3c2811ae508be11793a31b0d029e1008105014d3dbe74d906d0efd3abe75784bf17352b6e27f8adb01c5043e0ff810f12053b661028ed89ea709cc6c74f1f84e63c7a50bc63d142d3d3e9f888f115711dde10587769c9f10141fd8e4e804b46b40124e6984a6005c12a8f4f0ab23c4436286b91ea619b43148e6907b93d4ea468f4f86263d3a72bc0c9008e395a734c5a71cd13d3e1b3806e9e2f026c06f4f0d81722b9a77ec6d700dd3afe6f08d99057635ba030d24900c1316e27784f309ea316a757cf9f15251fbe38486ac8973224425c46b3881e1acc3f7887a9d4b132426a8a928aff1c1c2bf88da9d033a045c98ba5099e2df2740ce8116ee13145c14e81898613245cb4bdd869a2f7273ac5990a39226e385889a98ff477c16748dfa47e237a448c89118fd386e3ea8f6e85531f5470d40a7814e0aa2739c3d3222d38ae1ab916c9c0b13fc7fb4e038e363c326fcc359253d368e0fd8f4e86f308ac8a9411386f2044a6c4c8db28152b76103912e8adf16c42b7491b8456481a27bc55309ed242e0f9891a8eaf0284485437f8ab20dfa25cc75715ba12e2199d3790665359638c929287570eac7408d8898e707e40ff8f5297cb2cf45f28c73220631ba469c8d303a92ba605c8a928f034de4383477f854a4994151460f820218dc30782a088f3450c8b1433588f20802199c3350e0d01be2e7806f03470c44431406f834601bc09741a38346023c101c31102e5068e92d831f0b9e0ccc2e7806f063e068c840821b060a080c2d6c5ad22b641b474d91d28407032469941a38efe173c03785bb0406068c17c83df1f623afc4789383252e2ba42618781266e4ce434f420387be0c1485a8fb11d7e080c388929709861e0499c8a6d12be1a7c05c8d4190e20794a5848f1841a39d2084c2a50546042485741a387be42d484082031d7e1c4494b93830a121e0457482ff23de3efc93781a28f0325fc9658af48eff173c92d831f0f020cce2ae904320ae460423a80150efe092c00b855d019a1c64840824f06651e0618f85cf11420b3c18282a50546007c08491d9215d1dfe18290b503e607d411f8f168a9b02f44a343959b462e046b2406f8b9e2d6c037839508bb011c93c8130872b173c5ad806f24f24894057831f0b9e16ec6a090e511420f7c891871904aa090c1298efd06f60efc227839503ba2d844bc8b9515de082c8a243958a9a37e422e88f11c0a00bc117856901960e543bf8781208a417c17092730b1135060379279063e173c15391db22f1138e7468637028a) (ReplayFast.packedGroup 6 0xd041038aef0b0e1c3c585817b1646170c2f6884f10aa2134433876f0f2a48140d282d1220d292e5259429159943fe4828ab2917f0d1445f4f4987c239326f5c5c121fd01ee14d805900f52a5e6a7827904fe37aa117c557045d0af615e8a971e92398254bc2bb152d48a60bd83248c23044430851d3869e390608b8e349a873904a2081591a8538965568bd51836268c8a78b1c9c4311848e9499f933e30245e88aa9229e2c5a705d35b1c15387e15682c51c4a387c1e08e20a3b7081c08b807923ca1b028abc2ad058a389271fc2c71cc1346671f801f1a3144d605c8aaaa19b082c8ab4b55862e51fa57ec109219926ae0209046930f512412393e08eb74e742c391da826b0c1409a8987177a2d544d58bbb0eb21d6c54d49ab8ff22bf21d6c0b9069e0eb209ac311026a290c49989ab0eb227b43fc8a4093570c4409a8a0113aa1d6e1a78311025e241495b413586220c4c09a83df0eb64b1c55e475b989626b43ac8b290ff2311a09ac75b027218fc09a8b7f135631143889365186126ae09a8b7f06221d6496389aa826b1d6c957813493571d6c55d92af15151d6e106820b040a26ac3ac894e826b18fc09c89750ec62dac09a8b7d0ff22baa09ac9750e1e0c4418982f90eb22a2c0648b77025e48a405c8135226a184c3ad824b06ce01bc8268d4d15d63574139907ca55f18fc09c92af0e1e4d943ac831115664b1e097834f022e4ade1b38e34a55f1c3c31f813926ca18bc617529f920a4a6e0978e34a52f04847305293a6de28028acc21122b14a2e0b9808928b948ee0cb812f120a4cf43188e60920b065c9148a3b120a2802914c11702322dda908c6ed0cbd478600a829f05e50ed620b83b48c1b411c30689daa3a7117c7304f459b82106426e84269d6b021c3984de98b9e032412991229b1f363c6f48eb504fe3eda6f4c27b05023bba6c7cd771bd209f46df42759b1e3d1413a8de8a39b0afc15582c11bd9371e041816c8d5f371c35751bba97e3eba3aec4bf0eb9464ea3c8e9ca2a7197473050cb8c7e198a835c54123253fae2d585c89fab36443404f998cba4a6a78fcf1f04fa09bc70b4f1f9c0209dc6f5478d8f1a4eb26c7c2770502363a781c3c728c93b9638994b09d833f2c97784612011384e2498dc11c2518962a286251e06214a6ffc27d1bfd1e363c6827d1e3d386e9b4922a9a374a8c2e0870b2195344667a8d111a3537762db8e2928a24da42ae8706851b17741464dc78dca454a41ec6072981138e6e3883d1fc504c6080904702623a340e58e1b1206138a6e3cfeb080637742b18dc704fa4b647d64dc79fd60ffc80245639fd60fec1ff85631faa415c77245639fd60fec2b18ec11fd60fec2018dc725b23e6493f906a9ae713849c845639fd635cc2b18ede9ae7100c80c90571ae5457e1268172a203142c36384eca01b07ec80644bb897644028adc59922b543d60fa90f4a1e71c5c8794789898a1e22172c70305c91576381855ca0ff0d6483f40db81b64f7276cc2091db134f60328d3c9cab06f472a438b8a7a0e2a33bc5530ced044e090811291a704ac469515b862e48a287ac1ff276908a62a98228a1e71a549c74789841a457a209c0d702fa0f840d387670fe6205420986ef0f11429e7998268a12f0c5c28e502b8e1e1c2c60f4efd810e11d2679d47b1df90a2612f8349239907b638581ec818703ac4458288805300a40618cf29ff32c8c6188c3522062f6a7f0d23b092614c4a2d844f256e041a7c9c04928013d562e7842f0eb23e2a78ecf550191055e2e7831f24f2055c0644d3f84a618420dcc0a1002e00fc46f85d3117a06e25d6c03f280120b620b882c8d1b3f8469f83c51ff10e8e8dd83a308461bfca0b45d3a676490402e805f037112a6840842e88bb0d0c3fa4337804e019c2e992af09510bfe5f682ff1759031e12591670a4a031c9ae81bd066e41b40044337818e4d7484681bd0362027c0238e47118106863fc8b92818f09341258047018e028493c9223244a429c0e481c70dc206f48b3852720ae11749e58841066e2b6c840908303422f6c6189103164506867c981a10ceb0d445ca415da29a05720bfc68d052e05fa012c02508990c3e94a93ff039d096610880171a4e060c9dd909682cb0844815830f04b240ac78e902b0cea05942b5835702ca5354a1a91e08ceb0c3c815867521ab095c0b9430fa056084418b817102e60c3c28e90a303fe4354a1a8f2ca1ab061c86a502b862e061c8158d9f21e6084409381291182026c715502ba1ea40ac8a3c357066d43d61088187024e04a446090f3013e38aa460c01711822332879c1cb283d0cde0c3860f066d40e677c9038a1ab50dc19f5083967e31b463887f9137115b67478229083a15b2806c1f9065d0cd619a87069fb316ac8de47d98fb20b3a7a7d0d5115107b62ee85c103d90b9637d82e521113cf638e830929913cee38a8fd8876f0edc8274f2f83ee07fc0b84e6588ca3992790c89f0e6939f61628e7c9d7f013c4ed4e4f86ce096a723c12700ed242e45d805d0022242c0de8d809c8700fc97090a50136367c7fa4e3d9f3a071c719c16902c6420a6a4cd491fa60f1c8064e13a732007c73b46238c464e147194da7882e0f726cac60709c6276a6b8c12b0e2a16442ca928a9ad318a44704d218df652ea61bc6c70d7637d47904b5f91ee)) (q (ReplayFast.packedGroup 6 0x33b42a88ccd0a9650444f88c9a8aa333b436e91270c4215446668cd51936152c14983c3078219be647825719d115468938ccd19da1b742a886210cde326a365c6cb0b9d19be2a5808713e211646718c9f0b9e4a9c3658d068c433ad466e45519d6a337467686dd1d6a449c64d85510a7e29e4666440189e213bc20093f88aa3326c310855119b918862328ccc8aa315442a589f08aa30254668855109ea13c42e793f7254e1a8c2ce85a928760fac32c866f0fce32cc42482c90c4129e623289f187fa4ff48298cfc92cf32ec1cf49018e36276236ec6dd015e16ec47ec0c90b9e1bd427881e103de1bac277875923ae31ec6ea89be8dbb490c2e786dd01911cae1e0839e81ef471407b872a91b300dc438c547251d1f7627a84f300b20f0c1d043e387f60f8a3b7d0a12356086438d8f67279d056e03c90cd229a056a14ac2950d0e469a296c2671c3638a42968531028a50923b1d36116fe17145d4475d9b0a41422b1c5631fe50f2668e8ec484b3112c22481b5884210a20b7d29d0ec62e9c1e4808f04b21d740e081b50ede395c3b187590b9e08442f29143214e14c40b7476f8eba0f24047824b21b51d8e3b182588ebb09643ae876383964a723aec25902c6420212cc3c922f60d9c6e441859a4e061412c43c98792094c3ae84288ec35104a3e82ad1dce388a3aed29d0a161d740e691f28ebb0f2494e82110a161d647ef824d0b9e37747ed46c1802e04a40b091588113005c044808322b10f261e4929c8c7b438427b83cba73e34d21e4c31102e6072c84042b78eb218c2089cb3b02260f2c4f882b715de0bec57f864b05f20f248918a79022e04bc4b3820b01720d3c71a8359161605ec36081a500f21da458b882726964f7c59c43c982261c7415b82f9079627c44b38b3f167618f48f98fdf15de0d0458582fb0d162bfc32583c916724d2c58b80790d6a02f459146b58b82039c3a3879510b20a1c1638d9c87932cfc15b863d02261c7417c91f31fbe2c2c345834112ce0f2c4f8820b079118f653c8b3f1676259c1e589f10172170406485cf15de04bc8cd42b7856e2c8a308c34f256d11be1898f6a856f044c2378a79056e231c59f42b7856e2ce426481130e3a259c18991f316760d0488e446f95de259c05d82b71672132c1e589f10416045c23780e903ca21c43898b3a88df0f2c4f884cb0e8e1da47a142b7879627c44b3821b056e11bc59f875915de29e45918117253a3e5c2568413166d11be15b896701ae0f2c4f8820b16462cec2ed870b0ed50ade5968b2312ce109458b83cb13e201e459d82b7167e11bc59a92730ec21d2ca5c42b7a53a12b410d83cb13e2259c3ac8f9715de29e459b8117056e05f43a38769034d11be94e84ad12ce0f2c4f8807902261c2c2df846f14f20adc3a6885522321842237c5bf253a12b408988b5166e1a2423786118e16215443e85ed0d5a160430988fc88df259c1e589f100f21d34a5c43cb82260c5c3088b17022611bc38a8b3b0c7a4f3c3ac80c91646512c2e186b50b0217b442a876f079518f659c89671676044c237941f06ba0d0453c911309962c8a237cb3f08de2ce459d8113279e12b438d8611162e259c2e0863d14f2032405c83550fc21ad442a858128e11ad628e8681281a51ec95c94871b9d18f62e0870b02264f3c2568611162e259c0b28b0b16460d2c34586b5017a21f443d86b30e9a214407383c728e111be2378b3e8c4b238485142d3862a023c8ad82d28c232cec08989670c222ce438d8219084a2c8c59680d70bb6189459f919f254629e442a93e70f862cda312c5db12ce035c2e187591f2e29e459b919d0dca1d72308c11308de2cfc308859916a918462378b3f022616640898647130e023c84b915b062e18ac2fbc06104b511be59d8967041e044c95f8a7902ca2c2c1a5868b079344a459143ada0320f72089cb3b022627c41e48b3912ce4f7c4158851104e21643b488290ebe2cf4577830108de2cfc1d68a790bee448a1e4c3c90c221094596461192ce082c59e870f01ae176c3b58b2282272cec59e870f0792259c089871f1646109485f8b2d01ae176c18890811b92072c53c85bd840e1daa089cb3b1672259c59e8311042e0f240478841166a4f7c4158851104e216431e870f15de044c53c8b5b167e11be99994688227259c9ef882b0e96209c3b488250f7220a4408820f11b24afc05c834f167e52d488590b503ca07a406980d106b206942378b0b0b7a044a2fbc30515de18bc57f43cba53a12b410c89670eb23e5c53c8aef12022cda1e4c61116762cf458b85871672259c388916b1056214441488670fba083c7dc89f100f20f241e5839d0bee1d8c59a91ad15fd17de4b38587041e1c4457b8d6b117217dc1809471229218942f64fb9a55e161c4b3871122d620ac42891070682161c4b3871122d620ac42888250f72083ca388fb927b21d6c59f86ef06b2448c5778b0b14f20ac4914510790c651c459f461196762c5c59e85870e1e2bbc9579081258e441c59a861106b22cfca389333109e511c43392108c23259c53c80b9040e42041a08aef161605ec59185c30bda213c42a875f0ede476c0d2861103b94b1e577835706ba2c2c59f93330d16511a957c967060a0c4457f876313e1441e59e863d0b0e1c3c840910706b22cfca3893332659441e53c89670172) (ReplayFast.packedGroup 6 0x13cc62c8c5b18a2308c26f83850816300a098c12d25120f941c184f109e6105c8a8813107ea0534348838518c10fd627984ef18720e14631414d877e4a2420b915109320fb424d841b0832143428584dd1efa3f5c6e6814d237218f2098c12d2512105c8a883e5193613c42798131181e2fdc115c3ed081217246754131825a4a2420b915107ca326c27984ef084a30e4a3d8572804b0f9464d812d09e613bc1158ef90c0e33ec2ad8025251210f40988013088a0fd420b842522a230e42b9c40919d50fd67df83f50faa149441e8b68888b04b494484f509e611147558c02888b04b494484f109e613bc20d841722a2303c608849b0a1a137c7eb812e804b04b477c8cfb0ab613c42798025088a47fc3548573181d1116353812c804b04b477c8cfb0c1a004c30385c7217219543a88621025a3be467d860d0026171c3a88025088a1b743c2c4f509de309a3a8c12d1df2181c67d85c72172054432a81010832222473d87190c611b761f28c9b0812101c67745c789e213cc27791ff0d52105c21286dc8ab7171c09683e50706156c67d86071df21834008801300821d4432587850c6a1a5c38a937d0b5e10641fa4785825a15642a98cf1078e32523a8c3bf0c0e47548b288f70ab2515c691460d99f6181c823860d13b60d6c0b286308b8f0efc09683e50706156c64d84090b8d1b768a88c748d5313d427884f31d5631622e3c12d19f63be42e386a78d4e004c0528d95208d1a9e3038ef9217219540a886a7082e1202353c4270c430fd47cd85ae8b8f13d427891ff0d2230942b9c41722a1156e1df86071df208ac94481310082154469a8eab0769154648791651e8a445a00cc671121e51dc6c880188a77326c1f2803707821b7226dc27f19d5116605d89be844f15cc11392770b5635a4a19444789e213cc56a8691017626ea205c4f509e610945618c23017626ba1ffc4df031208540e843e5999a326c1f283ff193609ec66043ffa0ae329a1f2d057194e09fc6758eb102590e7e026850d239e05bc231429b873e0a6c64940f98bfa03e422343a7a54e1c1a1c7c3c104a3259c8c841b9a51a142c3834193a8f604b60c98c9b037204b4825804b19da462482c9057079a13d464f8ce9191e329c1c78cd4837304b48c4904b037241cc9de83bf079a09446468c9284a304b40dc9073277a0f341df904b0536094466b429b89ea13cc3a84251873e33520dcc12d0096413c29d93bd079a20fc0639189209615446768c8f19d633a46538cd504fa3e646608e3d197104b666681b9025a504467641b9825a09441f280310aa233b40dc8ce684a304b40c9855119da13c42778c9919a6333c353825110360a6a128c193193233b42a88cd3025a333c35384f109de094414dd27b09b50946676855119a604b466783ff1996064c64c882110be094406385c7038e1162128cced20e61544669812d199e0ffc66586a707ca13d427884ef193a0944664841718aa314c8798c5684a313d4279805905360e9c668851710d20b441648ca504a232ca1ffc3ff20350f96666812d19da50441f2405d80be017472a43e587ca04b42a88ced0ab633bc64886211942031c654803d0816337c2e381c70dc2330c35482cd172d18862a8812d19de00ec2058bad19bd156e2a88ced0ab600ec0dc455b87ca156c01e8ca7018e327a2adc551037233b226bc24f194d06e60dc8cea88b332f465241b98a9610143e584d6825b33341f28ced025a323c0188459193e156c0dc90cf1cca338c3e3849320e641543ee841719a906e61df83c3078e33540dc8ce888b3323c018855119d633b49408ce308b2102c8b98cdc8ba700c401d8c8a8373105c8ef8fbf084e1434033412d87ca04b41df85d3018a06e42adc55119da33ac64f8cdd0076119420541b98ba6237c0dc816f0836109a096c3e519da156c22c846519c6327c062812c8ab7154467583e519da185464f803b219e102c671845f9fc23372205c3e320a64c0a1f2c19319350e3e3c283e4832733b42ad8193006e102440c8ce308be064c676855b0a8a10244f8838f0c4233721c7c0370a8a10241c787cd103e102c673462189e2124c61641938ab6064c310445f832633b422f8aef2822506c9de8cce95df156c0c98ced15de2bdc310cccd27a2188257bc465193e040c13f8281194e4af46604aef95de333401b8ce308122062577c07319c529e627984ef187121c627a84f32609117e676819308be503c9de8ccc8ab71544675440b8816135a0c9c55119d6156c0c98ccd07aa33a20c9c55b19da15142798ccd079a0f5c66a8c8f032632e4125862184fe329a2adc3bf0aa200dc310855b19d6335436ec96710e1156e2ad83bf19da152c149855109ea13c427786dd282233ac66e8493081230942128c3c8dbb188401b83bf0aa233b4a6b87c720e61b742048cf119b20f6c3ee8c948dbb13bc36e8425185d1b7627a8c208c43156c1df8ced0a960a4c310855119da13d4278941119d633742498409082e3092310cced0a960a4c01b855109ea13c4a6b87cd19d6337440f840909ae105c67384931849156e1df8ced006e433c67145518dba326c75a8ced0ab633342a58551077e0a4c66e455b8ab61544310873119b918861ea83cd077e33542ad923509ea13cc310839f0742016464946218fae1f942d28efd1959154631091270dba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33a2012c12d19360f9401280b3029a33540408c9f08b647141c787ff20ca33a482e87cd0fba21c44298c8f195633ac1ed8226810304b405980f7010214340a58ce2829b04b405980f7010214340a58ce3025a0204059841701ee4a34285850d1f7e019c1dc947b077e00941f28c9b193e33ac20483888297124ca2d902281ef4a7404040db88c2339a059ccdd0166064c64d93fd0fce207c01283e51936339c64f8461080102ce01283e5193602cc64f8cdd07fa4ff43f3906501b6338c22d91c481b7326c1f283fd27fa40fc3e3808109ba142c24a80f701b633a207bc495092e02040128c9f07fe142c28683e5025a15043be9467191e0efc1e08d8119aa15d47ad80f681b7326c096855321d64d5c675827f09ad02ce0408c9b07ca04b427a84f1016633741fe8c25084a30fc55b947b2156036c62140b3825a065c05986d509d502ce0128c9f029a326a040c4f109de02040598ad91936116461e40b3825a02040a580b3004a326c27686d5193e05360ce8cc081ef125423991010e0d02ce04084ef12ae326c1f284ef01022ae420484f5158e23142798ad70296009401b838306e604b4059842f029a0efca3d83a90926328c6728cd9283a03dc128805919e20f6c64a414b89de052c64d80811eb1052e096819324aa1b7206dc5c119d5020601284f109de020406d86dd187a062410981d081b7009404081d7025a13c427785590da61744a0985ab224a064c61e4081825a51ec215802507ca13bc04080db0312052c0c68c2f0352335420f8f6d1482327c08d8b7c835302041f284ef031a2fec675853b078619ba0c6c3e50ae6326a06dc3e509e213bc61e8c13070a3192040c02507ca0e0c64d812d09e213bc0408c3d081205346518391195e13948bc86d518ca2fa4663941d0636501a040c3bf095a0f9464d812d0c261bd437884ef09c202040a68c4518921704670935f0a820a4a040c4e108560efc25684ef082e124c0bb802507ca0e0c09686130dea1bc437584ef19463364a0e825118d217e46364025804a0534096818d0c0a42e40d480db004a13d42778c270382020488481f903f6079c21184732331079e30290b90e061074240408181b613bc0d48025038217cc5ef8c2f022204b430986f103ce07843758c49045604b40c6860527da070406d84ef09ea309c85c81a9004a449438081eb0102108a0f5c12d031a181485c810301b613d42778c27123206a40c4834d038200941f2838319360ec41d983a920e20dfc5fd91b90aa6136c96941c181b613bc27a8c27025a063430290b903d60204096818d0c0a42e406d84ef035207ac27681cb189212b40e081511df22c94a108c4503da2f7a040c1ff083e0204318434d9eda04a448141eb8352036c27780251936475c7ac418d8352036c0128111193604b42778a79185e0d341be86d10d7612ac0fc84ef123213d4613847d0766063402681ea86fb044401280db035213bc617834d123213d46138a79193604b422184ed0c061a741d193ed076214e42ac81ea869b44dc2778bdf025a184c37881e703c21bac29084a5189208ae1a68ab8835313c427780db004a053461e40db993613d427880db02de06a411589b1158a02ec612422b8352036c0b78219004a1bc427a81e703c21bac0a68f9715623084614851f16e906a6115842501b600941be816f043204b47cb81a90c6219243b741a9822204b430986f103ce078437584f322fa30aca118c3b226e2f740d4437d845600941f28c9b07fa10240c98ce109ba173a115c0db02de086464d812d241a111ca31949b2142107c37d850f26fe0e7c0f5c4db194d064e1f28c9b07fa101c66f40db804a13d427880db084a053461281eb09ea13c41be8c24829b0f940a68c9a81b700941f28c9b01b605361fe8409080e33840c98cde81b7326c27880db17f2053426f8f8a829b036c2788bf9004a326c0a68f8a81b7044406d822b06fb137c097422b804a07ae097814d8f4e4e4a06dc4f103c207ac0f78a3f02b626a2012c0db004a04b47cd814d0c624f3c8fb812e829b1d64860812e81b7009409886dd0f0a009409886dd082e036c53c84ef235a2eea06dc4170836106401281310dba29e408883e5070604b4277814d241a127424f80db07da2464205822b0c92354c1be804107e9102e277891914f204b48d58d9f206e154c1facda71a6a2fea115c4ef188e04b430981e10dd64d64520414d882e009409886dd022229e4096861309e2078437584ef08f6203c23e949b0dfe07e42538c7d26b229620a5c4f309de0fd46084131a4aa04b2012c12d004a106420b8131084a10f4096850b1bea335429d855119d104c6012812d07ca326c27884f309de04c461c822b18e904c60128417083204c4096928902220f9464d861303c21bac277814b101e526c37d8f1519d610245208bbb26b2311a012c12d251200940888c9b07ca13d4277814d081611146138409025a052c407860124ae33aa222c111004a04b4944840b029a1f540a5880f08fa180492b908703fe0e7c2f2440b829a4a347df84450a1a142c205945b1b820cd2222c12d07ca326c27a84ef184e102421ecfeb19d5102e0968fbf0faa4a3419f83e51936184c37884f503ce078437584df09ba173c675840918422ac45ec8c29069b0d340d44131825a4a240988eab029b0f9464d84f509e2) (ReplayFast.packedGroup 6 0x54655d8151075a2ae20a8c94f073e10945588abb0e1e0ed454d81510caa46b4785839d0e524a844ea820b0f4229d21dac39f0cb20ed40c889d4876b0e7c31f894f041604e41cf8abb0e1e2acc9b28a8a873f0ed41cf43a3811e1664169908f21464e2a1cfcabd15722aec10d83a3157e0c4c4a7908114ea0d041cf406b862e10a4047934b29a2166473a90db21da01ac1ee439f86b23e5c55087f5156d064655e839f076a2ae4185819115350ed655d83ad929e1fe453a4191957a0e7c1888217011e210455a8abb075a420494e9443157e421c25684dd1bf22acc55b819115410ece38583b110ce1abc330887b0de636d21d8c70b109e21e4a1843ad87462af438f839f084a42fc55884ad0bb62a2c30d83a7a5460d4483c91ea87470c4c8408a75129e0d0406a85dd25462154426874d10b20e8c4ea90cd154e4a7473a84ad261d0e8e189908114ea2a2c2ee92a3109a21641a093cf095a47ac30f8ab2873f0e7c5538abb0b0e1c3c4a78a7501aa4f349e4884f0466219c4498ab529164b4454d439f95762a9c4a78a7501aa4f349e4884f109608cc433904d20fa0e7c12f8aa0873f0e8c4ea82f9073e42042c3870f06b22a2c55f82fd0c362a6c902948b15690e8e4a783a18b1a29d21cfcab9129e1c448b5882b10a22aec2c3875514e90e3e0f994d2813701047ce90a525c2026c6cf4389889a3f9c391437f8df20dac19d437d823204844ff43638232046c544434d842e05148b743378dfa1c0c2d393f685e728042e18a0a85bf40ec99142bb901e181498942a787ba157c1d6404b8096412c976406580ca3c5a14dc6ff0c9215d214ad2190a390a4e6818cf504fa33e2135cdfb08ca3b8a128c70711b64e620a7ce6317622db45e882911ec900761da91df082e004400e814f084e3efc286890880bb031402e9240805f00bc9d24249858a38fa115c2ed0401089e10c8fd683e34da4707801f04c907be04f868283d7169c9fb8e3683cf3c7c137845b1e7107867358e7083a3074436486bd03c237340f386d303823f6c1ac860711aa0a9a0f3c32905be007c9c341e186b2489a0e8c6d30382181c0e891d50a4a0d64153801f04da3f6a0e8c60717190706064819d86ba067430382a304261c641828370833b067429286070d2e448c10983051edd06a61fb80f2833b231c8ea41938d8a1ae42ac83a70c0215644638632831b004400d801d11824932001c003052905a6001877682c7000c5b8414d80060d8a0a5c0030ee503c600180f0825b000c41c410d800607c207cc0030e6503de00186f681b73f1c36a92b28103354c8ee407d86f20bca036c7150cf5017e34b9342804b017c8dc400d9f1a3a7c15d8f4a80173f2c7608e211cb500162a991b28007000c00283d1004a002c78e8cea8017000c0028571025a154c005824f0ada329c1398cac8017000c00283d10ae204b42a9859a8007000c66a40058006335403680f9033a00940a6810d19d232e46538ce31cfa327c0408ce3197239f464f83c700e20094256800b08a6028420b8005211e3c4a005c3c7006213d427884f301b6114c4178f510f8e1f443e4903f0ffa1d0482f8441087e003400585190a2e01f41f590a9060232d206dccdb01b603da086c19d194e04b407c814d021a33a467383c7029504360368cb9029a03e40128ce9078e043476d82c5055a0afc64f8cb10a363302086c02507f2101466e882d19d501b60a680f9033a00946748ca7021a338c0c98c9f00da114c040406d804a338c0c98c9f008e0f1c002815502d2058c72388f31c1a01b4655410d804a04b40868c9f008e45f40819281241e405c0a381690362005c7069401066d04361e3812d021a1184673814b8296036c90e8cea821b20bc7a887c7057241146588723021a0b5c9428caa81f303e41298c8e81f332e4647814d19d215040ce8003004a335465383d301f21fac3c3928721620afc64f8e43198103e6012800319aa03e40c68cdc833b04b44f180248327116c9fd882e81f3028473940dba5be414c1f140b38aa615c493e405d80ba46e2002c54100620e343e4905f0f9a207c3e387fd004a02bc37a84f103c207bc37584f309de0014220843f001603bc28b926128d64d3c90f8589032e1dac6ea84d904fa330a002c025008e3e74a008cbf04fa03da001c00519c604b430280f9032602cc1ce8d35029a067406d84ad2506052c0018cea81b7064c0a685d301f202cc1ce8d35053641cc3e381a90a820e3406d8c9e835303e4674419d804a011c9078103025a483430290b9073a00943de91ab002e1bec37f865104d6405c940863103620dfc36f41938326009401f800519c6327c062920e8327053407c8005004a338c674872b071e1f5c23087e5029606362d29435195905360598ccc82634a9c92d85cb1aa649da07cc0f919d603e401280af026223f207cc2570166333464780f90006151c3ee90730f8e200c202800519c6052e012845f19cd03e60598ccd0786323a001c4f509e6151c1fd83e3000640fc1d087c725f103de01280af11fa3392059c12d0abe40640124005804a04b49198ccd004a001422d8453193e020630a8ce6800b00143e390730101001627884f30166471407c8441087e0014289838d077e0f0c0128c9f191e32c40238d0b018a242c1bc40b38ffe4174040c7dd10e21cac6478cab0492)) (q (ReplayFast.packedGroup 6 0x109a21dc933087a10ec520443d826a448c0a88933148642041ac8a21229e27b221dc20f148610f4522870f026a27b489191770bba03540a890ef233a453c256843a887b290c21e83131266448c0a889ed229e28841ac84a8887b231c21e8a21088211141fa8df888830544500812f120a11041a78e3488830544482812f14761b54223443d887a1102223c93302a2032405c8d5b098e4a745204445888228841ac89330882288446386971482290c79d8ffd0b7612b4a5585dd13d911064638151148228ec2638a430692444c499443fa53e054221ec3f5087a43cc51f815127e2280451d81510e4e3cf4509443d82a228040978905068a38d436a929c887716ec83f8a2087731c648f980c88607025c3a240599c5210ea025c04b00b102d636a908080b348bc1dc851d21da415c01983d7079a0efc32c80b500aa10f402c8303058a066202cce5d1fc6402c6a280592762494a181c55726121e0c69d8e4b0f6e0564181443d9d323b847638edf1a2e4ec4421443b8bf639e40ac83fe884f241471643b9a45a503428e429b853619e2149c2931a2209fc13d8d3080cf105c2138fbf251a143428580670771102e16482c71c010a362ee87450e9a413442a828d0466096c2c085f0880743243278e8c87fb481c69a42719bc609c47a043f9a9024b721f8c7351a690f6e1588d6284a3106412841338ad600d4851402582c2009207fc12f118e498a048c0911b3e1b0407f81328073148c2978647225d00d62c88676806700d401c80328323004c00d8e5911ad025e82687b90321003604b800c84531c1c85182290cf90f06705844e820f462c08343a587e2347c1f941b1a186027c0d8837924e90dd671a9373058a0abc74543638e06195c21142e19b760b846f38eea85c309f46c3428b9c6a37fc7334043808601340b9426f9d763bf4699421f8bba03548199141051505a630381d10c69022e10b834d1e5e50da042c0850116062a0abc6d7095103c60978e2d01df0d8c96140e18a9a0542060c62f1795025e17c94811d25025616182c11cc1015604a80551a5a025c817909d2871025e02a8d2d1bd236a404a80971d39025602a824d1a59015604a80551f0a03049ea80551f0a02541278f7101823c747c38e9d212609f47b4912125b238b47c1854f07823b9a060c0551f0a093c060909301c216dc7bd40e180aa3e140608f87077e02541278e9d01c23dc41fd9249212609f47b491210782520a070c055245e3e12060c0951be2032204ac0951d3a36a4a1c809784e23bf478c409580aa093c7c24055812e3e1c04a8ef700aa030411f8e9d01c203bc6bd8f71212609f42db809f04ca3da47bd90a506520fec7168ee7249103be04a8ef7047e025ca1c40e1812a3bdc11f80c1012e01541e38f711af650e2060c0c11ef6025c04a8ef7047e16dc84940c1812e3e1c2c08071012a3bdc11f8e9d01820f74a4b809723c6424a060ce9d077e3e1c2be83cd1ee209fc1fd8edb1b52424c13e809f1ed24294132936b25b20ca415e944907b5025e04b809520ed025e04b80b581ba449a04bc5811d3a01547b883c71dfa1cc478c8f7b012e4924138826f1b523da406485cf02ae071c36982bc812f0ff41fc8da901c23e0a04ac58100e208cc12d8097012a3e1c05a8f7101ba4f4205ac0b5012e02547c392251b5232dc0608f8303d63d5205ac3bf078e4f447b840979ef6015404b87311f0d025e7bd82330b0201c404b8da91f26096a04ac59f0129025e7bd82790b6e3c6204ac3a50b0208cc038825b06ea0ddc29e856900ae087c82b8f7100620f1c3be92cf1de63e9478187c70416179c82291a105c204e406a87a1012a36a40b480c7012e38b40788720812b40fc04a80b501de4a821d2c581046601c412d837506ee14f42b4821f0ef21f3c3be90571ee10dd62018da907f6102c7b840ef8bea01641ba9073207e1c8421d83a5091603bc7c0846d08a1102e02a9018837310940dc4335a51a4ea4873945b066900ee01e8704805b00ec01c802c880f02f48b44401a63a4a6a1ffca971a9e38041388e1687cb299c60d8079138d0ede16882491f110cb66fe8e951dd10cae383832d1c1d0b9e702850881bb415c6868fd9010e07ac1fa83b708563d7468685cf24b646f42d483cd01ba0b9c29a831f06560f5472783130c663592173d18f05ce1b14366806e876f0f54195837b2122496c2e78efd1a1a3f6404381eb07ea3d740fd81f72212366c85a912306d6512448d86d31dea038c7cf8d5e83d70fd42e7947b07ca021c36581eb0c9239d446385cd0b564a9c3658e691eba0edc0fd920087eb173c1fa86d725390fd6840929d06260f921f4c08f211d0f9667985ce87c7285c50e864314a908d653589f9220628aa061c20f018503ae06a80eb21f2177a0b1c16f085d038696c8f1d28f6147403740c1812a4fcc3e8874301821f1c81f90450a8200dc203856900ae3c0c9789285046a3bcc7d2870f01c204e431f85dd02c612242d183e887b7027c1cd924f20fe09921e8d34d0ca50f0e19482bc87830ca490d437d8c3e3982002c66b0b5e00121b1c36306fa274a1dac13b26290eb61eb9090874344fc281439f898a28ea0c8c17b04be221a0a8c39f02a22ad432c819113aa2a2c4a7820b15761c3c9b38ab282a3253c0a88aa7073e0eb44ea83a115750eb61cf86590321) (ReplayFast.packedGroup 6 0x89402580e101560e52213c2790876120426d8135084d136e240871704f2054419b8bf5084a086485f89a7289630847cb84ad01ae30b40be8add0682068a240c27902a210ec8ec85cf247618c499e83111f2109e624082790eb247642e78ff9186a0d5c5bb8631267a0d447db427986261c748918278890330bc61881130ff2269a21dcc310902269c089843b16b6068c0a88359229e2f6a21dc1130bba269c06a8c3523b23fe48cf8151087605bc617448185f2269c26d8c3309ca2ee42408b7689cb0cdc5fa864b02264d2c3fc8c2e89b70e7c1808b76866f269c98f8c31022603542ee84db073e0fbc18881512102453c8cf833689b7044c06a8c31263e43342c687450e9a30cc8268855062641f4840825f10de0cde5ed8359186902ae0a8842721fe04bc30840a3814602ac2114275866e09d46df44d9a472423c9cf44d786020152231c71d08c50cde13a8a148263154c09883370b32494436291dc8977116481341ab899a06aa229c61f236110f6a0c884a87df05bc21e43c19d764a5473641418d321a7431240ad82e646248408217069a4a7438f9443044a05cc12b816f015a0d646e48429071e360400b8f2f251605c40a08b9f09d61a841f784ab1e4649a422680f3057a0f040a884531a2902b66e4842902e60e3c6c080171e5e4a2c1a0816f02e205045cf8ddd015a0fbc20c89211c3213ac36a9189057a3bfc5ae4497924a09fc7a941bfa4da46e40df91e88927352c7b444878a3a0f7a23bd2b71c5911b626a890c81c31c7410b83a2817f038405f845283432e540d08978821f014c087445fa22211844c787f917910af615e845f058e11b2230cb5707bd0cd624b8e1c84f33f7c7fc4225844a05bc0218279267e09348624279a2be089610d871f0a1e420487490812886418410d871f0a1e0934127833527a209e423b82250a3a0f043ac835908c23e2c71280551eea372a23bcd3500ce03ca1e0c51d1e56127c9758c0a844b089436a847684f30cd49e8824f04361c7c287822521020f0413c8477a10e498c2b0846391a21a021e0c33527a2086c38f850f21021b5413c4107820e0f0219ad05706690fc649f8943125e07b44944335884a093c126821b0e3e143c8409061288608b41ee84630a3a09e41f883350926137c77f846084f3093c28e824d21024184a21839f264e121c7168e61242e4cf413c875906b211849df8e1508ed121e1cf94430e3e24140a887591fbe3fe4975811b0ec5118e2d99472866b0cd41d2446183ba110ea259326885b058c1ff84611ac1105e6a682c91aed074e3fc869f0225062610981890dd206f40e9430381aa0c0c8b14227a11e431411343b589761bb41da43f19bae35548148e950ac50f2e3188f6484e3049c64b41bd837a049c023846303fe395a133c42b226210ba0d9cff1218e14120c7c19d0c610636a4083db124a0ac44914163831e09c4139827f1b15053e8da912a824f0c44093412984961792093c18d02c6084409384a9011e4f2c12d823d248e148c81883dc824f06340b18127025205bc10881b31182053c13393cb04b60ef6878823c829f049c0948211036623040b7814f04cf023c216414f86ae072c0c68b5b090e18c40b1812704224f2c420825b235e08f492383f10a5e0f7456d814e831b2d6c243863102c6049c0948211018e459c82b85230a4a149c1de81cb03660d5c0c688c11d1a099c12693cb218a21040568adb10ea0f2c0a743bda2ce149c2919057018e2d6c0b1812702de08442548371049a21041f486f907ba41d40ea83bd082e110a201c40305e9121e4c3941f03661c740b18127025205bc108909700720e8c4608487085b10b46cf44bf8abe40c2243c1b31b36391211ecd9b1f5608f21f8c3bf10820fc20b1cb5b02c61664108808f04aa05d40938129211e230412793cb0b2e121c9ba84bf0142400c7ed44bf8c6204a40b78017119207240e38c7f1d023b72243c211211e063409381291182027c24384bf03963aea25fc2111c5614b446944a5a37636da24fd2d500a90a666bc82991b251276a40853281ff03fc8c1449b8286371a24cc6471fa9125e04a8622815316bc054403d81460992017c03d005d125600f91e0891707cc80644898c1243d2240c2fb073d11f62a9856c88f708945af4413897e104a052c0a51b7111ce2a98c3687870f0c167432ba1120bac195446d85620b246f6445f9cc23d9415782bc877b085c1de817488b30d9c1edc53729020f6c6bb4453817225d205fc0bf01c1114605e80bf12b5111e0f38fa883571ecc8df81e50356209a222d10d1d4e1dd2042c085211d10ee2ee82dd295602bc2568e2a87631c348b5439f8762290421d8a47073e0ec4520843b148e290c49990fd140111061aa8209099a17046f586ef29110ec621e8151076228bc21d8a471486109451c89330bb6035c8cf443d93da24cc21d8a4714860ec451784251472176c951884d10b2212c82685c10e3e28ec385910320fa288412e811d1fbe28fc189933d27d50ec621d8a4714860ec41898933210227b42ee80d52206467c510835702a10ec6220843b148e290c2e08a3b0e16291430c8587076210f443381510cbe134c37686f326bd110621d8a4706a2280221eca43148a161c21d8a471476186438f85c10e160ec41d9886705f248147ef8a3d27724a4a213c151025e))) (q (q (ReplayFast.packedGroup 6 0x19c412a80cd1b1a189c97e8228819b164412385990cd609542a980cd21363fb48e181f902923a3c5b48a5e819b09547b5803513ba29840958591049e154c49e816314ca18a46b480cd015a03fc0918a091d1e1dfc8e68e3482c744f44fa40c38bba03540614123a6e2046408d8a92806b093c12a90d50246058c1ea803526a50f56091816307aa50ec3498d5287ab058c091801708e64304217416384ae048c12384f727c23be42c8866b0ce20954862908f024e005c2a98217095200241af869b248a1e02091c3d502c6125412a859904ae211c8be821707d2164c0988127002e154c86185b7268a148c8be81270a5e4a7402584b71f92048c6ed452f824e421c43184ea8a47042c84392010a160dc20b1c5990c6212542cc825704aa0fa400b85530b26211c8be90c50262085c09390b50e32033484390bf094e3bc425b81628a37049c7239016892b09546e443a19cda0e6c75d43239cda486c75d429381920a4a143c0c91d7504ee363863081cb3c7c71a402d805a37ca01ac0171ad200d42f08428815b02b407080e503ba0e5414383a1064604bc0ee871d01562b345c98117062638b417d8bbf0226177406a813b104641f411992cd03ea0dc412f8be106b2467c636413b972604bc56681dd022e0c4c71682fb177e044c06a83650c96318c09d879b0f3e1d7c086817b02fa2f8463284950a3616643ed926923fe44dc7f284ec8a37318c09d942f180d0e8607280ad025e0a1c07081dd072a02ac1d08acd1726045c1898e2d05f62efc2728fe7180e08cc089807924610e8607080e5050e02b40ee839501561c4c8b5917702250c5617d83131c590a1e08980e501c202ac4a989b30a36012a072c0e501561c741898fdf2246044c4c991031371039619180e101561c741898fdf2246044c5f0910318d9038605680ab01c2039414389b902261c741d08c0d084a4a7402588b518ae12b46338491062a2f9a1d0c0d503ba1c748668745209a41f41898fdf1efd0a1e14380ab015a0e8228fc7c310aa47b21d0c04b03ba082c05e88ad02250a1e072871d050e264c18ac3131fbd0a1e28c80aa81cb038405681dd015603948a5820b050e1c2c18a83a115521094560804b0933176c1d1c0d70ed50e8605580ad03ba03840728287229601e410591b702250c5605580ad03ba03840728287062a452a143cad3022e2e5a072c0ad025e03840ee8313210238b41a0828715a62e5c4dc820505f62f0c32581132696035405c80e518190c5624c8112850f02b409780e1015617042e780c928963572070c31300961d64056812f01560324a2580e12296170ca218d5c81c307743ac821b009642d41a083592896038410280c9025e044c06a80e90e8e1e542e19145050e01545b082ad04920b140e88d5081c3254c551820b228a044a056c0ad074205bc4a9831501c2012a18ac0ad074205bca0f8315042e1c741d18ad287430e849d08165283e0d04055851f17ce2f844c9911d0992012a28fc3a1274202ac0899103210514668818112874302b44a98acd064702ac0d0c7f9022502b61d0941f068202ac05681130a32533c4c380ab0a3e06843fc89930646262228fc9b3229e2f8228dc5dd11c514660cb941f068231b44dc91e7222502b6089941f279e4b642568315044a261c1d081970682512c0568111035a1db43a58519299e1b5426e8b5d235e116228cc9b9040e458a1d0c197283e0c5410b871d07420e8e1d181128933472c02543a3815617049e78f35095a261c1a085dd10de0e8c68d884d0d0a1a2442c84990d6e184c4ec851d23fa136412b922f0c8a076c0b990c50c6e39444cf909518090e8605581130bba0e84a6289b2874311040554303825e0f6a055c28501560c0c1d093cf019212b418b8acf172a0d3c4da80b9040e044c8b187470ed2144e056811103590e861428acf172a0d3c18180ab136a02e41038a4d1f760e8427782fb1782192c089934b01aa3024072c07901ca1d243a3875f0ed247940d243a1862602aa181cc69050a2b3c4da80b9040e012c26583a1022502ae1428acf015631bc35189b50172081c181811322c61d1c42c8b95253a12b48ec91c086070a1456789b5035631a2055cc7118de0a14567804b06060a145678b95069e29340978fbb0155061609381848a1f41fc1ac842721690c0e5ca834f136a02ec10381a306b2044c1818be28a13083c971910f188113ce264903c850b26d402580bd022603542798c71050a29340b78c69041e13d2142c04b136a044c05e820b22c6012c2798c71136a02f408980d5041613d463486750e3e47643a487470f5e1e54142825d04be2f8c7ef8f0f060a0c4c1478bc10e4a31ba27ac70d09924722279c113136a1d644638c69259631ba278d08511e913be0978fbb1c5913962cc83132859115e6d7845689b7049c82344818b9e064c0644477837a38cc07e443b8ad241aa213c4271cd2173c189948d0875109e213912688770c4c1828311224e3abc217821b04a6092c1b3831f0b5a042457e8759019204bc3cc442781ba39a21edc3531c810e5676c88f127a50cde09394d484f31c546b894bc81c34f3c10c816f0e2a0c54a0f94cf044a418454786d527c602f474b83da81570c0423b404b986209e40a8804b185e110461a843b026a0152025c27908760cdc5fa84270b320324a2583132892) (ReplayFast.packedGroup 6 0x1b600b806c8a9b005c945418b802e062a2a3c0172275150e00b857e8a77005c4814539802e1a6a29bc017268914d600b8d8881db005c0764533802e2382297c01711b914b600b88da8a47005c4684509802e233a277c017119912fe00b85e283b3005c0ec4497802e22f222fc0170a71114e0f68bec87ab0d5c8128fde87130e2402542118b86012a086c361021907361088900828338c40a081cc86e70dcc83188d883fb249424b81fc8717048460643078a8614f47594259817a13d20d4c12f07a90596263811281ff090c7c8407580ea015403a80ff02ca2dbc0d48a3305f60bc45d94211800a380a0d4c0ff02ca1c6c03a80ab279e086414a941f044a06a48308211183a137436a86d704b20a02108c16502de2aac4d08207226a117c58d4165982e05941088c1700ea28cc27780ff0e3a01d405591231fbe2dbc1838c1c8423305c108838b155628cc2298c1d097e2f4c5b7817b0156131c7a788bf068a1b943b387b922aa2c6a25fcaab14660d645b7834f0801114e51980ab07161e24413876916de2aac51980ab06a6125489a89a0871728cc07f80750156225c60e871d1fbe2dbc183c45317a5084660b8165842202ac07f8d97183a13140b28bd30d162684107941f06824e5c5b74211982e2dbc0558aab024203fca0f834101562aac26389a1041e44d458d81ad01aa1d9c3b48097104e2f4c98b94cf183906a638e889881ff08445558c1b00ea02ac07f830721020d040d48a331342081c5b782fd17662c6c06a838b1f662f4c5fe80970ece3cc21c5cc1b16de02ac1088aab024230749948bfc835303fc0d48c1a860f03fc60d8307035228ca183cc1716de26840558c1b04222aac40e88270ed2131c07f812105fa22a45d98bd31f6630741a991350359084603a821122463072108c0ab183608440b78c1713420c1c1a088ff0d160d5c5e9430780ea12a2108cc1b146603fc0d4c30116dd03fe02a807586ce12fc5558b6f05f202ac03a816f0422268460b820f283e0c1c60d8bb30c3a407c31f8c1d0cc621aca01872d296e305203ac07501562dbc519811b097e2aac21380ff183a0c4c4d0820b0156306c92e8305176503fe85586e080eb12fc555807516de06a40ce90e506862f4a03aca3304a612fc555821304aa02ac5b7811b084e38d47d681bd1f9a396407f807503530c4c318407593421a8ca018d2f1f5e3e540d48075071512fe5b7834f097d136e8c18631216e09b225fcb6f032e02ac0908e35062204ba1add0e506b60674370449589a64cba0d8c00504b5011e02381b088fb085c296447b865207c2239c1d10c610a2e14586e308b6400209dc13b230611ea230c0bb1745117e8b187470ed202ac1aa84d3035a04845b742ef847e0bba1ecc11f022a03440698092876f049c0b94399913e43621bad3ab12fd0ad61ba91cd1c5a0b2c15a8e88872f0edc7164295862e0e5c2cc8294872f0a5425f851c852b0a5428e8fcd0abe0e640b942958aaa0e5c0b983d9052904360bd810c84d709ac75e43efa616437a1eac0ef1c690b8e17194368247048c52543b9849651fa033c3bf00ce34d21c4d1c7073d0df612e8fda86f7440c51343798bb6177459942f19e9a192c00291fc857709fc7fd90e91d750a069d38dd904fe3b52114c0790a11085617d889483d7136c4ed41d7898a187c9908788808b01148dc41cd8f5a3a8a0b4c22d04fe38c40a0c2c5055a389a04ac11b06f901160b3804102d6005c84c841b28b9009e8c38027008a096a03ec09500fa0504097924d1cb2013c82b83790b6a3c6c1bd80528283025403e9057012a0b3c03e814102d23aec0379126828305a41ef837b0772412c3b1849e812b085c25481d7011e049c862933f239e3bc40098f1a80fb02540b49081025e493472c91f30df605040e6807d008e3c6a0e6ce59025e07340818723211a16d469941cda7ca3e9c76a82bf08bd050604a80c7009a1e949078fa7274e0a046ec4095a31a015404a8eff02d2075c0a0823f042905068c680551dfe0734975809502d20f7c0eb90810452160412381eb028108a613e9192842b420422f81eb8712232a0ebcdc9095107360059081033f07ac21741698a3a058e18985990951052677f80ac828344444c78461100a2f22098ce9105623b8a095c62d016714c4301812a800b02cc00286308257181c96040b3802e001405982550aa604ac1ac90b5210207cc0fb842b102e42bc30385b71c5d04ae00280b302561b5494e842b02624da40518264826309541278131224603247ed412b849e04c4191410f8b7e1324794403583ae00760cf8150800b001412782570b3204c412a8553006a04ac90b801d015a4a74840940d0daa05a431a8605019b1d843b140358b3200d4097842f04aa47ec8748f6a80a739b47ce8fda800b001427f801d8b3210ba002c599019a10bc830801d000a166421440058b2204c43388035002e0e7c9178053021610640024053806a1b54917839f0262095427581411aa61064079401d8b3204c43358671006a154c80383ef23f608540b490e90376073402980170039014e916944d01e500761278599245a095c02982550cd6091c1788591026200d4087847d003a107c8ca8c730401043e916866b0ce2154c15d93c3021e0804964825101e503360668255210104ae12a8054819b164412781310cd6)) (q (ReplayFast.packedGroup 6 0x18c9c4402b805618a431582ab097e0e04214402b81b218ac31482ab097e137487380eb015a00ac08d88c7025e1b4436a87150cb2042412a830d1cbe3974726853d06ee167c21483bf0a1a029c0838fa31c46394c12082230bfa465c70441098c5218ac15580d9097e1c0c9a5842881b303ac056802b0236231c097839501b204241a183150c5218ac15584bf118e1b542568179154a2a7409b92b1029505e62818825105641343a5817915922a0454f90f70466052a0bcd02d0ff247d453b414b86123a1c96640d981d618a431582ab097e231c06c834f12a1036601588c7072a03ac15585d5095a05f40d38361068a25644a2895702f2140c06c8713063a20c420a905b02960e744aa894906124e520d3c34f129505f601588c701d612b409b825d069e05e61ca894509e2255a09bc6bb0daa18a457e8339215e0a7c18481f3263500ae07586290c560aac25f85d5095a231c0158927125224d449f8345125e04dc49e8ed90a063aa4412904d04ee23d209bc935118e452c09786d509ba0e7c1548f49127500ae36a94cd0c5218ac15584bf0baa12b44638659021227744ef89cd13ae083c38988f9254a201406a802a82130d3c07540f9a16a41f40f9917e81d718a431582ab097e175425688c70cb203ac4e7892b14162794501820701aa03e45048713100e23e4952802b9d52105429e802a81f324ac26e839f140e118487c917081d718a431582ab097e1b5425688c701f2251c54a8a6d151a082c0848a9309ba0544548849107c22a1c07593b700f20974544845b15f9042646387f9128d03e6463812f0c5218ac15584bf015a046407c842b12ee13744ba90e71e9225ea07cc205015a0464314862b055612fc25682a509ba042406a80f9170e2dd40be80bb225a069a07cc62b0c520aac25f80ad0232137408482f301aa0d9410287030d761b5425688c70c2605e45bd80f9017e03a207cc17d040a04643a487451022202c3f9881501f211a495083b5026e10c41ce848316f105e620984610e8a1d1c826876920fa069c12e817902f60cf45b142f397162dfc2098b9c854b08140568119095a0a945d08503104e20ac3b4874b10ed0a963158629055612fc10280ad0daa12b42408b8915e60d2405c8b6522c61d1482687f3101a205483e92a104ba0e743a984d115fa2e6c8a883b5173104265788aed08262baa053c109054a4b148c580a685571aec3398055118e1b54a0f812f0e2a1aec339862b1b9a1b4431482ab283e0a1c7da80bf1bee377c99382f289030464160c0b90e263502155c2c1057e0aac71188b11bf507e60f981f903f605c4708908e88eb0efc2ba888c829f05140a741b38e2206ca1b1cf2f06c511966928f1888c3081c230445f8a9637ba0ebc11b03ad116e186926e88af1c342794129884e04a2228c1bd202d009e01392628313137c0c4405f8802017a223c1271a4d0d6e200835a872b05541ca441188020d7438c87d288031d6401a43f586a21ad21f3c08701e5000e320800282b7082c0ad43ab8fb20af21d4c1012071094612887c4870f055420043638936153204bc349012d04ce38081328123010404840198032459216dc07905b50c7e1ff846503f90c3e983918b27810bbea4e94b4833f12d48894157884e055a098c055093a04c2071c3870ace35f2043c087006903761fa8034810f109ca21403782de26ac0b840358b9e00d4213842f1cea0c3c89180c9006e01be05f809907bd00de187842f010e4a9c01a842724b639d40378f370e620c7c0cf842b006e026406e80e31bca1fec6d582c90f4a356a06ec4270a4214bc2f9888303f207ec22c82ef06c502669d78da8806f0c3c2178087006a109c92d8e75063e117c2ce8731085610440cf8efd01ba064c02a842707520efc1d5865d0a523f4c7f78f3f006e150404c940907cd0eae565944a87533e0c9b69004861f10bc01a8427010e4a9c398831f033e10ac06e824f048e38ec0fd91231e8e4424064830f075212dc0068e8d08ae512a1d4c427006a067c2178087254e10ac39891231c7607ec88480c9061e093c25b87fa861f02fc6af8dda832711440a880b91359037606e842e806b10bc2ac8475000a109c2e7925528f60c7c2e5848103261b4ca46945f01ba4c3418792230a5200d2187c4b707550bde1248f77059237ca145c2f70486419a142c29507b9079e8a98e2c83c3085c188808f108107164c881c506ce01520e2c9cb05fa260a01dc73d1ef2460c3369080805f1d64064402d807600bc01641c187da10aa018c03100f7070487280c8806309543098367015e109c064927913c606f43ac88c7033a094c2a884ad246607142708ec3004e1524187873d085642ac1df942b0752454412181351a1e1e340f0803107be01ec0558b9116c225e45c98737022501ee072828b08b601ec2e184471b4101ee5d0878b12fd00c60728057006235b403d828502361cfa03dc0310822170c2a9926100f636840f38fa08aa7154c77287b1019e44522a9c45d0416154c5a5914517d911764fa8a5908ba289a2a9c70f041645a40898b0102364d622a8c551084e0d9c79280c9037a47c43ac855308460ea4217455381920d9c1b781890ead154606487590855009e4639182802f005c0134463802e118a042c017010904ce00b813284a3005c128454f802e247a00cc0170031) (ReplayFast.packedGroup 6 0x9ac025417d849a002c8c984868017015406e83bf02fa127c1eb8249031619747e98b8104fe3b6c0058eff1eea0fec7f08fee831709240c5417d80aa092406e83bf07ae05f40c5ced117023f3a0bed38d0492458497d822f0a2e09143c18e0724e23c220bcc2bd078616820bac18b067d05ae57989f505f62c020b0c93f12fe0bec4c6415f95c602e44e3414d83ce39720a5ce79058a0ffa0a1d2471c9d02a6054803b029502a61ae84110e32084c2008d2122da050c0549399039e111c72c414b88020d748ba8f2508221c641098757015207520a1c40106ba1c642088d211ef104ee2e0893e825b2ba44be40f1842202aa031c9a501e228dc0318c19163e0c44840834102de2abc05c871f0b9e2dcc0968c0d1cc618c411281211cc219fc0fe847b08b104b64d280d500c630640788a3702de2abc10393cf095a03a43a38769071606b2078c0631832055407882f916e64d1c18082f1183d03c60aa806318321c7c0968bd702763f7c078413b96e626941058075060a0c4c5db8c1f205618fc09c9365181904b658f8b73134a035403a85dd06ca082c02a830506262edc60f902b0c7e0a4441b814d0f360c840964063963e26943fc807480771b54368806309ba0e4409d85e500c6137436386d50075018e0a1842f085600143638017230623dc03182531b4d050e36a813b0d8e47cc3688286827704dc00b813a826f106409b8dc080c7157c82481d900c504de26e842a82573c344e540c194d20304644410b8a6e14d429883d0821309242058eee820f187498041038192377a034cd3d00d208ac8c340ed8256363a06ccd052532403a067cea11f1e09fc6d640c585a238b2022ceff009500de1888009885200dc81a8111043205bc8628175211e089c0a1804502a20024062922f2426033c38d93cf075212b406c80ed175e30044ce82070fbe2f3c00293e90ad6108c19d9173049e3e2c22c40ed9ee634ac00294810562093c1e440d9a426021c06c40cfa426021ca2c92c5019e03665bf8b6b26c2076a067c4f70b02033c03a8baf18022ffca0a835305fa3cac1d940cfa4263dcc12783f8818b00240b7804502a200dc113908f043205d42149035277a012c062871b0752033c34090a31a6a157403a8c01133a2dac3858207114a2f3c2db833e818b18c499e8d49175e2ffc5b582fd1f1100260228219006e05d40a190c5001240d40b78f9721824ef480b91cf0f76031407580d9009637641fe8f8a81d7005c28e40c5818a005c9e240c58096021c1404045843200dc8628009044e40d40b780450e360a541d480c51f2e005c80b91cf0f7602b46ec93e51daa520405f40c5843200dc81a80450e36033c14a90c50012021c0b79017018a34d495d8f2b1bbd0316022871b018a14c429380050a9d031610c803702de01149e784eb206a1c6c067842921723f042994045a77a086401b90c50012089c81a816f008a1c5c7cb90171b62004c06283e681b3421c25440c5a7324b5c1fb4045a53a086401b8175218a00241139035008a142c0438429044a4204843906107ce4ad420c8f7325ba076c84494810ec501162858219006e43140048227085205bc11290810682421c83083e7083242247c58087097646046ef403781b2367c062816b010e00dc9e790c10852106c07693bd0c62042c22a804a806f03646cf80c5277a10a401b841b07cd00de06c8d9f049a08640b7816b02c200dc214841f113a040c9de8087018a012c022828109d6007c00b86d509b6179206cc16b0e3e07e485f40459b3e011421486f901da142c25340459b3e06d410c8d81049a095c7cb8429008a03b425586ff2146173c3188565048a150a067c4d90ae215e434040a78172377a052c5910c8e1a02036c3d91a81018e009825080c317047d740518b0e1c3c028885710da199c9cd40518e9e1d9486681e902bd0136067949e809301c40b9403fa08202fa01cc011003622ec10c84ee805b005c036402b847e3f6a00ec31f1ac1006600b8019084e34846b8925e8033005c0438278802f0014015862b003a512400b8313007217da00bc3130032005c34a929d0c5218aca2f846303824c3200bd449003a1c5401690690022004c00a83132146005a016c313007e00ac00e802d010e152400c907f2892489c056865928be01549e18ed70ec2350c3da403f918e04bc01f86ff16a900fe00e802b118e04bc18b81b100324f3c01a88810e2a1b7c0e890d3230d0076315904300560064056801500a20134024801d0da60ee4324866d24d205cc6a19015073d0076024804d00a200644638087202a0072015c02b04a60182015c00504a6021c314862b225e148c85188c7005600fc34187e30b7100ae91b824d0c5218ac897864b0032021c8ba945f015a231c015808f025e0d641b49445085900ae35f80198c5200ac031801924c9018e01585b100c21b5446380c9025101860028d0880571aec6a987151b9a18ac03187070c8e018436880630d7619cc6a987150e0e1924052802b0daa231c0d8905713c60f740538da7085613741d240a79b66456c21f40a58c561aec38a87070a4619246e680630056231c36a91890da2023c0539189087e10ac0648db309ba143405283f2814f1094273843f01920fb46d9406380561aec36a88c70e2a10a42848d53281a1c1c3248063283e06a2031c475111a)))) (q (q (q (ReplayFast.packedGroup 6 0x20a437988670cc60be4891919914da12d4578406f807201cc877820f0e2645dc0378aea80e725d4037c03900e601bc007c713041e43bca558f29017a40f44148825104e20c48bb86f30dde176c2ec85d729621ee440a87950fda07940f480d101a6001c206840f06ee0f1c2a080ad014a123c1f58dd10fd61fa40408779052e05fc00785fe814b0ddc05283eb1ba240fc3f487c70ef210e41c640ad843a088414140a583361f1c1c68437086a3c02007c541078e0ddc05287870102499c14182210636003c05683eb0fce40fc42487c708be399407d40ad891e066c42d845e814b1fac43083eb08be123a040c7930f0e098c933828280e700e438985c100e6083c04090ef223a52ac79483ef104e45dc1a585d90bae14fc3ca87ed15d602f422b82590e72103c068800706ee0f1c052828311f618647a840a58442098c3c8878f0f9e20d430b838c81031a8c7404073807225d426485c100df1ec42ee895e80d700e41a0806b032e01bc220807313063a94889407380e625d41ac807312e601bc035819700723d7c2224073807201ac1a0806f2226131c0d0406f80d600e457a897f01aa065c1ba82090356458c5d4874506b2025c5b3406b80d625fc01c8367152a448c5d4834106ae2d9c345888f16fd01ae1b3806f00d6251c891898280d701bc01c871300d60d9c039912315f2177406a876b170501ce0378a9906b22a1c03580bf228a29b2037c34100721a8c037911d1d4a0d5c01c834100de46a428c8b6080df01ac01c83410b82251c1ab89730d1642cc4bc406b86ce00e4107897f128e448c1ab8983002a257a02cc08f076d00e6579803900d62e9402c82f9174225f42ee80d510de440c8cf884b16ca2a4c82691f3030e41f437c917e80732e840358ba50b821c2c4be803916ca0d5c549812d040e45a45794039974201ac01c8ba480d72bcc4be805905f2448c5498207025a2e848b191450e8a2d9475b8067a09a1a5c07c405980b201545d0897d06ce0c441898a0907be2bcc105870f241645a442580af209a457409440599742170c5be4045a49a46e201fd223036100e68818af280670d5ca104029840e043200fcf3d000a512200dc3571fbe4dd493c8128802b440c4b940098626089400440118ec249a482040098e3e0c4c10d929d2102196400e92d91e6a0bc40528009002a1a04851825b0a3a050c3009187271608f4008801b0376077c8749049005234d41ee85491f163cac99380551aea05043da401586264a7417890811e6a073400e922f000a47f4322801521721c8c15e876325d602b200ad29d06261c7c0028599085200242ca854f210248bc0e681490396007401c84eb240e3f02004d29d003a0c4c10d871f04ae1474340860128aa029417890811e6a4b640e680e1007e10945988009263249a401981cb019a3fea004c015003e49b424b800902e100fe070929d003a0c4c28e871f0d021804a2a8d0904360bc48408f35039a0c3c03590e91ff61d8c3b0943723164222019c5490a3a196444e931900aa00cc7fd876128fa46043da8d1502aa0aea00ed29d003a03740ab401da53a007430a84dd0eb2011401f86d500b2019c03782571bbe512c9d387bb206a47ba037c0eb093e064c6ef4067807e4a7400e831121d1011601f929d01e2007430a84dd0a1a1c5c3ac86c30daa011402c82810f7642f427d8067028e1e747ed4067a3de007202cc01d23de4a7400e91890eb214340278f1106ce13ba022d0e9049609349a4403fa53a007430a8ebb04960892017c0c91aa9007694e8067016a0164037806700e64a740228257245e007404384dd0e2e1d6477f93911c2600bc6aa839f264e089401f405980ce01cc037929d008a095c917801d010e137428687170eb21bfc38180811dfe1224a308e7728b601dc6aa805880e7019c94e804504ae00743ac908103ba4b64221406fa53a011412b801d0eb20e248a5806700de42040ee92d9017a4c9a037c045245e01bc0028efe80df01149178759003a3eec1c4808700de170c975406f802e4882033c255008b007494e84dd0e2e1d640228135071203bc0339189072601cc82c940d0a4e004400a844f0d1a03bc7dd8087073a0a6c0d3858709c64002033c01d008a1d6409a80ef071201bc01783e7253a094c0334135810e01bc017824b033101be00e806f01d604d41ef8e2d253a1d64840822525b2064c36a82491a9904d600e806f253a02d40a6406fa53a03ac3ac83892296069c84092d9017a1b5404c4045808a4204022929d0daa03ac212850d0e2e1d64112835925b201bc68c82bc808b04d4022875906ce021c0dc81a8808b0d9c3ac9057019209ba00ec045011e011469f929d0852011412b824d2312068c00e86cf0daa137428687170eb2112477f804b026e05c407581450aba4f1c92582bd07be2a3c4bc80bb013104de1b381a2808b07040d1401d803a09341258172803b06d494e81370e06068c36a80870a1a4b640e08f5b235601143ce83e7003a012a022d29d03461b5426e850d03fe112c1f3804483830d9c0b941b9a53a00ec09b8d21037106d68c48202835303241f34037806e04ba0d3d2ab07bd062e0ff82e280b31d64097839f1bf2093c02c417d8c624cd4808400b849a002c76f83d7049a002c06e851d00aa05f417b8b590212062c2048405065a4b6420b418b849a) (ReplayFast.packedGroup 6 0x41ec52e400f94d600745314007815202f400780a9041e170c16e80b513f6225c46389f9000e1d6c4f540078152170c16e800f016a27ec46389f922460c144f3863f002a225c45388a30e260efc20889f3096248f481e94b11052034406980070f5e04f404940b58152132487e8014801f170c00740ad805e0052007c0a9017a02a405684cb257e444c1a7800e815b02a416e89cc815302a400e89430062249c1cf8009128200548a59328815300d40188927127e452c097839f01924ba2052d14b253500c6054871d015a10444a18031127a0c4c7ef80a507e102b605480ad118e250a056c13b12760054056861f126d02b6018893d09661a2449f871329661ab2054c015006224f44a0802f126d0296262893680630294004801d0c6224dc00a89431282186c49f85cf073e16fc267901109be24ec45b8030814b002400e80151286250430d80a5127e24c42c39446814b00744a1868b125e1a2449d803386ae0622018c425126900be30e8659005e00c40668033014a113401d82af112e0f2a019c0cd00621c4430e8659015224e4496898f1fe221ac43288130f5610cc8d1893b051e00cc97340a98c3a02a405a80ad10520bf443390ca815300c432c83e301ee0332052c0cd005e196418281112246015431893ef20ae438a018c06b0c3a02a4018892713be4f7c414886700963aac4e8403181520384079828b005e044405f80a901c203cc05280f70c7211fc06d8031224503de44b86a5073d029601781110c3a3d9408382b925ce225c27f8035264620a4433804b0cc602941ae90571d5903ce75582a305421934a3a40e1817e13fc01a90e5033a37e2054c0bf019a02a41ad8d7321c902a605f80cd08621044070820f0152296c51484af1d922eac28240e18e2224bc49d8181095e1a3c2478815223d02a644b87110c3a083c9ec93df0eb616142c18829104a20ac4058867102a2144025866301521bb4379863b095e123c24685ef08ce3b240f2859f11560dcca5840cd805e01ac49381d313bd02fe30e84ff017e02d441488670096099c05640bf928602fc4138859264a0e7a05fc943098a529a05ac20f27be4c5c53440ad925a286c50f84c521f900be01780b5128602b430e8711127e140405dc827105621644289468816b1874056820f0a0a20a4433804b0176286c017880b08d210c432c86311cc204bc80481cb1d5602ec10780ad0cb200bc318861d016a294a05dc0bb0c3a1964017863109fe00d480785bf073d02ee30e80ad041e1414414880b08d210c4433804b0cb200bc3188e61025e287c80481cb1d56295c05ac1b305f201f2056c02f098a250c53487f913f500be01784c3073d02a68918411060a2862017c4ff006a1c4430e85011052202c433846b00960e0c0178e61025e225c331803b014b19942c0865914360f8c837871906ba448c508824b22da090c1d784a0805f196430e87110a0220a4405846b08d210c41c1802e80770c1402a402f89fe00d41cf80a5025e00bc01d8e5a814b0e7c44b819d09f2029405480350db2355436a89e31f4502961cf9183006a39641fb80f3039211dc28a406b8242131c40e88270ed220ac3a5806b10ee24a42ee88e3073d01ae43b893e80970bf48654039832e005400e8009062218c40978039009607743349296809700e40cb8311025e002400e8631040e005403c81171cc2187430d8ecf1cc61c3c212933d0932315a01cc197062204bc004801d0c6200540d38e61007201e47318425060a005400e80090c62065c09781a71cc200e410382f9267a02ec0258c5f179a04e40ae8ba2809700541b383da80734fd40ee4015816a02ac05a8039014a10945c285db002a035c00e9185009600241ef806b0e121dac8ce820b151e05bc50240a5816a00e400483df002a2db405280ad03b9029601c800907be01ac38480b5002a05bc5478113040e0292035c06b016b00e400483df002a0074070870f017e02d421280cd15322e0c5c78207093102d605a80cd8072002499a80cc816b02fc01c80e1003a018c05a8a98817f00e40b780e100120f7c00e80f7010e10943b180bf141e1ac41cf8a03099e22dc0be84df140d02fe01c801d0ec600e400483df002a082c070870f003a18c407c8619017e4cf207cc087201d03de01c8009003a18c42e780f71cc63cac80740f7807200742e7816f01c2002431883df0e3e161c07b8a0f29c21ac480982551fbe27f488189e481ef038401c8009003a18c41ef80150b1a2be499a85c1201d038601c8009003a2ea499a80e081e3133c0be40e180720024066c01d0c62173c3b1900e817f101c57c40b5802a081c01c800907be007457c80b9279a222c8b140ad8b1a044a052c5c1017245a2037c495015501ae01c801d172d005601c800907be0294037897f007200744c1895f0bba00542e092a306ae21340358946814b0f7c1a0806f80de0d944af406f807242044bf801d13061c2c182895f12e2177443780150c7e214401080f70d1225ea035c8591eae25e201cc06f12fe00e457a806b07be4b2c5bf4073841e44fc972406b80de01ac00c941f0e3a0c4c5d48a0b23e62a541aa838680df01cc01c87f900de170c575407380de170c4ba406f80e63a04037407380d601bc25680350dc2184c8ba8f25007201cc0d1895f1d7224aa039c01907be083c99187f91d52)) (q (ReplayFast.packedGroup 6 0x21c00680b5060a0c447d68efb198a3acc00a8b1d176a28d4183856929be177409c905f000620cc2ce82611e4e18c41348e591c7101a61628e3480cb00540df926d006e297c0a0404f831a39e201bc1091d4603147c8402ba4461cec3a09045108a4a1424282d705b2422c7b240238046402a008cb5315ce2fcc8a789ca801b003400e85cf0022184c121823f001a00ac03280e1210240840348357006d0046008823f0486013c06d8243047e003400e801100ca00248408341002a18c425d404f847e00340088087009e07f404ec01d001218c2027c00d003a0024318800d002a09141238065009e02747908087047e007400880d9014209fc7958eed078a3b32050ceef290203fa04ec069010e00aa034c00d0e3e086c84090210662122c1ab938b061613f43c0842500d1013e04e804f00ca08fc00880a112263f6a050c04f00ca08fc006801d0022173c2f24065801a0194840409d809e08fc006801d002203342e781fd00cb0ca4810404f801a00742e78245002a05a411f81731d32003a015c01100550036006804f00ca40841948399248e0da420f841d065e0bb49154065847e00d40088fda809f004411f826e801b00d400880a10856090c122823f01b60194027809d06d20dac198848b06b20ca42bd938b002a419c05183ab0e5213f413487810a4a0bb408584b909d20032051c011006a10ac0508243048e08fc06d8065013a0da41b5848b06624e2c1ac80a31a1218c2051c4231b9a493c836409d8142090c04e80b30846028c0fd81f720da51bc85a83710a4a1c7489940b38142019404e80b3002208fc1218627048a013c14986fd097e0dc42af8217001e056400a812f1aaa474c0a8409d8022028411f82430c4e091c170804f00ca03346c7865d013a108c37e87010b624de41b892c10026085c765409d9b461f6c00a819305860b1c6b3404f80ca028411f82430022448c79683d506ae3f7c080846f0dfa108c836853b0a4a493c027801501da3ec499e406581424da401e842280230044063809d00ca001412283dd248e51242398011048a02b406383671b92011c8108087047e003c74c8465002a09cc0a04011810e0044023921a802300441218065000a51240794011818e0914121809d00ca001411f8015015a011c0b980f304724ee411d83bb0dce11cc02a8047015a0504795912300ee38940088301146103ce063836b008e02b400a8245013a0194002823f244e491c0a086e71e56448c35e923f230d031e1218065015a08fc063804714be489c03b94272929031e15a8014813b48cc032c243047e019405680cc80cb02740328421047e090c0569279018d027611f8243015a03841b4836b008e027410082e90aee3f7204ed2d9036e08fc12180ad01c20da40828047013a0654123836b26f6028407987011106128a079c0ad01c20414023860b1fba4c6c11d82eb0e0e14b42e7856481c30af400a40a1847e16dc05080c901b7021c7ed40a181c208fc12282430b6e036c05081c70386021c1b1800f1d32119413980f1a42e015206dc23f01b5038611f80870b6e39b206dc0870b6e3f6a063c36b002a0cac15e40ad88ee0054063851b1f3a03f47b5912308a20404318901c8017095c0054047808e0d5c064409f86d23832036c65b0159011e0648187008e0c141b794e524f2422497e9374808f03240c38fdf0df20cf493f80c9030e3f7c37c833d07361bec1ea846f00da036c04f92ad053e0054927804716b205e206dc0c9030e3f7c37c833d073614c41ea86370192061c7ef86f9067a0e6c237806d249e03361678014815b02a41a7911314ca130452c407b950a2b843fc8ae480db007438c83590d2e00d403d86da80370674872400f873e001e003800f14c2033453480ab098602b44ef842f077e01b400c8341003501b60548a610156130c05e80ad13be22bc4598a670e220b7c03694b0815b02ac530835d003202b4533401b800e02a40668a69017a0d64514817b00362b72066c0a9000e003c530820f017a13d400dc0d513ed003e003801d14d200245338709001e277c05586191f761f02007c0070012299c00e8a690b8a02a405e80db14b612f434481dd0c321fbc43e87f1266201d421293111491001e00385c30152006c05e80c9001e00d4091812f1ab9017e38584d506aa00ce236885510fa446a007c0070066006c054801d00122784528800f06aa11b443e91eb266a293a019c5c30e1e02a400d800700662774a2789f4806700742e780a9003602f4081401b80661c3c2e180a9019a017c00e801b145a27ec506920a8037017c00e871f019a00cc38785c30152006c4fd825d0f2d017e066800714ca1c6407090e5033a017a070c0cd000e299420880a908ba0052066c0330b86001c06680db13ea02a4881886f144e212ca0c811c81b71a8c2e7865909be1a8c07881dc819b00cc2e180db01c212f434480cd03ba18643f7887b10a2288c4f740e1800e038206dc00701b6038652c871f015227cc881886f144a212c826907d04ba006a06dc0330e1e170c05480bd000e12f434480db016a239c83d86b310fa21ec2ee874d10a2039c2f683c7084a27aa06dc9f50bba02d483d40cd8e16170c28f4033800e00cc05fc35d06ae08d40048a6506f627d2019c00708de003c01980b586a20052019c6a313f208d453185dd0066) (ReplayFast.packedGroup 6 0x12b421281130d660e1403a40a580122d3c384896b041602245978113164e02f426785c517463a0c90440818066022434580810012000c94e84ad084a1aac68d40818b82044c3518619010102261a3801481030024043888480672c440408b1301122c540178b0f006629c40b789e9010e02d42e080af1f5d00ce0448b151622258405a8033161102260408b13003a00bc5874081962225840048035161e020458a8019002e02241a0869527b612b4270911314e1028e1698002811302244638a70811300641a08009161e03144b04081801200544b08b11161e02048d4811281030d041a9846f14e101f60248b52809b2d3c01d80a50112068c0518a828077029400a803b112e00bc5a789f91506045c0b282c0807700bc00a89f900762a0c8918411060a2d1c58281390226046c2578d38807727e45a7871301020052017c02f009202945a88711041e044c9ef882900762a1402689fb015e044c00a8631106e01f41828b06815f0d9c049c4d700290136024802f16a20294188804d00aa2c1c025c2fd002900ee0528049005e2d449ef882b0e96209c3b488eb11de02e4263887705de0b7c889811f0232045406880d3068227ec07d8092805f0054388802f0602012c01d808180aa13fc01a834f23f212b483f806b86ce020201dc301007602ba025c4ff006a448c125835d07420c8c0138df8805f0294035802f06222d6c7e18a8114e2003405d8a7b27be20a443381130c3a22e40258a7314de023c39440bb95020784a458a73118629ba035c0a500d60c444318fc3068202ec08940c59622067c58640bba1a24bfc0f28b1101720bba035c06b022502be3178a6e814b25b4024896f0226005427f8035015e37e41ac801b034625141a780a4815f13fc01a896106864bfc4a2912306ba02061258322809301244b6896b0b821a8c27f8035002a186c442404980922d3c0578b2900060efc2e0820f0992043c2c78507017a096422b911d07de175c2ec882701a20d2c29f858b0f2a020442240af80922d3c085808913f2031408940898622016400140498216083c05d812701620124588868b06960472024c311024e083c38685c127be3aa4413882b0dde21643a58089015e01240734089866e09c41a094ae809b049c0a2887300e2013404440bb821a005430d802f01764b92017c02f0225047642e8112821b27dc00a830106a21cbc089410b83562a0c540820f0226186426285c107dd042600e8b1f084a2cca083c70f0e122d42082cd130029040e107820d015103fe269811281fb0ccc30740fb86220efc25440f9855a3d8207bc249072d00ce38585bf09aa00ca07ac301002903ce04381fd07fe0b2473c40ed95c6057c5f88b4f0512320203dc07b12b903a6220894b0ff229c2070c2fb002903661ac8018818f0c147f340c58b820d443bd40b7816e3a4205fc0871c4e37b413f8d50816f021c7b1827f1b3102ce24e80148007000c033c009085d019619a8014807f003401f405f803a10ba018c1ef1cd9000e001824b00060d9c02f80470061017e001836704dd00c6043921b1cd9000e02f80650062000c4e1896d12b6177447189ac800700c4001805f00ca02cc2ee80d500ce14ac389820f22ee31ac86e40678006017c01880b300ca02dc6e98adf040e453c8b18bed0e8a0d6403340b78006017c01880b30ff20192059c06516962a0c3898441017245245a989f90346028e1a08165222500c6001805f00ca448c0518031016e02cc5a98b4b13f21c2c8a440b780ca448c0188127016202dc5898b5316960d2c8d48be4816f03541778c8722062fb2018c96d139600c48818127133202c60238f2c814702bc89181970006017c03280a3006202dc05880b316a62d2c47288e913f21c2c2e0820f076208a416d8e85104a3aa408881e501a61ee43778f2d16260d2c19291a901ea0abc09240b3800600c406a80b300f2082c8db8c870e263a12059c7f914c500c64e1896d139600c42e08eb8814702bc891805f00ca049c1388f2d095a028c4b689cb03da2662051c0af066e049c7968271095a0d04891805f00ca028c5a9911d1695028e3fc8453190d019664189c7169e083c06a80652246322412c8c4a80cb271c06a820f010e057c57194b503561d143a58c89012e20ac5f894a320fd017e00180650146017c5a7815f15c6271c10390810682458c3a38769002a02ac26981ae80bf0054001806501464a7425680b300be2a0c2ee83a70c3e2b42059c96d0bba0e9c30f89b680bf1704385805f040e02e48b48b28814700745738c890256004400e8b531396081c06a80e90e8e1da4023801521020d040518a6b253a12b428940a3840e03a43a38769022e06940f1815a80cb1c7c00e800302de3f7c03280a314d62d4c4e58bf304be01e4105821e80cb1c7c7ef816f138e003c5a783e517e2082c12f806521f63172032c71f1fbe2fc45a7825f02de0f9410d801d010e377462780651a51028e84080150e3e3f7c0b784ff000602fc051896d162601e4345805507ea02f459440a3a206266403c820b236d000e03a842f003a018c00180090e3e028c7ef8bd522062c72051c42f0012268c00e80631e5601d4556805f17fd019612690810e3e05bc7ef80648007095400140a184a60d9c05a8d2e8007092c1898367085e245c48a82f900ea0074031870b1e56))) (q (q (ReplayFast.packedGroup 6 0xc4400d808f0e5201640168ae3005e2a7a016c3110036023c6e4803f015a1ca40068007006a0efc0168039191227245e580b9013201546ef8de11afe33fc12782fd0a8a032c6b7403986223724088805906aa133401c815f035a1da441391be80730c44047872903562634017c04b00a900b6188801b1b9202b40038035138202e4010c1771bbd006e00380170bba006c0108029005a2b844e28c8701aa081c7ff876b189100b60148047002e177404783110b823724088803f005a00bc4e192a90a5500be2e08035093e16042f58f591bbd00b62ee803512ae2b7c24f8581049e17a4015c43d1fb500a609380b08043006c00380170042023c1888035077e00342e08dc9007e1fe402a8f071a8e403c02b807f24063b84127802b201500860478311042e00d46e48729010a011c3fc81c506e23aec845837e8037005c003801b0042005c014808f062200d46e480590e5200fc00887f900f607141a48323049e34da014c7f91335008600b800700360084188805901d1008688180168037023c39481e1062200d400d8021132a17046e48059015a029c5524021a206006e4e28c77178e2fbc06a813f234a1e7c02c802915c1001e00d800704360c440f0830b011e42046e482250042393c1de90ac804300841889081011e43141f4830b084a05bc00e85970b260d7c10d871f1d3614e2010c31121020fa4112830b02de032438f821b066216dc9c583ad07cd006e03a80c9073e0c4411280db06224204112800d011e393c6e4830b03c21c7c004856f1e2209a200bc02d005e008400d801700ea05442128965164e081c05c889b164100b601780210036005c0168015008e086c38f8009000e05bc188830b011e10948408dc9044a43141a08111013a3a6c25d8193017a4ca44a2402f8042006c1df8017001200745a8896f16a6042438780750bb6035c54285bd1655008600d8017001200740108b5112de2d4c387820b084a2cac5998379074500860aa801b002e00b400a821b0e3e002400e81130c6202540978e59249a0d5c7ef8425060a037c8a38e9b0b69006e00d8017005a021c00a804700120074010800f06224204112863103fa0ca409840218006005430e811280370054089811b022600bc00d8021005a005c02384ad1c5600744b784d3128900be00b801d0006186407a8b5100c601444b7401b803600861058017003a0034001810726b203d492c80211632031c57d4021802e03d4006801d00f201445a88b03168602847f3401b802e002400e896b12da25bc4b185870b8225ac00b800912da1c3c00e896f0036213c426886710b24cac32f401b8bda25aa00bc021002e00b400d835706b2196400a802f01762a143898081000627ec27285992892045c5a28215160d00be00d8081005e008401683570682005c4e689f7227202a2019c599130e456c0478143050900be0168021008e0d5c18c801b06260d0400b83950072044c1df81550e1a0054262811b0f12187c0eb877b025e38b4414909f10120bec3d486871ab2236413f87c705aa1e8c14e4021802e00bc0248021061a192c38e81630d0100860198017005e1a8c0168049002a11bc010803b060601b44fb403b950229f425990fd128900e603380488067005c017941f009100be0168017003602ec06c846f283e1c4c4b78a8513f602e408984c70232350200dc017005e00ca00bc035169200b4089803b009a005c01c8033034637e438789f50c26006c53f8cf716020c14049404d816a00ec5a4803500c100ee089802d12d22d241a0835706b229fc5a680150172134c090861f035a1dc48f54033969601340194039969a00ce017807c805b01ac0198039007600b418882170346020423e80890147005400690c9028a053c20181d102da01dc12680f2811300e400e803300d600b4040808912d22d2c01d8a7f0172081c00a8b011076044a044c02f009902060068659014500b601d801d010e02a44fb89f5139a02241a49113062612b4016403b803a231c5ad803b13e900e60358033007202040528311024e01641a680030cb200bc3fb40a5815227dc4fa89fb041e1704089868b069642ca040c03900d6020405489f713ea27ec95f89cc810300e4006808100060b4c03e8b4a810300e40198659005e041c5a68969169229fc10380b90b8203fc43f403980d600e403ac16f001d00e6035808100ea0c4405080a90072273203ac081016a4a7406484ad0012021c03580332102089405780a500ea2732057c08700d601d405440a582f61a2c04380b90fc21efc1be832681030324004808700d627ec1888225210201d623e8fda80d701ac03a8081002e2d4c5a68015014a2c1c18280af2101029600b8b5312de082c5a8870f027218fc9b2811280d7007401a806b0102007403a80a5002f19640048313002e2d3205dc3130cb22d4400bc0171cea000a040c155011219640408002811300bc01d807c81030c4c2cc80eb0b320c4c03a944900aa03845834075806601d402486590626000c73a86132362044a03ac033069601d4040868b02aa022432c8313000616642728e7528922d043098b011b3a21e43d7801502d64dda044c6a300ea0224052c0931695022618287f681032d2402483130cb2000c2cc94491606038402a407580661a2c0048089010225ac5a78709014a2c9c05e85c5253a) (ReplayFast.packedGroup 6 0x135c007404985f60152023c155003501166278193004d010632c8599000500ee010803b0b82097c4cb401984aa0062002c0051da500f60028dfa8077001473f4039800a35da018c0051dc500be0028ec6804f00146ba4021800a3b8200cc2530032017c1258313004e0d9c00a80fb0c62001401092d2804f092c00c836d06ce009c01790ab0a1e0c8a017c01500320d9c03180051e560d447594027800a0064188812f01de37ea010cfe91d7e0aca00cc25306da00bc0108027006a00ec00c8039002a00bc1b38021037a00c201dc3cd054d00e6303818b0eb9009e0178021037a092c1b7836d06ce0054450830501623a5a010c24b06ce00bc0c2836d03220084189818f004e18c4872826d0bc900d600482b680430d9c0178185002a0db40c8836f006a008408082e5060a03f2010c021002900d6796818311420c14150403184963e8a017c0c906ce092c75d402d800a39ba012c0051d79006685d842a8027001476f40119d5a001600a802d0032004404380ad002608b4017800501f2033a00cc22d005a00642c080248023004c11682bd000a0042017c013093900b61b38427045a00b423b8eba805b109c00a8013045a00bc023921b005900be2138034805b039416582b9120d00861b382b280270084213822d002a004c0168031059a00bc77c84771b1d00c60168021084e004c1168477094900b60108015084e0c1401882cb1b7a489c023802c806300540108427002608b47f49227008e1292017c305004100b613d827d1ab900860168013003208b48f9846f0426448c37c8021006206c467d8ef9249e0ba48e88d84805b00b4009802f1df200c201ac22d1d7500c61168104805f00b400c8729025d00b60098021805a0052009c0210cfe07ac009802f006100ce0aa80068063021c1168fda805f0ca47e2826c804b003412d402186ce00641168021001a06c2010c367005d0066129801500aa009400c80ad0042015400a8025057e037411684a4804b009404d801500aa0ab411680b7008207aa012c055002a092401282c5055a11cc711402580421664012809b002a0154156822d0e3a51241d480b6804b008404780210b32023401284e52892054a012c021002a015416282ad01ba08b40a580bf06521c740f84021804201741298015005a0084830842e8043094c2548033004208b40228167004a021c01a8fdb1e6600c201ac0210082094c0f580b280670084122802504a604cc966804504ae03ac28e8ef9024e507c1af8041010602440ba926320d90086129801500420054016802f00ce095c0438015045a00cc797838f042e0dac0458b9f0282052c0b4847d06623f0c7918f2b1c3e3692019c087045a019c00a8ff5005e052c018c36b08f609a4132848b102e493a017c0f7002900b600c8e2d05963da2010c0552432092200cc2bf00d1004611691571aad002e018824f006210bc05c927b004200b40058207032e005c06a91630bba092c3a2919f003600648268155022200fc400907d005e39d404c825d13020042018c42f017249ec010802d0016003401a82070062096c1b385e504ba11e400b40318b3200d400b80d522c609541468ddf1c0a05da017c00b017200d40cb889109d20b040bb8de28043065c064802d001610bc05c8035032e00840d58c4d099600bc2768d00805f06ac05c8c4d1bbe00bc00b801b00e63714a1e803f1ce900be0d5831306220c1406080148043002c05c8035004100b6016803100e2093401a8207002e0df410f402d806200b4038800b008e00cc0178bee8067081c8db8016806301c405c80e70e8e1da4016800b085e32141aa806f003500b6038800b0172081c073874b10560b9c217808f085e002c01a859928921c7432c824d032e13941298017003601543408639005a01dc341803126c6027a016c0710172039c3a2904d0e9220440d5824d077e0f5c1e9802d18f22f2c5e2847105f64a446b792151b8500b612680710172003448e907d254a030c12e84c701c6358200cc1730071002e019842f017200d40cb87191bf20064126800b0db600b405694510bc900b612682530199002e01a8df906ce002c00a836706d2093438c80ad0082116423d91af01463b2a00cc033006a37e421780b9040e065c00c834106ce005473a8017000e055408b802d049e458c3a38769034a06b42568f0524d64664097814d17d500b600c8015085e001c08b8017068200cc01a8719017200341038e4f0b26165c2a384ad122206b200cc033003200d438c86db0d2637e41e040198032092c431800e803300cc38c80350db637e421783bf0172065c00c824b049e3eb40aa800d092602b4400945104ea0a646c140198066093c01a86e1095a1c6436d8d2111da00646fc80b9001a065c1a4824b06e207d400b82f500aa00b417f8099254a03b2019c42f017200cc12692230496001c4f1932680734c9c007403380660d9c217800d000a096c02a80b924f600d401981d10daa41fc1b48039007a023c00a81971c92003c08b8d6f055a354201cc015001a001412d8197011e001c08b812f07fd00ce0cb80c9006a3aea017c0170172081c06a9163012e1d12016c0ad00ee435c03240078036003c1888fc316b600b40d18007006a11f400a808f0e520c4410b8dc9218a02b401f91af239e013a00dc00f003600b6019941e8037)) (q (ReplayFast.packedGroup 4 0x2612005c0030cb2005c000801506020bf4054821710c63f0c23e80a3131626147fb8948800f0c0400340018002007401580130012009c62740018056005401280010056005402480068003006c0058001001e448c644801f1795006e00d802b004f0054012c4d7000d006e0158015000e012400b800b0002006c01291230ff22b7a012c7f9190d006e00b80010082512407587f9178d000601580150d4600040048013189e0154180801a80274204830929d044a021c00a8027017202f40a88035039600da000c6a300560004023804a80031a8c01580470001003e57180410025000601c800f002a0d4401580870002093401280f1007e39d4641877b0155009600785c5002a093c02a82fb189651245de401395c6512454f4001807200ac04380010b8a0082000c00d0002096c0208c4a8003003c006801504ae015417d83bf005a004c2888569107e411411b805b000200bc21d83cf004900e600b85c10e161a8c01580d50bba006c105876b0047021c006805500423c1c1269057049e351c0118fd0805700540018659085e0074840822520c200c426b807500562b9405c8ecf0c6200e2015c42f000600740188063210241841128017010e00ac9e64031844a00740018659002a186c31880308087093482b824f008608c46a4404b802a) (q (ReplayFast.packedGroup 3 0x4c891800b069e045c008824f01d626b2008c087002200f41ac84fd04ca014a009c0011396007c4c8400f8002270c00f898a801700044a4801f12b5000e00580030002021c006801509ae015405482fd095226341b5834d0e524324056824d08f63f6a005c0030cb2005c000800d002a002c00e9081006207140318fe7137a4b6c7de400b801e448c0058054801f01540018659002e00040438015060202a4254800f024e00a48af834d08fa00ec0e2400f8006005c000800f138a018c7fb895c801f00040018015060202a417e8017010e186c2e08013001e1ca4126802080270004043894d00860082007c98b1fee) (ReplayFast.packedGroup 2 0x87003200040028003000e271a001c00500060004019801f02c20152002c005000f01540018007002900160018001010e003400a800b003a00248408225253a41844d68425075a0114002803503961f54079400b80aa000c0198001002a02a417d8017001e040c88280230b82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29040 : (runProg 6 (evenMask 217) (s29040,get4 s29040 0) p29040).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h90 h96 h102 h104 h106 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29040 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3701,Z7840,(R u1 Z3 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R (R Z4970 u90 90) u102 102),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1933,(R Z5760 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2940 113),Z7051,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3880,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u22 Z1096 22),(R (R Z5099 u87 87) u120 120),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2240 u108 108),(R Z5866 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3122 u108 108),Z7198,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4450,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,(R Z5439 u87 87),Z1410,Z1410⟩,⟨(R (R Z2475 u40 40) u44 44),Z6727,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),Z7360,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4824 u72 72) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5557 u90 90) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6933,Z2647,Z2647⟩,⟨Z3489,(R (R Z7673 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3747,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4993 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2013 104),(R (R Z5789 u102 102) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2988,Z7098,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z227 65),(R Z4046 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1282 u90 90),(R Z5129 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2341,Z6155,Z2341,Z2341⟩,⟨(R u127 Z3166 127),Z7235,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z478,(R Z4722 u120 120),Z478,Z478⟩,⟨Z1467,(R (R Z5473 u87 87) u102 102),Z1467,Z1467⟩,⟨(R u49 Z2524 49),Z6783,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R (R Z7439 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z690,(R (R Z4865 u72 72) u120 120),Z690,Z690⟩,⟨Z1787,(R (R Z5581 u90 90) u120 120),Z1787,Z1787⟩,⟨(R u49 Z2707 49),Z6971,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,Z7703,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z998 84),(R Z5025 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2105,(R Z5809 u102 102),Z2105,Z2105⟩,⟨(R u63 Z3031 63),(R (R Z7132 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z269,(R Z4154 u102 102),Z269,Z269⟩,⟨Z1300,(R Z5165 u106 106),Z1300,Z1300⟩,⟨Z2358,(R (R Z6515 u44 44) u108 108),Z2358,Z2358⟩,⟨Z3212,Z7254,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z539 79),(R Z4749 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1500,(R Z5495 u87 87),Z1500,Z1500⟩,⟨(R u49 Z2544 49),Z6873,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3359,Z7484,Z3359,Z3359⟩⟩,⟨⟨Z710,(R (R Z4898 u72 72) u120 120),Z710,Z710⟩,⟨Z1821,(R (R Z5635 u106 106) u120 120),Z1821,Z1821⟩,⟨(R u22 Z2768 22),Z6993,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3596,Z7746,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1027 22),(R Z5051 u120 120),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2154,(R Z5838 u106 106),Z2154,Z2154⟩,⟨Z3093,(R (R Z7166 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z354,(R Z4354 u87 87),Z354,Z354⟩,⟨Z1369,Z5189,Z1369,Z1369⟩,⟨Z2384,Z6623,Z2384,Z2384⟩,⟨Z3228,(R (R Z7285 u44 44) u108 108),Z3228,Z3228⟩⟩,⟨⟨Z593,(R (R Z4801 u72 72) u87 87),Z593,Z593⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5525 u90 90) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2576 113),Z6902,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3436,(R (R Z7624 u44 44) u108 108),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z730 15),Z4919,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1873,(R Z5689 u106 106),Z1873,Z1873⟩,⟨(R u127 Z2846 127),(R (R Z7030 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3661,(R (R Z7782 u44 44) u108 108),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3708,(R (R Z7845 u44 44) u108 108),(R u1 Z7 1)⟩,⟨(R u15 Z762 15),(R Z4975 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1943,(R (R Z5771 u106 106) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2952 113),(R (R Z7063 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3885,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1142,(R Z5105 u90 90),Z1142,Z1142⟩,⟨Z2303,(R Z5872 u120 120),Z2303,Z2303⟩,⟨(R u63 Z3127 63),Z7215,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4486 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 Z1427 96),(R (R Z5445 u87 87) u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6738,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),(R (R Z7391 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4831 u72 72) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1734,(R Z5562 u90 90),Z1734,Z1734⟩,⟨(R Z2670 u20 20),(R (R Z6941 u44 44) u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3498,(R (R Z7681 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4999 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R Z5795 u102 102),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨Z2992,Z7106,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z238 65),(R Z4066 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,(R Z5150 u106 106),Z1287,Z1287⟩,⟨Z2345,Z6219,Z2345,Z2345⟩,⟨Z3195,Z7239,Z3195,Z3195⟩⟩,⟨⟨Z496,(R (R Z4736 u72 72) u87 87),Z496,Z496⟩,⟨Z1478,(R (R Z5479 u87 87) u102 102),Z1478,Z1478⟩,⟨(R u113 Z2528 113),Z6791,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3322,Z7443,Z3322,Z3322⟩⟩,⟨⟨Z694,(R (R Z4871 u72 72) u102 102),Z694,Z694⟩,⟨Z1796,(R (R Z5585 u90 90) u120 120),Z1796,Z1796⟩,⟨(R u113 Z2731 113),(R (R Z6977 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3566,Z7721,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1006 84),(R Z5033 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2130 u106 106),(R Z5813 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z7136,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z4182,(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1304,(R Z5169 u120 120),Z1304,Z1304⟩,⟨Z2362,Z6535,Z2362,Z2362⟩,⟨Z3216,Z7262,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z550 79),(R Z4755 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u22 Z1508 22),(R (R Z5503 u87 87) u120 120),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2548 49),(R (R Z6877 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3394,(R (R Z7573 u44 44) u108 108),Z3394,Z3394⟩⟩,⟨⟨Z715,(R (R Z4902 u72 72) u120 120),Z715,Z715⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5650 u120 120),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6999,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3633,Z7756,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1072 u86 86) u87 87),(R Z5055 u120 120),(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R Z2159 u44 44),(R (R Z5847 u106 106) u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3097 u44 44),Z7171,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4363 u87 87),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1381,(R (R Z5418 u87 87) u90 90),Z1381,Z1381⟩,⟨(R Z2398 u102 102),(R (R Z6679 u44 44) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3234 63),Z7289,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z603,(R (R Z4809 u72 72) u87 87),Z603,Z603⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5530 u90 90),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2598 49),Z6907,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R (R Z7638 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z735 15),(R Z4954 u87 87),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1896,Z5698,Z1896,Z1896⟩,⟨(R Z2880 u40 40),Z7036,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3668,(R (R Z7808 u44 44) u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7851,(R u65 Z19 65)⟩,⟨(R u79 Z785 79),Z4981,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1977,Z5775,Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z7071,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z3994 u72 72) u90 90),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1236,(R Z5110 u90 90),Z1236,Z1236⟩,⟨Z2319,Z6015,Z2319,Z2319⟩,⟨(R u127 Z3151 127),(R (R Z7222 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,Z4510,Z459,Z459⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R Z5451 u87 87) u120 120),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u49 Z2509 49),Z6753,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),Z7421,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4837 u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1754,(R (R Z5567 u90 90) u106 106),Z1754,Z1754⟩,⟨(R u84 Z2682 84),Z6959,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3524,Z7687,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z5014 u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2083,(R (R (R Z5799 u102 102) u106 106) u120 120),Z2083,Z2083⟩,⟨(R (R Z3014 u90 90) u106 106),Z7116,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u22 Z250 22),(R Z4110 u120 120),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1292,(R Z5157 u102 102),Z1292,Z1292⟩,⟨Z2350,(R (R Z6431 u44 44) u108 108),Z2350,Z2350⟩,⟨Z3200,Z7245,Z3200,Z3200⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4741 u72 72),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1482,(R Z5486 u87 87),Z1482,Z1482⟩,⟨(R u113 Z2534 113),Z6837,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,Z7450,Z3326,Z3326⟩⟩,⟨⟨Z702,(R Z4878 u72 72),Z702,Z702⟩,⟨Z1808,(R Z5610 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2739 113),Z6981,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3578,(R (R Z7726 u44 44) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1011 84),(R Z5041 u106 106),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2135,(R Z5817 u106 106),Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z7150,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4322 u87 87),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1308,(R Z5176 u106 106),Z1308,Z1308⟩,⟨Z2366,Z6559,Z2366,Z2366⟩,⟨Z3220,Z7268,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z557 79),(R Z4760 u72 72),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1518 22),(R (R Z5507 u87 87) u120 120),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2568 113),Z6888,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3410,Z7577,Z3410,Z3410⟩⟩,⟨⟨Z719,Z4908,Z719,Z719⟩,⟨(R u104 Z1850 104),(R Z5665 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7011 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3641,(R (R Z7761 u44 44) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨(R u22 Z1082 22),(R Z5090 u87 87),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2214 u44 44),(R (R Z5851 u106 106) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3108,Z7186,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z408 1),(R Z4370 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1389 u95 95),(R (R Z5426 u87 87) u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6703,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),Z7296,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4813 u72 72) u90 90),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5549 u90 90),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u113 Z2623 113),Z6913,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,(R (R Z7647 u44 44) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4959 u87 87) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),(R Z5705 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7042,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3677,Z7813,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z791 79),Z4986,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 Z2006 104),Z5785,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2977,Z7081,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4022 u72 72) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1259,(R Z5114 u90 90),Z1259,Z1259⟩,⟨Z2329,Z6063,Z2329,Z2329⟩,⟨(R u127 Z3162 127),Z7226,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z472,(R Z4606 u102 102),Z472,Z472⟩,⟨Z1447,(R Z5467 u87 87),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6761,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7429 u44 44) u108 108),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨Z676,(R Z4847 u72 72),Z676,Z676⟩,⟨(R Z1762 u106 106),(R Z5573 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u84 Z2693 84),(R (R Z6966 u44 44) u108 108),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3538,Z7694,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z951 84),(R Z5021 u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2093,(R Z5803 u102 102),Z2093,Z2093⟩,⟨Z3018,Z7126,Z3018,Z3018⟩⟩,⟨⟨(R u22 Z261 22),(R Z4130 u87 87),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1296,(R Z5161 u102 102),Z1296,Z1296⟩,⟨Z2354,(R (R Z6475 u44 44) u108 108),Z2354,Z2354⟩,⟨Z3208,Z7249,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z518 15),(R Z4745 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1495 u95 95),(R (R Z5490 u87 87) u106 106),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2540 113),Z6847,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3341,Z7477,Z3341,Z3341⟩⟩,⟨⟨Z706,(R (R Z4888 u72 72) u106 106),Z706,Z706⟩,⟨Z1814,(R (R Z5618 u102 102) u106 106),Z1814,Z1814⟩,⟨Z2750,Z6988,Z2750,Z2750⟩,⟨Z3589,(R (R Z7736 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3837,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1016 84),Z5047,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2144,Z5823,Z2144,Z2144⟩,⟨Z3071,Z7162,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4341 u87 87) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,Z5183,Z1343,Z1343⟩,⟨Z2370,Z6595,Z2370,Z2370⟩,⟨Z3224,Z7281,Z3224,Z3224⟩⟩,⟨⟨Z579,(R (R Z4765 u72 72) u120 120),Z579,Z579⟩,⟨(R u96 Z1530 96),(R (R Z5518 u90 90) u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2572 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3420,Z7587,Z3420,Z3420⟩⟩,⟨⟨Z723,(R Z4914 u106 106),Z723,Z723⟩,⟨Z1860,(R Z5672 u102 102),Z1860,Z1860⟩,⟨(R u63 Z2811 63),(R (R Z7022 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3649,Z7765,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z159,Z3876,Z159,Z159⟩,⟨(R u22 Z1086 22),(R (R Z5095 u87 87) u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2235,(R Z5861 u120 120),Z2235,Z2235⟩,⟨(R Z3118 u108 108),Z7192,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4406 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R (R Z5430 u87 87) u90 90),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6720,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z7343,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,(R (R (R Z4819 u72 72) u90 90) u106 106),Z618,Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5553 u90 90) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6921,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,(R (R Z7655 u44 44) u108 108),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z747 79),(R Z4964 u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1929,(R Z5756 u102 102),Z1929,Z1929⟩,⟨(R u49 Z2921 49),Z7047,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3686,(R (R Z7834 u44 44) u108 108),Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3703,Z7841,(R u1 Z4 1)⟩,⟨Z758,(R Z4971 u90 90),Z758,Z758⟩,⟨Z1934,Z5762,Z1934,Z1934⟩,⟨(R u113 Z2943 113),Z7052,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3881,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z5100 u87 87),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2241,(R Z5869 u120 120),Z2241,Z2241⟩,⟨(R Z3123 u108 108),Z7199,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4458 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1420 u20 20) u32 32),(R (R Z5440 u87 87) u120 120),(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6729,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),Z7361,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4825 u72 72) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1712,(R (R Z5558 u90 90) u102 102),Z1712,Z1712⟩,⟨Z2652,Z6934,Z2652,Z2652⟩,⟨Z3493,(R (R Z7678 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4995 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,(R Z5790 u102 102),Z2029,Z2029⟩,⟨Z2989,(R (R Z7102 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z232 65),(R Z4061 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),(R Z5131 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2342,Z6163,Z2342,Z2342⟩,⟨Z3177,Z7236,Z3177,Z3177⟩⟩,⟨⟨Z483,(R Z4726 u120 120),Z483,Z483⟩,⟨Z1468,(R (R (R Z5474 u87 87) u102 102) u106 106),Z1468,Z1468⟩,⟨(R u113 Z2525 113),Z6784,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,Z7440,Z3318,Z3318⟩⟩,⟨⟨Z691,(R Z4866 u72 72),Z691,Z691⟩,⟨Z1788,(R Z5582 u90 90),Z1788,Z1788⟩,⟨(R u49 Z2717 49),Z6972,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3553,Z7708,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5026 u102 102) u120 120),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2107,(R Z5810 u102 102),Z2107,Z2107⟩,⟨(R u63 Z3037 63),Z7133,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4162 u106 106),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1301,Z5166,Z1301,Z1301⟩,⟨Z2359,Z6519,Z2359,Z2359⟩,⟨Z3213,Z7255,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z543 79),(R Z4750 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u22 Z1505 22),(R (R Z5496 u87 87) u120 120),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2545 49),(R (R Z6874 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3380,Z7485,Z3380,Z3380⟩⟩,⟨⟨Z711,(R Z4899 u72 72),Z711,Z711⟩,⟨Z1822,(R Z5637 u106 106),Z1822,Z1822⟩,⟨(R u22 Z2769 22),(R (R Z6996 u44 44) u108 108),(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3613,Z7747,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1049,Z5052,Z1049,Z1049⟩,⟨Z2155,(R Z5839 u106 106),Z2155,Z2155⟩,⟨(R Z3094 u44 44),Z7168,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z364,(R (R Z4358 u87 87) u120 120),Z364,Z364⟩,⟨Z1370,(R Z5190 u120 120),Z1370,Z1370⟩,⟨Z2390,(R (R Z6655 u44 44) u108 108),Z2390,Z2390⟩,⟨Z3229,(R (R Z7286 u44 44) u108 108),Z3229,Z3229⟩⟩,⟨⟨Z594,(R (R Z4803 u72 72) u87 87),Z594,Z594⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5527 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2577 113),Z6904,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3437,(R (R Z7625 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z731 15),Z4920,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1892,(R (R Z5690 u106 106) u120 120),Z1892,Z1892⟩,⟨(R u127 Z2849 127),Z7032,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3663,(R (R Z7788 u44 44) u108 108),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R (R Z7846 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R (R Z4976 u90 90) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1944,(R Z5772 u106 106),Z1944,Z1944⟩,⟨(R u113 Z2953 113),Z7067,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z182,Z3886,Z182,Z182⟩,⟨(R Z1153 u24 24),(R (R Z5106 u90 90) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2304,Z5959,Z2304,Z2304⟩,⟨(R u63 Z3128 63),Z7216,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4498,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 Z1428 84),(R (R Z5447 u87 87) u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u104 Z2494 104),Z6742,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3266 63),Z7411,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4834 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1735,(R (R Z5563 u90 90) u120 120),Z1735,Z1735⟩,⟨(R Z2671 u20 20),Z6942,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3500,Z7683,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5000,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R Z5796 u102 102) u106 106),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨Z3002,Z7107,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z239 65),Z4073,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1289,(R Z5154 u120 120),Z1289,Z1289⟩,⟨Z2347,(R (R Z6275 u44 44) u108 108),Z2347,Z2347⟩,⟨Z3196,Z7240,Z3196,Z3196⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4737 u72 72) u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1479,(R (R Z5480 u87 87) u102 102),Z1479,Z1479⟩,⟨(R u113 Z2529 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3323,Z7444,Z3323,Z3323⟩⟩,⟨⟨Z695,(R (R Z4872 u72 72) u102 102),Z695,Z695⟩,⟨Z1797,(R Z5586 u90 90),Z1797,Z1797⟩,⟨(R u113 Z2732 113),Z6978,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3572,(R (R Z7723 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5038 u106 106),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z2131 u106 106),(R (R Z5814 u102 102) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),(R (R Z7140 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4186,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1305,(R Z5173 u106 106),Z1305,Z1305⟩,⟨Z2363,Z6539,Z2363,Z2363⟩,⟨Z3217,Z7263,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z551 79),(R Z4756 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1509 22),(R Z5504 u87 87),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2549 49),Z6881,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,Z7574,Z3395,Z3395⟩⟩,⟨⟨Z716,(R Z4903 u72 72),Z716,Z716⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5651 u120 120),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7000,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3635,Z7758,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3863,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1074 u86 86),Z5056,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2162 u44 44),(R Z5848 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3099,Z7173,Z3099,Z3099⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4365 u87 87),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1382,(R (R (R Z5422 u87 87) u90 90) u102 102),Z1382,Z1382⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6683 u44 44) u108 108),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3235 63),Z7290,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z605,(R (R (R Z4810 u72 72) u87 87) u120 120),Z605,Z605⟩,⟨(R u96 (R u88 Z1647 88) 96),(R (R Z5542 u90 90) u102 102),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2610 49),Z6908,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,Z7641,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z737 15),(R Z4956 u87 87),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1897,Z5700,Z1897,Z1897⟩,⟨(R Z2881 u24 24),Z7038,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3670,(R (R Z7809 u44 44) u108 108),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7852,(R u65 Z20 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4982 u102 102),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z2001 u40 40),Z5779,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2965,Z7072,Z2965,Z2965⟩⟩,⟨⟨Z194,(R Z3998 u72 72),Z194,Z194⟩,⟨Z1238,(R Z5111 u90 90),Z1238,Z1238⟩,⟨Z2326,Z6019,Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z7223,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z465,(R Z4561 u106 106),Z465,Z465⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5452 u87 87),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u49 Z2511 49),Z6754,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),Z7422,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4842 u72 72) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5568 u90 90) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u84 Z2683 84),Z6960,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3525,Z7689,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R Z5018 u120 120),Z917,Z917⟩,⟨Z2084,(R (R Z5800 u102 102) u106 106),Z2084,Z2084⟩,⟨(R (R Z3015 u90 90) u106 106),Z7117,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z251,(R Z4111 u120 120),Z251,Z251⟩,⟨Z1293,(R (R Z5158 u102 102) u106 106),Z1293,Z1293⟩,⟨Z2351,Z6455,Z2351,Z2351⟩,⟨Z3201,Z7246,Z3201,Z3201⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4742 u72 72) u102 102),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1490,(R Z5487 u87 87),Z1490,Z1490⟩,⟨(R u113 Z2535 113),Z6842,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,Z7451,Z3327,Z3327⟩⟩,⟨⟨Z703,(R (R Z4885 u72 72) u106 106),Z703,Z703⟩,⟨Z1809,(R Z5614 u120 120),Z1809,Z1809⟩,⟨(R u113 Z2743 113),Z6982,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3579,Z7728,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5044 u120 120),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2141,(R Z5818 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3062 127),(R (R Z7158 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4330 u87 87),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1311,(R Z5177 u106 106),Z1311,Z1311⟩,⟨Z2367,Z6563,Z2367,Z2367⟩,⟨Z3221,Z7270,Z3221,Z3221⟩⟩,⟨⟨Z562,(R (R Z4761 u72 72) u106 106),Z562,Z562⟩,⟨Z1519,(R Z5508 u87 87),Z1519,Z1519⟩,⟨(R u113 Z2569 113),Z6890,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3412,(R (R Z7583 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨Z720,Z4911,Z720,Z720⟩,⟨(R u104 Z1851 104),(R Z5669 u120 120),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7012,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,⟨Z3642,(R (R Z7762 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z150,Z3873,Z150,Z150⟩,⟨(R u22 Z1083 22),(R Z5092 u87 87),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2229,(R Z5852 u106 106),Z2229,Z2229⟩,⟨Z3110,Z7189,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z411 1),(R Z4374 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1390 u95 95),(R (R Z5427 u87 87) u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6713,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z7297,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4814 u72 72) u90 90),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5550 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),Z6914,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,Z7648,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z742 79),(R Z4961 u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),Z5707,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7043,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3680,Z7815,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3742,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4988 u120 120),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u104 Z2007 104),(R Z5786 u120 120),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2978,Z7095,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z221 65),(R Z4030 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1260,(R Z5118 u102 102),Z1260,Z1260⟩,⟨Z2330,(R (R Z6083 u44 44) u108 108),Z2330,Z2330⟩,⟨(R u127 Z3163 127),Z7227,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z475,(R (R Z4662 u106 106) u120 120),Z475,Z475⟩,⟨Z1452,(R (R Z5470 u87 87) u120 120),Z1452,Z1452⟩,⟨(R u49 Z2520 49),Z6762,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3296 127),Z7432,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z686,(R Z4848 u72 72),Z686,Z686⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5577 u90 90),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2694 u120 120),Z6967,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3539,Z7695,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),(R (R Z5022 u102 102) u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2099,(R Z5806 u102 102),Z2099,Z2099⟩,⟨(R u63 Z3019 63),Z7127,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z262,(R Z4134 u90 90),Z262,Z262⟩,⟨Z1297,(R (R Z5162 u102 102) u120 120),Z1297,Z1297⟩,⟨Z2355,(R (R Z6476 u44 44) u108 108),Z2355,Z2355⟩,⟨Z3209,Z7251,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z519 15),(R Z4746 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1496 u95 95),(R (R (R Z5491 u87 87) u106 106) u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2541,(R (R Z6851 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3351,(R (R Z7479 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z707,(R Z4889 u72 72),Z707,Z707⟩,⟨Z1815,(R Z5621 u102 102),Z1815,Z1815⟩,⟨Z2753,Z6989,Z2753,Z2753⟩,⟨Z3591,Z7739,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1020 84),(R Z5048 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2145,Z5824,Z2145,Z2145⟩,⟨Z3073,(R (R Z7163 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4342 u87 87) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1344,Z5185,Z1344,Z1344⟩,⟨Z2371,Z6607,Z2371,Z2371⟩,⟨Z3225,Z7282,Z3225,Z3225⟩⟩,⟨⟨(R Z587 u44 44),(R Z4766 u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1536,(R Z5519 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2573 113),Z6897,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3432,Z7589,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z726 15),Z4916,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u104 Z1863 104),(R (R Z5673 u102 102) u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2814 63),(R (R Z7027 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,Z7766,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3877,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u22 Z1093 22),(R Z5096 u87 87),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2236 u108 108),(R Z5863 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3119,Z7193,Z3119,Z3119⟩⟩,⟨⟨Z429,(R (R Z4410 u90 90) u120 120),Z429,Z429⟩,⟨Z1397,(R Z5433 u87 87),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6722,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z7351,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4821 u72 72) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5554 u90 90) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6922,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,(R (R Z7662 u44 44) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),(R Z4965 u87 87),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1930,(R Z5757 u102 102),Z1930,Z1930⟩,⟨(R u49 Z2929 49),(R (R Z7048 u44 44) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3688,(R (R Z7835 u44 44) u108 108),Z3688,Z3688⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3704,(R (R Z7843 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R (R Z4972 u90 90) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1941,(R Z5769 u106 106),Z1941,Z1941⟩,⟨(R u113 Z2946 113),Z7058,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z176,Z3883,Z176,Z176⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5101 u87 87),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2295,(R Z5870 u120 120),Z2295,Z2295⟩,⟨Z3124,Z7200,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z446 65),Z4466,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5441 u87 87),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R Z2477 u44 44),Z6730,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3260 127),Z7387,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4828 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1723,(R (R Z5559 u90 90) u106 106),Z1723,Z1723⟩,⟨Z2658,Z6935,Z2658,Z2658⟩,⟨Z3495,(R (R Z7679 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4997,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2061 104),(R Z5791 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2990,Z7104,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z233 65),(R Z4062 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),Z5134,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2343,Z6195,Z2343,Z2343⟩,⟨Z3182,Z7237,Z3182,Z3182⟩⟩,⟨⟨Z484,Z4730,Z484,Z484⟩,⟨Z1470,(R (R Z5477 u87 87) u102 102),Z1470,Z1470⟩,⟨(R u113 Z2526 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3319,Z7441,Z3319,Z3319⟩⟩,⟨⟨Z692,(R Z4867 u72 72),Z692,Z692⟩,⟨Z1789,(R Z5583 u90 90),Z1789,Z1789⟩,⟨(R u49 Z2719 49),Z6973,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3560,Z7710,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5027 u102 102),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2108,(R (R Z5811 u102 102) u120 120),Z2108,Z2108⟩,⟨(R u127 Z3045 127),Z7134,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4173,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1302,Z5167,Z1302,Z1302⟩,⟨Z2360,Z6525,Z2360,Z2360⟩,⟨Z3214,Z7256,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4753 u72 72) u87 87),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1506,(R Z5498 u87 87),Z1506,Z1506⟩,⟨(R u49 Z2546 49),(R (R Z6875 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,Z7488,Z3392,Z3392⟩⟩,⟨⟨Z712,(R Z4900 u72 72),Z712,Z712⟩,⟨Z1828,(R Z5640 u120 120),Z1828,Z1828⟩,⟨(R u22 Z2773 22),Z6997,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3620,(R (R Z7754 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1070 u86 86) u87 87),Z5053,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2156,(R Z5843 u106 106),Z2156,Z2156⟩,⟨(R Z3095 u44 44),Z7169,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4361 u87 87),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1371,(R Z5191 u120 120),Z1371,Z1371⟩,⟨(R (R Z2395 u102 102) u106 106),Z6667,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3232 63),Z7287,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z599,(R (R (R Z4804 u72 72) u87 87) u102 102),Z599,Z599⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5528 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2593,Z6905,Z2593,Z2593⟩,⟨Z3439,(R (R Z7626 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4952 u87 87) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1893,(R Z5691 u106 106),Z1893,Z1893⟩,⟨(R (R Z2855 u87 87) u120 120),Z7033,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3665,(R (R Z7789 u44 44) u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R (R Z7847 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z765 15),(R Z4977 u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1948 u40 40),(R Z5773 u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2955 113),Z7069,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u84 Z183 84),(R Z3978 u72 72),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1154 u24 24),(R Z5107 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2316,Z5995,Z2316,Z2316⟩,⟨(R u63 Z3137 63),Z7218,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4502 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1429 84),(R Z5449 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u104 Z2495 104),Z6747,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3267 63),Z7412,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4835 u72 72) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1736,(R Z5564 u90 90),Z1736,Z1736⟩,⟨(R Z2672 u20 20),Z6944,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3506,Z7684,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z5001,Z864,Z864⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z5797 u102 102) u106 106),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R Z3012 u106 106),(R (R Z7113 u44 44) u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z244,Z4074,Z244,Z244⟩,⟨Z1290,Z5155,Z1290,Z1290⟩,⟨Z2348,(R (R Z6331 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3198,(R (R Z7243 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R Z507 u106 106),(R Z4738 u72 72),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1480,(R (R Z5481 u87 87) u106 106),Z1480,Z1480⟩,⟨(R u113 Z2530 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,Z7445,Z3324,Z3324⟩⟩,⟨⟨Z696,(R (R Z4874 u72 72) u102 102),Z696,Z696⟩,⟨Z1798,Z5594,Z1798,Z1798⟩,⟨(R u113 Z2733 113),Z6979,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3574,(R (R Z7724 u44 44) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5039 u106 106) u120 120),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z2133 u106 106),(R (R Z5815 u102 102) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z7147 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R (R Z4314 u87 87) u90 90),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1306,(R Z5174 u106 106),Z1306,Z1306⟩,⟨Z2364,(R (R Z6551 u44 44) u108 108),Z2364,Z2364⟩,⟨Z3218,Z7264,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z555 79),(R Z4758 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1510,(R Z5505 u87 87),Z1510,Z1510⟩,⟨(R u49 Z2550 49),Z6884,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3397,Z7575,Z3397,Z3397⟩⟩,⟨⟨Z717,(R Z4906 u87 87),Z717,Z717⟩,⟨(R u104 Z1845 104),Z5652,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z7004 u44 44) u108 108),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,⟨Z3637,(R (R Z7759 u44 44) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1075 u87 87),(R (R Z5088 u87 87) u90 90),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2189,(R Z5849 u106 106),Z2189,Z2189⟩,⟨Z3101,Z7177,Z3101,Z3101⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4366 u87 87),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1387,(R (R Z5423 u87 87) u90 90),Z1387,Z1387⟩,⟨(R (R Z2400 u102 102) u106 106),(R (R Z6687 u44 44) u108 108),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3237 63),Z7291,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z612,(R (R Z4811 u72 72) u87 87),Z612,Z612⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5544 u90 90) u106 106),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2621 113),Z6909,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,Z7642,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4957 u87 87) u102 102),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1911,Z5703,Z1911,Z1911⟩,⟨(R (R Z2882 u24 24) u40 40),Z7040,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3672,(R (R Z7810 u44 44) u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),(R Z4984 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2002 u40 40),(R Z5780 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2966,(R (R Z7077 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z201 1),(R Z4002 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1239,(R (R Z5112 u90 90) u120 120),Z1239,Z1239⟩,⟨Z2327,Z6023,Z2327,Z2327⟩,⟨(R u127 Z3153 127),Z7224,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z466,Z4581,Z466,Z466⟩,⟨(R u96 Z1439 96),(R Z5453 u87 87),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u49 Z2514 49),Z6755,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),Z7423,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z669,(R Z4845 u72 72),Z669,Z669⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5569 u90 90) u106 106) u120 120),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u84 Z2688 84),Z6961,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3528,(R (R Z7692 u44 44) u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z5019,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2089,(R (R Z5801 u102 102) u106 106),Z2089,Z2089⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7123 u44 44) u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z256,Z4114,Z256,Z256⟩,⟨Z1294,(R Z5159 u102 102),Z1294,Z1294⟩,⟨Z2352,Z6463,Z2352,Z2352⟩,⟨Z3202,Z7247,Z3202,Z3202⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4743 u72 72),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1491,(R (R Z5488 u87 87) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2536 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,Z7452,Z3328,Z3328⟩⟩,⟨⟨Z704,(R (R (R Z4886 u72 72) u106 106) u120 120),Z704,Z704⟩,⟨Z1812,Z5615,Z1812,Z1812⟩,⟨(R u113 Z2744 113),Z6984,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3582,Z7730,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,Z3831,Z88,Z88⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5045,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2142,(R Z5819 u106 106),Z2142,Z2142⟩,⟨(R u127 Z3063 127),Z7159,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4334 u87 87) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1313,Z5178,Z1313,Z1313⟩,⟨Z2368,(R (R Z6583 u44 44) u108 108),Z2368,Z2368⟩,⟨Z3222,(R (R Z7278 u44 44) u108 108),Z3222,Z3222⟩⟩,⟨⟨Z565,(R Z4762 u72 72),Z565,Z565⟩,⟨(R u22 Z1520 22),(R (R Z5512 u90 90) u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2570 113),Z6891,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3417,Z7585,Z3417,Z3417⟩⟩,⟨⟨Z721,(R Z4912 u102 102),Z721,Z721⟩,⟨(R u104 Z1856 104),Z5670,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2806,Z7014,Z2806,Z2806⟩,⟨Z3644,Z7763,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z152,Z3874,Z152,Z152⟩,⟨(R u22 Z1084 22),(R (R Z5093 u87 87) u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2230,Z5853,Z2230,Z2230⟩,⟨Z3112,Z7190,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4393 u90 90) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1392 u95 95),(R (R (R Z5428 u87 87) u90 90) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6714,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z7305,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4817 u72 72) u90 90) u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5551 u90 90) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6915,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3462,Z7650,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z743 79),(R Z4962 u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),(R (R Z5754 u102 102) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,Z7044,Z2912,Z2912⟩,⟨Z3682,Z7817,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3745,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4989,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2009 104),(R Z5787 u120 120),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2981,Z7096,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4038 u72 72) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1261,Z5123,Z1261,Z1261⟩,⟨Z2338,Z6131,Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R (R Z7233 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z476,(R Z4698 u120 120),Z476,Z476⟩,⟨Z1455,(R Z5471 u87 87),Z1455,Z1455⟩,⟨(R u49 Z2521 49),Z6763,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),Z7433,(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨Z688,(R (R Z4859 u72 72) u102 102),Z688,Z688⟩,⟨Z1765,(R (R Z5578 u90 90) u120 120),Z1765,Z1765⟩,⟨Z2700,Z6969,Z2700,Z2700⟩,⟨Z3540,Z7696,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z969 u87 87),(R Z5023 u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2102,(R Z5807 u102 102),Z2102,Z2102⟩,⟨(R u63 Z3024 63),Z7129,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u22 Z263 22),Z4138,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1298,(R Z5163 u102 102),Z1298,Z1298⟩,⟨Z2356,Z6495,Z2356,Z2356⟩,⟨Z3210,(R (R Z7252 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z524 15),(R Z4747 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1497 u95 95),(R (R Z5492 u87 87) u106 106),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2542 49),Z6854,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,(R (R Z7481 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z708,(R Z4893 u72 72),Z708,Z708⟩,⟨Z1817,(R (R Z5622 u102 102) u120 120),Z1817,Z1817⟩,⟨Z2756,Z6990,Z2756,Z2756⟩,⟨Z3593,(R (R Z7743 u44 44) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1023,Z5049,Z1023,Z1023⟩,⟨Z2146,(R Z5835 u120 120),Z2146,Z2146⟩,⟨Z3086,(R (R Z7164 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),(R Z4346 u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,Z5186,Z1364,Z1364⟩,⟨Z2377,(R (R Z6611 u44 44) u108 108),Z2377,Z2377⟩,⟨Z3226,(R (R Z7283 u44 44) u108 108),Z3226,Z3226⟩⟩,⟨⟨(R Z588 u44 44),(R Z4767 u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1542 96),(R Z5522 u90 90),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2574 113),Z6899,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3433,(R (R Z7592 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z727 15),Z4917,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1868 u108 108),(R Z5674 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2815 63),(R (R Z7028 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3654,Z7767,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3878,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u22 Z1094 22),(R Z5097 u87 87),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2237 u108 108),Z5864,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3120 u108 108),Z7194,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4418 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1398,(R (R Z5434 u87 87) u102 102),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6723,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z7356,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4822 u72 72) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5555 u90 90) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6923,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,Z7663,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z750 79),(R Z4967 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1931,(R (R Z5758 u102 102) u120 120),Z1931,Z1931⟩,⟨(R u49 Z2932 49),Z7049,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3697,(R (R Z7836 u44 44) u108 108),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3706,(R (R Z7844 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R Z4974 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1942,(R Z5770 u106 106),Z1942,Z1942⟩,⟨(R u113 Z2947 113),Z7062,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3884,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5103 u90 90),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2300,Z5871,Z2300,Z2300⟩,⟨(R u63 Z3125 63),Z7201,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4478 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1426 96),(R Z5442 u87 87),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2478 u40 40),Z6731,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7390 u44 44) u108 108),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4829 u72 72) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1733,(R Z5561 u90 90),Z1733,Z1733⟩,⟨Z2664,Z6936,Z2664,Z2664⟩,⟨Z3496,(R (R Z7680 u44 44) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4998,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z5792 u102 102),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨Z2991,Z7105,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z237 65),(R Z4063 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),(R Z5148 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2344,(R (R Z6215 u44 44) u108 108),Z2344,Z2344⟩,⟨Z3194,Z7238,Z3194,Z3194⟩⟩,⟨⟨Z486,(R Z4733 u72 72),Z486,Z486⟩,⟨Z1471,(R (R (R Z5478 u87 87) u102 102) u120 120),Z1471,Z1471⟩,⟨(R u113 Z2527 113),Z6790,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,Z7442,Z3320,Z3320⟩⟩,⟨⟨Z693,(R (R (R Z4869 u72 72) u102 102) u106 106),Z693,Z693⟩,⟨Z1791,(R (R Z5584 u90 90) u120 120),Z1791,Z1791⟩,⟨(R u113 Z2727 113),Z6974,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3564,(R (R Z7718 u44 44) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5028 u102 102),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2109,(R Z5812 u102 102),Z2109,Z2109⟩,⟨(R u127 Z3049 127),Z7135,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4178 u120 120),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1303,Z5168,Z1303,Z1303⟩,⟨Z2361,Z6527,Z2361,Z2361⟩,⟨Z3215,(R (R Z7260 u44 44) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4754 u72 72) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1507,(R Z5501 u87 87),Z1507,Z1507⟩,⟨(R u49 Z2547 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,Z7567,Z3393,Z3393⟩⟩,⟨⟨Z714,(R (R Z4901 u72 72) u120 120),Z714,Z714⟩,⟨Z1834,Z5649,Z1834,Z1834⟩,⟨Z2774,Z6998,Z2774,Z2774⟩,⟨Z3632,Z7755,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1071 u86 86) u87 87),(R Z5054 u120 120),(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R Z2157 u44 44),(R Z5846 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3096 u44 44),Z7170,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4362 u87 87),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1376,Z5192,Z1376,Z1376⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z6675 u44 44) u108 108),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3233 63),Z7288,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z602,(R (R (R Z4806 u72 72) u87 87) u106 106),Z602,Z602⟩,⟨(R u96 (R u88 Z1643 88) 96),(R (R Z5529 u90 90) u120 120),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2597 49),Z6906,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,Z7633,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z734 15),(R Z4953 u87 87),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1894,(R Z5692 u106 106),Z1894,Z1894⟩,⟨Z2870,Z7034,Z2870,Z2870⟩,⟨Z3666,Z7794,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R (R Z7848 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),(R Z4978 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1950 u40 40),Z5774,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2956 113),Z7070,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z3990 u72 72) u87 87),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1235,(R (R Z5108 u90 90) u106 106),Z1235,Z1235⟩,⟨Z2318,(R (R Z6011 u44 44) u108 108),Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z7219,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,Z4506,Z455,Z455⟩,⟨Z1430,(R Z5450 u87 87),Z1430,Z1430⟩,⟨(R Z2503 u108 108),Z6749,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3269 63),Z7419,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4836 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1737,(R Z5565 u90 90),Z1737,Z1737⟩,⟨(R Z2673 u20 20),Z6945,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3521,Z7685,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),(R Z5012 u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R Z5798 u102 102) u106 106),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨(R Z3013 u90 90),Z7115,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z247,(R Z4109 u120 120),Z247,Z247⟩,⟨Z1291,Z5156,Z1291,Z1291⟩,⟨Z2349,Z6343,Z2349,Z2349⟩,⟨Z3199,Z7244,Z3199,Z3199⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R Z4739 u72 72),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1481,(R (R Z5485 u87 87) u120 120),Z1481,Z1481⟩,⟨(R u113 Z2531 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R (R Z7448 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z697,(R Z4877 u72 72),Z697,Z697⟩,⟨Z1799,(R Z5608 u102 102),Z1799,Z1799⟩,⟨(R u113 Z2738 113),Z6980,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R (R Z7725 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z5040 u106 106),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R Z2134 u106 106),(R Z5816 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z7148,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,(R Z4318 u87 87),Z300,Z300⟩,⟨Z1307,(R (R Z5175 u106 106) u120 120),Z1307,Z1307⟩,⟨Z2365,Z6555,Z2365,Z2365⟩,⟨Z3219,(R (R Z7267 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4759 u72 72) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u22 Z1517 22),(R (R Z5506 u87 87) u120 120),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2551 49),Z6886,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3399,Z7576,Z3399,Z3399⟩⟩,⟨⟨Z718,(R Z4907 u90 90),Z718,Z718⟩,⟨Z1848,(R Z5663 u102 102),Z1848,Z1848⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7007,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,⟨Z3639,(R (R Z7760 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,⟨(R u22 Z1081 22),(R Z5089 u87 87),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2212 u44 44),(R (R Z5850 u106 106) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3106,(R (R Z7183 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z406,(R Z4367 u87 87),Z406,Z406⟩,⟨(R Z1388 u95 95),(R (R (R Z5424 u87 87) u90 90) u106 106),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6695,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z7292,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4812 u72 72) u87 87),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5548 u90 90) u120 120),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2622 113),(R (R Z6912 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,Z7644,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z739 15),(R Z4958 u87 87),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1912,Z5704,Z1912,Z1912⟩,⟨(R (R Z2883 u24 24) u40 40),Z7041,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3675,(R (R Z7811 u44 44) u108 108),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4985,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u104 Z2004 104),(R Z5783 u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2971,Z7080,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z4014 u72 72) u102 102),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1254,(R Z5113 u90 90),Z1254,Z1254⟩,⟨Z2328,Z6043,Z2328,Z2328⟩,⟨(R u127 Z3154 127),Z7225,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z471,Z4583,Z471,Z471⟩,⟨(R u84 Z1440 84),(R (R Z5466 u87 87) u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2515 49),(R (R Z6759 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3293 127),Z7424,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z671,(R (R Z4846 u72 72) u120 120),Z671,Z671⟩,⟨(R Z1761 u102 102),(R (R Z5571 u90 90) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u84 Z2689 84),Z6963,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3536,Z7693,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),Z5020,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2090,(R Z5802 u102 102),Z2090,Z2090⟩,⟨(R (R Z3017 u90 90) u106 106),Z7125,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u22 Z259 22),Z4118,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1295,(R Z5160 u102 102),Z1295,Z1295⟩,⟨Z2353,(R (R Z6473 u44 44) u108 108),Z2353,Z2353⟩,⟨Z3203,Z7248,Z3203,Z3203⟩⟩,⟨⟨Z512,(R (R Z4744 u72 72) u106 106),Z512,Z512⟩,⟨(R Z1494 u95 95),(R (R Z5489 u87 87) u106 106),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2538 113),Z6846,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3335,Z7458,Z3335,Z3335⟩⟩,⟨⟨Z705,(R (R Z4887 u72 72) u106 106),Z705,Z705⟩,⟨Z1813,Z5616,Z1813,Z1813⟩,⟨(R u113 Z2745 113),(R (R Z6987 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3585,Z7732,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3832,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5046,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2143,(R Z5822 u106 106),Z2143,Z2143⟩,⟨Z3068,Z7160,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z309 15),(R Z4338 u87 87),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,Z5179,Z1341,Z1341⟩,⟨Z2369,Z6591,Z2369,Z2369⟩,⟨Z3223,Z7279,Z3223,Z3223⟩⟩,⟨⟨Z567,(R Z4764 u72 72),Z567,Z567⟩,⟨(R u96 Z1529 96),(R Z5517 u90 90),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2571 113),Z6893,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3418,Z7586,Z3418,Z3418⟩⟩,⟨⟨Z722,Z4913,Z722,Z722⟩,⟨(R u104 Z1857 104),Z5671,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2808 63),Z7015,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3645,Z7764,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z154,Z3875,Z154,Z154⟩,⟨(R u22 Z1085 22),(R Z5094 u87 87),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2231,Z5859,Z2231,Z2231⟩,⟨Z3115,Z7191,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z415 1),(R Z4402 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1393 u95 95),(R (R Z5429 u87 87) u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6716,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z7338 u44 44) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4818 u72 72) u90 90),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5552 u90 90) u102 102) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6916,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,Z7651,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4963 u87 87) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),(R Z5755 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),Z7045,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3684,(R (R Z7833 u44 44) u108 108),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3746,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4990,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2010 104),Z5788,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2984,Z7097,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z226 65),(R Z4042 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1273,(R Z5124 u120 120),Z1273,Z1273⟩,⟨Z2339,(R (R Z6151 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u127 Z3165 127),Z7234,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z477,Z4706,Z477,Z477⟩,⟨Z1464,(R Z5472 u87 87),Z1464,Z1464⟩,⟨(R u49 Z2522 49),Z6782,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7434,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨Z689,(R (R Z4861 u72 72) u106 106),Z689,Z689⟩,⟨Z1786,(R Z5579 u90 90),Z1786,Z1786⟩,⟨(R u49 Z2706 49),Z6970,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3542,(R (R Z7700 u44 44) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5024 u102 102),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2104,(R (R Z5808 u102 102) u120 120),Z2104,Z2104⟩,⟨(R u63 Z3025 63),Z7131,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u22 Z267 22),Z4142,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1299,(R Z5164 u102 102),Z1299,Z1299⟩,⟨Z2357,Z6511,Z2357,Z2357⟩,⟨Z3211,Z7253,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4748 u72 72) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1499 u95 95),(R (R Z5493 u87 87) u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2543 49),(R (R Z6869 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3357,(R (R Z7482 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z709,(R Z4894 u72 72),Z709,Z709⟩,⟨Z1818,(R Z5634 u106 106),Z1818,Z1818⟩,⟨Z2767,Z6991,Z2767,Z2767⟩,⟨Z3595,Z7744,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1025 22),Z5050,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2153,Z5837,Z2153,Z2153⟩,⟨(R Z3092 u44 44),(R (R Z7165 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4350 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1366,Z5188,Z1366,Z1366⟩,⟨Z2378,Z6615,Z2378,Z2378⟩,⟨Z3227,(R (R Z7284 u44 44) u108 108),Z3227,Z3227⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4799 u72 72) u87 87) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5523 u90 90) u102 102),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2575 113),Z6901,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3434,(R (R Z7600 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z728 15),(R Z4918 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,(R Z5676 u102 102),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R (R Z7029 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3656,Z7768,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3879,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u22 Z1095 22),(R Z5098 u87 87),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2238 u108 108),Z5865,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3121 u108 108),(R (R Z7197 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4422,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1404,(R (R Z5436 u87 87) u106 106),Z1404,Z1404⟩,⟨Z2454,(R (R Z6726 u44 44) u108 108),Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R (R Z7357 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R (R Z6927 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3488,Z7665,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z751 79),(R Z4969 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1932,(R Z5759 u102 102),Z1932,Z1932⟩,⟨Z2935,Z7050,Z2935,Z2935⟩,⟨Z3699,Z7839,Z3699,Z3699⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29040 ok29040)
