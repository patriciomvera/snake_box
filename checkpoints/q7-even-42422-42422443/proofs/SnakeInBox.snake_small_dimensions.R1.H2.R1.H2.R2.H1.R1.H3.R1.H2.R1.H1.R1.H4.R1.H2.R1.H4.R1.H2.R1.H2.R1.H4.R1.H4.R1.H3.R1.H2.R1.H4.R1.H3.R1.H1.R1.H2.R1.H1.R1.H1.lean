import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s22143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119857237147676) (lf 57349) (lf 57349)) (node (lf 16443154581) (lf 97867675353126) (lf 16443154581) (lf 16443154581)) (lf 16980386013) (lf 3244301)) (node (node (lf 5167620113) (lf 136352864600136) (lf 5167620113) (lf 5167620113)) (node (lf 175930450911264) (lf 7748542345840383574084) (lf 175930450911264) (lf 175930450911264)) (lf 66528037642313) (lf 3293515)) (node (node (lf 14429905047) (lf 9298140883638609985564) (lf 14429905047) (lf 14429905047)) (lf 1663051) (lf 16309182643) (lf 10939924496)) (node (node (lf 1035927981531652258) (lf 9298122889031309770816) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 16443285653) (lf 16846315739) (lf 918839888039215168))) (node (node (node (lf 1335443) (lf 16107044904) (lf 1335443) (lf 1335443)) (node (lf 1107986675685179542) (lf 134152364916786) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 140752589652128) (lf 3490079)) (node (node (lf 13892706443) (lf 136353804124246) (lf 13892706443) (lf 13892706443)) (lf 11953832472922519257092) (lf 1080992019110461640) (lf 3391835)) (node (node (lf 1286173) (lf 918844280247222312) (lf 1286173) (lf 1286173)) (lf 8634004080183119200394) (lf 136905641205941) (lf 11678277678)) (node (node (lf 1360147563759845390) (lf 9298167929425630068808) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 135254360244374) (lf 1153060609606975708) (lf 85771570872336))) (node (node (node (lf 2617319431) (lf 113261777895476) (lf 2617319431) (lf 2617319431)) (node (lf 136902151184565) (lf 1622086) (lf 136902151184565) (lf 136902151184565)) (lf 1990851) (lf 3326259)) (node (node (lf 5570453523) (lf 1008892084880736284) (lf 5570453523) (lf 5570453523)) (lf 118211393167559) (lf 7584210991) (lf 3178857)) (node (node (lf 1319063) (lf 8265042160611307880494) (lf 1319063) (lf 1319063)) (lf 14765629636) (lf 16577781975) (lf 13691805772)) (node (node (lf 11289920813158069854226) (lf 9298167939321234718810) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 121510733373595) (lf 8658034801) (lf 6641530507245635469328))) (node (node (node (lf 40134926016521) (lf 136351925076026) (lf 40134926016521) (lf 40134926016521)) (node (lf 1532061) (lf 127554489745446) (lf 1532061) (lf 1532061)) (lf 6912794663) (lf 3506497)) (node (node (lf 1243022086335799314) (lf 8265006121918684200988) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 7047028807) (lf 16175194345) (lf 3178869)) (node (node (lf 15101075617) (lf 8265123228703135580212) (lf 15101075617) (lf 15101075617)) (lf 14698602707) (lf 141303956185273) (lf 981874339434151964)) (node (node (lf 64325255864371) (lf 7305793433487435923464) (lf 64325255864371) (lf 64325255864371)) (lf 51133398229021) (lf 3187075) (lf 8855301925681393827856)))) (node (node (node (node (lf 1106053) (lf 138548935098396) (lf 1106053) (lf 1106053)) (node (lf 11437512781245968695318) (lf 1359910) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 139103322218653) (lf 3375377)) (node (node (lf 147339658625028) (lf 119860458373196) (lf 147339658625028) (lf 147339658625028)) (node (lf 12953526433) (lf 134153572876356) (lf 12953526433) (lf 12953526433)) (lf 108807751488355205487820872) (lf 3440975)) (node (node (lf 3959660571) (lf 819754091852234792) (lf 3959660571) (lf 3959660571)) (lf 120410416455883) (lf 68727597867061) (lf 864780748316999696)) (node (node (lf 57728185999399) (lf 9298140903429819285568) (lf 57728185999399) (lf 57728185999399)) (lf 134154513055892) (lf 16846119099) (lf 1080969474624847936))) (node (node (node (lf 73733) (lf 102266258800686) (lf 73733) (lf 73733)) (node (lf 31339772813353) (lf 115461069619256) (lf 31339772813353) (lf 31339772813353)) (lf 1892581) (lf 3309863)) (node (node (lf 7600842263877932630150) (lf 136354072559706) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 13758963909) (lf 16040943819) (lf 3318163)) (node (node (lf 10478164982626875818004) (lf 927853678659469352) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 5167996997) (lf 9298276040563618513076) (lf 13087703092)) (node (node (lf 130853629116558) (lf 9150548943038434689100) (lf 130853629116558) (lf 130853629116558)) (lf 8120885321) (lf 2105595) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 131953475846196) (lf 10134560903) (lf 10134560903)) (node (lf 136352328261814) (lf 1654858) (lf 136352328261814) (lf 136352328261814)) (lf 860261) (lf 3359031)) (node (node (lf 14161191059) (lf 7379508363183486566428) (lf 14161191059) (lf 14161191059)) (lf 118210990497927) (lf 16175194319) (lf 3178861)) (node (node (lf 1237135) (lf 7084387492795500675124) (lf 1237135) (lf 1237135)) (lf 1504262753983447054) (lf 2039929) (lf 14631329882)) (node (node (lf 133602945179827) (lf 91268592222216) (lf 133602945179827) (lf 133602945179827)) (lf 138003407855771) (lf 8657969217) (lf 8855139796094808195088))) (node (node (node (lf 9740205152083120300036) (lf 117660629778496) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1581213) (lf 7453367412465659838520) (lf 1581213) (lf 1581213)) (lf 15638257831) (lf 3195205)) (node (node (lf 12147925139) (lf 7600959364060951412764) (lf 12147925139) (lf 12147925139)) (lf 4899512329) (lf 7986913395) (lf 3424633)) (node (node (lf 1368103) (lf 8855446061760190873654) (lf 1368103) (lf 1368103)) (lf 14698569875) (lf 1121531563521933496) (lf 1134996726765027356)) (node (node (lf 1387172460663054386) (lf 127552476479496) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 68725987057693) (lf 3260675) (lf 8855419019271705673744)))) (node (node (node (node (lf 1597573) (lf 12482723880) (lf 1597573) (lf 1597573)) (node (lf 135802102669491) (lf 134151559610406) (lf 135802102669491) (lf 135802102669491)) (lf 9298167940976811278492) (lf 3178773)) (node (node (lf 3154255887) (lf 138552156323916) (lf 3154255887) (lf 3154255887)) (node (lf 614467) (lf 120960372670546) (lf 614467) (lf 614467)) (lf 132506789404873) (lf 3162451)) (node (node (lf 10537361547) (lf 927840484519739432) (lf 10537361547) (lf 10537361547)) (lf 120410282221707) (lf 13724936103172250566708) (lf 981874338628845584)) (node (node (lf 1333122668064743462) (lf 8043699260418551283784) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 5839151175) (lf 8389615709) (lf 927853684363739212))) (node (node (node (lf 565253) (lf 123156980039726) (lf 565253) (lf 565253)) (node (lf 66524279136297) (lf 108864805060676) (lf 66524279136297) (lf 66524279136297)) (lf 1876131) (lf 3195179)) (node (node (lf 1224996691971784712) (lf 138553498501216) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 15369609413) (lf 8389533773) (lf 3490145)) (node (node (lf 14832378013) (lf 1008926169741606952) (lf 14832378013) (lf 14832378013)) (lf 6241755205) (lf 8121147447) (lf 13087752250)) (node (node (lf 16174817455) (lf 9150566957436944203852) (lf 16174817455) (lf 16174817455)) (lf 1794139) (lf 2056431) (lf 112159850332176))) (node (node (node (lf 13355835527) (lf 109963377180726) (lf 13355835527) (lf 13355835527)) (node (lf 12550824091) (lf 1900648) (lf 12550824091) (lf 12550824091)) (lf 7852564549) (lf 3359035)) (node (node (lf 14161240211) (lf 8264952078723155656732) (lf 14161240211) (lf 14161240211)) (lf 7896134315035445444742) (lf 16040911055) (lf 3309933)) (node (node (lf 4362346525) (lf 8855301945472603127860) (lf 4362346525) (lf 4362346525)) (lf 130855776895118) (lf 8121032761) (lf 16644333688)) (node (node (lf 133603213631667) (lf 108860778528776) (lf 133603213631667) (lf 133603213631667)) (lf 1126020867820241050) (lf 17249050849) (lf 1080943082922639376))) (node (node (node (lf 900799099506311300) (lf 136352327729216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 2072757) (lf 111063023042616) (lf 2072757) (lf 2072757)) (lf 16577781927) (lf 3342661)) (node (node (lf 810733704834072708) (lf 9298059818845317169180) (lf 810733704834072708) (lf 810733704834072708)) (lf 110514274869385) (lf 16577896691) (lf 3219847)) (node (node (lf 56628540153895) (lf 8043681241621995257920) (lf 56628540153895) (lf 56628540153895)) (lf 16443482323) (lf 8389615731) (lf 131952334995496)) (node (node (lf 101716973740181) (lf 101165002326036) (lf 101716973740181) (lf 101716973740181)) (lf 139103322218715) (lf 3326211) (lf 9298239956233342550032)))) (node (node (node (node (lf 1597575) (lf 13825065000) (lf 1597575) (lf 1597575)) (node (lf 135801968418983) (lf 111062620389426) (lf 135801968418983) (lf 135801968418983)) (lf 141302345474209) (lf 3391773)) (node (node (lf 9731956875) (lf 136353267253326) (lf 9731956875) (lf 9731956875)) (lf 1663171) (lf 136904835899593) (lf 3178841)) (node (node (lf 12550627467) (lf 1135006070465789992) (lf 12550627467) (lf 12550627467)) (lf 129206509461643) (lf 16980549875) (lf 10940022812)) (node (node (lf 2441274) (lf 8265123239698251857992) (lf 2441274) (lf 2441274)) (lf 118211661586583) (lf 16980599005) (lf 1080977171206242382))) (node (node (node (lf 13221666949) (lf 100067638165556) (lf 13221666949) (lf 13221666949)) (node (lf 66524816023593) (lf 120959433146436) (lf 66524816023593) (lf 66524816023593)) (lf 1892515) (lf 3359023)) (node (node (lf 1204243) (lf 810733698323644444) (lf 1204243) (lf 1204243)) (lf 56630687948871) (lf 200119438573644) (lf 3195235)) (node (node (lf 221207) (lf 7084360467899201519662) (lf 221207) (lf 221207)) (lf 120960038027460) (lf 16712130775) (lf 13423108168)) (node (node (lf 131954281660560) (lf 9298239989218691383372) (lf 131954281660560) (lf 131954281660560)) (lf 121510733439179) (lf 8658067577) (lf 123154966773776))) (node (node (node (lf 7305658333200028598407) (lf 105565599039546) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953542837) (lf 134155183489116) (lf 12953542837) (lf 12953542837)) (lf 134155989721284) (lf 3375425)) (node (node (lf 29139004465171) (lf 7084387479601361141788) (lf 29139004465171) (lf 29139004465171)) (lf 1646665) (lf 1974385) (lf 3457393)) (node (node (lf 6510092321) (lf 8855337974269622157364) (lf 6510092321) (lf 6510092321)) (lf 63228026216531) (lf 136905775456441) (lf 89620666974236)) (node (node (lf 8929061900174174208146) (lf 134149546344456) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 53332555817037) (lf 17248952545) (lf 7379535378184181071888))) (node (node (node (lf 13624270987) (lf 117661166649416) (lf 13624270987) (lf 13624270987)) (node (lf 1581121) (lf 134152767569976) (lf 1581121) (lf 1581121)) (lf 66528037642343) (lf 3293511)) (node (node (lf 12282159251) (lf 9150503880653881835548) (lf 12282159251) (lf 12282159251)) (lf 110514207752328) (lf 16577880275) (lf 3359103)) (node (node (lf 10847144912193109417990) (lf 8855355995265201438784) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 16443400341) (lf 16980599027) (lf 1135007172595253302)) (node (node (lf 134702322573461) (lf 115458653700116) (lf 134702322573461) (lf 134702322573461)) (lf 139103053766861) (lf 3293449) (lf 105563585773596))))) (node (node (node (node (node (lf 155653) (lf 123155772080156) (lf 155653) (lf 155653)) (node (lf 1098979476296319124) (lf 101166210285606) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 15101304989) (lf 3260685)) (node (node (lf 147336437301252) (lf 138551887888456) (lf 147336437301252) (lf 147336437301252)) (node (lf 1581241) (lf 8117477227315245695044) (lf 1581241) (lf 1581241)) (lf 66528037642281) (lf 3342667)) (node (node (lf 963870385950048390) (lf 9150593952646429409308) (lf 963870385950048390) (lf 963870385950048390)) (lf 50033081294923) (lf 9224480056519836713138) (lf 734172510832263184)) (node (node (lf 1035923583015338118) (lf 8265123235300205346880) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 134155184259268) (lf 16846315707) (lf 918841539252813888))) (node (node (node (lf 1597587) (lf 16643981352) (lf 1597587) (lf 1597587)) (node (lf 1107986125593821334) (lf 107764488110136) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 17181712544) (lf 3522847)) (node (node (lf 11745222791) (lf 138552827412566) (lf 11745222791) (lf 11745222791)) (lf 97926681079912863791333380) (lf 1117020816129425608) (lf 3473755)) (node (node (lf 1946378261) (lf 981894675969933352) (lf 1946378261) (lf 1946378261)) (lf 8634058123378647646346) (lf 16712114357) (lf 11677491246)) (node (node (lf 11745419407) (lf 9298239987019668127816) (lf 11745419407) (lf 11745419407)) (lf 1108003719927611542) (lf 1007735) (lf 9664004112))) (node (node (node (lf 4764803079) (lf 117659824472116) (lf 4764803079) (lf 4764803079)) (node (lf 105565532897460) (lf 115462009143366) (lf 105565532897460) (lf 105565532897460)) (lf 1990819) (lf 3375413)) (node (node (lf 10134659219) (lf 1134992876326158364) (lf 10134659219) (lf 10134659219)) (lf 127007486189767) (lf 7449731119) (lf 3211625)) (node (node (lf 1319055) (lf 9150503890549486485550) (lf 1319055) (lf 1319055)) (lf 1695823) (lf 16577781943) (lf 13826023502)) (node (node (lf 11289920815357093109778) (lf 9298240000213807661152) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 138003542139035) (lf 8658034785) (lf 7379400270195359711248))) (node (node (node (lf 9740205138888510980100) (lf 109964048269376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2072763) (lf 134151559610406) (lf 2072763) (lf 2072763)) (lf 16040927463) (lf 3522881)) (node (node (lf 1243022085866012676) (lf 8855301932278463594524) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 4899528713) (lf 17248952553) (lf 3277173)) (node (node (lf 1008911880453062800) (lf 9298167918430513791028) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 16309215443) (lf 1153058410315284712) (lf 1008895937198424092)) (node (node (lf 64324987412501) (lf 107761266884616) (lf 64324987412501) (lf 64324987412501)) (lf 68725718605853) (lf 3195139) (lf 8043681215233716191248)))) (node (node (node (node (lf 1138821) (lf 11677319208) (lf 1138821) (lf 1138821)) (node (lf 11437512781245968597014) (lf 115459861659686) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 16980353229) (lf 3457297)) (node (node (lf 1207006483456327684) (lf 123158993305676) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 1597507) (lf 120959567364166) (lf 1597507) (lf 1597507)) (lf 108807456308923179341512744) (lf 3457359)) (node (node (lf 6107144219) (lf 864790088797028392) (lf 6107144219) (lf 6107144219)) (lf 129206509478091) (lf 13724936103172250681444) (lf 900809545336029200)) (node (node (lf 57727112241161) (lf 8855446067257749012544) (lf 57727112241161) (lf 57727112241161)) (lf 1098999269451923604) (lf 9298289549712696230074) (lf 1135012670153392192))) (node (node (node (lf 1409359877) (lf 105564793733166) (lf 1409359877) (lf 1409359877)) (node (lf 66524279136309) (lf 120958627840056) (lf 66524279136309) (lf 66524279136309)) (lf 1925349) (lf 3424553)) (node (node (lf 1187857) (lf 138553095848026) (lf 1187857) (lf 1187857)) (lf 112713432342661) (lf 16846250187) (lf 3375457)) (node (node (lf 10537361557) (lf 1008918473160097832) (lf 10537361557) (lf 10537361557)) (lf 6241755211) (lf 2023543) (lf 12215148598)) (node (node (lf 1581231) (lf 9298122895628379537484) (lf 1581231) (lf 1581231)) (lf 8120967241) (lf 2105591) (lf 102264245534736))) (node (node (node (lf 11208302727) (lf 136351522422836) (lf 11208302727) (lf 11208302727)) (node (lf 136352328261812) (lf 115462277578826) (lf 136352328261812) (lf 136352328261812)) (lf 7852597349) (lf 3408183)) (node (node (lf 12013723795) (lf 7527082315773431414812) (lf 12013723795) (lf 12013723795)) (lf 127008023109831) (lf 16175194287) (lf 3195245)) (node (node (lf 87971266216078) (lf 7600923348458071916596) (lf 87971266216078) (lf 87971266216078)) (lf 12322920480632667160590) (lf 8121147497) (lf 15033720928)) (node (node (lf 133603213615283) (lf 97865662087176) (lf 133603213615283) (lf 133603213615283)) (lf 138003407790235) (lf 8657838145) (lf 9297861653864642740240))) (node (node (node (lf 110510650499207) (lf 119859653066816) (lf 110510650499207) (lf 110510650499207)) (node (lf 2072769) (lf 107764488110136) (lf 2072769) (lf 2072769)) (lf 16040911047) (lf 3227973)) (node (node (lf 10537312389) (lf 8043681221830785957916) (lf 10537312389) (lf 10537312389)) (lf 57729259970569) (lf 7852679251) (lf 3449251)) (node (node (lf 30239724216359) (lf 7379562422871689527354) (lf 30239724216359) (lf 30239724216359)) (lf 133605361344659) (lf 1153058410315186360) (lf 105564055535656)) (node (node (lf 11363716797751741530132) (lf 134149546344456) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 68725718491165) (lf 3285391) (lf 9298140877041540218896)))) (node (node (node (node (lf 1138823) (lf 12885426216) (lf 1138823) (lf 1138823)) (node (lf 101717107859607) (lf 101167015591986) (lf 101717107859607) (lf 101717107859607)) (lf 1843297) (lf 3277077)) (node (node (lf 5301739535) (lf 117661569302606) (lf 5301739535) (lf 5301739535)) (node (lf 680003) (lf 134154512400466) (lf 680003) (lf 680003)) (lf 136904835915977) (lf 3195219)) (node (node (lf 14698127515) (lf 963869282075574312) (lf 14698127515) (lf 14698127515)) (lf 129206375243915) (lf 139104933028083) (lf 1008895936393117712)) (node (node (lf 10920940896786378440712) (lf 8265060189303468556360) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 5839151127) (lf 8389566557) (lf 1008918477656555596))) (node (node (node (lf 4630683653) (lf 131953073193006) (lf 4630683653) (lf 4630683653)) (node (lf 35737953542185) (lf 111063828348996) (lf 35737953542185) (lf 35737953542185)) (lf 1925351) (lf 3244331)) (node (node (lf 9731956873) (lf 136355548954736) (lf 9731956873) (lf 9731956873)) (lf 13758931077) (lf 1639378441600794700) (lf 3514795)) (node (node (lf 14832345237) (lf 1135026961187029032) (lf 14832345237) (lf 14832345237)) (lf 630853) (lf 7986667575) (lf 12886237248)) (node (node (lf 1581201) (lf 9298140910026889052236) (lf 1581201) (lf 1581201)) (lf 12765561280206010400794) (lf 2023663) (lf 113259361976336))) (node (node (node (lf 11208417415) (lf 112162400469046) (lf 11208417415) (lf 11208417415)) (node (lf 16845856947) (lf 1998964) (lf 16845856947) (lf 16845856947)) (lf 16443580645) (lf 3391803)) (node (node (lf 14161436819) (lf 8855247889082935050268) (lf 14161436819) (lf 14161436819)) (lf 8486430125394151096454) (lf 16040911023) (lf 3342701)) (node (node (lf 6509830173) (lf 9298023803242437673012) (lf 6509830173) (lf 6509830173)) (lf 130855776862350) (lf 113643749955258445950943288) (lf 16644595832)) (node (node (lf 6863008549520194945170) (lf 1114120) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1126020867820175514) (lf 17249018097) (lf 1134986279256391696))) (node (node (node (lf 109960357789828) (lf 138551351017536) (lf 109960357789828) (lf 109960357789828)) (node (lf 16980025501) (lf 115461069619256) (lf 16980025501) (lf 16980025501)) (lf 15503777959) (lf 3162439)) (node (node (lf 1237015) (lf 8043699236229295472668) (lf 1237015) (lf 1237015)) (lf 128106595147913) (lf 16846332147) (lf 3391869)) (node (node (lf 56628540137479) (lf 8855337980866691924032) (lf 56628540137479) (lf 56628540137479)) (lf 14832787605) (lf 8389615707) (lf 864791194952532022)) (node (node (lf 134702591025331) (lf 107762072190996) (lf 134702591025331) (lf 134702591025331)) (lf 14832853197) (lf 3178761) (lf 10469310492)))) (node (node (node (node (lf 1204363) (lf 14362001448) (lf 1204363) (lf 1204363)) (node (lf 828762948696850582) (lf 1458226) (lf 828762948696850582) (lf 828762948696850582)) (lf 17181712604) (lf 3490077)) (node (node (lf 9731956871) (lf 138552290541646) (lf 9731956871) (lf 9731956871)) (lf 1728707) (lf 136905372803273) (lf 3211609)) (node (node (lf 14698111115) (lf 918836583665713192) (lf 14698111115) (lf 14698111115)) (lf 129207314768011) (lf 139104933028069) (lf 13087506460)) (node (node (lf 1433647) (lf 8855419050058031251528) (lf 1433647) (lf 1433647)) (lf 135254360342726) (lf 17249050869) (lf 1008923977362178134))) (node (node (node (lf 107762072748165) (lf 105565196386356) (lf 107762072748165) (lf 107762072748165)) (node (lf 11511308765289750364200) (lf 127556503011396) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 1990891) (lf 3506479)) (node (node (lf 1543675923) (lf 900805692213231644) (lf 1543675923) (lf 1543675923)) (lf 47834057990151) (lf 1957999) (lf 3228003)) (node (node (lf 221199) (lf 9297969756748374245422) (lf 221199) (lf 221199)) (lf 13758972100) (lf 16712130743) (lf 13423370312)) (node (node (lf 1466419) (lf 9298276018015710412876) (lf 1466419) (lf 1466419)) (lf 138003542139091) (lf 8658067569) (lf 131951059927056))) (node (node (node (lf 1122313) (lf 109963645616186) (lf 1122313) (lf 1122313)) (node (lf 1581243) (lf 134155988795496) (lf 1581243) (lf 1581243)) (lf 1892455) (lf 3408193)) (node (node (lf 29139004465157) (lf 7379562406379015110684) (lf 29139004465157) (lf 29139004465157)) (lf 4899528773) (lf 7584211049) (lf 3482023)) (node (node (lf 10805813393) (lf 9298059832039456702516) (lf 10805813393) (lf 10805813393)) (lf 50033618214931) (lf 141303956283625) (lf 819744752848519196)) (node (node (lf 8929061901273685835922) (lf 7231952413996934955016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 68725987057755) (lf 17248821441) (lf 7379562399781945344016))) (node (node (node (lf 13624369291) (lf 119860189937736) (lf 13624369291) (lf 13624369291)) (node (lf 175926222979104) (lf 7453376426261984362564) (lf 175926222979104) (lf 175926222979104)) (lf 62129454243881) (lf 3342663)) (node (node (lf 14429642899) (lf 9298077833243826683932) (lf 14429642899) (lf 14429642899)) (lf 1044945627757707400) (lf 16577880243) (lf 3383707)) (node (node (lf 100617059360903) (lf 9150503900445091135552) (lf 100617059360903) (lf 100617059360903)) (lf 16443482309) (lf 16980599019) (lf 1116994973108994106)) (node (node (lf 12416622741) (lf 127553281785876) (lf 12416622741) (lf 12416622741)) (lf 121510733389981) (lf 3326217) (lf 109961632350236))))) (node (node (node (node (node (lf 155655) (lf 131951865233436) (lf 155655) (lf 155655)) (node (lf 1499191) (lf 107763280150566) (lf 1499191) (lf 1499191)) (lf 139103322218701) (lf 3293453)) (node (node (lf 1207006483456327684) (lf 113263388508236) (lf 1207006483456327684) (lf 1207006483456327684)) (node (lf 12953526433) (lf 120959433146436) (lf 12953526433) (lf 12953526433)) (lf 62129453998121) (lf 3359055)) (node (node (lf 1269787) (lf 9298167905236374257692) (lf 1269787) (lf 1269787)) (lf 1486230763086635074) (lf 2007157) (lf 89619861667856)) (node (node (lf 1035927981061849222) (lf 8855419045659984740416) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 120960373522580) (lf 16846250203) (lf 927847087293972544))) (node (node (node (lf 7158066364012550996100) (lf 16912449576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515577) (lf 108863999754296) (lf 1515577) (lf 1515577)) (lf 942183) (lf 3162407)) (node (node (lf 13892706439) (lf 123159932829786) (lf 13892706439) (lf 13892706439)) (lf 11953940559313576148996) (lf 1117024664621465800) (lf 3490139)) (node (node (lf 6241361947) (lf 1008916274136809512) (lf 6241361947) (lf 6241361947)) (lf 8634058124478159274122) (lf 16980549861) (lf 13087653934)) (node (node (lf 16040452263) (lf 9298276015816687157320) (lf 16040452263) (lf 16040452263)) (lf 6510272585) (lf 974959) (lf 95667175669776))) (node (node (node (lf 4765048839) (lf 119858847760436) (lf 4765048839) (lf 4765048839)) (node (lf 1116998273120780468) (lf 120959567364166) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 8929278100447367282850) (lf 3391797)) (node (node (lf 10403094675) (lf 7084333436405832597532) (lf 10403094675) (lf 10403094675)) (lf 113812943986823) (lf 16175194347) (lf 3260777)) (node (node (lf 1269911) (lf 8855446057362144362542) (lf 1269911) (lf 1269911)) (lf 1504262753983479878) (lf 16577650871) (lf 14362632278)) (node (node (lf 102816619602099) (lf 9298276037806919712880) (lf 102816619602099) (lf 102816619602099)) (lf 138003407855819) (lf 8658034753) (lf 8043483056850111528976))) (node (node (node (lf 9740205152082650513412) (lf 112163071557696) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16980074653) (lf 120958225186866) (lf 16980074653) (lf 16980074653)) (lf 16577798375) (lf 3547567)) (node (node (lf 1243022086335799300) (lf 9298023790048298139676) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 57729259986953) (lf 140753663541480) (lf 3309941)) (node (node (lf 1368227) (lf 8265060179407863906358) (lf 1368227) (lf 1368227)) (lf 14430134419) (lf 9445854497302812360888) (lf 1080953531236483100)) (node (node (lf 64325255864341) (lf 108860778528776) (lf 64325255864341) (lf 64325255864341)) (lf 68725987057741) (lf 3219847) (lf 9298059812248247402512)))) (node (node (node (node (lf 1204357) (lf 12080021544) (lf 1204357) (lf 1204357)) (node (lf 101717107957927) (lf 120957419880486) (lf 101717107957927) (lf 101717107957927)) (lf 14832738461) (lf 3490065)) (node (node (lf 1171471) (lf 131955086458956) (lf 1171471) (lf 1171471)) (node (lf 565315) (lf 127556637229126) (lf 565315) (lf 565315)) (lf 108807751456828358694338600) (lf 3490127)) (node (node (lf 6107389979) (lf 900818886352863272) (lf 6107389979) (lf 6107389979)) (lf 113813212455051) (lf 13724918087124272316468) (lf 918823943845543952)) (node (node (lf 57728185999369) (lf 9298167925027583557696) (lf 57728185999369) (lf 57728185999369)) (lf 134155184144532) (lf 2072701) (lf 918844286085726280))) (node (node (node (lf 4630585349) (lf 112161863598126) (lf 4630585349) (lf 4630585349)) (node (lf 35737953558569) (lf 127555697705016) (lf 35737953558569) (lf 35737953558569)) (lf 1990885) (lf 3457321)) (node (node (lf 1140973577) (lf 131956428636256) (lf 1140973577) (lf 1140973577)) (lf 15369576645) (lf 137454927306954) (lf 3408225)) (node (node (lf 14832345243) (lf 1135019264605519912) (lf 14832345243) (lf 14832345243)) (lf 630859) (lf 8121147507) (lf 13087719478)) (node (node (lf 1433745) (lf 8265123241897275113548) (lf 1433745) (lf 1433745)) (lf 189122443133000) (lf 2105583) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 138550545711156) (lf 13355786375) (lf 13355786375)) (node (lf 1531963) (lf 1720402) (lf 1531963) (lf 1531963)) (lf 958565) (lf 3424567)) (node (node (lf 14161207443) (lf 7600869292068403839004) (lf 14161207443) (lf 14161207443)) (lf 118211393151111) (lf 16040943823) (lf 3244397)) (node (node (lf 1318945) (lf 8043645206227906461748) (lf 1318945) (lf 1318945)) (lf 130855776895174) (lf 8121131113) (lf 15033983072)) (node (node (lf 133602810945683) (lf 101164197019656) (lf 133602810945683) (lf 133602810945683)) (lf 1126020867820241098) (lf 17249050873) (lf 900799095143464976))) (node (node (node (lf 110510650499205) (lf 123158187999296) (lf 110510650499205) (lf 110510650499205)) (node (lf 16980123805) (lf 8560172056890246201400) (lf 16980123805) (lf 16980123805)) (lf 16040911015) (lf 3260741)) (node (node (lf 12147990677) (lf 8265042150715703230492) (lf 12147990677) (lf 12147990677)) (lf 7047028745) (lf 7852679219) (lf 3539321)) (node (node (lf 56628003282983) (lf 9150449853951027707962) (lf 56628003282983) (lf 56628003282983)) (lf 8929206034056095482002) (lf 1153058410180968632) (lf 113260637044776)) (node (node (lf 1387172460663054356) (lf 91269397528596) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 15101305051) (lf 3293443) (lf 9150593946049359642640)))) (node (node (node (node (lf 1204359) (lf 13422362664) (lf 1204359) (lf 1204359)) (node (lf 135802102669479) (lf 107764085456946) (lf 135802102669479) (lf 135802102669479)) (lf 6510321697) (lf 3293461)) (node (node (lf 5301723143) (lf 123159127523406) (lf 5301723143) (lf 5301723143)) (node (lf 1614019) (lf 127558113624156) (lf 1614019) (lf 1614019)) (lf 136905372803301) (lf 3277139)) (node (node (lf 12550627475) (lf 981883680853491752) (lf 12550627475) (lf 12550627475)) (lf 129207314800843) (lf 16712114419) (lf 1080953530431176720)) (node (node (lf 1333122668064743432) (lf 9298077857433082495048) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 7986667591) (lf 14020102025499227619420) (lf 1080976071694614604))) (node (node (node (lf 10000343173) (lf 136351119769646) (lf 10000343173) (lf 10000343173)) (node (lf 66524816023605) (lf 1605700) (lf 66524816023605) (lf 66524816023605)) (lf 1990887) (lf 3260715)) (node (node (lf 10805715081) (lf 138554572243056) (lf 10805715081) (lf 10805715081)) (lf 8412634141899923931268) (lf 200118633267276) (lf 3539297)) (node (node (lf 990879889489084564) (lf 1080987063388209192) (lf 990879889489084564) (lf 990879889489084564)) (lf 761933) (lf 16712130803) (lf 12885450816)) (node (node (lf 1974465) (lf 9150593979034708475980) (lf 1974465) (lf 1974465)) (lf 12765696388745191374874) (lf 140754267586798) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (node (lf 16845856923) (lf 134154512400466) (lf 16845856923) (lf 16845856923)) (lf 15638241477) (lf 3506491)) (node (node (lf 7748434236364146507923) (lf 9297969746852769595420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8486466154191170060422) (lf 16040714415) (lf 3285391)) (node (node (lf 4362346513) (lf 7527172400960118521908) (lf 4362346513) (lf 4362346513)) (lf 1071970524325265550) (lf 136905775554793) (lf 16912769148)) (node (node (lf 8929061901273753084066) (lf 120955406614536) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1126020317460381850) (lf 17249018081) (lf 7084360451406527102992))) (node (node (node (lf 109960827576454) (lf 112163608428616) (lf 109960827576454) (lf 109960827576454)) (node (lf 2072733) (lf 120958627840056) (lf 2072733) (lf 2072733)) (lf 9076870068535266164902) (lf 3211591)) (node (node (lf 5838659591) (lf 8265060165114212745244) (lf 5838659591) (lf 5838659591)) (lf 128106595131529) (lf 16443662547) (lf 3416479)) (node (node (lf 10847144907794660253702) (lf 8043699256020504772672) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 16443400389) (lf 8389615675) (lf 1008906383028650038)) (node (node (lf 12148170901) (lf 108861583835156) (lf 12148170901) (lf 12148170901)) (lf 16980353243) (lf 3211529) (lf 95667980976156)))) (node (node (node (node (lf 1335435) (lf 14630469672) (lf 1335435) (lf 1335435)) (node (lf 1107986675685277862) (lf 115460666966066) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 15101296800) (lf 3522845)) (node (node (lf 13892722831) (lf 123159664394326) (lf 13892722831) (lf 13892722831)) (lf 1613893) (lf 9150666052579048063176) (lf 3293529)) (node (node (lf 14698373275) (lf 900825483422728232) (lf 14698373275) (lf 14698373275)) (lf 8634058124478226456770) (lf 16980582645) (lf 1335336)) (node (node (lf 3154436111) (lf 9298140907827865796680) (lf 3154436111) (lf 3154436111)) (lf 118211594469526) (lf 17249050845) (lf 1080987066810892384))) (node (node (node (lf 1105927) (lf 109963242962996) (lf 1105927) (lf 1105927)) (node (lf 136901614297269) (lf 134153572876356) (lf 136901614297269) (lf 136901614297269)) (lf 1925315) (lf 3162419)) (node (node (lf 3422724115) (lf 918820090991149084) (lf 3422724115) (lf 3422724115)) (lf 98531217785703672605851654) (lf 7584211047) (lf 3309923)) (node (node (lf 1288047087359016974) (lf 7379562416274619760686) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 14765629642) (lf 16577880279) (lf 13691543628)) (node (node (lf 32439284441139) (lf 8855446079352376918102) (lf 32439284441139) (lf 32439284441139)) (lf 121510733439131) (lf 8658067553) (lf 136349106503696))) (node (node (node (lf 22541129293831) (lf 112162668904506) (lf 22541129293831) (lf 22541129293831)) (node (lf 12953542813) (lf 101166210285606) (lf 12953542813) (lf 12953542813)) (lf 7047274567) (lf 3440961)) (node (node (lf 10182836931262867980292) (lf 7600923335263932383260) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 57729259987013) (lf 8657969257) (lf 3506545)) (node (node (lf 15100813469) (lf 8265060178308352278580) (lf 15100813469) (lf 15100813469)) (lf 63228026183699) (lf 141303956283577) (lf 864780749122306076)) (node (node (lf 1482805) (lf 101164197019656) (lf 1482805) (lf 1482805)) (lf 53332555816989) (lf 9482761497348356702400) (lf 7600923328666862616592))) (node (node (node (lf 111061010333835) (lf 123158724870216) (lf 111061010333835) (lf 111061010333835)) (node (lf 175930450911288) (lf 108864805060676) (lf 175930450911288) (lf 175930450911288)) (lf 66528037642341) (lf 3162443)) (node (node (lf 12282159239) (lf 8265123215508996046876) (lf 12282159239) (lf 12282159239)) (lf 127556839325832) (lf 16846315731) (lf 3408255)) (node (node (lf 127005875364007) (lf 9298077853035035983936) (lf 127005875364007) (lf 127005875364007)) (lf 14832672917) (lf 16980599003) (lf 1116999922454822970)) (node (node (lf 16443187381) (lf 101165002326036) (lf 16443187381) (lf 16443187381)) (lf 139103053766813) (lf 3178765) (lf 112160655638556))))) (node (node (node (node (node (lf 1161964988953313284) (lf 136349911810076) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 31339772796967) (lf 108862791794726) (lf 31339772796967) (lf 31339772796967)) (lf 123709890863261) (lf 3326221)) (node (node (lf 147339658526724) (lf 117661435084876) (lf 147339658526724) (lf 147339658526724)) (node (lf 1581217) (lf 127556503011396) (lf 1581217) (lf 1581217)) (lf 66527500509225) (lf 3408207)) (node (node (lf 1946378259) (lf 810743593928343592) (lf 1946378259) (lf 1946378259)) (lf 1486237360156401730) (lf 68727597867123) (lf 837759150552727568)) (node (node (lf 31338833174537) (lf 9150566950839874437184) (lf 31338833174537) (lf 31338833174537)) (lf 134155184259220) (lf 16846250171) (lf 1008911880586788928))) (node (node (node (lf 1089541) (lf 98967723868206) (lf 1089541) (lf 1089541)) (node (lf 35737953558581) (lf 1507384) (lf 35737953558581) (lf 35737953558581)) (lf 1594336947097862210) (lf 3211559)) (node (node (lf 13892968591) (lf 131956025983066) (lf 13892968591) (lf 13892968591)) (lf 11953940561512599404548) (lf 1117024664621449416) (lf 3539291)) (node (node (lf 6241361941) (lf 1135017065582231592) (lf 6241361941) (lf 6241361941)) (lf 1679437) (lf 16443547829) (lf 12080930868)) (node (node (lf 16040452239) (lf 8265105227498765598796) (lf 16040452239) (lf 16040452239)) (lf 8120967255) (lf 1720445434587955310) (lf 98965710602256))) (node (node (node (lf 9597689991) (lf 123157382692916) (lf 9597689991) (lf 9597689991)) (node (lf 136351858475188) (lf 134153707094086) (lf 136351858475188) (lf 136351858475188)) (lf 1876069) (lf 3424565)) (node (node (lf 12013707411) (lf 6715425576528734748700) (lf 12013707411) (lf 12013707411)) (lf 127008023060679) (lf 16175194343) (lf 3309929)) (node (node (lf 1269903) (lf 9298167915131978907694) (lf 1269903) (lf 1269903)) (lf 1504262753983479822) (lf 9150697582724241866934) (lf 14362894422)) (node (node (lf 100617462112403) (lf 81372987424776) (lf 100617462112403) (lf 100617462112403)) (lf 120410684874907) (lf 8657969249) (lf 8264843985735028801552))) (node (node (node (lf 9740205152083120300038) (lf 113262583201856) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1581237) (lf 134152364916786) (lf 1581237) (lf 1581237)) (lf 15638257863) (lf 3178821)) (node (node (lf 10537312403) (lf 7527172387765978988572) (lf 10537312403) (lf 10537312403)) (lf 7047028805) (lf 1990771) (lf 3252619)) (node (node (lf 1466531) (lf 9150503894947532996662) (lf 1466531) (lf 1466531)) (lf 16309248211) (lf 1153058410315284664) (lf 1116982328255512604)) (node (node (lf 1387139475112869908) (lf 120955406614536) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 53332555702301) (lf 3227907) (lf 8265123208911926280208)))) (node (node (node (node (lf 1335429) (lf 12214255656) (lf 1335429) (lf 1335429)) (node (lf 101717107957911) (lf 127554489745446) (lf 101717107957911) (lf 101717107957911)) (lf 16980353181) (lf 3522833)) (node (node (lf 1140973575) (lf 136353133035596) (lf 1140973575) (lf 1140973575)) (node (lf 581699) (lf 134153707094086) (lf 581699) (lf 581699)) (lf 136905372803303) (lf 3539279)) (node (node (lf 10537361555) (lf 918833285130780712) (lf 10537361555) (lf 10537361555)) (lf 129207314784459) (lf 13724936101522781798452) (lf 927831143100301328)) (node (node (lf 1333096278779019272) (lf 9298239982621621616704) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 1761367) (lf 8389615733) (lf 1080973872671359048))) (node (node (node (lf 172037) (lf 117659421818926) (lf 172037) (lf 172037)) (node (lf 66524816023607) (lf 134152767569976) (lf 66524816023607) (lf 66524816023607)) (lf 1876163) (lf 3162411)) (node (node (lf 2214731785) (lf 136354475212896) (lf 2214731785) (lf 2214731785)) (lf 13490495621) (lf 8389533797) (lf 3473761)) (node (node (lf 10805813397) (lf 1135020364117164072) (lf 10805813397) (lf 10805813397)) (lf 6241755205) (lf 8121147479) (lf 12483584058)) (node (node (lf 1974447) (lf 8855419052257054507084) (lf 1974447) (lf 1974447)) (lf 189124053827656) (lf 2056439) (lf 109960827043856))) (node (node (node (lf 11208351879) (lf 105565330604086) (lf 11208351879) (lf 11208351879)) (node (lf 1414197357163462682) (lf 1802332) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 827461) (lf 3178809)) (node (node (lf 12013756563) (lf 8043591149838238384156) (lf 12013756563) (lf 12013756563)) (lf 8486466157489772093634) (lf 16040943791) (lf 3260781)) (node (node (lf 2214830097) (lf 8265006135112823734324) (lf 2214830097) (lf 2214830097)) (lf 113813011087502) (lf 8121131065) (lf 16107462768)) (node (node (lf 102816619585683) (lf 107761266884616) (lf 102816619585683) (lf 102816619585683)) (lf 990912328639266970) (lf 17249050865) (lf 918813493921382416))) (node (node (node (lf 79174032212100) (lf 131954281152576) (lf 79174032212100) (lf 79174032212100)) (node (lf 1482909) (lf 108863999754296) (lf 1482909) (lf 1482909)) (lf 16577781959) (lf 3293509)) (node (node (lf 12147925125) (lf 8855337961075482624028) (lf 12147925125) (lf 12147925125)) (lf 128106595147973) (lf 7718199347) (lf 3187075)) (node (node (lf 30239321546759) (lf 7527172407557188288576) (lf 30239321546759) (lf 30239321546759)) (lf 14832787653) (lf 2056315) (lf 123156241842216)) (node (node (lf 12416622771) (lf 97866467393556) (lf 12416622771) (lf 12416622771)) (lf 123709890977997) (lf 3318163) (lf 9298167898639304491024)))) (node (node (node (node (lf 1335431) (lf 13690830888) (lf 1335431) (lf 1335431)) (node (lf 100617327796375) (lf 108863597101106) (lf 100617327796375) (lf 100617327796375)) (lf 1585337444088905760) (lf 3326229)) (node (node (lf 5301985295) (lf 131955220676686) (lf 5301985295) (lf 5301985295)) (node (lf 1630403) (lf 134155988795496) (lf 1630403) (lf 1630403)) (lf 132506789388489) (lf 3342675)) (node (node (lf 14698111123) (lf 1008905279020367912) (lf 14698111123) (lf 14698111123)) (lf 120410416439435) (lf 136905641320629) (lf 1134996725959720976)) (node (node (lf 2441262) (lf 8043708267617806041160) (lf 2441262) (lf 2441262)) (lf 135804116164807) (lf 16980599029) (lf 1008919577168183374))) (node (node (node (lf 13221568645) (lf 138550143057966) (lf 13221568645) (lf 13221568645)) (node (lf 66524279119913) (lf 115461874925636) (lf 66524279119913) (lf 66524279119913)) (lf 1892547) (lf 3309867)) (node (node (lf 87970662170760) (lf 138555109113976) (lf 87970662170760) (lf 87970662170760)) (lf 1630279) (lf 200119438671948) (lf 3162467)) (node (node (lf 270363) (lf 1135030259721961512) (lf 270363) (lf 270363)) (lf 121509793849541) (lf 16712130791) (lf 13087801408)) (node (node (lf 1974417) (lf 9298167931624653324364) (lf 1974417) (lf 1974417)) (lf 12765696388745191309338) (lf 2105473) (lf 119856431841296))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (node (lf 137451504287898) (lf 127558113624156) (lf 137451504287898) (lf 137451504287898)) (lf 16443547845) (lf 3350935)) (node (node (lf 1220629) (lf 7084369465202851627036) (lf 1220629) (lf 1220629)) (lf 8486466157489704943750) (lf 8855513644349823500462) (lf 3375473)) (node (node (lf 6509830161) (lf 8043681235024925491252) (lf 6509830161) (lf 6509830161)) (lf 1728595) (lf 136905775554745) (lf 16913031292)) (node (node (lf 8929043885775664726162) (lf 127552476479496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1810525) (lf 17249018049) (lf 8264952072126085890064))) (node (node (node (lf 109960827576452) (lf 113263120072776) (lf 109960827576452) (lf 109960827576452)) (node (lf 1135012671697354908) (lf 127555697705016) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 1908841) (lf 3260743)) (node (node (lf 5838921751) (lf 8855355975473992138780) (lf 5838921751) (lf 5838921751)) (lf 127556839325892) (lf 16443662515) (lf 3539325)) (node (node (lf 10847144912192706764806) (lf 8265060184905422045248) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 14161584277) (lf 8255135803) (lf 1116999922186387510)) (node (node (lf 16443154611) (lf 1212436) (lf 16443154611) (lf 16443154611)) (lf 14832853149) (lf 3227913) (lf 98966515908636)))) (node (node (node (node (lf 1597579) (lf 15033172008) (lf 1597579) (lf 1597579)) (node (lf 1107986675685277846) (lf 127555295051826) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 140752589652128) (lf 3359007)) (node (node (lf 11745222795) (lf 131955757547606) (lf 11745222795) (lf 11745222795)) (lf 11953940561512800755778) (lf 1117024664621465828) (lf 3359067)) (node (node (lf 8043618171440365453450) (lf 918839882200645672) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8043708269824413548682) (lf 16712114405) (lf 1597480)) (node (node (lf 7449468967) (lf 8855446071655795523656) (lf 7449468967) (lf 7449468967)) (lf 135254360342678) (lf 16980549853) (lf 1135030262339436640))) (node (node (node (lf 1543577607) (lf 112162266251316) (lf 1543577607) (lf 1543577607)) (node (lf 136902151184567) (lf 111063962566726) (lf 136902151184567) (lf 136902151184567)) (lf 1925283) (lf 3309875)) (node (node (lf 5570207763) (lf 981870486713860124) (lf 5570207763) (lf 5570207763)) (lf 98531217821732469624815622) (lf 7584211023) (lf 3342691)) (node (node (lf 1319067) (lf 9150449847353957941294) (lf 1319067) (lf 1319067)) (lf 120960038027460) (lf 16577880247) (lf 13690830915)) (node (node (lf 63225878454323) (lf 9150593986731289870426) (lf 63225878454323) (lf 63225878454323)) (lf 138003542139083) (lf 8658067521) (lf 138548129792016))) (node (node (node (lf 22541129293829) (lf 131953878499386) (lf 22541129293829) (lf 22541129293829)) (node (lf 1532085) (lf 120957419880486) (lf 1532085) (lf 1532085)) (lf 7047274535) (lf 3473729)) (node (node (lf 1243008891726479364) (lf 8043645193033766928412) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 40136939708425) (lf 1657395039200723048) (lf 3539313)) (node (node (lf 15100813457) (lf 9298077846437966217268) (lf 15100813457) (lf 15100813457)) (lf 12470512451469747699730) (lf 136905641238713) (lf 927831143905607708)) (node (node (lf 31339638579221) (lf 8560117987306438590472) (lf 31339638579221) (lf 31339638579221)) (lf 68725718605901) (lf 3162371) (lf 8265006115321614434320))) (node (node (node (lf 1946296325) (lf 131954818023496) (lf 1946296325) (lf 1946296325)) (node (lf 1441222253865271328) (lf 111063828348996) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 62129454227497) (lf 3244363)) (node (node (lf 14429642887) (lf 9150566931048665137180) (lf 14429642887) (lf 14429642887)) (lf 127556839309448) (lf 16846315699) (lf 3506559)) (node (node (lf 819750800901554310) (lf 9150512907644345892928) (lf 819750800901554310) (lf 819750800901554310)) (lf 16443482261) (lf 16980598971) (lf 900825489529700416)) (node (node (lf 134702591025301) (lf 134150351650836) (lf 134702591025301) (lf 134702591025301)) (lf 15101305037) (lf 3195149) (lf 117658213859356))))))
set_option maxRecDepth 524288 in
private def p22143 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa41a046df8cc61b7a5bdc15f0841107e0af841e96f3035c09a4b7782ba10825bac4bf09bd2dce35886dc96e31a143044b6f836601d25b6c48515dd2dae26181a096bb02c456e84de96b31a445ae4b558ae60ed25a2c6d50d592abe5b48aaf01612ce657282809667011c024814a963b17b43104b03827a1af256ec60f0dbd2b66264835295a7004c0374acf88a22d62552c4c909c92a1616083a08dff024c05846fd8202151456483630446034c0ec46fb81a614040ec46f9889a165237ac28d159d1bce0b28b328de305945aa46ef8056038a045c02f01151bae2268ad28dcf0cd454246e386662c722bdc57b15b91b6e5a28b38854f0a3415346b3851a2c0a354c53715b11a960aa8aa4857f0a3c15f430585220c12151c28d0545199601982a086bf0a4c1af42bd851e0af230fc6650c3d198e33286628c1f1994307413d8d6604f230dc6b30c351a36359868c8caf1acc352460d8d661832003c657000d181e32b86068bf7195c2fd46418cae19022f6c6a90bd91a76354869c8c0b1aa430246d98db61b62345c6db0d1518b636d862c8c8f1bac32346d58dea1bca350c6f50d41194e37a86528c8b1bd432246bb8df61aea2f8c6fb0be11a7e37d869e8d0b1bec34246518df61942324c6fb0c911afe36a86e28cff1b9c33f46018dce180234dc6f10d351ade37786b68bbf1bbc2ef46918dde1a422d3c6fd0b4d1af637f85a68d771be42d344278d76109a35cc6b9084d1ade35b84268c471afc21346218d7a109a09ec6210279187e311813c8be3187c09e40078be2001a2f6c5ed000d17a62f480068bcf179c00345e38bc6001a2efc5df000d18660a984170d5a1bd430c810902521bcc2ba85950d561bec32881e3049d0c1e148830695ff11cc57f4b6982ae2c3a54cc5cb15312c162808b049553057456d45f5851e17d21fec3fd15510ad614a82b4864b0a64192431f85320c7a18ec29906392a860b38aa0830b05940c2418182ca06020e9c16703a5075e0b381d686db0a6c1b6417f82ca05fa16ac29705a9076e0b381da83ab059c0ea41d982ce076216bc29705ad0b4e14b82d2859f0a5c16742d1852e0b42190c29906410c8e14c832281470a5c0514ad782ce2b5a562c16515892d9e01a8b3501e12d962298528830711cc0c14b6396320a925b0c453093e2d7e21a852896bb1b842864b5b8cba063c315c6eb0c551936375864c96b31434372c2a50cde1b9259ec0bd16792d5e30a86e496ab013c04f8af696a7012c02b82fa8147015c23982d6813f028c04f8024854b0a34152441f8802107a5a8cb4709c91b1e3638814969f05445a6c10902512d2e08d809902951ad60a986b502521876332861c969311a42514b47898e131422246e98dd61ba25a2cb45102608bc4074b45846208e44274b4388d2127a5a0c03500dd2cfe2d585af0b412cf6146803301c62c641524b3b85360a541c44b3990ae208c1168870966f004400c806e96672cc45994b35802a01ba599c04b03092cc6238846d0b692b762e78adc8d8f214411688628bf31b1c35485f8965f05942348180965b02440d04b2b8b7214242ca4b2996460662593c4d3099e1112592c5d908452c8e55a85fc953f2a7c4258839045e20ea590c5af0b5215aa58fc5bb0b292c7601882a7889e0a9a337c6a90cdd185635486149637138c27085b4963319c430bc6570c2d2c5e21984350b152a8e2398aa2962b16c42d7817d04462c4e0a481a8962316fc13f4b0f8b8e105a308c4ed017a038c0e0863d0c212c3657d85cd0b692c262ed8b08961715642b085b48c7b1bbc31e4b0982c2108a583ca23030e2812544c44d089e2a22582c0d306d92c0e01682a296030a5c02880a705ad060e0b28057034a060a57fc20d15452b8e2e38ae315da2bf632c86398df618e255bc4df156e1a1257dc57b0af2111257cc4a909ad2bde0b28182954705945514a7f86660cb453f4af588a6147424f4af388a6157c24f4af182160eda577c4c109bd2bb6260816b03412af60538abc95d716041b383d0950b0ccc5424ae982b22b9e54c8ae5882e1984358c6b30d612b8e1168a9895c315dc086824e95bf161c56ec4c50b692b6e201841e95b3124c2b14ad78a02034c0eb45f588c2011415f456d8de217d22b4c56d0b5615a256ac5cf0b412b4e2c9833509710a7e146829e95a30a341534acf854612e4565c66b0d9b1b9c366462f959618ba566c5450202087a565c6ef0ccd2b262a28101073d184e36a86128cfb19f437785fc958f15542ad85b48117049c19a808a80ef15f41e8407580ee002403a4ac588d2084c02981849587030c0784ac1888a135c27985b4957f000c55d40c3818a030c0a54abd89aa0d4254ec16703f22a7255dc4ed038119e635486788d031a043174ab98b4e137c37c8ab78df61b5a339c6ef0cf917862f08672956b1bbc31746c38506092a34ac64f047517ae2f586948bcb179436146758bca19d2340c6ef0d91189e37886268bdf17bc3404ab393e607ec51146258dde1892319c6e70c652ac622f848c955f1abc305c6db0c152ab607d80ff00492aae07e80f900492aa62be8aa782260f42552c09101612a8e02b8184954307c406381d6953f2a7c550822b109d2a864388a9f846a089c42b4a9d818e13dc0eb4a69865a0ccc53442a1851a0a8254dc029005e271a54cc15904fd) (ReplayFast.packedGroup 6 0xb7c1728a8685bb0b744f149e193ca0b744f049e594fa0b7e17582df15190b764f482dd13c933d627d81d88e8f1d143a3844499e705440aa87a099e3152463941eb837a07aa5e4c4bf0126198432f860d0d1a1b645e480b099df13342224bf787de2fda574c5cb15d133b604984bf069133ae2d685b10b4133a62e6856299cf148c2b44ce5897e32a2671c153025133861ed889099bf0e4462a4cdd83e6075a66dc4f506d9336627b852899af07f43614cd5841a0912669c36d0711334631285f28a17164c2854ccf851a1bac56586e2999b006c0784ccb850606e2664c0c701e132f665e8ad082eb117c020818b02e9331e60282a2998b23e41ee89b4868f1a341a34cc3806a33060258072997f031c0ec41f989ee031c0fc81d8997b19c430380889977022460282a68bd717ac2f4467f8bce19fc1824cb986522b4265bc43b06d932d627b81d899670f6c43548a581c62d5c2874801900232cc45283e9115532ce1ee83e3116132c611081d496e7054c34dcb73082d19a634d8668995f02fc2758b1c995b172425f815519572dfc13f4ca98b8e2da45b9cb7309bd329e2e4827c96ff2dfc32f4ca582b2172c2b983db162217fe2ff8594994708341214b0585362c12650c1b30495327e02682d09903113c6404bb183c62b82404c057176120064008809100532762e9856a975704fc5d54c9b8c2a038a64cc4a1094613245854c979396078c4e34c95849a0662649c46705a5180e30986029923174c2b18c8f8b661392244c50b09621222646c32d010d0af622e82e500860af2182c32d06090e8e10681d682e315141d1416f82de05c458e4c8b977217c432c4c898cc61bb2320c6bf0d9d070e0e186410c45321e2e2827e990b10940e04c83886a10b42514c8195a22b2c25a4c7f85ca31da63ec45d09152b8e04b8ae298f702fc0714c798bc2199c1524c4d956a0662484cc4d121131de021806498e731cc4434c7583ba090a639c88f074e222a638c0bd03c6319c5ab86ee98cf112c0f18c6698df0afc212835e98db0d7c33bc5eb0ced319e2768c6698d7126c2b14c69809a0b52633c54d0a193196069850103b5318e17a8037056931860718b570a19317e27b81d498bb2fa40444c5b85d20a9262cc2d90549315e23382d498ab13bc060835e98a7211c42283db109931462c6812104ed313e276850c989b2034116883a9897012c0bf4c498aea1aea623c6490cb113ee27f84fa988b14642928b269887108c0a18350982311dc60882fa97c7025c5f14c418d62195c20b8137076d01e603c833a987f04742c483d0987b173428e8566987717542b34c398132026c0124403880630de2ea8b76880b17442024b87970e09fa5f6c1090aea093a0b0c16117d930d62a182228a6716f41ed84168417175421140f78a6603dc1054c33955600940e3821e913b22bc43e83a9113922864508c3296eb120c5ba43a382020e8a404c3db101130ce43c83a7110122861d583a511412a0e19683331505033606880cd029530c61d387fe92030f941f383d9120130be1b0839a985b30b41f283e90ff930b644883e710112b6e05284c915b530ae089830f07a530a620682b30681309e26a80a706a52e6e0508b9a983303dc60c46538ca6196a5c2c15917092f062bb8bc0894f0c2419c44a5894a10a42534c2586c20e7a611c04102ed2f760a98bdc981b30340944c218d161aba087c10f01ce04d260fc1bd15c130760de824e968b2d1458f41d3818e074a60dc1010741305e60b83610b5e0f421e7c29b05320f3a60cc5330411305e1b083cf073e0c445564c15802a03c2609c1170295304602d80b0981f2dc40584c0d8c36195230cc3e90c31302e1b08ac898130a8c603c087180b181c33841078bda18da06cc0d9020d300e01a8b330049300601a8bff966601ba5fec15f16492fee2e8841a97f3176420d4bf78612107420d813f0b520f4a1c9c657021615cc09e839307692e560b085db1729107e2e8841e95b70b141a946ad8d421ab20aec15d0bb22b6a5fac61b0cc12fce2058340881317442044bf186022af2088c10f022200925f7c14b042e06a2343c6a10d0d2fb62ed842097d712140308b5c97d3181c3694be78a7a16d25f2c30317c7130c1a344fb89f616d25f0c03101112f7e1b083d10b5e0e7a202c40508412f761f485bd082d2bbe35786d90c161aac31c809109822bbc596818b01612f6e15483388bff1b5432d448d811212342f285fe97b3056459c4bd781d604d2365c5e50d952f56180834697a715dc18183b697a32aac1104bcf812e0d225e6c1bb04392f1e0a88bc6979716241ea4107820e04a25c0c4bf17012f26049834905ca137a30ec61d0ded2f1e1f48b38978b10345e1c2a907052f0608683b6977f0aa419d4bbd80962bda265c4cb09c92eee2348af6977316fc140440982ba10242104bb78bb22e425dac4bf068d2ece03080b0976311cc16a4baf880e2eb60ae841c9757051c05b4ba987fe2e9e0af841c974b042c1f18ba38ae60eda5d0c15d080610725cfc3d716f92e762058b7c97370c3403e4b9986122af25cbc40716ed2e561ff8420972704742c483d297230ffc20d4b8f82a6105a5c6c151171717241404b8982be108a5c3c60d0cc10ff61b083fc970b172c1404b8386020adc1a24b398b962ce25c0c093068d2dfe36c84de96fb)) (q (ReplayFast.packedGroup 6 0x15041d04d2585c63492713c9f303c62852712c4330856128a711c4fb03a913e627e84f90b69388623481849c3f053c3d844f189e613c42da4bb382aa2eca70ec0e701d6027a5b5c09716d5386e261816b1659386629b853508892e1e0aa8b8696bb055404985c9097e2d7270bc4010835385629c85629c2714e4542c2c1150a05241a94e1189363272707cc8d0cfa0c125c3cb8701613836249849915f5382e2e685a086d70b0461340698a720e82033c36b07a90006034800100cd32ee1998cba9c13175420d4e07898202445f54e05859e2394701c46f0b6938062ea84209bff05940d44cdb871a336c1c24dfd82aa0a026fdc1550b922f241404dbd8b8236f2070c4c317c603840d04df980e2011c02683529bef16a42d785669beb124424b8afa9b3336645664d238202306c5648d1d1a4537ce2d78df18a3a33a2072c495091e2bea070c68d0c75000e072800301c137b623382f309412dce2e38b72931b0a5c6f645bd8b8e16f44c7493791c226341f18982918324dc1f188c086c714f41b14d858b8236126a8c53f1aa12c4629e8b10979f130c5e74c5b805a316a6f7c5d5171134de2a28d369a3b11cc68e4c2b8b0a30aa64dc0bf1935305e1e78c16869711b41a54ded88d611126f5c817111e08e44324de9866629aa6f3cacb053d331666289b09bcb003400a80729bc7118c22a84a09aef064c546c62b0cb92a1e6bb8ac894fb2a3453e82e1150d3786007801700e52a3616d82e71519377e1608c1a9bbb012c6e74ddb828a0f426ecc07b078e047a372c03313ed05e602281788a23114401986e50a21375e6e288149bab08e44574a0d941a27526e9c823074e206a492c37d05fd247648e8ae9124937462438485116529760c38a10941b295c0c58a0c8c6b1afc31a49c994ba275c4e481891399373e2368af69b9b11b40d28af694ef28ec502818b139d143e35f84eb0a1d1a6e2e3869a933f2ba44cf4a619b96289a52eca5d031a061c5304a5d94ee062c52e4dcb93a6061c5044dc9849207bc6a44dc79b82274a6e2c81f1b870eac4114dc194a236ce0c58a08959f00cc5674d819b6636025bfc5c916fe2e326dfc46315f136066c0886c9b7b120426f4dbb82b221f26dcc1590e95338e08583dd19c536de36f8b8a9b6b05040a480b69b6736040a888029b63034c1c44daf8ae6042c1f183b49b5b05444034dab984a10421b4c11706d134ee2358d3a827333f409c824e9b530fd42d04a83866a2a0a6d3cd2d02190d1e1a386609b4b074413b4177808a05da6d1cd4d1139368653b854d14f1367e1ed88de95cf172c5734d9d8f4e1eb411a87bc9b37035c1014d4384be350a69acd350845366637d8ac899a70fcc6694d598b66356467740c981920e0a6cbc6fb03f20e126cac1410441364e0e485029a3316cc111814b1a3236460658d389b1f172413f4d8d8df60e226c5c8b3115a0e9c44f4d8988d60b5a1b4c36907a9361e27b81d69b0b170c2e2898a9b070d941cf4d8182b2054c3fc498998362272472c46b059d135e21484d6914323941ee8988913b228444e4d4d9aaa35326bcc4f71af1135e21584d6935b0fac1f189ac9aff095c13b4d7d89520c826bdc1bd183135e66a983889aef04046a982229aeb0fcc1e64d738b6604046b98171052e2c9c0b28167044535ce26784d30b660a6c6a98b2702ca088a07bc16b01ed35c62d685b318d535be23184a09adb054413f4d6b886a10ec26b45a7821a15dc2d34d6982820e7a6b2c5191ac9359e10f821d01fa2bda6b2c5b10b5a102c2d04d5d9aba088a1b1c363073d358e0a280769ac3148c61d4d5f85520e326aec14504ad1a860b281670439169e35085a69ab7118c24f4c0d97da04246064d5985822c42677c4d119dd101e2038b7a9aaf0e7c1cd80ff05a5355614d82970735354e0b3829b0a0211126a8c1c9043d353e28083889a9b2ab41d04b1186c60e6a572c1590b960f94572823316212b9e0ac8ae697a704343438bd28c3b15cc08585950c3a04a26a5c40d0681352608082229a8f16b42d985628d6b1ad420b4d4594a627dc0f18a1a9a87076c1014d41827e0f42573c3e715cd34fe4e98a3505d6294269ec2ad0a4e116269dc2c109ad34e6067814a9a6f04041104d3582820e82699c141084534c60678d189a5f05445884d2d8d42196a695c549094918662de86188697347402b84d5069534a61eb83409a4f014c0c24d25948e27d40f18a169a471bec11143f987f21682690ca3505d2274a68fc11d04ad347602b8af69a370bb45284c97992e276268cc25103b1345e1f9836107053456005801300e5344e0258049044519e652981e1143518a631486790be9274668889cf05b62742688c2e305d228c25bbc13316ed343e01589ce9a1b031c0eb4d0b819a0db2684c2f3009a324a65cc33314691bd622786f48a171134285461183c618425f2c03119712f4e04b8be4821b04345e94d07881a2f5a59cc157167134161ff841c98570fec6154bb982a22ee2371c28d0dc5316e2288c5a9a070ee41914d01861a02841a74c1b8a8a306a67fc46308ca16d2631c45518c533e61fb8cf899fb14c41044cfb882e30841a44cf986c22a9a67bc1e513b127962d985b10a062d1a168c05505a1278e0a28141026927862548324869711ac16942e580a2052a16fc09709860d2a16ec9e105ba) (q (ReplayFast.packedGroup 6 0xa6c117839d01e605c439687290e6206f467e81eb8c9619140f5422f80320a64117879b079e102461b8e96879f0064011829500220a6c1c1838506530804078422f80320ca474c874d0ea60ea439d822f1cb50ca600c83290e9a102474b432988061d3214cc019052a0a6c1c1850514420a6474c851d0a460f3c3ab87290e9209a43c18ca504661c7a14cc3a70ea502561d786690541007e2418ab88033025400f80188517172426f401993ea006200fc333065a0a5414b82990536190a00cc0230032007c0088740845f0a5414b8bfd0cc902565108095045e008c00c801f00221d04206871a845f0a5c6aa829905360e740a285af07aa048411789f90046006400f801107fe1d02117c0230032007c008840b0e81025614b8a211aaa16cc14c829b073a05241aa81450b5e0f540798e9506520f5c1458095045d0a2e2208a20812b0a2c14a82990e9a1d4c3a487430b86054c08583030cf628cc355869f0be20ecc04a80c10bd63152117c2971aaa16cc14c829b073a05241aa81450b5e0f54217852b1d2a0f5c3a6871b0ea61d243a185c3081e0c0c3ab85731882198435e84c30e4a1cdc0ac822f04fd27e620889f5852a0a6419d464395020e4453d43938726190a332cb3705f1190e3308bb8888335542d58297053634cc1ce442f852e0a6c0b8872c86530a5414d864303ba0ca474a8b19085e167c1c4442f888210bc14a829b0a520e2221ec53b0acd04a60a8810b025110de2b985bf0b290ca63218441085e10f421b8b3b0e8e11040ee802303b209345f2837f0cca006414a8011052e0a644fa8a31147e00cc19481990c6e18143378087054202ac16c807113a1199614a829905360e4451b89f914960b6c1948c4d0cc92f9622081dd00460764126829b17ca39c41c88a549ce30a5c5234be59ce20a5414b829914622f9451f4e71852a0a6414d8391146e292c5f2c45117ca3136626866696772cec5104b19804600447524643963204cc7388643144310f421b842f08821d1a321cb190c8604cc75081fb03ea3a5450987530a9e2882738c011167607d46644c7b8a7630ea59dc29b1d520e4450e4a1785b6285a58cc643167528663298bec8c870dfc39481f7052a28547538ea90c8627bc16d8299143231ec58c8e709d530a5c50b4ea785362872752c13301e11b3e29d821c8a1f143c3674e43956a390a751c3890b3e0e12750c023002203c2359c44f096a2b2c359417788c205da74fc3d917a53a7624d82f68f070a5414c833b0f060a5414c8a7e9d3708540c24e97888210bc14a829b070a3a5c1c1473783561cda74cc023052a004414d83850706148c0784687976a1a1c5784e9781da14a274ac5391aa9396e14a82971cb60bda1e7c113079d01de65a86fb019e01da749c23f0a76087c10e80fd1b9a16d2719c49b1c653a4611c88729d1f0034005812d023d3a3641e83ab108d0b7e34682de9d1707141254e89823201f235ac15307ba1ad2519c03114653a1e03d832487170f141c54e279c4e28f260bc3f3182d2a1e1638545150d3a1629d8c3c9d0703ec34b4d838a72360a740c5b30b5a15aa6a4c0a11a9139fe2278449147539a62eb8e689ba7374c40f42478a7215141234e7d8ae60eda371c6e30062301a73dc53b044539e61dc84109cef10441dc838886d30da42084e75833634726a4c31906a12d8e09389fa957737bc03746ad8992362234bc539073d1a4e08586ac8cf7054c1ee84168bf7393470a45e596c6000a244c5451a9110961608e3886bf161c12b42bf886a10b424e40058722117414784eb06be001415f86750d710d7e275845d089a0e442a6835f0d261a442f286e10911018e05f8293005e010c171839100c6109415f80070cf5018e05f802f00860e441af80630d2d037e14980430722001c34b835e80c7185c2fd80df0102018a356c15307ba2c3c35683b482e718f427680bd0d6e177c0b98aba97ab198434684bf01262f5419e4e7389f6076a681c38d1a060e22630c4eb017e3182738c329054139be0d18af6981f05540498c0f19d939b629f82210446072412543b7882e1ab41db4e6b84722a62734c23f1ccf14ec2b54e6598d238e2731c433087607646b347418e821cf40124e618906064a070c0c101c130162d98ddd0441021660280849cbf08e44374e5d886610ac24f4e5b886e10bc24f4e59887210c424f4e579836347469b4d3981f234e429d821e838f071c10d4e5588aa119c17784a298b3117c245463f817a2aec31f80750cde3162324c1550f71180e30180e28c8700cc4f74139845606f42ba85090272190c0f441398c92194409c4e539a3a029c1694e5182822c92727c5390735393628f85150889392e23382ce9c83107409f837507a216a420d411b82363902724ce3d088a0c541e946f78dee198c1404e4788ce31a2722cc890aa5390e36484b4950b16b42d58a849c83045c012431b86c22c44617839d0b5e15040a28aad088a0c6c1ea4d75861e35d271fc4c91add35a610585391ad12fd65fa827e9c2f174470b4bcb828e0f5208ec11d179538f62c08585088938ee26483509c7302741a94e37835a347271ac5d309c938ce2e98e1485e3013417880728383176455240e189de070204bc09701c138c629d85b49c5f172470342d380ae0b4a716c495091e1112169c47305a538ae03087a69c53) (ReplayFast.packedGroup 6 0x11ac70145fb84662b9a008c0110bf51d9e0088e4c8ebf0044724475d802238f218dc0110635046e008811a8eb7004470e4111802204423aac0111c19039600880e48ea7004470c474f80222f423a6c0111be91d1e0088e2c8e8b00446ac472f802233ba393c01113c91c560088c448e23004461c470f802230ca384c011164d1c160088c028de30044378470380222d1a380c011161919060088afa89fb004456044b780222aaa222c0111559009600880248887004422243bb8a76348a117c4fd07760db20cfc593096d06761ba839a824b1bac320850a80e301c40b28a0880e3049412f812500e209c43aa4071833a06d40ce8071024a067c24d85d309ca148c6b8419f8e661d44092819d036e09bc381865902ce05943a984890b7e0a642218431087e10e43a3872f0a5e15d40cf419d824a09c4137826704be1c0414c816b045e0894124875502ca059c24487330b7e09f432c87050a56088c079819d0a5e1d120cec2990ef61d9c6d6810903391c162df874f05321304624872e845f08bc39547018532066c0928267037209bc138816b086210e4387849f0e0a08bc3ba87730ef22f1c3ad40718e220494218843900e21c542518753045f059c0b2823d0d9d01c600b800f036e01c2092c29903361d34141875d024a08bc0dc85d9049634cc39d422f824a1d341418def049504963a682830e661d34141829903361d7c0dc875d02ca059c24482250532110c218843f0872092c384873b0a7609ec07981450282197433086470e4e1d1c3a5870117b20e9404883d70e7204f411781250a0a1c645bc81ec8ec30984078475f836e1d3c3a6822505061c2413d865f0db20a641458477090a1ce416c874d044a0a0c3ae824b0a7606dc05587610ebe1d9673f8a350ec700c46044761866a2ba43ce8df109621e7a3afc2a90d711d763a4874c8eaf0fa4654474d8e9a1d4e14c816b0e551d360b381650d9e1d340db8e590e1d1d360b2800f002e01bc53041c3817a13b40e147498506090a3a1c443004207ec0fe87208e8310345be42a180620a8239dc16702ca39ea38fc42d0e3d170e11c85c28517130414547378bae3a4a398c57d1b511cb60aa8e2e8e53024c5d946498baa2e42261c1150985071e0ac8648822f03e40e34067822e019a2dec5cb0b791c962668d48813f00440cd8299013d1c86669838c8e3f10d46bc461d87c6187238dc09d06a11c5e29c8df08e2b05946e34713970a2bf40d0470d87ba2bc2381c5bf1bfa2ee4381419f833e1aea0cec19d0be11c266dc87328e0b06dc21884391bde127a334c48309bd0a6e28e856885330a6c3908299035a1c1214cc29905361c840d5876a85330a640ab829b0e421c6c2e5870917b22e14334876c8e1306bc3b846698cbe1b64330868d0c1a0f5c25f8dfb17aa1bfc67684df066a016c15b847705fa1e3214cc29b05321dba14dc721035e0a64390871b05361c243cb879d0e3e1c4c0d587870cd21d8c25882750f3d1c260d681ab0e121c343c447098e1a1c24258878b04ea02043ae470d866a2f6214dc29b05321c8438d81650f261e443ca84bf0b8e06b4386815703561e046fe86610cbe183436c86ff1b66137a387ca5102ca289c0c48a088e17024c5c3429b8e4206ac14d43fb85520bda1e6ca1b144e077c4fb429b8e3e0a64390871b05361c543cc879d0f12172c0498bd91bfa0f5c33083410c1a0aa45d9878e85370fec38f82990e421c6c14d87130e1e1c243818bd9097e0f5c5bf8341090a0aa4385429b8e3e0fec14c87210e36059438b87850eba1e1c04984bf0536171c5f5877f173e2da45b986af08ee182c1e6471787f61c8438d85c91bfa1c943af871707ae2f52392c71f05321c8438d80170862059421c800f0cd21e5c5ec83d706820aa403884a11b8d19a62e48dfd0cc218340aa8165097e1bfc6d98b7e87f71c8438d801d087e0fec192866887f70fec1a082a90e211c7e0d687208e2f0a645ec87628e23005c21881650872003c25080731b8d09960aa85c904c90d1e0aa8d8e85330d1c0b287210b5a06a40a18d0505311c1e11c848305290f366e086fe868f2e4414cc7210e7a06bc0d581ad0e362e8414c871501021d9214cc43f003a0c8414c83cd0e0e0204258876885330a6413183470e0f12c438b4299868e1c3c38887030e121c1c1f082991b4e2e2a1a3c0810ebe1d843ae84bf01260c0c0aa834717150f362e883f10afa2a0c1e683750b411c6e05384d51bfd1ae60108017003a003c3a0468786061a1a334c40d0679199672181968c970f8c21b464587ce2f62321c4cf035117fe2e28b868bd7029c0d445c3890611022d3c22f0ad214ec12145718022039458d44c3839e095a23ac0110a3a16bc7068ce88883056425f8294885f00442e9849b16a1103e4d088ed07c62662204c53708e90f3e2df85ff04f90ca62088cda857300442c185871c590a6e0a98151029e1f7a14cc151029e1c2214bccf304f50a562e48caa84cb2f246c7422f8ba631aa104c10b191507ae29d822082e315c435c40238b8212fc2d3401985720d6c58e401180460a54008829b00320e0c1c280d706520a6c00c8295045e0e1474a80ed1d2e08bc74a8297053605c400c82950706099428281eb04da2a7a0f5c297053608bc1ce8d5501e614ac74a817105321ddc425877d037a07ac1044299852e)))) (q (q (ReplayFast.packedGroup 6 0x92266cc1f719b1396e19283c1068137266e4824a9c9b290417189d29c9309246b88d2e81bf13ac05f80de9c870aa46394e3f8592009271ec4ab0b1538be44e8d9f094538b601e8e55163138762218c6d09f6359a0b9c1730ccd38662768a529bab0cb452442d19baa21b2167c2d3059e0b4461a4e0d901a204c11ac235104526564c9899511ce0fa44b7c99317b225ba117c22f0711380e29c81028273224442e813910a537fe1d58870878f207c1e3881a9bf312b42214df5861612b26e0cdd31b730d941ce4db386ce10422c1c5870b061e02619c46900a630ca645c2570b06322a44ac83117c622526d4c4f109f20e226d3c5b30b5a159a6cfc4671c5132962da8adf95be3292074c0e9004935e62c182569aef27741748a6a9ae316bc6b84d7587d2367a6b8c4ad18d9347e06584268b13162468f4d63898a1d9c6b84c41802631026acc30d06a1355617282d48b3b16642ce4d4998da16d2699ca2f1426078c4f84d2f8442088c695c1ef049514866a38e810a42090a685c369004933f62e68e3099df2cc40c24ce1842a16d2669c1630492084c0a5453d95ae14f2655c0d5004932962c1844297cf2f9c2a0844291970fa44654c8b8b0e110a637c46b160116762ce85b498db150c29f844290ab14c442a4c6b83360a6426984cf189b1d9c6a34c45895616d2621c5570aba16d23c8c4ed0f21310600d8102954313ec5504c3988e23a6a619c185022212dc0a54c158b5e16a42b24b47968e27da604c1030295300e3a9870097fb04440a54b299652021a5fac1470292035224eccb503aa03e424e4beb8b9a2f9632085a097a31d745934bcb86ea0e725e4ce8d10952ece03d814a971f046c1e84b7d98ca080a5a3c1e514a512760f5822108ca12720e1c0bd03852ac64fe838114f1290e222839c8c6714e46ab45fd8ece24021e3c3a51029070e04385df0bf900f65a3804b002a004c01e8c63078e0dec1b7837d07e6103419b8ab1023e34241288b7d038618cc52141c3849a0a3c31989f71416295450e8461089a070a319c9f70c6629225bec2511a8918ce148824d017e00bc2f3863303312ac65a382f5166602d403a442789f6075a1e3cb47171e02d45998b4708aa0bd41e480170026318c1e38427158e1454558833d09561d1a558c4a108662df419e4427894638942528465067a2df458d43c788aa0bd455884a108b60f1c684837718c60c9c520828f149a293c2138a52973f286c5278a5309da04921e5c3cb164d2ac60db8b8e878f115417a83c9168e012400a80171a12318c1e38465156201a429a8753067a0e1c187836c879313846b743c7968e012400a8d0905ea318c22a83c909c612942508069086a0e1c1b683c706790f265c780b507912c9e255832487932d1c02480471a122c9c1e48386971f0bd403a43c995020f242da4b7d87960c925bcc79b0e012dce6bb827e951b08b40b58a8c8dc31d741e9450f889a164c287819e85730ae42da442789d6109a259c6fb17262c12213c44d0b26109c35b86cd0dc212cc28584d91a55180e017860319192d661c880bf09d631b43e54b5182360c4403e4b47806e0bd40394b3d824e293a475c3e907b623aa59dc0cd00492cde2b3853503ad2c6622a82f51c7e00dc58c4b279c5201a45584b1d80f60c8a388c711016d2a360c98a8d15312c6671c8df886ab0c542c28bcb06a92c361b08d749563115417a84a28a03027c0d440e183c20382029c053009e052a1d1c0d30a020e8a225c44b1561193e31e864e95fb30d407c836c95f700d45614ac1888a03ac4f14ab9812612fc5f54aaf86420c7c25583d0955b052c0888ac2955714e42b54a9f8126055c30586d918221e0a541c15117ea2d3a540c4f91a1524063a985668f3f24043cf49a980962eea002c2e10a9a112c1c88005135129ee21a842d09411ad608586b494970a0c1244a3f885a127a467c451119d28ce2a68ace8cef0b8c33b4a218f721ed41d387bc93f3002460a46178c2e1a0a467c1e316791e3e3c783e907b6233a070c20701c127d623382d68cef0e443e5867718a9279643d887d07b6220a4d9c5230acd23ee40a823310c523ce01a80f091cb11a425048bf87b622fa2f2c0330bc9224e2af8cd690ef0aa417c47cb872217d23e3c357070d1f163e587c507b61f1a00fc52f0b82007a3efcce111111e7e3ce88fb07b623ca3cec3dd07d226ca1d6c04307591e6e205851d167d0e2e1df838a87e30fc45bd479987ca2ba2290c5210a2e110a3cbcd1d18351e5644a887709361e4e44c83a711251a66177836311c90eb61c880bf075a1a642f0869118dd1e460f08b5918a914f629e80fb07391e3e46883e312c1068632f86d90b7613045e381a109bd1e361f28bd88f1715f41fc47898a72159a3c3c57307c60f3a3c2c5d5172d1e0e2e384de8eeb0f8c3ba454b8baa310a246c1430845068625784c102ae12c404885c70cc21964358860d0c72105c05881a10b2200a4176818b08be1aec2a5848c8e3b01c438e42e580aa0b923c0c4990926110a3bfc5c7171d1df61f28b0e8ef7044409a477982b604d22d3c49b0b4d1dde052802487eb0d8461283f51ac51dd60858b551a5a34ba1dbcd1d157a0b4a0a9c10b02a60eda3b9c157155d14f61cd8c1b0a7a075a12ac25504ed1da61f6842102823092314c62902ed0196015806488d7) (q (ReplayFast.packedGroup 6 0x357431ac20f04a2052a20cc0851469060e0b982f3192201340c18b4103de06e40cd82f305e20b6465c8e7f083227cc51e8a151476319c31a819688330a7c3338ab5032d060e0b98def016a02cc11e82f305e209c412f81fb04de030c78683890306376419d428d8036302403d833b1e19046600d81190295060e0a580c307123bfc60441738e86060c5d4874303062e242e881ad1a3a2e9c5d082f31b920b6412581dd05e2089466b81fb03de0e241f68357197239fc40b88f914b628ec50789fb143e0a3401881730545060e3a18dc905e601340378b4103720bc41258249040a089466b826f03de09c412f8c351872084c0c181a3083218fe1ff8340883332e473f82b7004e016c1c683ed07123a3c1ab814b11ee10641c58abd123e23e44fd8a5b143e18fc51d491f8f9e247c60789288e87092c1388dc919a602cc05a806d035a1774125824905e2013466b81fb03de1e5c1e9833b01861d0c3908da9061a35aa6d4c0c31b510f4e124824b03de1e5c13781fb19ae030c1c6822f065239dc1e98a7f0d71334e6e482f319a6092c124804d037230d60f784891dfa06a40a48c3516013c3e58b846a9dfb13546c44cd384960bc40268165187234742398183035a068c56989bb19ae09bc138825f08b2334c2ee8efd023d3726787804d036e2d044dd82f305e20b640d78d1d191e092c0ee8cd71b921c842738a5114a615347714f0f84920bcc7878b25028206bc68e8f15991e34ba787c24b19ae09bc7874f1390d20e9c43843b382160eca788c2c30616110a787c04d036e2d04178838d035e092c124827103de39dc3cb8a7f18e504b6098812d02953bc61c68ef107113c361c683891e173a84208836118113c2629d80ce87a31d741e847438e862cec1c44f078a460e32782c5b31ae12d7e2148b5e8463212c118880c9e0707646b58cf49e0330e45de8ddd162e16d277fc39905ed3bf63ae85b4955b05941098aac9ccf17547334efb8496090c2ea85638a76158a779cef3103d3be6407822710253bd60898ef49def094409682769b5336a43904ef39de61fca16dc55f045e1c8416d8b0a9deb0fdc3bc4ef3901a204430c88249dd73bac41f41198446046465a4cb787120e3468183b9196d3bc61de836c90af08a442b4aa7954e09da777c2330452213a776c4a909562c2c72e49af8ad2369c4d74eeb84662192622c4a918893ba625484d118993b9e59389e11c613b963978e38993f0bc401e4c058e12301247dc8fb107931a664f8c6909a21c6a706ce951c1933be7188cee93273b1c4c94db1818e36c2771c9f714a62b3c51a4ee19a26090a600c12f18013b7e6a385d50ad225ec7188242846308c441c4d0b8492350a1e9c11b07a601f46854d7d9afa0c8418f85851885397e4108e5f11653b36219842b09413b0e68a8cc10e9d353e6a78720942f3b1c44549af85e638e216dc42d1add0a9e153866d0d7e0b6c6278a1685b70b6c523497b8b5e16a42b148f7935e23da47cc97b11f128fe21a8a3e9d7b08bc5854e479d9a205a6d1c72f06a52cd60e8881491f323dc24188f89377003459a49b1871a0e241f6836c92f726bc24189bb12f61dd44d849af937225e43ba89ae9b0716cc1114c019dbe04ac60042b98ba60ae263bc2e318ed054e1ee81528413054410446b386661aca65dc2f31d851e761f3879c963300c465d471f88761c7a27fc4ff1d792c362c28b0c86ab13341aa403d963200f266ec4f719b90fc62e883f08b030bcc72340fb81f6360a033c58100cd18fe0f1863e87270f8c1c947398e72368a5bac5c116e92a1e5438c1a9a471514691470f8d421c3a76fc8f3018a300276ecacd02fa354a569c00b15a53b6e76c843b0e4137e638e8df8968f2d1c5134e5b9cb60cea76cc33b064a3b5e1f983409dab080c13b4ed39a26033a768c86d108e08cc40f4ecf843e1a8425b42d185a2207a751c58904ed0c7618e831f0866004c57b4e9f847220d2535c23911311d3e350874e929321ac42c886d10563a7c4334939927225244a6894f1d3e252a3a5c2630df63a8a197ca6b065e29d239cc7510e960eac39c41398272223a646cc8d17d212d2766c865045a214a2dcc5b90a12154a765c75d0a050f0e1e184109d9311141cf4df98e0637e26ffcdff10c508be117838c9d8f21d41d288869d8b1c0c2da4ec3935234dc7234be797ce16d2760c0e516153afe03d84ac9d7b094c0ea4ebb80f60c7a75cc05315ed3ade24b84429d6b39dc1c64eb384a607bc67a4eb1846608e44254bfd82b602cc035806d17f93abe2e2827c9d5b0fb418e4521898a131c2904eab889e379e6f384b49d5307d40fb8388960f2c1c4ed4db99b722c44012831308853a9e59881809c7b278c07582a089f3174c270855905710e2e2da84f9071638f23cbc7970911358e03d8024933b16a42d884e491e31394475c4c71ac5074643182391101072e0e581d10485103e20788eb11e20f744ce42a1828a01f425b40858062021415040cf896e00940a580cf04452c7608d8b1c9d4b2eac3bc4ea1871a0e2409683bd082130265998c089d371f7c4454e9987c20f744c94e959d2a08cc11b88709d2b3a5442542f1806e0bc26dcc0fb1b713a5e0c48a049d2b08e441d4e938ac607f47404e8d8a3a382a647c5ab191d3a2e01280c3818603341c44e7b84423a2c1114e718426) (ReplayFast.packedGroup 6 0x2164dd8ad300de027c5ff804b023e06a41de80f680470aa474e4005822a02cc05a806b00da008c002824b04861c7429d80850b9a33a413a8c4505ea2bec58e814b041e046a042c005048608941258def0e3a02cc05a806b00da008c0db810d04ee23e408a81ad0a92029c042803d1a8e0d4c5cf827702660f5c1fb82571a8a212449c8ae90962258a12bcd45107d0216002824300da092c38e80b3016a01ac01181b7021a09dc47c8121022a152405580a705b20bdc776878109ce095c37382df010a049451e42df810a28e212bc1330237351465c883e822b02cc05a806b00da008c002824b04861c7429d810d022a33a417a8bf2821b18d408641158e8209da086c10d00cf095c2618d62800b029c0338249183604540338023016606dc053811b17122e9c2d6835305be0dbc03380a7036e02cc011811502362e9c5c485ad06a60b7c7168a4d14a2294c0028a4085bf0bdc72e8eac823706dc05980b500da008c0338249035a09c413781150e3a01ac1e9811b1c860a3619a8a4e82373604180822507ae10441e0814b096e0c5c08d8d8a822b019c0fd8023016a02cc0db80a71abe07ec19b82f7147e030c390410d8b0625ea07bc5ad0b663a4c17a8388819b03346ec8c0880cf37bc1378271047a07ec03680b50166029c03385391c9e01a406680f71c722a1474982f51e1a340438e844481ef029c0338e4f0a7209bc1388def004603dc73c8a4f185e200207bc1b7004606b408680a700ce393c138825f03f6357c29c833707f615841c5406784de09c411e8def03f607bc036806b016a02cc053871d00ce38e426685b30b5a16c4749878105ea140c1468b3a80cf37bc38e826f1b0208f40d6827100460c04036806b016a02cc0db8225021a019c08a814b181231040668aaf07ae046c437827b15d219744b48945137a24d432680f68237046c439827d8962219208dc27b15d219843468894822b046c75d410d8b6616b46df8e9280cf1c7401180b50166029c0338c4107f612642498bd11615019e0a5807b07962c2c1fd40238166029c1a780230496090c38e853b00da02d405981b7035a0a840338ce913521d545858d6b1a31019e036806b016a02cc1508bfd029609dc08a8e890049008e05380b303de019c12482711836097c0d681fb069e0924036806b016a02cc0db82250e3a0a840a5811b06d205a478085b70bba2e9c1eb8ba9021a219413e886f05be14bc433886b0046216216fc4b1130109f64bf893f130e2f4c4b6410d84fa0ecc13e86590c72198432b865d0c56016c16f810d1cc220cc5b58896821b2064408810d10390ece32f86d90cb218e44428817111a2dd45b5894286d309240db83690446135c2d58a81055a0e221b4c2491b06392216fc89916d620d2033c26f00cd060e258887280cf37bc05980a7069e01b40db82250306051403e8067088a01c43b5876f0ee21d643b6864508821ae423b83fa80cf060c0a2823d03f602cc05a8c09019a2efc1c38def04e20084208836900ce16a42c280c3055a1aa42214183816601ac0368def016a052c5df81fb03061c7408d8025019a0e1c1388410830702d45a58dd51bde2efc0fd827113ee104459e8a4f0f3e23d20b9ce191435054e31c86d716e9029e17880a702422c6451a40a782a605cc05382df03fa090c2ae82f3058e2b2427a8183076637cc28d8d7318850ece0fe871d04ee157463580110b0e310a0c1c71d05e6060a16fc0a703fa090c026815313761c740b9855d05e60b7c0dc8efd188637cc12a8eb304ee2c541af876685bf1ab4272418391e206e20a9c173014e155c02680b3016a01b40a9824303060404564873b019a009471b8118830706b405380b30306054c12188f9024205cc03680ab0aae0bc416c8d1d04460b7c373841885bf09d4130855d0aae0dfc38e82a1188a145477a851f0ece2c5c4c68d48830706b40a9824302e637bc03680b5016606dc0538557009a34740c18167041e046478441839a3a2bec121855705e2013415b822301f2060c28e8ea319b5060e121855704460514282822507ae167c13b87430b1215bc208833b06021c747848b9b030621bc57483cf1385060e6c081830b7a2ba420b8b4510e5060e43685c904fa0f3c0c1866105be251a0c1c3cf1135054e053852302e5029e1798173192223dc0dc80a704c201345a08d470306090c29d82f102a6084c0d1812d0719054e0dc82f11626363411140a7809a23dc1798173192206e45a08d4712f6060c1218e310b6e33f429d8edf05e2089402d8277014e083412b858907660b0456483571a8a054c22c83d706821e7a22cc7d70faa2ba4049894a8767028c55e8301020a09dc2c48389071a0d5c1eb8d451b021e9c0a98b39129a39f44a9415391a225844a7877512c5029e0dc89bb05e60bc402d81a91aba02340a480a702a60c9c53f8e770dcd054e22c82b7123e2b245438357095a0c041c68c2507ae0ecc3048b8711c626144c7898b0ae6054a304c7c90fe21fa43ba87e0876736043ee8b8701621dcc4c1860911c21a7c1d947dd9b021ee457487dd097e33ea3ebc7d5170e253c3b989508fab1f5457487d6923f0e346a783d7111a1ec43b98b8712ed23de05a80b302e60bcc4bd8d470306090c67e853b05e206b468e874304ee32e447b48f982ce083c5fe48f78156048416c84188e87))) (q (ReplayFast.packedGroup 6 0x1bce539806313f91aa607f8a608beb126c0da81af05f2347437986a90bea37a440b46a9835e0be468e849b036a1aa4379c6db1cae1ab65308dd28d53136416c83270c133aac51145f5835e0be42f5cd1d14c1169e1968a708b0b0dec0b0452195160e44548451b8b5e14d46fc45179226212c1d3891689fb119c6aa44e79b4e114c6b744c3814631bc321445986a602945dd442f9c622cba20ccb07089e27345018a25005a31e42fa440988aa2d0a1fbcc6d04410f4e26a85ea879714ec4d943c18a720b521dec11700490eee1c4838d072e36aa1dcc40d01da0e321d9cc6d04390e2e6b38b2e86d321fc190c48311010b7e229849e85b7347417c40e981de03a2153c3db0a661dcc355813b0d3e2d52115c8230456203a116ceef107608b441c42578e5e1c6a11ec0f903d5014e0298bba84532eec00a8e6283ff2a8c693806883e70f8c3f341c3907a2054114885082ff31141a8411f902a220411b883c82372b24551839b073a11c46934119874a210a07fce5702fe34740c080ff1c5104566c881d8821b37fc43640f7846e215a067c72f069903361c483b90719011661f8aa6807b1c8465b402386820cec1df8b26800b008c66b8023049607ec011824b0492001403a80b50166379468a8de104be00f41378045006e00946608ed3166616ac08f80cd07da2dea066c24909122272022c005004600f412480450912227431f8de51a2a033465b8a7e819b01d46f28d15113a18fc0db84a5196e31a453e8874808b001403a8023049609c4137824904be06b405a80b31bca345468e8e711bba2ef40a58e39086610d408f8ed91d42302c4d8403d9a56008e0028075016a02cc6f28d151bc200f42ab8045004600d40ff8cc31da6090a011c0051bca01d405980b5007a01146f7855d0aae157c28281ad1a2a378411285230a2a147428f82431a261e5c0398037004609dc77a8c29019a29f46d18d7d14fe264a011cd1300e600dc03a81ad0f2e37bc0598de51a2a3784130858919b60ca41eb833b188a3b9c2218da308d615bc06780231469033e43183cf1105033678782d4808b07cc66e8635196900f60028075016a02cc6f28d151bc2011401e8afb02561c1201ec045048614ec0028075016a379468a8de1019a0bc401e803719d200945998d1304a21bec77b8386819b0114121800500ea06b405a80b31bca34541c480cf06c20eec3cb82610199033e0028075008a090c05a80b31bca34546f080cf196e03dc53f825681ef083c38f8ef10295033e0db833b0e423b6c16d8ee9086a3992066c20f0296094408f404583f609c40028d151bca01d405a823d04de37bc0598de1008a0334178803d006e0ad46a38025085638e4024832100d2375450b40cd87123c2c7834045800a34546f28075016a08f413780b31bc201141788037004a0124599806904be047c1f98387019a0cf2022c327000a01d46f78d151bca02d40d6823d04de360462581dd0a9202cc055822507123b5c19d835703de097c08f80cd1666052c0398399004e033c54482a70089033e03a833b06023b5c193826f036e02ac02d80f70eca11dc0678d8f10c5033e32e86610c56195c0ca80ce808b28545188ab3140a0a3c02281c281ef25cc4d188ef0eea266a067c92711762e9449140a791da26643ba89a080470b9c5284005804600140538cd7036e1c742af85570aba0bdc01b845700de1394217852109ee344a011c00519ae0014053855f0aae008c036806b016a02cc0fe82430e3a04340678119054203dc7748e3881ef00142ae8557004603dc0fe82430e3a01b405980b5021a01ac067811905423114053855f05ee115c27e84090b621d0c28e837b0702278c13b410d83fa157403580b50166373467782130b2e2ff412a814a81ef06b4011c005014e06e466b855f0aae0bdc01b845700de008c28b84f71dc1008e037804b1376027c38e810c800b008c12585a7014e00140dc80230496045401e80f6822b029c00281b9184e008c1258243183626ec56982f70932124c2b08115168230044fc4115845e0e2476d8e31196e133c53f8d5304ad03de4dd81148047029c01180f71836092207bc023000a26ec569871d014e08f429c8e4f1c66353403481b9006a00dc0a081491dfe2b14613820b04e209bc3218ed91e19008e07b82df09c60bd40118005023626a41b48423028207ec1248e6d137626c21b4c0050e3a03dc16f8271092e0bd40118249137607ec1c684e1045e2c6c29f826f1ae21c8473b42df81ee008c00280a704922b4c38e82f7006e01bc25b804b1e29046e0d780f780460014053822501ee11dc17a8e5d0372309c569811b064229fc3d88885111a32b4432411b95a63b6207bc0050372008c12489bb15a61c7407b803700de12dc04f804b1cda34f4086c709035103de05382f6804703dc0118005047a15240ee82d90372043417a81ef03f60b7a086c20b028617546a3897b0de606a2011c0230936174c38e88f0804709c400281b91376029c011803d006e31ac037809f0219008e00281b9004626ec05382f703f608f4117826f1616058c0d38f0c810b027c32140238c92021405380050046046a16fc1731dc5046e4dd81b9068200f408ac03700de027c6a3810d809606a2042c08501ef126c6484085814e00140fd89bb15a606e412f826f184e058c04280371db5) (q (ReplayFast.packedGroup 6 0x36842a78551152d215e1f383d911fd210e01c82fe907334ec1cd47dd935a1f72163c2c7073520d658080a3035120ce0d18222905f0b0c268834c901f349464b47778eee1fea1a7cabd1a3a0d3a400c72f06a11ffe6d88d4e8fe3084412985b48fd31dbc1a947e791160eac44747e1804a1dbc6ac4255829609542da40c9870603241b647dd936e0f844e043a790620e9c41a40c981920e321d3c3a7105d1f5e1ff838c849334bc12447d5886a2c1457e47c9805a00cc4e3434f869e0d340528dce8f2f0adc676477790060e943ff4771904a20741ed881e8edf02843bb476d80fa11123b5c4b704451d961e981b88e0b16ac38240d181a237623acc9d914b6062c508474396de0012120c24100091c162d785b317cd14de6c881d68a37309c55183d28a3308e44034231846212d2255c18d14ad0f563ae83d4885f031c67a441989ee1b3a1e0c7590f4502a600a80a91b210ef629b83c087770d4406780a505a90e662e9871d057233d2150c33300623202118cacb054508ae0a482a081ef08ac07b8230863b0fa445f417f90c621b41d28868829b22145e7882c822f0ef408b817f035e0c7468e81b5029a29f459a431d8ba63a045908e311d4d0c6628c852508850b9e1c48399077505fe0bf81170ba63a04272417f836a05fc36d811705ce17640da842302823c520bfc2e7176e1764554811705fe27240db817f102e1f3404088ba85cf045c0a689c91bad05fe0bf8a6d05da276a0bfc2e705d2277a0a6c2ff022f05fc08b849b092a123c0a6831d001210bc18c439d8d9e17d218cc319029b0e740a68117093605fc2ec81af036a34744e88418873b045c0bf85d9084605040f58117029a05fc0da86491972391a0a6c117091e125424d817f029a0c74004839d085f06bc57b439d829a0c660bf8319022d0c7632482b4863306d424d848f092a1764211814103d604fc554841b0e3a192470b85fd06fa0dec15a843b001a350c0eb8318829b045c0bf849b0c9235dc6f48874822f05fc2ec8aa9083606d40d783ff022e38340a689f906fa37a45dd851a829b05fc70b85d90846138408b81b51c1a106c1f683ff028605040a68aa9036e0c7472a836f06a60e74217431d82fe176408b81b51c1a106c1ff81af1aee37a443a82db02fe176420d83ff0a35045e0bf85d908360fb41ff8423028613840d781171a3a0d4c18e84ab06fa0be44e88a7f10e912ae0bf85d908360fb42118141035e045c5978d5101fe11a457b801506da0ffc27081431a3a0d4c18e8aa9036e385c0a681b5085e37546f5442f8e0a21943d88885012612aa08bc17f0bb2108c0a0842f043607d40bf85d9083606d41ff8aa9036e1d0c08b47598f5a08e43de47439bd629842f5c5eb0f45182653588668bd702043f944ab9122221c3fe83931111045e0bf85d908460504217841b07da06d47368d37022e0db41ff85eb1caa12aa2f5c17f0bb2108c0a08ea9043510be0da817f0db6176420d83ff085e0df46f4851b94c2205a217c1b502fe1b6c2ec841b07fe10bc72a836f095729843828816885f06d436d83bd9aee13646f48608871f28540f08a3c86f327640f089ca86bf243c48d88bd125a1864495422b845608c218cc35f04ed05fe0d7831906f20e3c247849509c2138c38e85fd077a0ad40048bbb06fe14e42b383750d2e355c0a4817e877b06bc0da8319071e138c1de841913a234742178dcb078d10be29c8e570ace148c2fa44198d8e0f2c47d43bd8e3a06bc18c8379071e125424784e30bfa35dc20c8a61165e03fc29d83bd132510661e389210a720ef66228a68871f227407f8a611bad0de61de831909c2138c0d7871d071e125424785fd06f200e41c087431bee38c40c0837f94c20f1a1bcc71d071e125424784e30bfa0ef418c8379078e1c7424a848f09c617f427081af06762984255842e86f314e42b3837f06f20ce41858d56871f0ef418c838f08aa0ddc72a84a308ca0e6c44e438f863206d40d78dd70a36274459a889d071e03fc20c451b835e17aa1e1c1490d2d0ef61e184e308aa0ef4247871d06320acc2fe8743078e0f0c27184e108aa0ef4247871d0bfa06bc28d84ab1c621d6228dc3bd0786138c28d856706f60cf23acc18114c1146e1de848f0786115428d47438a72159c1ba8d570e4a3b22028c2d51c9601441858350877b0f0c22a83190946119472a84e109c60ef4717889d13122f2468f839b0e730dd46a243bd87860c6415981b50779029e053840f15d10ef622a84a308ca395464183bd113a262400d839b06ea342a2fac22d1df224221e1c71d0786125424784e30bfa0c6427081b5035e0cec255830f1c6206042fa8a6106822fcc2068277194a14e41e345f58a46159c1c48539160a080a1e1c3191bae0c640d786a911390ef6251846508ce1ce218cc49b036a06bc51386db1cae374c0d7849b036a289c36d8e570bea06bc27184e109221c7424b849b036a1b6c70e8e0d05a2390c15783c31baa0c043a1879315b60c645dd83bc8e871d6419a89e68787126c0da8e431c1a06bc27184e109221c7424b86db1c3a0df41bd83c30e8631123acc187012e3a7c415474394c2086410143c3893606d4706871d04e20c9c0d784e309c2124424b86db1c3a10ec0da81af036e29841018af704de085c0278df902c60f0c0a5473b866a29d2382c9dd14de) (ReplayFast.packedGroup 6 0x1c961a2871384be383200fc2f71c1a097c392801f068b218411c8858803f1c9411282f70db60d1469b81b71cbe1c4c11c8e9110d215d400f8239097e130430483d310551c4e1a282f7116e06b417b887105ee1c9474f822505ee1b6c39281b71cbe13042dd80b50ef6062438982d11a0a12c46f547138aea2e14389865902761944624824f0a562f323bdc1b705ee397c2588deb05ee06dc72f87411b5a0a2a392c2f71046204c0db82f71cbe170411286db068a34dc40d852f07f7209470681b71cbe06b412f880b102213046248659171a09bc3f9434585ee09c470642f78e3a08940108ce7044a00842b48b21016a01b403582f70f9e0dd45c783810ef601b40358abb044a008474087cf05e22c842fa8cfd07f60f7c7688bd912a621cc15484b102050bde11280210bea01b403580b5016634e401281ad0ad22aec28a837b05ee0adc68e86cf03d604541158261060236041a282c30e4a1d9a1a2c3d71da22f644a98867097e0d146108b0e8f9f1b9c1a081028393072445543038b6616bc2d58009001a0c0a3e5c5af0b562cc44b0443d8bae08fc21e479196423a0467747118e0a0e6a2c5c0c702ce1c440978cc88843006c0058500880b10d4219840508420fbc2c5473784563c1411046cb88ce0bbc250448b8892122c336c6cb09690d966a683651c7d17860e3827e8b03068c47845638b8a154a29bc1b7091b01d408b446388aa2392223cbe917c110fe0448be909710c4e2b1824283c71f3c66240c38186078a181ce311c050b361818b80845f0c045df41e385822a14246835281870b042d685b31a69009e49582fe804300841798743004e00841798d090b020b340398035036e12946f684531d9a345464f8da71a061c6a013c0c300420bcc6848581059a01cc01a8027036e12942a48ded08a6111c53d8de5193e02d405983270f12175c6a185f50a6e288c568866d0d7e28bc50989f103c6313a061c021035a32ea010c1b3000a289c010831308c610fc01083130d72089464f80b50166082c6fb8da70bc2285c036806b0932030c012873712363afc117473780420c4c21f85e1044a16ac2e685d71c8e040c01080b50416285c249806d0d72327c0d689a91ace09bc3ee81f51d6917861128c1b0f12175c723443f80420c4c21f8463836637aa21fc021062606cc2918102864b1a8410e84f708850c4e64f8cb8845f369c6fb87891c623022081ceeb102d008664f833b00421f2c2f0806b087e118c64f80b5016606dc4b7822f1cba3a1c192814b00360c4c081472185060012189c1b71cba28fc5ce872108a6224c5b081f716860eca117c96f00421f2c21f85e10f22118c64f80b501661264249897300360c4c03d8767181224e43ff822f19161cdc0028ed492e702d401087cb0bc201ac21f806d193e02cc4f08b27004a2b1c061496f80421f2c2f0806b087e01b44b9896e887f10fc00e83248bc306dc2f049738932124c6dc496f983606cc00286db144d1f2e1f98c9f06811e4664f8d4a873b0e74706450d9b4e356a231c1b3035a26a4002846303ba00841938c9f036e02ac10081f506820cec76b83730a1a0b642f0cd151d9a0c92286ca890f220a7c33386710cda178431e86910c0e1afc4b7850d1416281c66f8a008a1b143450e8a29040e2afc043450d89d61f2c286854f144925be5088a470f9629523c8ca23147a153c50a8a370f2228c2273c031198e2f82231cc9f016a02cc57d81330681008605981b706a6340423184cd09ce01b4035896d12de114c6ad80210e3a0092010c0210ecd25be059806d016a01ac64f81b7135e3964745496d836600124b4ca191771139e3a180b306a606dc27384a4851736dc14546df85161b7c5c2415991160564432479187221e424b1c49900211da61f683610ed210842d78d40842316d41088e2281ab051c06a4961842a06024aec2af0075256625888b692ab00e444bc45505691f3e3e7889692a706dc437495192b6256425889548873077413b4259887210c425041db84b2076a468c16500ae009226bc4d71add12ae2558a2a9197069467047d3919623443e948cb92be232c4ae431187e60c4419f494f8a46350a4a6c79b1879239e4b788e71d3226424a5c4110191251e3cd8df08abf157c75e48578892113452d47d391aa0f9c4b147d1961612923e7c41310ae33123b7c7cf0fa212c43e940d5829203543b742db93520b6a4a2c1c7128a21b2450cd7511412156297885486cb006c1b28ec88a7b306c29e494582ae1eb249fc12b01e124e6205838c920b002400a82c491fb33cc3fc48f593ee077c50d479f84d209bc125479d822232aa1efc79d0f3e23d448283df11f9200e4018c31100d23461f283eb11a124d62088db31d9524ae4fa82f8924706245284921944e247e4e9818d14a112ae25589d492371d4c2b584930bf9244e0d48bf50a0124261618da28fbb08ac0f5479d8f3a1f7247fc5c716d90b1e2a082c691f3175455540198526006247bc4bf153d23c60b28c32893b13dc24e48ef829238f23a5c2710e950e4e0a8839291db3b7469b48e39c8622723f0c2c50fc123860e48c6d04421c2458942c5858a1fa23b6c14502921db245fc0891646065a45ec00b1999039e07580e7004922ee115821e915710d429f8d6691370f64455404d85ee0bfc0268b40912f240c1f089be912b))))) (q (q (q (ReplayFast.packedGroup 6 0x150e5fc8c7288c310a42158962831711dc17e4065831601920bcc46102f1114604087f8872716b42d989b28423209c42388490dbe20ea043c0ab010d07e60c082291c3907ce2b28c150a763a9a02ac71d0e06132464980550d31076644783a9110d0756049839282cf164c4f540cb8f8a07cc3f583dd0fdd02a621387f119e901462288ad0802f005c004845505de119c3658e55112e174c6d3878900a217f203bc1f70a3a01dc650854280ef07e4054851d0a4a13dc0fb859f0b36165c0b3807706ea06dc5bd81d51592098c0d681d9002a032c4b083f71cba27246e940a98152007c2a140a98b3e165c74681f7015208442cf859b03f201dc5bd889c8a8701dc0fcc26303f21d2a108c1f71592098c37d41d583ee02a61318c5e80ef02a427b81f704c6075403b88f70432200c1358764815313dc0fb826303aa1bec56481d9002a01dc47b854305ae08642cd85971c6208444bc80cb1c2e248c6e040778b3e115c27b81f704c60764006880302ce1cbc03b801b13c225f4384859b0152075437d8ac9002a36244bc80cb04ea106c17e8c0512ff0a140b1497d867a0ad24bcc80312e7165c2cd8cff15e9200e27b81f704c6075422b859f0b36165c13a81670e0638c447b8bf90a8a238c401808114410fee1fd8a7492df14ec2b8496d88a633fc250496196622bda0c2c21908e2061400a8e7292b3066c14c8708923f3c4c43648f78b36165c2da47978f2e23da382cb0d0e09242622984f108851da63b485ab0b5223f233eccff0945113e33e8088888f1c1461744078baa1e22152c031089e0a921cec2251bd6391c29d8e10845b09a40dc4053845a014c0108908845b08b4029801f004204846608037197221d465c8a51090a111c51a422d845a014c00f8225123e256469b889d003e101c2d5839c92b3014c00f8c291981247e1168053003e089429d839d98523b0a029c053045b06cc137822c80a706cc0d6839d02b6247c5d58052873b09bc112815b036e0e7474a81eb016a07ac0a48261022a29ec4e4494f99aa0694585493f8666041243bc5c51c8a21da49bc4a30b2e33fa127c109049d24ae09387f2924724245134105820a28ea484c923141123ce4798b67003e379247ecc2506c2376a478c71d15aa15ec18c40a99e06006c05440ef801a03bc4a740a18142039a2d7c5af15bd0a26144824a873313841cc48e182a22192113c83f044e214a09cc139107d23465a38c5f07991f9e29c8c24839f00340e78ece8af31f9c43a40c99d1a14742be857901912006788880088b3132461384589177202407d88d08d971154365468780723322301c3e30ae6042c330865b0c36195c36a812917460ed459580bf0c050f861f0868682ef33440bb467f852219fa0a7c14f11f9111e227844709690cc61988bd8915706dc08b849b00e90e2e234838a914b17246b6481b83ea34c22fcc04b1986007c5a04065808201942a685f880cb0bb403245f98bf2206a450c87500c21ec244dc1b71041206e0c5844a8edb00ac40d43a18eda0e8471485af1bf1226617c84a490ef0544643482f803e01ba276c4ed146519a62e0866881772cfc674403f817600fc2ef482b841a3372259c53d0965206e05e84ed1149075e7418ac903ad14fe29f8d92858b005c1624811803e21da1d6c2e30759013e0278e6e9017008403a42bb8e3a173c7624019857600623efc16711c10eee39783ba845308a459747dd864e30b224ec45309391f3e35088ba8463113c118405188ce0142162c00905891d861808ba48e4b0fb4700471b8b8216ec4d2414f829e05443d644d181622b743c1434d8a3e12642b442cb89a20d341658761105e0d440a1871b0416119c2398dc7078d1c6e268835102860d34165871b105e2af4392889c8ef71dec2e485bf13711dee4bc85bb12f91d86268871b105e01d23afc5a91afd1c965928b09037110fe2c9843e8e272bac3af470f865a3232329c1dd049519161658e4e8c132d8c52b458b828e050c09a43fb824e27f20f9c3e903e5028e051821c87e303f410d42f78fbe0f9444d4273968639741d9422b8ba6159a10bc0311979000e0018b57189d074e62e84b482a72a7459b41059d2e288a062c0c5127d02d600f8db4816707d42c5401f92da007a036c0c703ea1d840e9401f803e289a012c1651b22085c5d9802480d7228449b401f836604140db82f71cbe01ac43880b3003e05a438e8e0d0db608940d681c910562ef421489090c12054c5b5406b85ee041411c806b100e09bc706406b820a08e417b806d00d602cc05a82250db606dc72f8e0d0e3a007c38985c9171a198432c86570456009425b870f182614ac2d5854311522ef42bb86bb097e226455e830108461c34168422b836e0bdc72f806d00d602cc05a801f0e262e3433086570cb2041411c871d0b9208ac45481b71cbe08e45a88deb0c8a0b441f889588457194436d857715c206ec139822b06021c345d282d11c2e22da139c6db044a052c10f807b0a560d3c35d84bf0c110416036806b016602d417b87130e3a38340db8e5f0db6089440982731036151456681010e1e06ec0a58b4b020a044440e87f30aee2e34329824e84e706b417b88230a5e06dc72f85c1102602cc00f81690e3a383436d82250392202c5de8429121220641fd8b6b04e618e43f9865917191c4e39287131021) (q (ReplayFast.packedGroup 6 0x123c24a881710ca1ec439e89dd052e198430686570e522214264854b19320ae47048301077e21741eb8bc11111064e0db849b0e6201d429d85591c8e2772084c865111613840c981090936242a0c9c8651116172c40b873d111e37ac735865d0dd20eac43a8491092e2ba463983d703ae173c0c941d785ee143c6164193892e124423b874d17ca23c4282852b0aa5042624784950ba61cf438085b50eba0bdc5ec406790ca04244328deb0aca22240db87b102aa223c64386610cae183432e862b102e11dc2ec873d10ea01d43988e2503ae1ca40c9882d110a05ac264885308462fe4554814307ae1ff471d835306020c8c72a8bc115e2002c009811710ba15bc3f8806683af1984306865d0c56205c0db87b110ea1cc43948193110a07160b483d2802321d40db807505ba1cc439e81c5111e174c4ce84e5154a11ac26280111c09071640b848713d103b603a873113bd01be40b80ed193e01bc2ec84e50996377449140ed80de003c584892108aa29840768b4880df01bc40b8c63035e003c3548c7280df205c0db89231242012c01b806e81db003c022c10910c9003e007829b008a148c35c8355055e0d7c138849309360bbc0e283871c9e03b40eb8a7514de29cc0ed8a7883af035c72786b91bee09c4133877b1c8e14ec0fa87fd043a359c0bd8b8f07be075c45141c5808a148c35c835504e20ddc13782030ffa0fec13381bb1c8e0714448886512d221721aac3550bae0f5c1af888b07232f644324355801e0a6c177836f1c9e0df41eb80450a4637dc1c9835f04e2124c24d84550bfa38c41aa83910366080c0ac877b1c8e06ec432827f0cba198432686b1082e269c60c896486ab0d54137841087230f5c23b888d1116221467287b086bf003c022829b093638246f785d51612082c1be814306f60e4c61d825f0372080c0c281a88537339c02241d5886631141ea4045801e011458481d518c6126c24986b9035620fc14d8b47079a155427b8781036611dc446888b102e1ec44168a61098206041148ca91d0a0974616429b808a2c240ea8c630356175c1c0837d1bee10f4705826904b63a9c530835e83ab01142eb8569164239a41c081ab1d4e248c487825b11a101160ea837502060e440ea8b2105360dec7048a75008a3a6a1c8c1d50702003c17783cd020614f4537888707220dd453941d5801e075406b83770ad20bbc1be8df71c9e040c7058ab114de29cc53a81db872218e20ebcbd90a42269a0eacb47107d003e00788970012075c7048e1716122e846f7820b06de0dec1f687fd028635a46d38c5706a6219444887b11112221c0ea888483af076c0eb85a90b9a222c4328bd90b2e285a0ebc00f12aa16141ba85230a2a075c1e642cb8e5e0b2c1dd43cd879a20fa0ebc1d7142d076e0078897001a25542eb849d0a460e4c101843d09f6076a24ec5d7001e318c4aa8455093a0dec2c2449d8bae12742c2c789142d12760da88e5107e0f342c2849d04ba1ff22c2c3fb1b96205a007c56908ae0dd429182b506f6002c007858512c6175c4b049638ad214742828b2112c216ac0818a170d2e23f456087690ff925862b5890b8a72285a2c2c56908ae0ad4006837b0a3a148c59084031cce16147008d87027e35fa483c19b177922c60cd8bba8b8b0a045c585c4914725dc35a8974844f089c43246df92161b7c48348a19bd631ec723482f89223ada401c03114691fbe0188029139d1fae01789f2815307740548d448def01e45d946e18a761d3a2dfc6bb0d55143e3ae8cf8886f16fc37b8436878715d460e42bf857e2d92185c77100c22792122c3350a1d033e18580ce836306040d8824480cb0bb40324073905e01ca1ddc35107860eea27ac1eb0be912a627a837106da110c25486e0862f1ec441f888d10ca32b4074831711091f165628a268f0f04ac097814a8eeb00cc687476990ca22443c388888ecb2194448877511111d2e1f687688e63228440b4709962e33fa381c5cd0e611a6645183a5116117162e285bf138918f6715880c8c73164c4d545f18b6a094c67a45af83ea34322d1c59d070d0426084888e8b3f189431e8c851845166e3028127066a02222cbcc2d19f20bda2bcc8250acf2084258881689a3055c2684545812202c45b88be28a8723dc5af448d8aaa3114484446f939a33dc4e340a3959a0b5c23780a2873306dc24b84550919093e22a89d083f309bc0fc81b51c1907e627084e30e3a08942478495049e0ae42a181af0a8a07e411ec4e10e3a0ae42718e23047a0e622a2c225036a06bc6b385f48a87093c112852309c6159a127c53b036a09bc2fa415d99e2377c2bc4109821205743fe4109835e20b42cb81b7035e20b43d881550a9209e46f58c870cb218e433086570cba18ac2a2854310ba042413c8477036e1ec40aa85491bd6321c32c86510cba18ac40b80910be203cc0c8816b10a6166c29585a3044606ec127459b88ee06dc3d88155190e1964328865d0dd217142a98bf907ae2a0c03f861117da385c4484545905a05a468e845916d622122a1c4770a9237ac40b854310a605ac0c845438bb21c7424884970b5e15247288e7b0b6615146368543095a385c1f6830111222e944444597836e1ec40aa854904f237ac64386590c72205c2ec84e5191e2a9425d8885165a386c0b488531ca234ba2b2c3ed17f1) (ReplayFast.packedGroup 6 0x129207ac157054d03b62d4840481d70d3448d40d983c207944f740cd93fa27ec0c489ec816f27fc53381df1a6502760a081490229019e41088230902205202fcdd106d1014e1348ef2808b18f441e401180ce222c0228011185a03341c84011819a21940338159111600444468045112216ec39e805f110a12fc02987b10126027417b8591170a198432c865f0c1a1a3435d86ff19da0e54443873119da0adc3cb82af055a0c6a04ec067019a0564432888b00222234574869b0ee6063440b405380ce0334432888b0e7a014c0a3809901362f641eb80e70ef1014e0ad801100ce017c4428045111a0334432888b0e7a06b4416881715c6014c4298a9915d219841eb82f70d1a044c5f1814b060223ba02fc04500ce222c02f815b013a03641eb82f702261de407580b701c72ccc03940d980be033443280671116205c0298ae880bf019c00887b1008a22444468121019a0564432888b170a197433081a10c56183441683d302d2205c137810301b202c402f88be81b302b40c740cd84ce096c42e80451122019c445883f0c3209a43fe4067961201144488ba10ffa21945dc865b0daa03340338225002222342dd88a1020614142ca857504be2172066c0cd07ae05846f58066819b0f5c704406797421ff40228891019a15246f787b11612019c0ee80e311120f8c06c40e3819a0fb470440d9808a22444328bb90cb61b54330861b002222342dd88890eca1da42b981290df201fc6304067974201145848277107e22443fe886517721984346860d00ce21d40668def1c3e1ec4008888d01b222140498cad19da2e0423b82b7060230440078efb0a0a0dec5c9876881b301144488ba10ffa2c244328bb90cc2195c30d806710ea03346f78e1f0f620d0c0618e09110e0f5c06c83ed1112042c5d180e300fe023c33f40e39772198432b810b1746082403f80f50cfd03364478ba10ffa019c43a804511220044446873d161221945dc86610cae04e407688850186038c20d841d0b5a04fc0a1890506a20d4c18082c3174a222438982ad019a120c40b40cd808a22444328bb90cc2195c1808ba51112223c443852f0cba1ba4008873d10ee16e428283170199038e033887517421ff4584813901da221406188870f62011444888651772198432b861b07ae0fb444487650ed2042c5d1812906b6142403f83050c2e038a09ccba10ffa01144488b0910ca2ee40558ba70c060fb444440ed91c2219402288910022223439f80ed0f6100661ac801881db024c25f85bb17721c2c65687070cc2196423e847900fe1a341a48c7f0be615b435b81710a5a1aea033c0ed00ce37ac033813901da175408183cb1c8d019e03387b101da21940aa8011111a0d1c330860d029a20b435282ed0515053602288910f6200444468265110a055416c85bb102e1cc424281c516e504e607682250272100c3fe806710ca011444887b100222234112815505b216ec40b8731090a1cb45c38b7316fe20b40468169097606a209cc0670f62004444680ed10ca0d1c32f86d90cc2186c32e86e9008a22442dd873f111e12046de81d90b4a12f4257874b0aa616e444485070b2620fc31081390eca04a403f8c9a827309bc3fe40ed8bb603b455487fc81db019c3d88e1f0022223402288910b7606ac40b8e071059019e008888d1bde223c24081b310ca2e843fe88e1051606b4416404584d62194008888d102e01144478deb0906019c2828e1704ea222c3fe85c310ee2214298815d10a5019e1388011111a205c022888f04d6219403388751c2e222c2e1888501da31cc00f842506d60b042d98ceb099a20e41b782f881db385c445826b008a2194008888d1bd609d43fe88a50cc21ac42e487b1167219ec63983d711122cfc1fa406784d6004444680451bd6092c40b888f09060b641d584a51116107c076404584d609c42e680670a3a1e24443826310ba3a1402240678a3a09ac1388103102e0044446806710ea121443285c904ea098c65387fd10ba197c36c81390976137a09cc26b10ca00444468103194e196432882430a7620fc2e685c91c6216742be888902720f74704888a82732a0c5d88a5880cf019c131885c8213072c6bc406784ea147439e84750e063a3444483d704e2019c135886480cf20fc3fe8109111600444468b39171a19643288067183e214a084c5cd0e7a147420084750b41019e03382750ff9019e138883f170a198430d8e85044a195c29d8011111a14746f8870308ee222422085770e1a338c06d8e0e808b214c4328011111a20fc1138d7b188e329a008c1b5008a0e740084045808a222c4328a990cc21ac400885cb036e1ec40aa810918e6019c20b873d07ae0bdc6058361058e30fc0eb8139055a149c1c1406780ce01144458011021231cc2e788651532198434685cb036e1ec439e8aa5110a1c2c02d81af105a05345f182b706020bec58882af055a0e82084c73d002223ac2e9806709c900460db80670e6200440db87b1008a222c43a88650b96019c39e806f044a0eac574870b111e3b1c44285d31c2a14e428f83751be219140eb404580ce06dc3d8886502aa042444788171bd6321c330860d008a21d439481c111090116022810980ce1cf42ec84e5098a131c62640678212019c0c981db044a358408141db8212019c24d8403032606dc398807510ea))) (q (ReplayFast.packedGroup 6 0x9d4131852b04e20aa41c08e0d06ea01bc15780d501d60c6c5c783f10a8d03ae4a289490606078c1a740b586f6138c20d8023112606bc07f832302d20b6400783a70f2a238c19680968137003c229815c80ef224c01182f5001e1ab2011c4e3001e224c22984a302521194233837b0836067444e400f9126003c24d81af0aaa123c03b838b0046202c38e84530ab6138424684f106f60dd470482cb0c660dfa03bc893001e06bc38e84530ab61554270848f194a242429182290479008e00788931155003e04d802304b609ac0078b2f00ee0d3405a8493039e15e205ac34d0aaa156c44984530942119c3848c2f161202d203bc077001e026c133845301d6202c25081c308ce3932075c8930e3a15542ad80ea80ef026c133825b04d206cc38e800f00ee03b4008855b0aaa224c075c0eb188a2efa076c00f1126026c0d9826904d6096c1338077050e15542ad8453101612844b689dd08ce1c243988c2f01da02d616e83c680ef317c38e85550ab6224c2298327069a277405a84a1008a119c03b87fb10a2286c04081bd0fb102d60758c450b4d026e00788930a4617d451340779126009e1718a6e801f224c2ad85550046009c2498d670d4213dc3c08523188a114c04d81b904ae01dc23b800e80ef3c0c11480f90441003e6b384f71a6201dc35081b91bde395c0ac81cb04c212ec2548d81023a02d468e8af7102227e41ef8329001e169c7688bd90d3621ba05ac0b50441026e2aa88931ace13dc04d82210282052412d811481371554449825b0451009e29185551126114c472822101f21b3c2ad83c90be1008e2aa889308a6008c04d802711ca2c4c110409b92b2069420c40278046124c04d88930aaa0cac096834d03aa04c410e8acd009e06941a88026826306ac2ad84530aaa066c14c84930732026c44984f703ee1e044ac85f11a62072c006801b1b2e09dc39b81310b01075644980230aaa04b40d5855b08a6066c14c84930732026c00785a706ea0c9427b81f70f020dec69881d51c123b4417b8a4e864b224c01185550926026c15787ce825b0aa4249833b0137066c14c85550ab6224c229848d188a0694192402383360a6444983bb0046160c04d4023912606b40cd829908a604b45698c9f1bda0d3461380230137026c563412d88a615540cd82990776124c1cc855b03560dc40d28e2103fe2b1c278848d002a1d741b68e210926349c02788930a4617d41638277025a0e145ed85a7001d0dc61dd88930356114c2aa819b0532124c1cc855b0a461d9c04d85f518be0f4c3218c4502920dc441a83bf07961d6c13b43cb92ba244a1dfc37505f10dc62aa889300d20e7c177837114d20ce400843bb9126114c40583c911ca12840d481430292367c105837e876f13846ad43998a262564380439584ce2d821a7cae9120626d404087ec8607158c6448c86857714bc43b40d581aa2b62127c093097e2adc5da41938eea27ca068c16508d2190425188e5056a3b046b282ba807b064c0688bbb002a004c597826b04e2098c22a842d04ea092c4fc84950932348c12784d7007a0d3a127c19304e209ac12580d1177609d44fc801508aa2cbc1318d230abd0346138819304d610b421580d102ca1e0412540d18326093c0d781a50fa203442be8193094a173410a859d04d6115413a841b0dce0d04473424f84e2064c13582428327289c1358271085a10ac0b2819301a209ac13888fa83271e0470640d185b2039423182d910160b6407284a50b9a09d44e8880915463474729805706960edc29c8cef0afe09ac2ce8e09035a040425281630296034434b40e585b2039423481af1a3a2ef40c9824f1691064e07281af165e1c744b740e5836e1c742e782d909c20e541dd83bf0732125424780e503261d1c67e8beb0ae209c40da811704c6388c256833712aa225c05b830303b218f44ee439987760e6416c85cf0cfa16641dd82d917f204a464f8a611b890efe2e78453126e1c740728ac68777138438e8ec1050609c412543a183f6092a10fc7c5043d0e5621a843b085a300c641439383fa23dc13b41f18fe22a82052c1f1085d028605280a10b150e4634c888280cb274c4fb8a5314a20194504436990c625a442d416782ce279a1b0c8ed159109fe2eb827e86bf175c480435b840e167c34a43598ff214643f9435594fe00421a6cc63041332e4008415b8982024426841358552082204dc4cf1b4e134c3b3409982b6051c04c809b01ce04d21a4c5350a050cae004801302f61d3a191cd1d08b10c5e2b4882285bb24844728a60858f1e1c4fc42c58aea0f3a161c8011b450ae61f78e08854f293c52981970d021baa14dc20d09fe253a06fca5313a600a40cb8637156a19bc3648c5b0dd628d452782ef06de0df45208a4d01be27da06cc679144d02de69980d9016d09fe3a9856a84e708e4241870704fe1694722426584ca09d4139428b83360a6438a88f684e709cc41283e5103d09ce5d082658fe609941f5882484cb099470b881e84cb0f9c3f94227977234b45d2420987e6129a0efc40b08ea3a320edcdb507ed076627a8e0c83af0cac18341cf94c22bcc6e341cb8b0e12b20e2c43108c106162d5818483831b943f541938936202a0b8c51d0e05057603b8cd882b3006c0e7414d802a0b1209fc435126900ae0158c608273396413941298a6e) (q (ReplayFast.packedGroup 6 0x83c3a440c183f61b0a05ec09703f60ddc04c889308aa059423480bd08122d240d8820d042a1c9c562846902ca07ec027828909c60a0c58d87870e9a095205ec099012e2b14234816503f6224c22a804f0506041c3c380b9807203141be8c8b17d609da04fce0917f2102204cc0990e42025a04cc09703f61d2404b8dc70426025c6e3809f0f96041c0fd828300e2092c05c81330f0e013c2368e350132332a05cc03903f60314141838119d225ec6bf409f83360e041be82a6812f025c49085f91245025e1bb8c9f022e289c526854f09d60494041c37d149d001e06083771525000e51a8003006e03dc51a8003193e001a004c0d30df62b5c04f86348007000c51a8009124229840cd8083035e118a041c9210016037a004c003033628d4004800b0106025c52640838012002c52989d313ee2a6c0cd8293017e020c0158e551482010c076402b889a152401540838012002c52989f703ba351404181af14121b2c5208e4d16b1020e141829a8013274c54d819b1b8e00244fb81970c6e181405c8a4d052602fc2f6805d0086020c5208b3d15fe0dec6a240b983ba0e8c39c40099b8e27dc54d819b032e18dc64d8a4d001202e405e8a1b1056025e1b782a68013185409480dc800728d40018c9f01f2001e3908922800728d400189f7153601c44e980071242045c513800b08aa11a45dd8b2f03ca0054004844d022a072422180ff0a9e00ac5268b05023a0dbc008830f0679001e68e8a4100860a3c0b48107143602f42f485e3000e179c07686130cea180404b8a510016351437740978da61a0c14782bd089211745b580970c4618ec1968307011213bc32b8daf0971045e490800b14a5002668e816900e224841c5820308aa2eec59785b31e0a002400a87e90602209c04b8840822b086422a847702122d0c61d843d0421042627084e30be1041e14181ef1945000e4fb8117146a29846e3800b153601c400181dd1a8a294c22689d31412010408386fb149a0a4c05f8caf02da03b2083c5610506115427c810704a609443658ccb065a2c2c67f81091dca2be4524400394c2371c2a4828300162a6c03889d314a62824226802b149a0474083800303de286c0b98115017a05ac391816e820f093427c8b290156332a001c02b149a1bec50d810718a2000a094c36f1679047619a836f149d045e6e38a610506002c54d8a4b049608140f78a1b022b27dc3088a52820f27dc3b68a1a81f300dc07bc04b00e503b6083819681ab2e046108b68816b2774537833514ea0df41b786f2802f0bbc3658017077a08aa04dc21f043901de659887280b30ccc371402783ea1a1a011ca5d145d003e1b488828017002c01189728017008c00784530016202c64f834d0682127c5b0801d07e602d412f85dd0e11002e007845302ba02d401380d50016003c01181451b3e0b7a005c4770a0a003c02c80b51126114c0118b4301aa34dc076820100ee026c0ae800b12ba11141b280f705920e5c65540f797960be203bc7190e661d4403b872a81db0574294827706c605146bc40d5816a0164007845302ba008c28280d51166201c45b8871114a196c36a864b1152162443082c507ae0fac1f48011115e39041a040d5912602d404d8059001e114c0ae80231686141423b80d50b8203b42a986ed0cc63abc48f8873003a09f2076c52b043a215206ac805113e0aec43740b58046003c1ca4059801e008c02c826f057d016602c8c9f01690166007845302ba002c0118b4301aa39541ba82af06f60e044f1858b00b203ae38e879c816b352c1a640278046003c449845302721b6a00ec2a90c7d002e449800f0046114c005815d0271002e005800f004e099c07b400b816a009c009801d0036002c011800f1126114c6ad8b430db6076c28081b8816b008c0078e5c8137003c01184a4804f02d4449801313ba026c01382f906ea03aa013c0b51742385c449809b002627740138b090046003c229850508ee128c23287fb10c622040768151060630bc297887881db1fec43f887b10c6220c0a880ed0e361872076c87b10c6220c093843681d7104c1c089fd14de0eb453940b58136007400780b5064e03ac47182a908a638941ba871081d7004c06ac09b0046003c44c40138026002c03940b58136008c007834d1132224c1bd873b0021026e011800f08ce0b7a03bc53110ed01be20d841d0b563652011c4e3036e1c7427084f1004620bc229806f1126045c03b800f17220cec18082f3019e016c0d781b5128a289c36d83c105a2306c3c98545074d01de0378355004601bc0da807719720e7203bc06f0046224c0d782db036a138c0db871d09c213c44178c450a56045c1798ad300b6003c28284771bd201dc0a7809b164a050c1a98565063d026e6398865102e34dc18189b512ce2a344a1407789c61384278800f08a609d4137852880df1c74007845301da0dd401184e309c213c41778893055201bc294837b083602d40da82f5105e0b64137809b0b4e01dc622409b8db60b443ee820514c2297c54585210c5101de29580231126114c27184e109e2003c076852904be09bc0db871d01360dd41c082ef055e0354154806f06f6106c05a81b5035e141423b8077063603aa076c4e306f6106c05a809b0046224c0da81af05de06dc38e84e109e220bc248800f08a6141423b857b0e9a) (ReplayFast.packedGroup 6 0x3c600087a681db00043d540e18e3a110a06ec0010f65034600087be818300043e640bf80021eba05ec0010f4502e600087a4815b00043e040a980021ee203ac0010f6901b600087a880c700043de405980021e8202ac0010f59014600087b680830aa4008403f80da24cc18e8930807b2394005803c80472724005802313b100ae015840680630054252402d846608d2015c00b11f100661968226801f003c3fd4017800201d200ac04109b20054018800b051a293c4e98a530052067c36886050cde014402c812701110056018801513ee001c14e8cb913a600b401540158062005c0178041001600541eb802b146a0cdc529844d005e13644e98a4905221c3c25a81d3015e02b43648123156a19cc3488305060e065c0cc8577007e187c09e86a70d1e19541da8bcf15c2006462a402b89b2320200bc011002b035c020800b066628d422a8a5313a60dbc52680631482119c00b8e5505de01542e98015015200aa020c04114a1010e52989f7119e286a020c03113a60bb4060800713ee000c51a803113a600a40d7844909b2034414680bd06de1b045268293017e177c0218041017103460608003035e112426c866d0179030601889d309b20bac35940bd98fa316405cca411a3a2822045c45702b900c60db808b0062327c51a800b1512136465c8de680631c840db803101170b6403a403180620ccc5138031000628d46478265193a208c44a837b011500c60d784d9017a00c405c40bd846202e60018a510916116c22f8bbd141102ce14e800281570a74050c003078d025e08987e7182e0504683408b8aa22a5200ac01501f60b52043c0a106a101a63e187db0fca089c3f140279bc6351a010cd43084d007e29886bc8003021c013808b07ae008400f81ad036600040348a35012e0ba41e3891d1cae1b1a034c087004e000400f805b036e008412c8ecd094a002c6da84550ea630ec25286cb00d20f1a043c01f00b606dc013808b07ae000401084a5036608946f7891d010e1b2c7264087836e000400f805b0042022c1eb8027036608942528def1a422472013c003053a007c02d80ab004e02cc5308e37010e000c14e8d108167000c04583d7036e000400f8021094a11dc0d681b3044a37bc17480b90166130449e8ae9128102e60db899f12a502ce4318dbb0529022e0458003053a027e37383410021022e00f805b01160a740038ea5149e24ac4fb408b8dce007c0148a350042002c0558a53180e0142010c021146a007c52882eb1cfe02ac043ccb90ec500860108a5080b3001c4fb402180020a74001881505da007e4e98001003e000c51a802114a200dc44d81b30e8603e468a8073144e016402481d919ce015a02cc6c70dc22cd200fc0ab00b10006043801f013e2a6c0d680ab13a627dc00085f30bee18040458a4f06de293414980bf0166290402185de816706dc3658d1d00cb0dec0324001803e274c14e800305b202ac000409f8132021e0138803146a0b6465c82a30ce2181c0434099853a001a04bc15f036e082c2524083886a11a4658407182e2237a037c523077101b61d888c1063a0f7446140578902121441140279512002c73f401b9cce14ec0058c3a800f28d400180070702009c00d8549112a11545a181af01fe374c1be809e804f006c2a480c08037006c16c882306fa0ddc704811b078d006e00d83770bf200e41be80271046382402b812f021e01b417e8469158a1bc43c3406d9c9e0f1a02bc03900360df42fc81fb06ee0e04013882300ae38240628165117a290c03682fd078d01b6704816508aa11a41e8806d149d015e0b28b3f1c1637c43aa845501a1009e00d8071104600e40fd80f1004e22f4239805707020ddc0b2806f11762b0c1568285017101c623980570072006c0fd8165025e2bdc3ad8aad154501be2398e8316022bda00dc381062e0e041bb837d003501b61ef82a9081d006e411811b013e37dc70583c7104a0aa424d8566800f000c51a8a09000e0ddc00d854d149a13ac036844b0d8a1afc285808280db001c17082ed14820bc44e9401b8702294a003ca51003607740fd820103ea001c1bb8a271412286c0368a4c800f327c53c89eb14c6299c0148207000e152472a8a8f02ee31da003c00706b501b6103854f03c20384327823a802f005c72a401b88aa006c1be84770072002c03781af03560f4c410850d00da06a42808149018e076406c88131222110448b406f8016327c1be8477007201bc0db81b301662e9c41080d90dbe245a037c37706fa002c037802701b22032037c00b045a098426c84e309c207e42178a7314f229d406c824480db0314037841b175a2fec036875e8037006c2ac80c080370a0c64f8039003602cc083401b80720ddc22a871d0182037406f801b026604bc5d687490912043c28083c70936332a001ca350006025c04c8c9f08aa224c0fd8377017a294c03882830182156406e80ed020e037c00dc1fb018203dc2ac80391996140400d876b0e91041e1218db5044503de2ac828309f215c413b40ed812e026464f80bd018203742ac81fb06ee224c22a8039026604ac0978bad0e921224111810f1b6a037c2808275045a126c24783911aaa059c2c98a4d14be291433b8a6481bf224c2d884e10a06256466540dd8ab215840fd8c9f0072031c05981090be2332c0d380270f0e)))) (q (q (ReplayFast.packedGroup 6 0x12c40084045808a02b441d406780b6057a022c08f1c2e21340eb808f008a024407887f71772020400883ff05522f5419c884106020c241138844808b20340eb804501e2023c70b815504f204644258eb1190e1c1c32e84bb045a18ac0308e610bfe05a40468066823303c40478e17023202040bb84b111a905de201808e82330044022c0f102aa09e40478e17008a3ac42ea81d70b9204645fb8b97109a211407f87f717e2089a08cc1d701e220f455c8840808b023c3248279049601140c540ad9612023a048cba1011f03c404780ff04d202b4048884702ae075c2e3826b11aa02044af891915de381c5b481991a5102b6047809104d624ea048c091011e209a048c269023202440eb84c1108e055c2e388b91c0e02b431d86dd165a2bb433484df0312231c425823f144d0466423815703ae171c5ee8aef101902b60eb88470d621a345b48bdd07ae0464056878e811f06ac047411984d61f4a056c0ad17b62322056c301061202b2047c83b03be0f5c4238177011e0f7408c8847178e213208cc171007a03244ab408f82ee077c1eb8119007a023a08cc11918a6077a08cc7f703be211c08c884d07ca004208cc83b02ee025c12b81d7108e055c5c581190cc223ec346825484af075c42383470cc20464346883d04ab077c1eb81d717322f6c1808b81108105de12a827502ee20ec4238e0d0fee2b9c0084177864e0954423815703be20ec0eb884b04ea16342e383ab02ee09cc22684b90da219bc14f800282ef211c42583ab1172145c48683dd055224540bb8d1684ab075c41d88471096077c42683e50022203462985c317322102117cb21001637da0efc84703562ce441d41c588161f1a047c2750192232202ec05d011d05de145852502ed02b605681df1702233208ace13150a071408a4221845e089a027c149009e0882128cb7d070d09162608756806729445a38245112a215c16c8a3513ee294c15080330a222b3c26d84dd1972164c2c784e90bca02542df877e849b306c6a14245912a15a414e8003104509065f68b4d0376366a11ec649112d019e0d480fe802b00540334193802a064a0bec01502f900a600a80288477005443f4027802a009a11ac0151041017e00a805e846300542e2422d802a2542115c0150af1067600a819c84530054365421f802a143210ec01508c5086e00a8a7a843300547664215802a397a108c015147d083e00a8e5c841300542de4207802a36120fcc015168507c600a849e83c7005425040f7802a03da0efc01511a5076e00a885e83b3005445641d7802a21220eac015113d074e00a8804839f005445341cb802a21ba0e4c015116906664ad82a912bd02be25d859c81130a9433586cd0ce2181c3338ab50666113466787630332022425c80af181906be00a81ae812700540498872820f041c10d41c7848215a20e1c5930eb102ee28e80ba836b051c6bf40e384e22652065c0fb01c5023e04780b0807f00fc20780610195009607d80248317005c4ee418583ba27e20b6c1dd197e033a0afc2b7031504c60cd80fe81ab0354072c30117b503260948e8c814b14742e683f8807b09c40af82d904ea14740b881850816251c3cd80e519d6090c01e82b30562118c365813118361f540e18387117a05b201ec51d081633ac4a385cd12720324052803d091106161048275053a004400181b482bf0b6413a851d0b9a37dc3c485a1080225343bb815381020042072c27101ca14742e683130ad1019e03080f680bf017c03340a583e2029207fc01501fd030e21580c2827f16cc0c2410b885a04fa063c0c702a500be017859a81e71f7c0af40cf86f22732061c43b019d024e258886e803f007c5c88011096221cc200841b003f007c06188630e9621ac26c85d10baa21cc438848117421fe41f184b100220ffc2528a94803f2e843a5886b038e174443985730baa21c42d585b710ce12fc02a8093029e1fe4085801f06ae2b241cf884f01e614c458141c795521fe470b887300aa219c3a5886b012615cc1f08b910021007e3a5886b0b6e17442ea887310e215cc6d784bf00aa1a8c32b868b19da0adc60d801f109d070e1c18687070d05f60be80fe837b10341c34165855600ea060c4f30b0e0382014c05b10420a045ec86610cbe0f5c34686d9103212fc014878302ca11dc17680c105520cfc5c182fa80532f6413283d71bf62e040148301037a249c5ed892c837b0f6c22781d6837314f43ff40b59bd20bbc05a4073806a01ca0d2c33b0dee396a0c9c1a501fd01a63e481928003000403440978e3a025a043c71d010d06de38e836481bf000406f41b5800217aa022c001008906ce38e827e83631c741af41af8002332a0d6c00112fd069e38e81de819f1c74067419f8e3a2402065c00101950676000822c82ef1c7438241738e3a111a0b7c71d0585053e000814e82db1c743b5416b800217820b3c00112890596000876e827f1c7409f40e78e3a039a0b1c71d0fc1057e38e83b2809b000402640e98e3a03a20aec71d06310566000873082a300044dd413d8002288209cc71d0b0504c638e8b78825b1c743c041298e3a11d2092c001052d048e38e8766823b00040e3411b8e3a1d6a088c71d0221045e0008d9c822b1c743a2410f8e3a305a084c71d0e01041e38e84b681ff00040dc40fb8002058a07bc0010f75) (q (ReplayFast.packedGroup 6 0x282007c03108aa003c2b08075110601dc10c81e30452097c1378709010205cc70480aa8103019c11d84b107e60fb4071407780ee01d4018800f0ab21584033807f813211540f1802719fe17c4129800d01a609dc0de82b480ef00c4007856100ce11540d781e319fe2c5412140758062003c2ac809904e2098c0228d450df6009c2d1400f806202640288df71b4e003c44185cd04e2098c67e8e22801f019c04c829d0b1a003c038c0070089003e02881bb04de097c007406788aa002c033406b88ca02740414067850600c410c81b080c3108407f405f887e28e202bc8330f0d005602f82d90062005402b8a5080bf0b6400b803100be27a202ec0610031005600a8234800f001c5a3402f84963834197401f803e08d411d83a5003201840ea8235003a005c13a81c904de0114017823304862ba460583db039d007e00c801d003e019c1128ae907ae172c02e8b87011a09bc121810118362b24123824b008a005c3c382610dfa1bec1a582d308e6325c2ae8123188a021a02ec01d044a2ba4209806b02b2017413a830a80d72ba43cc83d904ca018444183fd10f5019e00e801704ea019c008806b00e22ba43cc826500c2220a038c01d00ce09d41158233012d01ae137802e80cf007413a8017082609bc02e802f06162ce202ec40d00ea044c0a08bde805f27741308d990be9007e00e8413002e0f1c13a8391003e09bc0228ae504663b1c59c802f13b9007e209801d04ea0e441128799078e12bc090801e805f0394185401f842e000a00ec02f01a200640ab8071003a007c0bf887301e221ac0e583db16d21aac35786850d3e182c03388670e8202e43b087f8803f01c404980d10032055c0388209102601ac1eb801f082e1aac35786850c1601740e5806710cd01760ab80ed0dfe219a00fc06b081a0f5c01780d10032055c0388209003e204c1a1811501da105c35586af0d3e182c02e80b1027621cc43581cb0e6a218c3fc80f5174612bc242807f19520374182406b803e00bc068801900e2204c0358115002e03b403b89e680d700bc00c8071003a204c040801701da000c4f3829d1a9601aa040c02f003201c4068807703960354433402f803e03c41f980a5005e14e460588fd048608ba017c0a50102011407883f301a200640ab807104120074409817f026a219c0e5873501aa0fa43fc8bdb06022e0412786890d1e11ec323860f04c2039c23f86ff10b214140c681e903da06fc017862081cf204c00f80d10032072c00e80f102fe04d4154886707e6020406a83e90ff20c446158bc31abe0d9c09680e70ad22d4c00281c2814b03c400f801d0a4603dc052817e81ef0fcc29c8c2f1a2e23f4114897a81e301c4049c0930021020643980718032007c13a808100e200f40a9851d0b9a1e2c0d389708103007c13a80d1003a204c6c0827104c601140e5803d0a3a171c07888db12d61ad4040857701ae00440e2869281e3171c06481a702520f5c0088b690d562bbc3288685059a020446c88c511ba307c26a8cfd11ad03b6030886281cb000c14e8ed681bb12f433f85ef06ba1882068c01d10d9007e0e5801f003a204c4388483040e0344436801910ce339412783d701ba0c045ed801081bb0f9c1f287f904ea21ca068c01d003e03fc1b5891e817b03945c0406799ca33b403386fe81732af407f40b784be011200fc10d003b007432481cb0022385c0c1401d90e200740e588630752007c43440a981fe064c0be88cb01820e4a00ec0a9003a0042054cba108a20062052c2a91dad025e137804481230b0461380fe80db07f40fd81ef14b627ec4678a1e80c70b9416b4059871e288a02ac429086611a423684710366150a028c203016e011200cc05101a200641358054803302f402880d100c6004400c80a900da01642fd808f84e20112028c0f700c6023a00cce1701a22c24031801101220144036805900320152031c063012e19240544097812e01540528bd880c703dc04b80550b92029403680590122014403180b9022e35b430180d11c2e2ba405440b9812e02e413880d08173018c02a806d0122014402c860317710296048805100da01641ee83e30152385c068409784b603b4036805904d603445ca80dd01510246036809701a2029405480f7012202e426080bd161201540a787070962018c15c8010814b025c068806d00b2029406e825b01d9037630c80ad84ce0112052c06d00b22f1c02a4097812e02b400840979c2e02a42be80a500c60eac05f82a9027a0fd45868d170a820572048c091012e0042048c09101a202b670b80a900da01640b8826b00aa09c408b8ae6812f0244068857d04d6015407b8e17014a018c0548b9901ba170c05e409181ee12c404880a900da03dc00883ef17ee037425f8e0902c2018c02a814f0e0e02f2048c06d00b22f1c0d5805480db03dc13a80d1011e1d040364075881a044c5eb810e80db0244036826d01a101b60568ba1017e02a403683ab00c501b604880f1026e2e8405f80f7015210541d28075011e1b5c32886dd0cae09bc022809700a22d541ab8ac900da0f0c12e80ec81e32e8405f80a901ee0eac1d2806300ea02b436e86b10a661df40288097002102b604880bf174202a407b81ab017a23fc05c409180aa09d40688ba1017e02a41d5878d17b2018c1d2801107b601d404b8050811f) (ReplayFast.packedGroup 6 0x38c43f8851f00dd01361418005009900260ee81c107120024032404d8506013202bc05f1479013617f804b009a00940ee80ff0496090c29d820d0426015c6a2855d00e101960ee8e2700ca0a942c6866704ee2ad464a40659c4e0ccc37a404d850601344928074809b03fc0cd8075009a0b6400f81970c6e19bc152806514ed01d614180ff003a013401281dd044a049432e864700ea035c0f681e70a0a06ec12580c91a8e25ec0da81a880eb03fc0cd804d1536007c5068335032e22fc3188609024e189c4e3817513d9013603a807706fa013203bc283032601d401281dd00da328c03b855718860dec1c982fb0b0e11cc09140779a8a009203ac02503ba0894141801d024a19743238075019201dc06b81e703da06ec282897b1afe210c0624077804a077414180750e92083429d8d450aba147c0544075850601b632980248087010c51a4025803e1c8402281fb03fa009413388570336007454d8075064e02cc69f806d0cca065c45f84830c6e2ad434e86c909722f1c1d74075808a07f40fd81ef016634fc03a806d00220ccc50d89f318e228f2036c06d147501d669f89d913ae272c4e384ed139d01ce1118141041501c61ba84570506068c0c9817d02f6084c27880e1055e3114088807d01d501be58a80c080cf07ec022406180ba007a000c23b068204cc00080af09bd000613b8589110608ec19d8c27060200045c088e9174a265a029c0b3003d001e11c8006809f0844006821a8097371c00f40499242208a023c86317b221f2015c0ff04d600ac0e4403d801a339a010c1ab004d007e0178047103e008440a8dc30042205400e8047103e006401e8825178e007c3f94021803a08d400c8047103e2f641eb8265002201240648dd301220082024c047103e08d400c801d17b209940088b85104a1dc40d08027173200860108818808f2c2411a8e17104a16ec00c801d008e01246fe8baf0fe6012c110881c809708d400c83ef17ee2f5440c40499c2e08aa023ce17045608d400c8815003a385c4128dfb10322fdc07f881d002a2af43c28301044e1fca020c0411246175c02587908083099c2eb81ab139207cc7348055030100be1358b0904b6099c029402b84b6099c13481db008a18640e940298aea09042828b1e804f03fc584883101fe099c022825b04d209ac41b87f50c3220a2012c26701fd00865c28b390cc20f5c34680bc801f000c0058a890266003400580450242084416c800304c209a465f802f00410036013800b001e00341378da704c209a409781331c020674001811b070606a437d8024804f002c006826f008a0984090800315120b641938bc50df600862738058801b002c007800d01fe099c2eb843d008a031c06c400d8006003417c80270016369c0078493035600843c4853906d60b242e68029087600ac051804f0202206c07d814a805706ac11781ff0b5e06a4030814701d235fa014c00b0042369c2498499025a0d840ff81a902920d8a010c00d0356000c17c80270016369c117800f09262c0441a8abd0a36053429d8cfd004204b40148341061a0dcc07480fb06923bdc5f74029805239e4085853f1b4900a600186e70021008621d8df50041009e006822f001612640018b090baa006c01580ff033e0be428d84c2804b000c007800b0926011402c80251c42349c1634025803a14ec04d810306623b42010c3151295003e010800f001a002c001827100a2099c137803b05f2009401582e6804b000c00682f901fe002c6d38493160220d41a881a90a36053400d80248043002c007800d04ce03fc0b2826f1b4e0144249849900060be419d8021005614e416481b701f601e403d806117de3882010cb01106a05bc0e68162801f002c03a400d8016000c179834d001a003c0dc8050801f1d04479400d801a00d424c800b05e60d3400780030bf201cc024804700de192413380ff01f6032c32181a4801f030c61381b101fd00360a8800b00a20d3417980030ffe1c7c126400790e2201c45b896910c1000e006829d001601c422a800303f2083c0068007193e099c07f80f30db602d40204003801a001c177845508ee002c10f802104be099c138826f01fe000c1058e091876050c0d4813f06fa0142001c0ff184e053c00e829d0006003a010c00d001601da007c2350b92006440c881f104a2d745e38028801b115400781f9050603fc0f88465001a0524124400f8506001c00e829d000608d42e482ef01fe309c2ac8493044a115423b8ca70cbe1b6426f84bb097e042449784b1055224a2006c1f9076e06a2003c00b00ce087464f829d0062003c013800d000e011413780fb00fe009c04c8051001a0a7400380450006097c01085ab18ca0f1c114839a80ff07ac69b814509fa3932010c07f0062009c6d38df70132014422a829d033e13ec71884ad066e225c00380ef0089003601880271b4e37dc04c80510baa08f427d8e31001a008203fc099004e01fc12f8031001e094464f821d03d634dc07e8c571c9901fe0138077813201d65a38044804f003c04c8c9f00ea01140138229101d009e01380750062158404c845503c608a467f83870a7a12cc1e28b04804f01d401885590ac2003c03380450132327c1148027101e167403f4075806208a410c845504e215840f1802704be1c240b9821d053a06bc0d481430e4a))) (q (ReplayFast.packedGroup 5 0x4c5134027815a001e01380110006001c06b8013001a025c05b808f029e0b6400e81310462198430d8039003e00741ac834504722d3c45b83d707d60d046f54007800e009e0088013001a000c16c802c800f0044005801d011e02dc04b80110026003402881bb003e001c51340138506001400980670022000c4498a8901ae089423b82d9026200743f78027024204ac0998261025e00f43cf801f186e1b9c102849302ce015c13d82a30cba199c335862b0c8e1894366819103da05e40b4806d00e2018c3758a44804f004c01380110ab2035c1128067003a049432e864703ce06ec24c802901be04c44498373054d00a624c84930ab2042458581390871009e1d080138022000c009803b012e0484449803d0f3e017c249849900522c6471340138022224c001802700d21264249801305b201bc032803b18ea00a610683891b62011c6a940278ca6004e00888930052000c16c804280230044134801300ea012c03b4013802209a402680110026010400f40138022009c02680750066289c03b82d9005e08dc4038055019a036c12d826b0026218449f88b7020a186404a405580aa241a03ac04d003e27240088075004101de056801080eb39d417e402b80560762013c0210021004e0ee801280130024013400183ba0004013402b833600aa007c1dd001d01ae0ee806a80ab077402a407183ba1bf2037c19b035d01b61e9802680bf066c0ce405383363ae2025c1dd11e501260ee811e808f021401340459e0e011201ec1dd0e9100de0ee8d30806b077465f402983de0112008c025144e0044022801d0466007a009c033008a289c04588f4802300440128a27005200d42fc81f50402071c0094029804a00f40088025006607dc12f826f04e2289c0148a27006e03e40094029829e007400f821506b208c41a282390cc2196432d88b70c36194436a84b1005234a46f540138026041c36d40118022009401fc01d003e08cc513402d803a03fc016819b0073288c0cb862f054900460228025007a00e4012801f05fe0aa41bd8011066a12aa01cc025112a0122012c025009a1d0a012c283004a346c4e94025804a013401c8053013d00e61eb8046804b01b4201802503ba012c036803f1a7e0e04343837d007225ec05d80c51afd00fe036804b009a017c01f87170176251c1be8cb9132500fe036805f007d012e037804b044a05a400e801f00c22d6c092406f80da01bc01f851d004a077400f82431b8e08346a2403f809a009411d88830b76077413b8225003a007c121816b1b8e19740b4820d0c56063c2c4803f008d01be036805f804a077470b82770baa03fc1218efb18d6) (q (ReplayFast.packedGroup 4 0x9ac0008269000e000c00f80170082096c23b800b0436003402e802b0ff6220c05f824510f900360b6846e8013000401f8003803e001c0008003002a001405681d0800b08ec018801f064228b2001c0ad011e000400380970006220c002887d00361b1c5134005803a2f1c3fd4003803e001c00b805d13a5000601280070506003c63a801f00621564098801d000611dc112800501ae002408e8cb904f61974330865f0c56191c32b868d0db206540c881e700c205640b481bb047601b424485c9059e0002004c56116ee035c2ac8477044a049432e862b0c8e06440f38169037601ca002c00f004a007c0038283000a00c42b08131003a002c0018477044a00ec006811d197209ec32e862b032a01840ac838d081a06b4004400d801a18b432f8aa90249003600f8007032a1f5c006400f804a001c018808f003e0a0c00e800b000611dc112809700ce049432e862b032a0184022838906ae00343eb83f3014d003665c8158800f001c008800f1612004c513805b001a11dc010801f0056009c11b801902b622ba007c0110016001c0108029004e004c008800f009e035c00182d904b600d43f780cf00b2007c0c288b10046289c0f080888053004c01380110052007c02880070042013c237825b050e00dc0c3806b00a627b40f28a108053) (ReplayFast.packedGroup 0 0x80070006002400a80490009002600480211612))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22143 : (runProg 6 (evenMask 217) (s22143,get4 s22143 0) p22143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h12 h18 h40 h76 h84 h86 h88 h94 h104 h106 h108
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6205 u18 18) u40 40) u82 82) u104 104)
  have u95 := (R (R (R (R Z6206 u18 18) u40 40) u82 82) u104 104)
  have u47 := (R (R (R (R Z6207 u18 18) u40 40) u82 82) u104 104)
  have u111 := (R (R (R (R Z6208 u18 18) u40 40) u82 82) u104 104)
  have u6 := (R (R (R (R (R Z6910 u18 18) u40 40) u70 70) u82 82) u104 104)
  have u21 := (R (R (R (R (R Z7195 u18 18) u40 40) u82 82) u85 85) u104 104)
  have u44 := (R (R (R (R (R Z7273 u18 18) u40 40) u82 82) u104 104) u108 108)
  have u54 := (R (R (R (R (R Z7276 u18 18) u40 40) u82 82) u104 104) u118 118)
  have u5 := (R u21 (R u6 (R u1 Z200 1) 6) 21)
  have u17 := (R u49 (R u21 (R u1 Z830 1) 21) 49)
  have u53 := (R u54 (R u49 (R u21 Z2707 21) 49) 54)
  have good : Claims4 f s22143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4916 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u94 Z1333 94),(R (R Z7175 u18 18) u82 82),(R u94 Z1333 94),(R u94 Z1333 94)⟩,(R u106 Z2386 106),Z3375⟩,⟨⟨(R u6 Z262 6),(R (R Z5019 u12 12) u76 76),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u31 31),Z7742,(R (R (R Z1630 u24 24) u30 30) u31 31),(R (R (R Z1630 u24 24) u30 30) u31 31)⟩,Z2664,Z3668⟩,⟨⟨(R u79 Z557 79),Z5186,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1871,(R u113 Z2958 113),(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R Z965 u84 84),Z5742,(R Z965 u84 84),(R Z965 u84 84)⟩,(R u106 Z2182 106),(R u127 Z3162 127),Z4518⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4934 u12 12) u76 76) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1392 u95 95),(R (R Z7226 u18 18) u82 82),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R (R Z2504 u104 104) u111 111),Z3465⟩,⟨⟨(R u79 Z341 79),(R (R Z5045 u12 12) u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1734 u42 42),(R Z2696 u84 84),Z3735⟩,⟨⟨Z671,(R Z5268 u84 84),Z671,Z671⟩,Z1920,Z3006,(R (R Z4062 u12 12) u76 76)⟩,⟨⟨(R (R Z1154 u24 24) u31 31),Z5785,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,(R (R Z2240 u108 108) u111 111),(R Z3224 u118 118),(R (R Z4733 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4971 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1433,(R (R (R (R Z7258 u18 18) u40 40) u82 82) u104 104),Z1433,Z1433⟩,(R u113 Z2537 113),Z3561⟩,⟨⟨(R u1 Z426 1),(R Z5069 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1796,(R u63 Z2815 63),Z3793⟩,⟨⟨(R u79 Z743 79),Z5469,(R u79 Z743 79),(R u79 Z743 79)⟩,(R (R (R Z1976 u70 70) u104 104) u118 118),(R u127 Z3061 127),(R (R Z4088 u12 12) u76 76)⟩,⟨⟨(R Z1259 u17 17),Z5865,(R Z1259 u17 17),(R Z1259 u17 17)⟩,Z2330,(R u63 Z3269 63),Z4754⟩⟩,⟨⟨⟨Z160,(R (R Z5000 u12 12) u76 76),Z160,Z160⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z7380 u40 40) u104 104),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,(R u49 Z2610 49),Z3618⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z5144,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,(R u44 Z1826 44),(R u88 Z2892 88),Z3842⟩,⟨⟨(R u79 Z794 79),Z5577,(R u79 Z794 79),(R u79 Z794 79)⟩,(R u106 Z2110 106),Z3115,Z4170⟩,⟨⟨Z1292,Z6839,Z1292,Z1292⟩,Z2357,Z3318,Z4856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4920 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1364 u31 31),(R (R (R (R Z7181 u18 18) u40 40) u82 82) u104 104),(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2390,Z3392⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u22 22),(R (R Z5024 u12 12) u76 76),(R (R u6 (R Z272 u5 5) 6) u22 22),(R (R u6 (R Z272 u5 5) 6) u22 22)⟩,⟨(R u88 Z1649 88),(R (R Z7753 u40 40) u104 104),(R u88 Z1649 88),(R u88 Z1649 88)⟩,Z2668,Z3683⟩,⟨⟨(R u15 Z621 15),(R Z5222 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1899,Z2978,Z4006⟩,⟨⟨Z979,Z5746,Z979,Z979⟩,(R (R u106 Z2186 106) u108 108),(R u127 Z3166 127),Z4542⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z4954 u12 12) u76 76),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1396,(R (R Z7232 u18 18) u82 82),Z1396,Z1396⟩,(R u113 Z2525 113),Z3505⟩,⟨⟨Z349,(R (R Z5049 u12 12) u76 76),Z349,Z349⟩,(R u106 Z1749 106),(R u113 Z2738 113),Z3756⟩,⟨⟨(R Z694 u30 30),(R Z5277 u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,(R u6 Z1931 6),Z3013,(R (R Z4068 u12 12) u76 76)⟩,⟨⟨(R (R Z1181 u85 85) u95 95),Z5805,(R (R Z1181 u85 85) u95 95),(R (R Z1181 u85 85) u95 95)⟩,(R u44 Z2250 44),(R u127 Z3248 127),(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4976 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R (R Z7265 u18 18) u40 40) u82 82) u104 104),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u54 (R u49 Z2542 49) 54),Z3572⟩,⟨⟨(R u65 Z441 65),Z5105,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1800,(R u127 Z2840 127),Z3810⟩,⟨⟨(R u79 Z751 79),Z5521,(R u79 Z751 79),(R u79 Z751 79)⟩,(R (R Z2002 u40 40) u47 47),Z3071,(R (R Z4104 u12 12) u76 76)⟩,⟨⟨Z1265,(R (R Z6748 u18 18) u82 82),Z1265,Z1265⟩,Z2340,(R u63 Z3273 63),Z4765⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5006 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z7644,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,(R u113 Z2624 113),Z3633⟩,⟨⟨(R u106 Z495 106),Z5149,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u44 Z1833 44),(R u49 Z2914 49),Z3860⟩,⟨⟨Z917,Z5647,Z917,Z917⟩,(R u106 Z2116 106),(R Z3121 u108 108),Z4186⟩,⟨⟨(R (R Z1310 u18 18) u30 30),(R (R Z6866 u40 40) u104 104),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,Z2364,Z3323,Z4895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4925 u12 12) u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1371,(R (R Z7187 u18 18) u82 82),Z1371,Z1371⟩,Z2398,Z3412⟩,⟨⟨(R u15 Z308 15),(R (R Z5028 u12 12) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7819 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2679,Z3697⟩,⟨⟨(R u79 Z646 79),(R Z5227 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,Z1906,(R Z2991 u42 42),Z4030⟩,⟨⟨(R (R Z992 u18 18) u24 24),Z5756,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,(R u44 Z2191 44),(R u54 Z3185 54),Z4590⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z4962 u12 12) u76 76),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1403,(R (R Z7248 u18 18) u82 82),Z1403,Z1403⟩,(R u113 Z2529 113),Z3519⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5053 u12 12) u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,(R u106 Z1755 106),(R u54 Z2767 54),Z3762⟩,⟨⟨(R u94 Z713 94),(R Z5303 u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,(R u6 Z1942 6),(R u63 Z3025 63),(R (R Z4076 u12 12) u76 76)⟩,⟨⟨(R u88 Z1217 88),Z5809,(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2295,(R u127 Z3254 127),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4981 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z1479 94),(R (R (R (R Z7275 u18 18) u40 40) u82 82) u104 104),(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R u49 Z2549 49),Z3589⟩,⟨⟨(R u65 Z450 65),Z5111,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1813,(R u127 Z2849 127),Z3816⟩,⟨⟨(R u15 Z761 15),Z5539,(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R Z2027 u104 104) u111 111),(R u44 Z3091 44),(R (R Z4114 u12 12) u76 76)⟩,⟨⟨Z1274,(R (R Z6755 u18 18) u82 82),Z1274,Z1274⟩,(R Z2344 u111 111),(R u127 Z3293 127),(R Z4781 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5010 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z7660 u40 40) u104 104),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,(R u113 Z2635 113),Z3641⟩,⟨⟨(R Z506 u76 76),Z5156,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1848,(R u113 Z2940 113),Z3868⟩,⟨⟨Z926,Z5712,Z926,Z926⟩,(R u106 Z2168 106),(R u63 Z3125 63),(R Z4242 u84 84)⟩,⟨⟨Z1317,(R (R Z7041 u18 18) u82 82),Z1317,Z1317⟩,Z2377,Z3327,Z4902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4929 u12 12) u76 76) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1382,(R (R Z7219 u18 18) u82 82),Z1382,Z1382⟩,Z2496,Z3452⟩,⟨⟨(R u79 Z328 79),(R (R Z5034 u12 12) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,(R u113 (R u65 Z1704 65) 113),Z2687,Z3725⟩,⟨⟨(R u79 Z658 79),(R Z5234 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,Z1913,(R u106 Z2997 106),(R (R Z4050 u12 12) u76 76)⟩,⟨⟨(R (R (R u21 (R (R Z1048 u5 5) u17 17) 21) u22 22) u53 53),Z5779,(R (R (R u21 (R (R Z1048 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1048 u5 5) u17 17) 21) u22 22) u53 53)⟩,Z2230,(R u94 Z3213 94),Z4638⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4966 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1412,(R (R Z7253 u18 18) u82 82),Z1412,Z1412⟩,(R u113 Z2533 113),Z3536⟩,⟨⟨Z406,(R Z5059 u84 84),Z406,Z406⟩,Z1782,(R u54 (R (R Z2778 u22 22) u53 53) 54),Z3767⟩,⟨⟨(R u15 Z731 15),Z5420,(R u15 Z731 15),(R u15 Z731 15)⟩,(R (R Z1971 u104 104) u118 118),(R u127 Z3050 127),(R (R Z4082 u12 12) u76 76)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),Z5815,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,Z2326,(R u63 Z3265 63),(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,(R (R Z4991 u12 12) u76 76),Z139,Z139⟩,⟨(R u94 Z1527 94),(R (R Z7289 u18 18) u82 82),(R u94 Z1527 94),(R u94 Z1527 94)⟩,(R (R Z2593 u82 82) u118 118),Z3614⟩,⟨⟨Z465,Z5127,Z465,Z465⟩,Z1818,Z2859,Z3829⟩,⟨⟨(R u15 Z768 15),Z5548,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2095,Z3106,(R Z4122 u84 84)⟩,⟨⟨Z1286,(R (R Z6763 u18 18) u82 82),Z1286,Z1286⟩,Z2350,(R u127 Z3298 127),Z4839⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5015 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1606,(R (R Z7672 u40 40) u104 104),Z1606,Z1606⟩,Z2652,Z3649⟩,⟨⟨(R u79 Z550 79),Z5163,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1866 u104 104) u108 108),(R u113 Z2952 113),Z3880⟩,⟨⟨(R Z943 u17 17),Z5722,(R Z943 u17 17),(R Z943 u17 17)⟩,(R u106 Z2172 106),(R u127 Z3151 127),Z4466⟩,⟨⟨Z1324,(R (R Z7047 u18 18) u82 82),Z1324,Z1324⟩,Z2382,Z3357,(R (R Z4910 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4917 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1338 u82 82),(R (R Z7176 u18 18) u82 82),(R Z1338 u82 82),(R Z1338 u82 82)⟩,(R u106 Z2387 106),Z3376⟩,⟨⟨(R (R u6 (R Z268 u5 5) 6) u22 22),(R (R Z5020 u12 12) u76 76),(R (R u6 (R Z268 u5 5) 6) u22 22),(R (R u6 (R Z268 u5 5) 6) u22 22)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z7744,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,Z2665,Z3670⟩,⟨⟨(R Z562 u76 76),Z5188,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1873,Z2961,Z3978⟩,⟨⟨(R Z966 u84 84),Z5743,(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R u106 Z2183 106) u108 108),(R u127 Z3163 127),Z4520⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4935 u12 12) u76 76) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1393 u95 95),(R (R Z7228 u18 18) u82 82),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R (R (R Z2505 u104 104) u108 108) u111 111),Z3467⟩,⟨⟨(R u79 Z343 79),(R (R Z5046 u12 12) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1735,(R Z2697 u84 84),Z3738⟩,⟨⟨(R u6 Z676 6),(R Z5272 u84 84),(R u6 Z676 6),(R u6 Z676 6)⟩,Z1922,(R u106 Z3007 106),(R (R Z4063 u12 12) u76 76)⟩,⟨⟨(R u88 Z1161 88),Z5787,(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R Z2241 u111 111),(R u63 Z3237 63),(R (R (R Z4734 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4973 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z7259 u18 18) u82 82),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u113 Z2538 113),Z3563⟩,⟨⟨(R u65 Z434 65),(R Z5072 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1797,(R u63 Z2826 63),Z3794⟩,⟨⟨(R u79 Z744 79),Z5479,(R u79 Z744 79),(R u79 Z744 79)⟩,Z1977,(R u127 Z3062 127),(R (R Z4092 u12 12) u76 76)⟩,⟨⟨(R Z1260 u17 17),Z5870,(R Z1260 u17 17),(R Z1260 u17 17)⟩,Z2331,(R u63 Z3270 63),Z4758⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5002 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z7382 u40 40) u104 104),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,(R u113 Z2621 113),Z3619⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z5145,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,(R u44 Z1827 44),(R u88 Z2903 88),Z3847⟩,⟨⟨(R Z810 u76 76),Z5583,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u106 Z2112 106),(R Z3118 u108 108),Z4174⟩,⟨⟨Z1298,(R (R Z6841 u40 40) u104 104),Z1298,Z1298⟩,Z2358,Z3319,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4922 u12 12) u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1366 u31 31),(R (R Z7182 u18 18) u82 82),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u106 Z2391 106),Z3395⟩,⟨⟨(R (R u6 Z273 6) u22 22),(R (R Z5025 u12 12) u76 76),(R (R u6 Z273 6) u22 22),(R (R u6 Z273 6) u22 22)⟩,⟨Z1659,(R (R Z7778 u40 40) u104 104),Z1659,Z1659⟩,Z2670,Z3684⟩,⟨⟨(R u15 Z622 15),(R Z5224 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1900,(R Z2986 u42 42),Z4010⟩,⟨⟨Z980,Z5747,Z980,Z980⟩,(R u106 Z2187 106),Z3175,Z4550⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4955 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1398,(R (R Z7234 u18 18) u82 82),Z1398,Z1398⟩,(R u113 Z2526 113),Z3510⟩,⟨⟨Z353,(R (R Z5050 u12 12) u76 76),Z353,Z353⟩,Z1751,(R u113 Z2743 113),Z3758⟩,⟨⟨(R u94 Z703 94),(R Z5281 u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,(R u54 Z1932 54),Z3018,(R (R Z4070 u12 12) u76 76)⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5806,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,(R u44 Z2259 44),(R u127 Z3249 127),(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4977 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z7266 u18 18) u82 82),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R u49 Z2543 49),Z3574⟩,⟨⟨(R u65 Z446 65),Z5106,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1808,(R u127 Z2841 127),Z3811⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5534,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,(R Z2003 u47 47),(R u44 Z3079 44),(R (R Z4106 u12 12) u76 76)⟩,⟨⟨Z1268,(R (R Z6751 u18 18) u82 82),Z1268,Z1268⟩,Z2341,(R u63 Z3274 63),Z4767⟩⟩,⟨⟨⟨Z174,(R (R Z5007 u12 12) u76 76),Z174,Z174⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z7645 u40 40) u104 104),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,(R u113 Z2632 113),Z3635⟩,⟨⟨(R u106 Z503 106),Z5152,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1834,(R u49 Z2920 49),Z3861⟩,⟨⟨Z922,Z5653,Z922,Z922⟩,Z2128,(R Z3122 u108 108),(R Z4210 u84 84)⟩,⟨⟨(R Z1311 u30 30),(R (R Z6868 u40 40) u104 104),(R Z1311 u30 30),(R Z1311 u30 30)⟩,Z2368,Z3324,Z4897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4926 u12 12) u76 76) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1375,(R (R Z7215 u18 18) u82 82),Z1375,Z1375⟩,Z2454,Z3417⟩,⟨⟨(R u15 Z309 15),(R (R Z5030 u12 12) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7822 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2681,Z3699⟩,⟨⟨(R u79 Z648 79),(R Z5229 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,Z1907,Z2992,Z4034⟩,⟨⟨(R Z995 u24 24),Z5757,(R Z995 u24 24),(R Z995 u24 24)⟩,(R u44 Z2193 44),(R u54 Z3194 54),Z4606⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4963 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1405,(R (R Z7249 u18 18) u82 82),Z1405,Z1405⟩,(R u113 Z2530 113),Z3521⟩,⟨⟨(R u88 Z385 88),(R (R Z5054 u12 12) u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,(R u106 Z1756 106),(R u54 (R Z2774 u53 53) 54),Z3763⟩,⟨⟨(R u94 Z716 94),(R Z5306 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,(R u54 (R u6 Z1943 6) 54),(R u63 Z3037 63),(R (R Z4078 u12 12) u76 76)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z5810,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,(R Z2317 u47 47),(R u127 Z3257 127),(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4982 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1480 94),(R (R (R (R Z7277 u18 18) u40 40) u82 82) u104 104),(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R u113 Z2569 113),Z3591⟩,⟨⟨(R u65 Z452 65),Z5112,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1814,(R u127 Z2850 127),Z3817⟩,⟨⟨(R u15 Z762 15),Z5541,(R u15 Z762 15),(R u15 Z762 15)⟩,(R (R Z2028 u104 104) u111 111),Z3093,(R (R Z4116 u12 12) u76 76)⟩,⟨⟨Z1282,(R (R (R (R Z6757 u18 18) u40 40) u82 82) u104 104),Z1282,Z1282⟩,(R Z2345 u111 111),(R u127 Z3295 127),(R Z4783 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5011 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u94 Z1545 94),(R (R Z7667 u40 40) u104 104),(R u94 Z1545 94),(R u94 Z1545 94)⟩,(R u113 Z2636 113),Z3642⟩,⟨⟨Z512,Z5160,Z512,Z512⟩,Z1854,(R u113 Z2943 113),Z3874⟩,⟨⟨Z937,Z5714,Z937,Z937⟩,(R u106 Z2169 106),(R u63 Z3127 63),Z4426⟩,⟨⟨Z1318,(R (R Z7043 u18 18) u82 82),Z1318,Z1318⟩,(R u106 Z2379 106),Z3351,(R (R (R Z4904 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4931 u12 12) u76 76) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1388 u95 95),(R (R (R (R Z7220 u18 18) u40 40) u82 82) u104 104),(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R (R (R Z2501 u104 104) u108 108) u111 111),Z3456⟩,⟨⟨(R u79 Z331 79),(R (R Z5035 u12 12) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,(R u113 (R u65 Z1705 65) 113),Z2690,Z3726⟩,⟨⟨(R u79 Z659 79),(R Z5249 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,Z1917,Z3002,(R (R Z4052 u12 12) u76 76)⟩,⟨⟨Z1129,Z5780,Z1129,Z1129⟩,(R (R Z2236 u108 108) u111 111),(R u94 Z3216 94),Z4680⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4968 u12 12) u76 76),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1418 u12 12),(R (R Z7254 u18 18) u82 82),(R Z1418 u12 12),(R Z1418 u12 12)⟩,(R u113 Z2534 113),Z3542⟩,⟨⟨(R u1 Z408 1),(R Z5063 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1783,Z2806,Z3769⟩,⟨⟨(R u15 Z732 15),Z5430,(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R (R Z1973 u70 70) u104 104) u118 118),(R u127 Z3051 127),(R (R Z4084 u12 12) u76 76)⟩,⟨⟨Z1235,Z5816,Z1235,Z1235⟩,Z2327,(R u63 Z3266 63),(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4992 u12 12) u76 76),Z141,Z141⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z7291 u18 18) u82 82),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,Z2594,Z3615⟩,⟨⟨Z476,Z5138,Z476,Z476⟩,(R u44 Z1820 44),(R u54 Z2860 54),Z3830⟩,⟨⟨(R u79 Z786 79),Z5550,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2096,Z3108,Z4138⟩,⟨⟨Z1287,Z6819,Z1287,Z1287⟩,Z2351,(R u127 Z3300 127),Z4849⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5016 u12 12) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1627 u24 24) u30 30) u31 31),Z7733,(R (R (R Z1627 u24 24) u30 30) u31 31),(R (R (R Z1627 u24 24) u30 30) u31 31)⟩,Z2654,Z3651⟩,⟨⟨(R u79 Z551 79),Z5164,(R u79 Z551 79),(R u79 Z551 79)⟩,(R Z1868 u108 108),(R u113 Z2953 113),Z3881⟩,⟨⟨Z960,Z5723,Z960,Z960⟩,(R u106 Z2179 106),(R u127 Z3152 127),Z4506⟩,⟨⟨(R u94 Z1326 94),(R (R Z7050 u18 18) u82 82),(R u94 Z1326 94),(R u94 Z1326 94)⟩,Z2383,Z3359,(R (R Z4911 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4918 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1341,(R (R Z7178 u18 18) u82 82),Z1341,Z1341⟩,Z2388,Z3378⟩,⟨⟨(R u6 (R Z269 u5 5) 6),(R (R Z5021 u12 12) u76 76),(R u6 (R Z269 u5 5) 6),(R u6 (R Z269 u5 5) 6)⟩,⟨(R u94 Z1644 94),(R (R Z7750 u40 40) u104 104),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2666,Z3680⟩,⟨⟨Z618,Z5189,Z618,Z618⟩,(R (R Z1894 u5 5) u53 53),Z2965,(R Z3982 u84 84)⟩,⟨⟨(R Z967 u84 84),Z5744,(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R u106 Z2184 106) u108 108),(R u127 Z3164 127),Z4522⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4936 u12 12) u76 76) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1394,(R (R Z7229 u18 18) u82 82),Z1394,Z1394⟩,(R u49 Z2515 49),Z3498⟩,⟨⟨(R u79 Z344 79),(R (R Z5047 u12 12) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1736 u42 42),(R Z2698 u84 84),Z3739⟩,⟨⟨(R u6 Z680 6),(R Z5273 u84 84),(R u6 Z680 6),(R u6 Z680 6)⟩,Z1923,(R u106 Z3008 106),(R (R Z4064 u12 12) u76 76)⟩,⟨⟨(R u88 Z1162 88),Z5788,(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u44 Z2247 44),(R u63 Z3241 63),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4974 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1442 u84 84),(R (R Z7261 u18 18) u82 82),(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u113 Z2540 113),Z3564⟩,⟨⟨(R u65 Z437 65),Z5091,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1798,(R u127 Z2834 127),Z3797⟩,⟨⟨(R u79 Z747 79),Z5503,(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R Z1998 u40 40) u47 47),(R u127 Z3063 127),(R (R Z4098 u12 12) u76 76)⟩,⟨⟨Z1262,Z5872,Z1262,Z1262⟩,Z2338,(R u63 Z3271 63),Z4763⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5003 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u94 Z1536 94),(R (R Z7614 u40 40) u104 104),(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u113 Z2622 113),Z3620⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z5147,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,Z1828,(R (R Z2906 u104 104) u118 118),Z3848⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5621,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u106 Z2113 106),Z3119,Z4178⟩,⟨⟨Z1304,(R (R Z6849 u40 40) u104 104),Z1304,Z1304⟩,Z2362,Z3320,Z4867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4923 u12 12) u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1369,(R (R Z7184 u18 18) u82 82),Z1369,Z1369⟩,(R u106 Z2392 106),Z3397⟩,⟨⟨Z300,(R (R Z5026 u12 12) u76 76),Z300,Z300⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7779 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2671,Z3686⟩,⟨⟨(R u15 Z634 15),(R Z5225 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1901,(R Z2989 u42 42),Z4014⟩,⟨⟨Z990,Z5749,Z990,Z990⟩,(R (R u106 Z2188 106) u108 108),Z3177,Z4554⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4957 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1399,(R (R Z7235 u18 18) u82 82),Z1399,Z1399⟩,(R u113 Z2527 113),Z3512⟩,⟨⟨(R u6 Z354 6),(R (R Z5051 u12 12) u76 76),(R u6 Z354 6),(R u6 Z354 6)⟩,(R u106 Z1752 106),(R (R Z2750 u85 85) u118 118),Z3759⟩,⟨⟨(R u94 Z707 94),(R Z5284 u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,(R u54 (R u6 Z1934 6) 54),(R u63 Z3019 63),(R (R Z4072 u12 12) u76 76)⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5807,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,(R u44 (R (R Z2264 u12 12) u42 42) 44),(R u127 Z3250 127),(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4978 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1447,(R (R (R (R Z7272 u18 18) u40 40) u82 82) u104 104),Z1447,Z1447⟩,(R u54 (R u49 Z2546 49) 54),Z3575⟩,⟨⟨(R u65 Z447 65),Z5107,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1809,(R u127 Z2846 127),Z3813⟩,⟨⟨Z758,Z5537,Z758,Z758⟩,(R (R Z2024 u104 104) u111 111),(R u44 Z3085 44),(R (R Z4108 u12 12) u76 76)⟩,⟨⟨Z1271,(R (R Z6752 u18 18) u82 82),Z1271,Z1271⟩,(R Z2342 u111 111),(R u127 Z3291 127),(R Z4774 u84 84)⟩⟩,⟨⟨⟨Z180,(R (R Z5008 u12 12) u76 76),Z180,Z180⟩,⟨(R u94 Z1542 94),Z7649,(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R u113 Z2633 113),Z3637⟩,⟨⟨(R u106 Z504 106),Z5153,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u44 Z1838 44),(R u49 Z2921 49),Z3864⟩,⟨⟨Z924,Z5661,Z924,Z924⟩,Z2135,(R Z3123 u108 108),(R Z4222 u84 84)⟩,⟨⟨(R (R Z1314 u18 18) u30 30),(R (R Z7037 u18 18) u82 82),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,(R u106 Z2375 106),Z3325,Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4927 u12 12) u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1376,(R (R Z7217 u18 18) u82 82),Z1376,Z1376⟩,(R u44 Z2467 44),Z3418⟩,⟨⟨(R u15 Z318 15),(R (R Z5032 u12 12) u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7827 u40 40) u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2684,Z3703⟩,⟨⟨(R u79 Z656 79),(R Z5230 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1911,(R u106 Z2994 106),Z4038⟩,⟨⟨(R (R Z996 u18 18) u24 24),Z5760,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,(R u44 Z2197 44),(R Z3200 u30 30),Z4610⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4964 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1407,(R (R (R (R Z7250 u18 18) u40 40) u82 82) u104 104),Z1407,Z1407⟩,(R u113 Z2531 113),Z3522⟩,⟨⟨(R u88 Z396 88),(R (R Z5055 u12 12) u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,Z1761,(R u54 (R (R Z2776 u22 22) u53 53) 54),Z3764⟩,⟨⟨(R Z719 u70 70),(R Z5307 u84 84),(R Z719 u70 70),(R Z719 u70 70)⟩,(R u54 (R u6 Z1944 6) 54),(R u127 Z3045 127),(R (R Z4079 u12 12) u76 76)⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z5812,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,(R Z2318 u47 47),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4985 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z1483 94),(R (R Z7282 u18 18) u82 82),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u113 Z2570 113),Z3595⟩,⟨⟨Z455,Z5114,Z455,Z455⟩,Z1815,(R u127 Z2852 127),Z3823⟩,⟨⟨(R u15 Z766 15),Z5542,(R u15 Z766 15),(R u15 Z766 15)⟩,(R Z2029 u111 111),Z3099,(R (R Z4118 u12 12) u76 76)⟩,⟨⟨Z1283,(R (R Z6760 u18 18) u82 82),Z1283,Z1283⟩,(R Z2347 u111 111),(R u127 Z3296 127),Z4815⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5012 u12 12) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z7669 u40 40) u104 104),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,Z2645,Z3644⟩,⟨⟨(R u15 Z530 15),Z5161,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1860,(R u113 Z2946 113),Z3875⟩,⟨⟨(R Z940 u17 17),Z5720,(R Z940 u17 17),(R Z940 u17 17)⟩,(R u106 Z2170 106),(R u63 Z3128 63),Z4454⟩,⟨⟨(R u94 Z1320 94),(R (R Z7044 u18 18) u82 82),(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R u106 Z2380 106),Z3352,(R (R Z4906 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4932 u12 12) u76 76) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1389 u95 95),(R (R Z7221 u18 18) u82 82),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R (R (R Z2502 u104 104) u108 108) u111 111),Z3458⟩,⟨⟨(R u79 Z335 79),(R (R Z5043 u12 12) u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1712,Z2694,Z3730⟩,⟨⟨(R u79 Z660 79),(R Z5258 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1918,(R u106 Z3003 106),(R (R (R Z4054 u12 12) u76 76) u84 84)⟩,⟨⟨(R u21 Z1141 21),Z5782,(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R (R Z2237 u108 108) u111 111),(R u94 Z3219 94),Z4710⟩⟩,⟨⟨⟨Z88,(R (R Z4969 u12 12) u76 76),Z88,Z88⟩,⟨Z1424,(R (R Z7256 u18 18) u82 82),Z1424,Z1424⟩,(R u113 Z2535 113),Z3553⟩,⟨⟨(R u1 Z414 1),(R Z5064 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1788,(R u63 Z2811 63),Z3773⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z5454,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,(R (R (R Z1974 u70 70) u104 104) u118 118),(R u127 Z3056 127),(R (R Z4086 u12 12) u76 76)⟩,⟨⟨Z1236,Z5857,Z1236,Z1236⟩,Z2328,(R u63 Z3267 63),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨Z147,(R (R Z4993 u12 12) u76 76),Z147,Z147⟩,⟨(R u94 Z1529 94),(R (R Z7336 u40 40) u104 104),(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u49 Z2597 49),Z3616⟩,⟨⟨(R Z480 u12 12),Z5140,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1821,(R u54 Z2870 54),Z3831⟩,⟨⟨(R u79 Z788 79),Z5555,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2102,Z3110,Z4146⟩,⟨⟨Z1288,(R (R Z6822 u40 40) u104 104),Z1288,Z1288⟩,Z2352,Z3316,Z4851⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R Z5017 u12 12) u76 76),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R Z7734 u40 40) u104 104),(R (R (R Z1628 u24 24) u30 30) u31 31),(R (R (R Z1628 u24 24) u30 30) u31 31)⟩,Z2658,Z3661⟩,⟨⟨(R u79 Z555 79),Z5183,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1869 u104 104) u108 108),(R u113 Z2955 113),Z3882⟩,⟨⟨Z961,Z5724,Z961,Z961⟩,(R u106 Z2180 106),(R u127 Z3153 127),Z4508⟩,⟨⟨(R u94 Z1327 94),(R (R Z7111 u40 40) u104 104),(R u94 Z1327 94),(R u94 Z1327 94)⟩,Z2384,Z3372,(R (R Z4912 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),(R (R Z4919 u12 12) u76 76),(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨Z1343,(R (R Z7179 u18 18) u82 82),Z1343,Z1343⟩,Z2389,Z3380⟩,⟨⟨(R (R u6 (R Z270 u5 5) 6) u22 22),(R (R Z5023 u12 12) u76 76),(R (R u6 (R Z270 u5 5) 6) u22 22),(R (R u6 (R Z270 u5 5) 6) u22 22)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z7751 u40 40) u104 104),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,Z2667,Z3682⟩,⟨⟨(R u15 Z619 15),(R Z5208 u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,(R (R Z1896 u5 5) u53 53),Z2966,Z4002⟩,⟨⟨Z978,Z5745,Z978,Z978⟩,(R (R u106 Z2185 106) u108 108),(R u127 Z3165 127),Z4538⟩⟩,⟨⟨⟨Z35,(R (R Z4952 u12 12) u76 76),Z35,Z35⟩,⟨Z1395,(R (R (R (R Z7231 u18 18) u40 40) u82 82) u104 104),Z1395,Z1395⟩,(R (R u49 (R Z2524 u17 17) 49) u53 53),Z3500⟩,⟨⟨(R u79 Z346 79),(R (R Z5048 u12 12) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1737 u42 42),(R Z2699 u84 84),Z3741⟩,⟨⟨(R u6 Z689 6),(R Z5276 u84 84),(R u6 Z689 6),(R u6 Z689 6)⟩,Z1924,(R u106 Z3011 106),(R (R Z4066 u12 12) u76 76)⟩,⟨⟨(R u88 Z1165 88),Z5803,(R u88 Z1165 88),(R u88 Z1165 88)⟩,(R u44 Z2248 44),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z4737 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4975 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z7264 u18 18) u82 82),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,Z2541,Z3566⟩,⟨⟨(R u65 Z440 65),Z5102,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1799,(R u127 Z2837 127),Z3799⟩,⟨⟨(R u79 Z748 79),Z5505,(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R Z2001 u40 40) u47 47),Z3068,(R (R Z4100 u12 12) u76 76)⟩,⟨⟨Z1264,(R (R Z6731 u18 18) u82 82),Z1264,Z1264⟩,Z2339,(R u63 Z3272 63),Z4764⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5004 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z7617 u40 40) u104 104),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,(R u113 Z2623 113),Z3632⟩,⟨⟨(R u106 Z492 106),Z5148,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u44 Z1832 44),Z2912,Z3854⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5623,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u106 Z2115 106),(R Z3120 u108 108),Z4182⟩,⟨⟨(R (R Z1309 u18 18) u30 30),(R (R Z6865 u40 40) u104 104),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,Z2363,Z3321,Z4894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4924 u12 12) u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1370,(R (R Z7185 u18 18) u82 82),Z1370,Z1370⟩,(R u106 Z2393 106),Z3399⟩,⟨⟨(R u15 Z305 15),(R (R Z5027 u12 12) u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7781 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2678,Z3688⟩,⟨⟨(R u79 Z645 79),(R Z5226 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,Z1905,(R Z2990 u42 42),Z4018⟩,⟨⟨(R (R Z991 u18 18) u24 24),Z5751,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,Z2189,(R u54 Z3182 54),Z4578⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z4960 u12 12) u76 76),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1401,(R (R Z7237 u18 18) u82 82),Z1401,Z1401⟩,(R u113 Z2528 113),Z3517⟩,⟨⟨(R u6 Z364 6),(R (R Z5052 u12 12) u76 76),(R u6 Z364 6),(R u6 Z364 6)⟩,(R u106 Z1753 106),(R u54 Z2764 54),Z3761⟩,⟨⟨(R u94 Z709 94),(R Z5291 u84 84),(R u94 Z709 94),(R u94 Z709 94)⟩,(R u54 Z1941 54),(R u63 Z3024 63),(R (R Z4074 u12 12) u76 76)⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5808,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,(R u44 (R (R Z2268 u12 12) u42 42) 44),(R u127 Z3253 127),(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4980 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R (R (R Z7274 u18 18) u40 40) u82 82) u104 104),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,(R u54 (R u49 Z2547 49) 54),Z3581⟩,⟨⟨(R u65 Z449 65),Z5110,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1812,(R u127 Z2847 127),Z3814⟩,⟨⟨(R u15 Z760 15),Z5538,(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R Z2025 u104 104) u111 111),(R u44 Z3087 44),(R (R Z4110 u12 12) u76 76)⟩,⟨⟨Z1273,(R (R Z6754 u18 18) u82 82),Z1273,Z1273⟩,(R Z2343 u111 111),(R u127 Z3292 127),(R Z4775 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5009 u12 12) u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z7653 u40 40) u104 104),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,(R u113 Z2634 113),Z3639⟩,⟨⟨(R u106 Z505 106),Z5154,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1847,(R u49 Z2932 49),Z3866⟩,⟨⟨Z925,Z5708,Z925,Z925⟩,(R u106 Z2167 106),Z3124,(R Z4238 u84 84)⟩,⟨⟨(R u94 Z1315 94),(R (R Z7040 u18 18) u82 82),(R u94 Z1315 94),(R u94 Z1315 94)⟩,Z2376,Z3326,Z4900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4928 u12 12) u76 76) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1381,(R (R Z7218 u18 18) u82 82),Z1381,Z1381⟩,(R (R Z2478 u40 40) u47 47),Z3420⟩,⟨⟨(R u15 Z320 15),(R (R Z5033 u12 12) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7831 u40 40) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2685,Z3706⟩,⟨⟨(R u79 Z657 79),(R Z5231 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1912,Z2995,Z4046⟩,⟨⟨(R (R (R u21 (R (R Z1046 u5 5) u17 17) 21) u22 22) u53 53),Z5763,(R (R (R u21 (R (R Z1046 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1046 u5 5) u17 17) 21) u22 22) u53 53)⟩,Z2229,(R u94 Z3210 94),Z4634⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4965 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1409,(R (R Z7251 u18 18) u82 82),Z1409,Z1409⟩,(R u113 Z2532 113),Z3524⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z5056 u12 12) u76 76),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,Z1765,(R u54 (R (R Z2777 u22 22) u53 53) 54),Z3765⟩,⟨⟨(R u15 Z726 15),(R Z5309 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,Z1955,(R u127 Z3049 127),(R (R Z4080 u12 12) u76 76)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z5813,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,(R Z2319 u47 47),Z3264,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4989 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1499 u85 85) u95 95),(R (R Z7287 u18 18) u82 82),(R (R Z1499 u85 85) u95 95),(R (R Z1499 u85 85) u95 95)⟩,(R u113 Z2575 113),Z3613⟩,⟨⟨Z459,Z5116,Z459,Z459⟩,Z1817,Z2855,Z3826⟩,⟨⟨(R u15 Z767 15),Z5546,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2083,Z3101,(R (R Z4120 u12 12) u76 76)⟩,⟨⟨Z1285,(R (R Z6761 u18 18) u82 82),Z1285,Z1285⟩,Z2348,(R u127 Z3297 127),Z4822⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5013 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u94 Z1549 94),(R (R Z7670 u40 40) u104 104),(R u94 Z1549 94),(R u94 Z1549 94)⟩,Z2647,Z3647⟩,⟨⟨(R u15 Z531 15),Z5162,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1865 u104 104) u108 108),(R u113 Z2947 113),Z3879⟩,⟨⟨(R Z941 u17 17),Z5721,(R Z941 u17 17),(R Z941 u17 17)⟩,(R u106 Z2171 106),(R u63 Z3140 63),Z4464⟩,⟨⟨(R u94 Z1321 94),(R (R (R (R Z7046 u18 18) u40 40) u82 82) u104 104),(R u94 Z1321 94),(R u94 Z1321 94)⟩,(R u106 Z2381 106),Z3353,(R (R Z4907 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4933 u12 12) u76 76) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1390 u95 95),(R (R Z7224 u18 18) u82 82),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R (R Z2503 u108 108) u111 111),Z3460⟩,⟨⟨(R u79 Z340 79),(R (R Z5044 u12 12) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1733 u42 42),(R Z2695 u84 84),Z3733⟩,⟨⟨Z669,(R Z5259 u84 84),Z669,Z669⟩,Z1919,(R u106 Z3005 106),(R (R (R Z4056 u12 12) u76 76) u84 84)⟩,⟨⟨(R u21 Z1142 21),Z5783,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R (R Z2238 u108 108) u111 111),(R u94 Z3222 94),Z4718⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4970 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1427,(R (R Z7257 u18 18) u82 82),Z1427,Z1427⟩,(R u113 Z2536 113),Z3560⟩,⟨⟨(R u1 Z415 1),(R Z5068 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1789,(R u63 Z2814 63),Z3774⟩,⟨⟨(R u79 Z742 79),Z5462,(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R Z1975 u70 70) u118 118),(R u127 Z3057 127),(R (R Z4087 u12 12) u76 76)⟩,⟨⟨Z1242,Z5864,Z1242,Z1242⟩,Z2329,(R u63 Z3268 63),(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨Z153,(R (R Z4999 u12 12) u76 76),Z153,Z153⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z7379 u40 40) u104 104),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,(R u49 Z2598 49),Z3617⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z5143,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1822,(R (R Z2884 u24 24) u40 40),Z3832⟩,⟨⟨(R u79 Z793 79),Z5558,(R u79 Z793 79),(R u79 Z793 79)⟩,(R Z2107 u42 42),Z3112,Z4158⟩,⟨⟨Z1291,Z6826,Z1291,Z1291⟩,Z2356,Z3317,Z4855⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z5018 u12 12) u76 76),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R Z1629 u30 30) u31 31),(R (R Z7741 u40 40) u104 104),(R (R Z1629 u30 30) u31 31),(R (R Z1629 u30 30) u31 31)⟩,Z2660,Z3665⟩,⟨⟨(R u79 Z556 79),Z5185,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1870 u104 104) u108 108),(R u113 Z2956 113),Z3885⟩,⟨⟨(R Z964 u84 84),Z5730,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u106 Z2181 106),(R u127 Z3154 127),Z4514⟩,⟨⟨Z1330,(R (R Z7157 u40 40) u104 104),Z1330,Z1330⟩,(R u106 Z2385 106),Z3373,(R (R Z4915 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22143 ok22143)
