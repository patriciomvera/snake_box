import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s38592 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309923) (lf 134148203511820) (lf 90117)) (node (lf 417827) (lf 1135019269370642508) (lf 8560172056890246201400) (lf 417827)) (node (lf 120410416439435) (lf 1080962874132037672) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867093) (lf 882810540257738772) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2751668233) (lf 878300893047848976) (lf 9002758786880050085908) (lf 2751668233)) (node (lf 1974465) (lf 819734300642836496) (lf 1098989367538319434) (lf 1974465)) (node (lf 64327135043605) (lf 927837186387722286) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 105015306584114) (lf 8255135803) (lf 8255135803))) (node (node (lf 10403094675) (lf 918841536836894748) (lf 108856349114404) (lf 10403094675)) (node (lf 35737953558581) (lf 7526974227183351070744) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990887) (lf 9298276005921082507318) (lf 1990887) (lf 1990887)) (node (lf 3408145) (lf 134148203995228) (lf 3408145) (lf 3408145))) (node (node (lf 10268893333) (lf 918833290969448500) (lf 7748515307749944885286) (lf 10268893333)) (node (lf 1135012671697354908) (lf 918820090991149084) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7315742763) (lf 1117024657037197396) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 7305712368694143107080) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597575) (lf 3506545) (lf 1044936275599491084) (lf 1597575)) (node (lf 88859811120685952419553314) (lf 131954482479188) (lf 9002956965054864048184) (lf 88859811120685952419553314)) (node (lf 59929625468941) (lf 1116994970222805032) (lf 59929625468941) (lf 59929625468941)) (node (lf 136905641205941) (lf 6375686180) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624369291) (lf 981891930814890000) (lf 9002812830075578630164) (lf 13624369291)) (node (lf 8929043885775664726162) (lf 7895990169053459496976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711868569) (lf 7084387492795500675124) (lf 16711868569) (lf 16711868569)) (node (lf 14020102025499227619420) (lf 891820491177246788) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 46732801155093) (lf 98960543219752) (lf 909828284765110308) (lf 46732801155093)) (node (lf 35737953443865) (lf 1116976278524985368) (lf 35737953443865) (lf 35737953443865)) (node (lf 7315693605) (lf 9150512907644345892928) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 945830694041518088) (lf 3391773) (lf 3391773))) (node (node (lf 12550643867) (lf 878307492667850806) (lf 891813885987192874) (lf 12550643867)) (node (lf 1597507) (lf 6715425576528734748700) (lf 1597507) (lf 1597507)) (node (lf 7584211047) (lf 105012487602184) (lf 7584211047) (lf 7584211047)) (node (lf 3211591) (lf 882780299929878536) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 3375485) (lf 111056849027084) (lf 4630683653)) (node (lf 57728185999399) (lf 1117024659922944112) (lf 945863680062013508) (lf 57728185999399)) (node (lf 1071970524325265550) (lf 113255335444520) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880247) (lf 12818677796) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 819744752580083736) (lf 7453376399873705295892) (lf 5301739535)) (node (lf 12416622771) (lf 9150404794865009737744) (lf 12416622771) (lf 12416622771)) (node (lf 1126020317460381850) (lf 9298077846437966217268) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056431) (lf 945864778902454335) (lf 2056431) (lf 2056431))) (node (node (lf 810733705035423890) (lf 13086916648) (lf 1044943972181000228) (lf 810733705035423890)) (node (lf 1116998273120780468) (lf 8855256894083166552088) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16040927463) (lf 8855365009061525962828) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 666607518889443336) (lf 3326245) (lf 3326245))) (node (node (lf 10478164982626875768844) (lf 102265520816186) (lf 1044950569250865194) (lf 10478164982626875768844)) (node (lf 125357547602052) (lf 9150449837458353291292) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129856946281) (lf 1098953083654496264) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490125) (lf 945830695786921992) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355786375) (lf 98966985793588) (lf 828743699055018004) (lf 13355786375)) (node (lf 25841409253391) (lf 7895891089861657165840) (lf 9002956972751445442630) (lf 25841409253391)) (node (lf 133605361377491) (lf 1135043453861691432) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710125199416) (lf 105014501408806) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 10035172900632860393480) (lf 1116999920173121560) (lf 1098959680724238356) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 7896134284241535614992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 9298239976024551850036) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 1098989372571549770) (lf 3227907) (lf 3227907))) (node (node (lf 12282159239) (lf 918829992434565166) (lf 134148204101668) (lf 12282159239)) (node (lf 1532085) (lf 9298077831044803428376) (lf 1532085) (lf 1532085)) (node (lf 8121098345) (lf 963883575726997582) (lf 8121098345) (lf 8121098345)) (node (lf 3506479) (lf 7231871349203642138632) (lf 3506479) (lf 3506479))) (node (node (lf 1269903) (lf 981890282822516800) (lf 7748524321546269409330) (lf 1269903)) (node (lf 7047012361) (lf 9298122869240100470812) (lf 7047012361) (lf 7047012361)) (node (lf 7986896979) (lf 115461539381260) (lf 7986896979) (lf 7986896979)) (node (lf 3490135) (lf 945837291111350284) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155655) (lf 3342697) (lf 1044926379994693644) (lf 155655)) (node (lf 10773348927599102173218) (lf 963883583041880142) (lf 7748524324844804292664) (lf 10773348927599102173218)) (node (lf 8634058123378647646346) (lf 918834384642424872) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 66528305913909) (lf 909832138022010900) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 79174032212100) (lf 878304191582781456) (lf 945837291111530516) (lf 79174032212100)) (node (lf 1466419) (lf 927820693310341136) (lf 1044950569519480914) (lf 1466419)) (node (lf 1761367) (lf 1116988373153251374) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 1098983324385181746) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161207443) (lf 107212853379100) (lf 7248101412) (lf 14161207443)) (node (lf 35737953558569) (lf 8855139800492854706200) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925315) (lf 1080966172667183162) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 1099005865245966440) (lf 3522833) (lf 3522833))) (node (node (lf 10268876937) (lf 98961684070435) (lf 7748542329347709157414) (lf 10268876937)) (node (lf 516151) (lf 981870486713860124) (lf 516151) (lf 516151)) (node (lf 16846250187) (lf 9150666044325327929434) (lf 16846250187) (lf 16846250187)) (node (lf 3408193) (lf 9002812823478508863496) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3309941) (lf 909834881834975244) (lf 1335443)) (node (lf 100617059360903) (lf 138551552344148) (lf 1044936275868319800) (lf 100617059360903)) (node (lf 1695823) (lf 963875879145439272) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863540) (lf 107758515421220) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 15944059559941) (lf 1116999919636250640) (lf 7748461254658811691028) (lf 15944059559941)) (node (lf 31339638579237) (lf 6862999522521609830416) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133398278219) (lf 7600923348458071916596) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 945863680263340100) (lf 1056891) (lf 1056891))) (node (node (lf 83418980840614172431630340) (lf 102265520603176) (lf 101162317971492) (lf 83418980840614172431630340)) (node (lf 94298575369917379513745432) (lf 8855220865286147522584) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 16443580645) (lf 1116998268757901376) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 1098953083653816328) (lf 3522845) (lf 3522845))) (node (node (lf 14698111115) (lf 107214598209590) (lf 1044936275599491114) (lf 14698111115)) (node (lf 680003) (lf 8855247889082935050268) (lf 680003) (lf 680003)) (node (lf 7449731119) (lf 860288693024784392) (lf 7449731119) (lf 7449731119)) (node (lf 3424585) (lf 7453376393276635529224) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 1044950569250865164) (lf 13221666949)) (node (lf 57727112224777) (lf 1135043456478969976) (lf 1044942872669552708) (lf 57727112224777)) (node (lf 1695889) (lf 117653516222504) (lf 1695889) (lf 1695889)) (node (lf 9150697582724241866934) (lf 105014500868134) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956875) (lf 878307490654584856) (lf 891794097328144404) (lf 9731956875)) (node (lf 16443154611) (lf 864770298930003984) (lf 16443154611) (lf 16443154611)) (node (lf 68725718605901) (lf 9150512901047276126260) (lf 68725718605901) (lf 68725718605901)) (node (lf 1958079) (lf 1044943978019749958) (lf 1958079) (lf 1958079))) (node (node (lf 1237015) (lf 131952334995496) (lf 111056849027108) (lf 1237015)) (node (lf 1531963) (lf 7527136356769936703512) (lf 1531963) (lf 1531963)) (node (lf 16040911047) (lf 981896874993287244) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 801715503818375176) (lf 3424553) (lf 3424553))) (node (node (lf 270359) (lf 1116999922454822970) (lf 134148204101674) (lf 270359)) (node (lf 5839052807) (lf 7896125283639350624284) (lf 5839052807) (lf 5839052807)) (node (lf 1657386792662171752) (lf 6375637004) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3490127) (lf 1098953083654471688) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355901063) (lf 10939433027) (lf 945837291111481364) (lf 13355901063)) (node (lf 11745419407) (lf 9297843639466133225488) (lf 1044943972449714246) (lf 11745419407)) (node (lf 1089988771729391762) (lf 810743596075876398) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775456441) (lf 105015708942378) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1224996691971784712) (lf 89620666974236) (lf 91262283989028) (lf 1224996691971784712)) (node (lf 101717107859607) (lf 1080943082922999824) (lf 101717107859607) (lf 101717107859607)) (node (lf 942181) (lf 864791189650931766) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 1044950575089516626) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 963865988708352046) (lf 1098969576328478758) (lf 1253401)) (node (lf 2072763) (lf 9150512885654113337368) (lf 2072763) (lf 2072763)) (node (lf 108807751488355205487820840) (lf 1135020364117213262) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326259) (lf 747672312182259720) (lf 3326259) (lf 3326259))) (node (node (lf 1564815) (lf 1116998271643877440) (lf 7748542335944778924082) (lf 1564815)) (node (lf 180326886850568) (lf 864786790262095912) (lf 180326886850568) (lf 180326886850568)) (node (lf 16846332147) (lf 127556167467020) (lf 16846332147) (lf 16846332147)) (node (lf 3490139) (lf 1098959680723648524) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 828760191729549324) (lf 1106053)) (node (lf 1368103) (lf 1080977173353726030) (lf 9002902921859335503928) (lf 1368103)) (node (lf 59928551710789) (lf 1116992771199516712) (lf 59928551710789) (lf 59928551710789)) (node (lf 112434528969722038816768052) (lf 105013293318164) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1006739467) (lf 918841536031588368) (lf 1098959680723828756) (lf 1006739467)) (node (lf 32439284424723) (lf 1116971880478474256) (lf 1099005860212703324) (lf 32439284424723)) (node (lf 14430134471) (lf 9298276001523035996206) (lf 14430134471) (lf 14430134471)) (node (lf 9298289549712696230074) (lf 945860937456959544) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7748434236364146507923) (lf 1080971123422527516) (lf 891810587452260388) (lf 7748434236364146507923)) (node (lf 66524279136297) (lf 819738698689347608) (lf 66524279136297) (lf 66524279136297)) (node (lf 8929278100447367282850) (lf 7896125303430559924288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 666607512983797768) (lf 3326229) (lf 3326229))) (node (node (lf 1269787) (lf 963877534721294388) (lf 1044926379995136038) (lf 1269787)) (node (lf 1564855) (lf 6641611578635998052380) (lf 1564855) (lf 1564855)) (node (lf 68727060930637) (lf 107764958093380) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522881) (lf 7748461248061741924360) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 3408249) (lf 107759387836428) (lf 872488965)) (node (lf 1035927981531652258) (lf 1117010366271782998) (lf 7748524331441874059332) (lf 1035927981531652258)) (node (lf 12322920488879339945998) (lf 1135012667535654952) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023543) (lf 111057050353700) (lf 2023543) (lf 2023543))) (node (node (lf 9887797105876965343236) (lf 878287699444989976) (lf 9002839851673342902292) (lf 9887797105876965343236)) (node (lf 64324987412517) (lf 810727103401459728) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003407855819) (lf 8855301945472603127860) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 1044942878508122180) (lf 1007735) (lf 1007735))) (node (node (lf 99516071190675) (lf 107215269134376) (lf 945863679390810148) (lf 99516071190675)) (node (lf 101717107974297) (lf 7600869289869380583448) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892455) (lf 8855419045659984740416) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 6567707497755597504520) (lf 3473695) (lf 3473695))) (node (node (lf 15944730714125) (lf 1080971125167358006) (lf 1044942872669356074) (lf 15944730714125)) (node (lf 1728707) (lf 7527091322972686172188) (lf 1728707) (lf 1728707)) (node (lf 16175194287) (lf 909801897895477256) (lf 16175194287) (lf 16175194287)) (node (lf 3162443) (lf 891787500258377736) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 7248510988) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 6420151563962208682000) (lf 9003056050843736145988) (lf 10920940896786378440712)) (node (lf 131955221430416) (lf 138546787287080) (lf 131955221430416) (lf 131955221430416)) (node (lf 70926621122665) (lf 882796792805621798) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706443) (lf 927848735823216664) (lf 909808495837659156) (lf 13892706443)) (node (lf 134702591025301) (lf 9298023783451228373008) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995575837) (lf 1080962874132299828) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658067521) (lf 1098987168514957382) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838659591) (lf 138549404860456) (lf 1044950569250865188) (lf 5838659591)) (node (lf 11585104751532957843482) (lf 9150449835259330035736) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15503777959) (lf 8043744298613848326220) (lf 15503777959) (lf 15503777959)) (node (lf 3162411) (lf 909801896485879816) (lf 3162411) (lf 3162411))) (node (node (lf 221199) (lf 927847081589604387) (lf 8560118010396182773810) (lf 221199)) (node (lf 127007486173319) (lf 9298077833243826683932) (lf 127007486173319) (lf 127007486173319)) (node (lf 16175194345) (lf 97862910623756) (lf 16175194345) (lf 16175194345)) (node (lf 3277139) (lf 81366276538380) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271623) (lf 684626312694005776) (lf 1098959680723779604) (lf 13745036271623)) (node (lf 1071961176664227982) (lf 7084252365015470014480) (lf 8560235117180634153034) (lf 1071961176664227982)) (node (lf 64327672045651) (lf 819750795330633774) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114361) (lf 111063492804650) (lf 16712114361) (lf 16712114361))) (node (node (lf 1204243) (lf 878297595318222876) (lf 891803990382395428) (lf 1204243)) (node (lf 135801968418967) (lf 9298122862643030704144) (lf 135801968418967) (lf 135801968418967)) (node (lf 942147) (lf 918834385179476022) (lf 942147) (lf 942147)) (node (lf 3211529) (lf 1098993770618060882) (lf 3211529) (lf 3211529))) (node (node (lf 31338296188949) (lf 1116988376039227438) (lf 7231952430489609371686) (lf 31338296188949)) (node (lf 16980123829) (lf 1116976278525345816) (lf 16980123829) (lf 16980123829)) (node (lf 1117024664621465828) (lf 9298122896727891165262) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424567) (lf 891787497708011528) (lf 3424567) (lf 3424567))) (node (node (lf 4362346525) (lf 927853686511222860) (lf 1044932977064902706) (lf 4362346525)) (node (lf 58829979623499) (lf 1135002771930857512) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577880243) (lf 134153237331980) (lf 16577880243) (lf 16577880243)) (node (lf 3277149) (lf 101158828146700) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 891813885987192844) (lf 1597573)) (node (lf 56628540153895) (lf 117660831105108) (lf 9002920936257845018680) (lf 56628540153895)) (node (lf 59928551710733) (lf 927843783054671912) (lf 59928551710733) (lf 59928551710733)) (node (lf 136905641320629) (lf 105013293449236) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 2885804043) (lf 107212048072720) (lf 7453286327881157722132) (lf 2885804043)) (node (lf 92487031319405306755432466) (lf 7084333429808762830864) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430036119) (lf 819754093865517108) (lf 14430036119) (lf 14430036119)) (node (lf 70926889558125) (lf 1044940129259290680) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 46731190509587) (lf 1135014318951071772) (lf 97863783039012) (lf 46731190509587)) (node (lf 66524816023605) (lf 927825091356852248) (lf 66524816023605) (lf 66524816023605)) (node (lf 7047258181) (lf 9298077853035035983936) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 828737101985054728) (lf 3473689) (lf 3473689))) (node (node (lf 6107144219) (lf 1135006073083625524) (lf 1098969576329019430) (lf 6107144219)) (node (lf 1441222253865320504) (lf 783712102706954268) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 13429788193594314408012) (lf 666607518017028104) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3260741) (lf 9002839845076273135624) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 1044943972181000204) (lf 1409392645)) (node (lf 31338833174565) (lf 1080983770423492698) (lf 9002902928456405270596) (lf 31338833174565)) (node (lf 13893197967) (lf 981896874993221672) (lf 13893197967) (lf 13893197967)) (node (lf 16712130803) (lf 6376095780) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 878297595049787416) (lf 882786896999645204) (lf 1171471)) (node (lf 64325255864341) (lf 9297969740255699828752) (lf 64325255864341) (lf 64325255864341)) (node (lf 137453652033738) (lf 7896125296833490157620) (lf 137453652033738) (lf 137453652033738)) (node (lf 974943) (lf 1098986074036666436) (lf 974943) (lf 974943))) (node (node (lf 99516071190661) (lf 112163272884264) (lf 1098986069003108388) (lf 99516071190661)) (node (lf 136901614297241) (lf 9297969744653746339864) (lf 136901614297241) (lf 136901614297241)) (node (lf 7449927719) (lf 9298276011418640646208) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 7453151213295266594824) (lf 3195173) (lf 3195173))) (node (node (lf 10477894764999764770828) (lf 1135014320695902262) (lf 1044943972181000234) (lf 10477894764999764770828)) (node (lf 125907840311429) (lf 7600923335263932383260) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911023) (lf 1044940126038065160) (lf 16040911023) (lf 16040911023)) (node (lf 3293515) (lf 909801898767892488) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79187223900077411688054791) (lf 3539327) (lf 134148204101644) (lf 79187223900077411688054791)) (node (lf 10994736881380318601250) (lf 7084234350616960499728) (lf 8560199086184591867974) (lf 10994736881380318601250)) (node (lf 102158438020456222141603906) (lf 1080983764853276712) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 113643749955258445950943288) (lf 105014501277734) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7600842263877932630150) (lf 981891931351760920) (lf 945837292856688660) (lf 7600842263877932630150)) (node (lf 31339772796967) (lf 8043699229632225706000) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839352759550854397980) (lf 9150548929844295155764) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3162371) (lf 111057050501194) (lf 3162371) (lf 3162371))) (node (node (lf 12282175639) (lf 819750800632234030) (lf 7248511012) (lf 12282175639)) (node (lf 138001260109979) (lf 7896125281440327368728) (lf 138001260109979) (lf 138001260109979)) (node (lf 7584161895) (lf 9150566957436944203852) (lf 7584161895) (lf 7584161895)) (node (lf 3359023) (lf 74774038741000) (lf 3359023) (lf 3359023))) (node (node (lf 516111) (lf 105564055699520) (lf 882803389674061874) (lf 516111)) (node (lf 1035945575395639430) (lf 1116978477548601372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990771) (lf 108864469516300) (lf 1990771) (lf 1990771)) (node (lf 3490133) (lf 828743699054886924) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1677795335) (lf 89619861667856) (lf 7231871355800711905300) (lf 1677795335)) (node (lf 12953444497) (lf 8855139796094808195088) (lf 111057922916426) (lf 12953444497)) (node (lf 64327135158293) (lf 918829987132964910) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615731) (lf 134153237332010) (lf 8389615731) (lf 8389615731))) (node (node (lf 5570207763) (lf 878301993364799516) (lf 91266713174052) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 9298275985030361579536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 1080963973643927606) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 12818677852) (lf 3260685) (lf 3260685))) (node (node (lf 10330428900450345598996) (lf 819754099167117364) (lf 8560118003799113007142) (lf 10330428900450345598996)) (node (lf 1482909) (lf 783712100156768284) (lf 1482909) (lf 1482909)) (node (lf 136355549880548) (lf 9298276019115222040654) (lf 136355549880548) (lf 136355549880548)) (node (lf 3359035) (lf 74774038790152) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 981896882039767116) (lf 7305793459875714990136) (lf 1335331)) (node (lf 99740291233316286277107722) (lf 918833285130780712) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2007157) (lf 860278798225293332) (lf 2007157) (lf 2007157)) (node (lf 3514795) (lf 115454224138252) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 801731996492808204) (lf 155653)) (node (lf 1368227) (lf 113260637093966) (lf 882806689282687032) (lf 1368227)) (node (lf 8634058124478226456770) (lf 1116991671687872552) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727597867061) (lf 882786897200971796) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79790579942186610048679940) (lf 819744752043212816) (lf 801722100888190996) (lf 79790579942186610048679940)) (node (lf 1974417) (lf 837748699420753936) (lf 1044950569250947154) (lf 1974417)) (node (lf 12544308438262509879364) (lf 9298086850338686091310) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599027) (lf 97862910967858) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013707411) (lf 927831143905607708) (lf 115454224187428) (lf 12013707411)) (node (lf 31339772813353) (lf 702645110390882328) (lf 31339772813353) (lf 31339772813353)) (node (lf 1892547) (lf 7527136375461634375738) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 127556167499880) (lf 3440913) (lf 3440913))) (node (node (lf 10268893321) (lf 918841538447507508) (lf 8560172046994641551398) (lf 10268893321)) (node (lf 1564735) (lf 927827290380107804) (lf 1564735) (lf 1564735)) (node (lf 7449960491) (lf 1135039055815114836) (lf 7449960491) (lf 7449960491)) (node (lf 3522875) (lf 801715506637062152) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1204363) (lf 3539313) (lf 101162317971468) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 136350381572180) (lf 1044936275599786040) (lf 88859811084653856798556166)) (node (lf 12249052438445024641036) (lf 918839882200645672) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104664461493) (lf 105015306240036) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 111061010333835) (lf 1080953530431176720) (lf 7231952420594004721684) (lf 111061010333835)) (node (lf 8929061900174174208146) (lf 9150368766067990708240) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2039961) (lf 837768492375031860) (lf 2039961) (lf 2039961)) (node (lf 14020102025499227553884) (lf 891820484734795844) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 46732801187861) (lf 107214463729704) (lf 945857082320945188) (lf 46732801187861)) (node (lf 66524816023593) (lf 1134990677302902808) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852564549) (lf 9298086860234290741312) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 74772964802568) (lf 3440925) (lf 3440925))) (node (node (lf 14698127515) (lf 918841538581725238) (lf 909828284765110314) (lf 14698127515)) (node (lf 565315) (lf 7084360458003596869660) (lf 565315) (lf 565315)) (node (lf 7584211023) (lf 74773166374920) (lf 7584211023) (lf 7584211023)) (node (lf 3293511) (lf 8560172030501967134728) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630814725) (lf 3391869) (lf 1044946171204288524) (lf 4630814725)) (node (lf 57727112241161) (lf 1117024662070427760) (lf 8560235113882099269700) (lf 57727112241161)) (node (lf 1695949) (lf 1080977167783411752) (lf 1695949) (lf 1695949)) (node (lf 16577781975) (lf 7248535588) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239499) (lf 878301993096364056) (lf 7748524305053594992660) (lf 3154239499)) (node (lf 101716973740181) (lf 7084387473004291375120) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398294605) (lf 927840484922605620) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056383) (lf 945864779774967878) (lf 2056383) (lf 2056383))) (node (node (lf 810731505810817156) (lf 117658683621416) (lf 108858899480612) (lf 810731505810817156)) (node (lf 9150449853405433594008) (lf 9150404799263056248856) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 16577798375) (lf 9150512914241415659596) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 9002677715489687502856) (lf 3162407) (lf 3162407))) (node (node (lf 10537361557) (lf 107214866645050) (lf 127550328897578) (lf 10537361557)) (node (lf 1026932878448541828) (lf 9298023790048298139676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 70926084186217) (lf 105013292728332) (lf 70926084186217) (lf 70926084186217)) (node (lf 3359055) (lf 9002956938666584981512) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 100066497421366) (lf 882786895388770324) (lf 11208351879)) (node (lf 61026049810471) (lf 8043465042451602014224) (lf 1044943972181180486) (lf 61026049810471)) (node (lf 133605361344659) (lf 6715425586424339398702) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775554793) (lf 1098983323579875366) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10035172900632860393480) (lf 1134996726496591896) (lf 1044916484659019796) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 9150512881256066826256) (lf 101717107957927) (lf 101717107957927)) (node (lf 778319) (lf 9298276004821570879540) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 1098989367538212938) (lf 3260675) (lf 3260675))) (node (node (lf 14429642887) (lf 918841538044854318) (lf 801731996492840998) (lf 14429642887)) (node (lf 12550840477) (lf 927825091759816728) (lf 12550840477) (lf 12550840477)) (node (lf 66528037642281) (lf 981897974504915022) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 7305658325498614562824) (lf 3162419) (lf 3162419))) (node (node (lf 1564827) (lf 981891934036115520) (lf 891810588928819250) (lf 1564827)) (node (lf 7046995977) (lf 9150666010240467468316) (lf 7046995977) (lf 7046995977)) (node (lf 7986896947) (lf 115455096930316) (lf 7986896947) (lf 7986896947)) (node (lf 3539287) (lf 81370034634764) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 155659) (lf 3178861) (lf 1098969576328445964) (lf 155659)) (node (lf 10773348921001831055364) (lf 981897979403911246) (lf 891813887463702584) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 927841584031383592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727329169461) (lf 909808494965243924) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83572078723204) (lf 864780748316999696) (lf 81370034814996) (lf 83572078723204)) (node (lf 32439284441139) (lf 79170474672144) (lf 9003056058540317540434) (lf 32439284441139)) (node (lf 12617996332616565440534) (lf 1135002771931168814) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846315739) (lf 882810542673657912) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013756563) (lf 963877533110681628) (lf 134148203560996) (lf 12013756563)) (node (lf 35737953558553) (lf 9150287705672744402968) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925283) (lf 9150666026733141884986) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 1099005860212703327) (lf 3178773) (lf 3178773))) (node (node (lf 12416393365) (lf 98966985932852) (lf 8560199068592405823526) (lf 12416393365)) (node (lf 516143) (lf 1080949679992406044) (lf 516143) (lf 516143)) (node (lf 137454927306954) (lf 9298276037806919712880) (lf 137454927306954) (lf 137454927306954)) (node (lf 3440961) (lf 7231952413996934955016) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3342709) (lf 945863679390810124) (lf 1597587)) (node (lf 127005875364007) (lf 981902379597906006) (lf 9003056044246666379320) (lf 127005875364007)) (node (lf 61028197556295) (lf 981890277923356712) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117027414004498612) (lf 108864469516324) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 42333143965709) (lf 1134996725959720976) (lf 828743701471100948) (lf 42333143965709)) (node (lf 31339638579221) (lf 7084360451406527102992) (lf 31339638579221) (lf 31339638579221)) (node (lf 67626206978123) (lf 864790090139303988) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 107764958068804) (lf 1056887) (lf 1056887))) (node (node (lf 83418980840616371454885892) (lf 107214866432040) (lf 1098979471933243428) (lf 83418980840616371454885892)) (node (lf 94300641436780481776877608) (lf 6715425574329711493144) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 15638241477) (lf 1135012667535818816) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 666607514057605128) (lf 3359007) (lf 3359007))) (node (node (lf 14698373275) (lf 963877534855512118) (lf 1098979471933243434) (lf 14698373275)) (node (lf 1614019) (lf 9150395794262824747036) (lf 1614019) (lf 1614019)) (node (lf 16175194347) (lf 882810539452432392) (lf 16175194347) (lf 16175194347)) (node (lf 3457353) (lf 7748524298456525225992) (lf 3457353) (lf 3457353)))) (node (node (node (lf 107762072748165) (lf 3539325) (lf 115455969345548) (lf 107762072748165)) (node (lf 57728185999369) (lf 1135043458626453624) (lf 107759388033092) (lf 57728185999369)) (node (lf 1974477) (lf 119852807913512) (lf 1974477) (lf 1974477)) (node (lf 2039929) (lf 860285396503117862) (lf 2039929) (lf 2039929))) (node (node (lf 9731956871) (lf 918823944382414872) (lf 9002902902068126203924) (lf 9731956871)) (node (lf 134702322573461) (lf 7896071233846752313360) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398229021) (lf 9298086853637220974644) (lf 51133398229021) (lf 51133398229021)) (node (lf 137455464202430) (lf 108864469827654) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 3691192343) (lf 131954482479144) (lf 1044946171204288548) (lf 3691192343)) (node (lf 32439015923739) (lf 7600923333064909127704) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911015) (lf 1080976068271833164) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 828737101985251336) (lf 3457321) (lf 3457321))) (node (node (lf 270351) (lf 1135014320964337722) (lf 7231952437086679138354) (lf 270351)) (node (lf 56630687948871) (lf 8043699236229295472668) (lf 56630687948871) (lf 56630687948871)) (node (lf 1657395039200723052) (lf 105014500835340) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3539279) (lf 1044909887589253128) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13356032135) (lf 131952334995523) (lf 81370034765844) (lf 13356032135)) (node (lf 16040452263) (lf 702640709391581200) (lf 9003056051943247773766) (lf 16040452263)) (node (lf 1089990970752647314) (lf 8043591159733843034158) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130745) (lf 107764957872170) (lf 16712130745) (lf 16712130745))) (node (node (lf 1224996691971768328) (lf 85766403588124) (lf 801731996492808228) (lf 1224996691971768328)) (node (lf 135802102669479) (lf 1116971880478834704) (lf 135802102669479) (lf 135802102669479)) (node (lf 876647) (lf 8855301946572114755638) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 1044950569250971730) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 963877534318641198) (lf 6789203551122010554406) (lf 13745439023113)) (node (lf 16980074653) (lf 963853888913047576) (lf 16980074653) (lf 16980074653)) (node (lf 136905372803303) (lf 8043744299713359953998) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424565) (lf 9002758780282980319240) (lf 3424565) (lf 3424565))) (node (node (lf 104463940632718) (lf 1116999922857476160) (lf 9002920932959310135346) (lf 104463940632718)) (node (lf 180326886834184) (lf 918829986595848232) (lf 180326886834184) (lf 180326886834184)) (node (lf 16443662547) (lf 127550328922124) (lf 16443662547) (lf 16443662547)) (node (lf 3539291) (lf 91262015537164) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 882803388063301644) (lf 1138821)) (node (lf 30239724216359) (lf 1117005968225271886) (lf 909828285973217336) (lf 30239724216359)) (node (lf 42336231399437) (lf 1135007169977434152) (lf 42336231399437) (lf 42336231399437)) (node (lf 112434676543674628493180980) (lf 81370236551188) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1812045835) (lf 927831143100301328) (lf 6789203541226405904404) (lf 1812045835)) (node (lf 63225878470707) (lf 1134986279256391696) (lf 134148204101724) (lf 63225878470707)) (node (lf 16577650899) (lf 6863008549512073887796) (lf 16577650899) (lf 16577650899)) (node (lf 2072701) (lf 101161244287032) (lf 2072701) (lf 2072701))) (node (node (lf 1220629) (lf 1116982328255512604) (lf 909824986230177828) (lf 1220629)) (node (lf 66524279136281) (lf 837753097467265048) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876069) (lf 8043699256020504772672) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 74769206706184) (lf 3375385) (lf 3375385))) (node (node (lf 1946378259) (lf 981883685752750132) (lf 1098969576328888358) (lf 1946378259)) (node (lf 1564847) (lf 7084333436405832597532) (lf 1564847) (lf 1564847)) (node (lf 110016824881924623630630988) (lf 105012487356424) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3547567) (lf 828737104401334280) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1098986069003108364) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1117010368419266646) (lf 891820484533469252) (lf 1035923583015338118)) (node (lf 12322920488879339913230) (lf 927853678659469352) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147479) (lf 115461539381284) (lf 8121147479) (lf 8121147479))) (node (node (lf 9887797112474236461066) (lf 89620398538776) (lf 7305793440084505690132) (lf 9887797112474236461066)) (node (lf 64324987412501) (lf 7896017190651223769104) (lf 64324987412501) (lf 64324987412501)) (node (lf 120410684874907) (lf 9150449850652492824628) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 1044942872669577284) (lf 1007727) (lf 1007727))) (node (node (lf 99516339626131) (lf 112155286634531) (lf 107758314094628) (lf 99516339626131)) (node (lf 136901614297269) (lf 810731501447970840) (lf 136901614297269) (lf 136901614297269)) (node (lf 7449944167) (lf 9150566950839874437184) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 6789068426640514777096) (lf 3490079) (lf 3490079))) (node (node (lf 51129237069837) (lf 1116992774085738550) (lf 107759387836458) (lf 51129237069837)) (node (lf 1613893) (lf 819740899725983772) (lf 1613893) (lf 1613893)) (node (lf 16040943823) (lf 945830694914506760) (lf 16040943823) (lf 16040943823)) (node (lf 3195211) (lf 9002902895471056437256) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2617368583) (lf 3441023) (lf 134148203970572) (lf 2617368583)) (node (lf 10920940896786378424328) (lf 6641512492847125954576) (lf 1098986069003436100) (lf 10920940896786378424328)) (node (lf 1728595) (lf 1080981565829988392) (lf 1728595) (lf 1728595)) (node (lf 70926621122617) (lf 909832139229970470) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 11745222791) (lf 107212584943640) (lf 9002920916466635718676) (lf 11745222791)) (node (lf 16443154581) (lf 7600977371862391160848) (lf 16443154581) (lf 16443154581)) (node (lf 68725718556701) (lf 1116991671688134708) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 945866985240674378) (lf 8658034801) (lf 8658034801))) (node (node (lf 5838921751) (lf 138546787147816) (lf 115455969345572) (lf 5838921751)) (node (lf 12550824091) (lf 9298023787849274884120) (lf 12550824091) (lf 12550824091)) (node (lf 9076870068535266164902) (lf 8855401037858544992332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195179) (lf 945830694041714696) (lf 3195179) (lf 3195179))) (node (node (lf 778267) (lf 927847087293972544) (lf 828760195219259442) (lf 778267)) (node (lf 1035945575865442498) (lf 7896134290838605381660) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175194345) (lf 105015708942348) (lf 16175194345) (lf 16175194345)) (node (lf 3293523) (lf 747678904554258444) (lf 3293523) (lf 3293523)))) (node (node (node (lf 22541129293831) (lf 878285499884830736) (lf 747678904822841364) (lf 22541129293831)) (node (lf 1581231) (lf 7526974222785304559632) (lf 945866979670638666) (lf 1581231)) (node (lf 51132995624981) (lf 7527136368864564609070) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712016057) (lf 6376095786) (lf 16712016057) (lf 16712016057))) (node (node (lf 1543675923) (lf 810737553593761820) (lf 909818389160312868) (lf 1543675923)) (node (lf 135801968320663) (lf 9150566924451595370512) (lf 135801968320663) (lf 135801968320663)) (node (lf 106994141370981130044981282) (lf 8855355989767643299894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 1098993765584724050) (lf 3293449) (lf 3293449))) (node (node (lf 31337759285257) (lf 1116999921649516590) (lf 7453313359374526644262) (lf 31337759285257)) (node (lf 1581213) (lf 1134990677303263256) (lf 1581213) (lf 1581213)) (node (lf 131957033582820) (lf 9150566958536455831630) (lf 131957033582820) (lf 131957033582820)) (node (lf 3473719) (lf 909801896485928968) (lf 3473719) (lf 3473719))) (node (node (lf 2214797329) (lf 112155823800355) (lf 1098976173398655026) (lf 2214797329)) (node (lf 99740291233317385855918146) (lf 819754091852234792) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846315731) (lf 134148203995148) (lf 16846315731) (lf 16846315731)) (node (lf 3293533) (lf 107756703219724) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 909828284765110284) (lf 1138823)) (node (lf 30239724199943) (lf 119859854393428) (lf 945857082992246840) (lf 30239724199943)) (node (lf 59929625468997) (lf 102260219002920) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104664576181) (lf 81371108990996) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5033287691) (lf 963859940119330832) (lf 7748434233061047418900) (lf 5033287691)) (node (lf 102816619602099) (lf 7527055287578597376016) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108003719927611542) (lf 8855256909476329340980) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926889492573) (lf 105015709368376) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 29139004497941) (lf 95668450738216) (lf 1098976173398310948) (lf 29139004497941)) (node (lf 31339638497305) (lf 83568521183256) (lf 31339638497305) (lf 31339638497305)) (node (lf 7047258149) (lf 927847081992372288) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 882780298318807048) (lf 3490073) (lf 3490073))) (node (node (lf 6107389979) (lf 837769597188259894) (lf 828760191729549354) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 7895990175650529263644) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788191944845590604) (lf 105012487553032) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3293509) (lf 7305793433487435923464) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 3539321) (lf 108858899480588) (lf 2483134469)) (node (lf 22542605918217) (lf 1117012567442522202) (lf 909834883042984004) (lf 22542605918217)) (node (lf 16040714439) (lf 1080976068271767592) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 127556167467044) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973579) (lf 810737553325326360) (lf 8560172037099036901396) (lf 1140973579)) (node (lf 64324987297813) (lf 7084369458605781860368) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410617757850) (lf 8043699249423435006004) (lf 120410617757850) (lf 120410617757850)) (node (lf 909407) (lf 1098986069003329604) (lf 909407) (lf 909407))) (node (node (lf 99516339626117) (lf 113260637044776) (lf 909835981346619428) (lf 99516339626117)) (node (lf 136902151184565) (lf 7084369463003828371480) (lf 136902151184565) (lf 136902151184565)) (node (lf 7986798663) (lf 927853679062138956) (lf 7986798663) (lf 7986798663)) (node (lf 3227941) (lf 7748299118475156291592) (lf 3227941) (lf 3227941))) (node (node (lf 10478164982626875818004) (lf 864793393975787578) (lf 1098987168514752554) (lf 10478164982626875818004)) (node (lf 125358017388738) (lf 864776895999770652) (lf 125358017388738) (lf 125358017388738)) (node (lf 16040714415) (lf 105012488142856) (lf 16040714415) (lf 16040714415)) (node (lf 3342667) (lf 9002920909869565952008) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9597689991) (lf 89619861889040) (lf 747678904554389524) (lf 9597689991)) (node (lf 10994736874783047434250) (lf 7526956208386795044880) (lf 945864779573641286) (lf 10994736874783047434250)) (node (lf 102157552558725185994768402) (lf 1135026961187029032) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13872528070710259515448) (lf 91265841201190) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187857) (lf 1080953530968047640) (lf 9002956945263654748180) (lf 1187857)) (node (lf 65424633258023) (lf 9150503874056812068880) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492372788972978204) (lf 9298122882434240004148) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3187075) (lf 1044946171204460618) (lf 3187075) (lf 3187075))) (node (node (lf 14429659287) (lf 878301994572759086) (lf 134148203970596) (lf 14429659287)) (node (lf 1126004372998078618) (lf 8043699234030272217112) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8121032807) (lf 9150666036628746534988) (lf 8121032807) (lf 8121032807)) (node (lf 3408175) (lf 1098953083654012936) (lf 3408175) (lf 3408175))) (node (node (lf 778255) (lf 107215269298240) (lf 8560172053591711318066) (lf 778255)) (node (lf 8486466157489704943750) (lf 1134992876326518812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986913395) (lf 108858027065356) (lf 7986913395) (lf 7986913395)) (node (lf 3359063) (lf 882786895388639244) (lf 3359063) (lf 3359063)))) (node (node (node (lf 22541666230281) (lf 107212047712272) (lf 7748380189865518874644) (lf 22541666230281)) (node (lf 16174817455) (lf 9150287701274697891856) (lf 1098989367538188362) (lf 16174817455)) (node (lf 64327672045637) (lf 8855355985369596788782) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615707) (lf 882810542271004722) (lf 8389615707) (lf 8389615707))) (node (node (lf 3422740499) (lf 878304192388087836) (lf 1098969576328445988) (lf 3422740499)) (node (lf 9076653869361651826838) (lf 702645107438092312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 1116992771199762486) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 7248535644) (lf 3293453) (lf 3293453))) (node (node (lf 10330428896601853558792) (lf 819754092724666420) (lf 828753598149492774) (lf 10330428896601853558792)) (node (lf 2072757) (lf 810733698323644444) (lf 2072757) (lf 2072757)) (node (lf 7449976939) (lf 1080981565829988436) (lf 7449976939) (lf 7449976939)) (node (lf 3391803) (lf 1098953083654062088) (lf 3391803) (lf 3391803))) (node (node (lf 303139) (lf 1080976073842098252) (lf 7453367412465659838520) (lf 303139)) (node (lf 99740291233317385788735498) (lf 927840484519739432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727597867123) (lf 747678908379611156) (lf 68727597867123) (lf 68727597867123)) (node (lf 3162467) (lf 6174310412) (lf 3162467) (lf 3162467)))))) (node (node (node (node (node (lf 286725) (lf 3211625) (lf 828753594659684364) (lf 286725)) (node (lf 1466531) (lf 113262784577614) (lf 9002893914660080746552) (lf 1466531)) (node (lf 8043708269824413548682) (lf 1135006070465789992) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528306045013) (lf 891817739512496148) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 684626317392527492) (lf 878301992559493136) (lf 828743699055067156) (lf 684626317392527492)) (node (lf 16174817425) (lf 864770297587630096) (lf 115455969427538) (lf 16174817425)) (node (lf 12544200348022960848916) (lf 963865983540953134) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980599019) (lf 1044940128856637490) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161191059) (lf 927848736091652124) (lf 6174359588) (lf 14161191059)) (node (lf 31339772813337) (lf 7895909108658213191704) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892515) (lf 918836584202731578) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 127550597431391) (lf 3457297) (lf 3457297))) (node (node (lf 12416393367) (lf 927840490224205876) (lf 9002893904764476096550) (lf 12416393367)) (node (lf 532543) (lf 85767544438812) (lf 532543) (lf 532543)) (node (lf 7181262891) (lf 9150666042126304673878) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 8560090965708674318344) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3178869) (lf 1098979471933243404) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 136352529055828) (lf 101162318266424) (lf 88859811120682653817520134)) (node (lf 13758980293) (lf 927847081589604392) (lf 13758980293) (lf 13758980293)) (node (lf 1135043461982863588) (lf 105015708942372) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944059559947) (lf 1080971122617221136) (lf 7305739396888977145876) (lf 15944059559947)) (node (lf 8929061901273685835922) (lf 9297942718657935556624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16644751512) (lf 9150422829054728552500) (lf 16644751512) (lf 16644751512)) (node (lf 16980599029) (lf 909834883244310596) (lf 16980599029) (lf 16980599029))) (node (node (lf 83417800140907063963435012) (lf 100066497314856) (lf 101161244229668) (lf 83417800140907063963435012)) (node (lf 66524816023577) (lf 7527055291976643887128) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852564517) (lf 963875879145603136) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 1044909887320064008) (lf 3473693) (lf 3473693))) (node (node (lf 12550627475) (lf 927848737836482614) (lf 945857082320945194) (lf 12550627475)) (node (lf 581699) (lf 7527082315773431414812) (lf 581699) (lf 581699)) (node (lf 7584210991) (lf 860285394489851912) (lf 7584210991) (lf 7584210991)) (node (lf 3342663) (lf 882780301003620360) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 111057922768908) (lf 10000343173)) (node (lf 31338833158153) (lf 1135039058432458864) (lf 945863681135755332) (lf 31338833158153)) (node (lf 16174932173) (lf 1117005965339246632) (lf 16174932173) (lf 16174932173)) (node (lf 16577781943) (lf 134153237332004) (lf 16577781943) (lf 16577781943))) (node (node (lf 3154239495) (lf 878304192119652376) (lf 891794096254402580) (lf 3154239495)) (node (lf 134702591025331) (lf 7527136352371890192400) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725718605909) (lf 7896134304032744914996) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 108864469696582) (lf 2023663) (lf 2023663))) (node (node (lf 810733704834072708) (lf 117660831105064) (lf 1098987168514752548) (lf 810733704834072708)) (node (lf 1116998273120780440) (lf 9297978751853001097240) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15638257863) (lf 9298086866831360507980) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 747672307484622856) (lf 3211559) (lf 3211559))) (node (node (lf 10537353364) (lf 963877535123947578) (lf 127550597431338) (lf 10537353364)) (node (lf 5839118407) (lf 7600977378459460927516) (lf 5839118407) (lf 5839118407)) (node (lf 13577380161132323242088) (lf 81370235961356) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408207) (lf 1044909887320719368) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13355835527) (lf 105564055560256) (lf 891794094777729044) (lf 13355835527)) (node (lf 11142328850567594852366) (lf 8855121781696298680336) (lf 108858899660870) (lf 11142328850567594852366)) (node (lf 1089990970954113218) (lf 7527082325669036064814) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130805) (lf 1098969576328912934) (lf 16712130805) (lf 16712130805))) (node (node (lf 1224988445433233416) (lf 1135014318682636312) (lf 9003056024455457079316) (lf 1224988445433233416)) (node (lf 101717107957911) (lf 9298086833846011674640) (lf 101717107957911) (lf 101717107957911)) (node (lf 843877) (lf 837769591886659638) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 115461539463250) (lf 3285391) (lf 3285391))) (node (node (lf 14429905047) (lf 95668451049518) (lf 828753594659717158) (lf 14429905047)) (node (lf 16980074677) (lf 7896134288639582126104) (lf 16980074677) (lf 16980074677)) (node (lf 7584161833) (lf 1080977167783460942) (lf 7584161833) (lf 7584161833)) (node (lf 3277107) (lf 747672311108517896) (lf 3277107) (lf 3277107))) (node (node (lf 1237135) (lf 1080969474624847936) (lf 8560181060790966075442) (lf 1237135)) (node (lf 180326886850628) (lf 9298275991627431346204) (lf 180326886850628) (lf 180326886850628)) (node (lf 7718199347) (lf 12818546700) (lf 7718199347) (lf 7718199347)) (node (lf 3359067) (lf 1044916484389896204) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548883) (lf 3244397) (lf 107756703268876) (lf 548883)) (node (lf 88255274414891845003001860) (lf 981897981551394894) (lf 8560181064089500958776) (lf 88255274414891845003001860)) (node (lf 1679437) (lf 100061195714600) (lf 1679437) (lf 1679437)) (node (lf 112434676557187077582389300) (lf 945860935041040404) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83572548509830) (lf 878307490117713936) (lf 1044916484390076436) (lf 83572548509830)) (node (lf 32439150206995) (lf 963849490866176016) (lf 1098993765584830546) (lf 32439150206995)) (node (lf 12618104422856248672278) (lf 9298122879135705120814) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846250203) (lf 882806688410271800) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161240211) (lf 981891931620196380) (lf 828760191729549348) (lf 14161240211)) (node (lf 66524816023607) (lf 783709901133512728) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990851) (lf 7600977398250670227520) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 134153237332076) (lf 3277077) (lf 3277077))) (node (node (lf 12416393353) (lf 107214463991860) (lf 9002920926362240368678) (lf 12416393353)) (node (lf 1581247) (lf 1116978477548240924) (lf 1581247) (lf 1581247)) (node (lf 68727060930667) (lf 105012488036360) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473729) (lf 7305739390291907379208) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 107758314094604) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 1080981569252753494) (lf 1098979471933669432) (lf 127005875298439)) (node (lf 43435743043599) (lf 1080969471201902632) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135041812513980596) (lf 108858027065380) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9887580933094851559428) (lf 1135014318145765392) (lf 8560117993903508357140) (lf 9887580933094851559428)) (node (lf 64325255864371) (lf 7527082309176361648144) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 7896071253637961613364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 107758515617860) (lf 1056879) (lf 1056879))) (node (node (lf 83418980840616371656237060) (lf 105564055535656) (lf 891820483057057828) (lf 83418980840616371656237060)) (node (lf 94300641405253634983526424) (lf 7084360455804573614104) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16443547845) (lf 8855401031261475225664) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 6124985639985762959368) (lf 3408159) (lf 3408159))) (node (node (lf 8043618171440365453450) (lf 981891933365026870) (lf 891820483057057834) (lf 8043618171440365453450)) (node (lf 1630403) (lf 9297969746852769595420) (lf 1630403) (lf 1630403)) (node (lf 16175194343) (lf 882780300131205128) (lf 16175194343) (lf 16175194343)) (node (lf 3490121) (lf 891787499184635912) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1105927) (lf 3359103) (lf 1098993765584617484) (lf 1105927)) (node (lf 10920724715757726105608) (lf 5756068777307456864272) (lf 1098986069003305028) (lf 10920724715757726105608)) (node (lf 1679505) (lf 131948912214056) (lf 1679505) (lf 1679505)) (node (lf 66528440393833) (lf 860288695038050342) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892722831) (lf 918841536568459288) (lf 7748542319452104507412) (lf 13892722831)) (node (lf 12416622741) (lf 8855301925681393827856) (lf 12416622741) (lf 12416622741)) (node (lf 68725718605853) (lf 963869282075836468) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067577) (lf 108858899685446) (lf 8658067577) (lf 8658067577))) (node (node (lf 5838675991) (lf 136350381572136) (lf 1098989367538040868) (lf 5838675991)) (node (lf 67623924949035) (lf 864774696976515096) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577781959) (lf 1117004865827668044) (lf 16577781959) (lf 16577781959)) (node (lf 3506473) (lf 882780298319003656) (lf 3506473) (lf 3506473))) (node (node (lf 778273) (lf 918839888039215168) (lf 7305739413381651562546) (lf 778273)) (node (lf 56630687883271) (lf 8855355975473992138780) (lf 56630687883271) (lf 56630687883271)) (node (lf 1657395039200723048) (lf 12818137100) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162451) (lf 9003056017858387312648) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7305658333200028598407) (lf 684626310546522128) (lf 1044916484390027284) (lf 7305658333200028598407)) (node (lf 16040452239) (lf 6420169578360718196752) (lf 1098987168515063878) (lf 16040452239)) (node (lf 8929206034056095482002) (lf 9150395804158429397038) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114409) (lf 107758515421226) (lf 16712114409) (lf 16712114409))) (node (node (lf 1187983) (lf 107212853018652) (lf 828753594659684388) (lf 1187983)) (node (lf 100617327796375) (lf 8043744265628499492880) (lf 100617327796375) (lf 100617327796375)) (node (lf 942183) (lf 9150449851752004452406) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 115461539594322) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301641) (lf 981880387217866798) (lf 801732000385220646) (lf 31337759301641)) (node (lf 1581237) (lf 981868287690965016) (lf 1581237) (lf 1581237)) (node (lf 136905372803301) (lf 8855401038958056620110) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359031) (lf 828737101985300488) (lf 3359031) (lf 3359031))) (node (node (lf 2214830105) (lf 1135012670153392192) (lf 8560235103986494619698) (lf 2214830105)) (node (lf 1663051) (lf 95663149137960) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 12818677772) (lf 16443662515) (lf 16443662515)) (node (lf 3178845) (lf 2818867212) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1098976173398310924) (lf 1204357)) (node (lf 25841275035655) (lf 1117005970372755534) (lf 8560199078488010473528) (lf 25841275035655)) (node (lf 59929625469003) (lf 864793387331960872) (lf 59929625469003) (lf 59929625469003)) (node (lf 112434676557187076642734132) (lf 1044940126843371540) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 2885787659) (lf 927848735286345744) (lf 7231925398996240449556) (lf 2885787659)) (node (lf 63225878437907) (lf 6641611572038928285712) (lf 1099005860212736104) (lf 63225878437907)) (node (lf 14430134423) (lf 7084369478396991160372) (lf 14430134423) (lf 14430134423)) (node (lf 68727732084845) (lf 105015709237304) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46730922074131) (lf 1116999920441557020) (lf 97862709297188) (lf 46730922074131)) (node (lf 35737953542185) (lf 864774695634141208) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315726437) (lf 8855355995265201438784) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 747672307484426248) (lf 3408153) (lf 3408153))) (node (node (lf 1946378251) (lf 1080962877555081268) (lf 1044926380263669798) (lf 1946378251)) (node (lf 1581121) (lf 7527055294175667142684) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314408036) (lf 74773166129160) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178821) (lf 8560117987306438590472) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 909835981346619404) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1135024766928781398) (lf 8560181070686570725444) (lf 1035927981061849222)) (node (lf 13893198023) (lf 112155823800360) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 115455096930340) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887797112474035109892) (lf 107212584583192) (lf 7453367392674450538516) (lf 9887797112474035109892)) (node (lf 31339638464533) (lf 8855247882485865283600) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855771) (lf 9298023803242437673012) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007711) (lf 107764958199876) (lf 1007711) (lf 1007711))) (node (node (lf 86321931657349) (lf 112161125400616) (lf 1044942872669356068) (lf 86321931657349)) (node (lf 106115288719513) (lf 8855247886883911794712) (lf 106115288719513) (lf 106115288719513)) (node (lf 7047274567) (lf 9150666030031676768320) (lf 7047274567) (lf 7047274567)) (node (lf 3522847) (lf 7231790284410349322248) (lf 3522847) (lf 3522847))) (node (node (lf 18143888187405) (lf 1116999922186387510) (lf 1098986069003108394) (lf 18143888187405)) (node (lf 5704884293) (lf 9150404801462079504412) (lf 5704884293) (lf 5704884293)) (node (lf 16040943791) (lf 105012488011784) (lf 16040943791) (lf 16040943791)) (node (lf 3244363) (lf 7748542312855034740744) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617434119) (lf 3473791) (lf 127550597431308) (lf 2617434119)) (node (lf 32438747488267) (lf 6715299469142098378768) (lf 7748542346939895201862) (lf 32438747488267)) (node (lf 50033618231379) (lf 1117010363385823272) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306077753) (lf 909818390569893926) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13892706439) (lf 963859940656201752) (lf 945837291782946836) (lf 13892706439)) (node (lf 1098979476296319124) (lf 918813494458548240) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725718491165) (lf 1135006070466052148) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034753) (lf 945866978798223434) (lf 8658034753) (lf 8658034753))) (node (node (lf 10268893331) (lf 138551552344104) (lf 1098993765584617508) (lf 10268893331)) (node (lf 16845856947) (lf 7600977376260437671960) (lf 16845856947) (lf 16845856947)) (node (lf 1908841) (lf 9150548943038434689100) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 74772964999176) (lf 3309867) (lf 3309867))) (node (node (lf 188431) (lf 927847081589628992) (lf 9002839868166017318962) (lf 188431)) (node (lf 963883583311200390) (lf 9150512887853136592924) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1974511) (lf 107764957872140) (lf 1974511) (lf 1974511)) (node (lf 3342675) (lf 81366679191564) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1140924423) (lf 734172510832263184) (lf 6567788569145960087572) (lf 1140924423)) (node (lf 1433745) (lf 7600761199080276983824) (lf 9002956974950468698186) (lf 1433745)) (node (lf 64327135158341) (lf 864786791604420654) (lf 64327135158341) (lf 64327135158341)) (node (lf 1121531563521933496) (lf 127556167467050) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1812111379) (lf 878300893853155356) (lf 91265639432228) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 9150666003643397701648) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 9150503894947532996662) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 127556167467100) (lf 3178765) (lf 3178765))) (node (node (lf 84626873552489231146975240) (lf 1135002774548742190) (lf 7748461264554416341030) (lf 84626873552489231146975240)) (node (lf 2072769) (lf 9150666008041444212760) (lf 2072769) (lf 2072769)) (node (lf 136355080093924) (lf 9150666037728258162766) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506487) (lf 74772965048328) (lf 3506487) (lf 3506487))) (node (node (lf 4362346521) (lf 112163272949836) (lf 9003056040948131495986) (lf 4362346521)) (node (lf 99739700883462732043010058) (lf 837768490630152232) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846315699) (lf 105013292859412) (lf 16846315699) (lf 16846315699)) (node (lf 3342685) (lf 108856349065228) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 945857082320945164) (lf 1204359)) (node (lf 56628003266567) (lf 131952334995540) (lf 8560235107285029503032) (lf 56628003266567)) (node (lf 51132458639373) (lf 963872580610506792) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104933028069) (lf 105014500835364) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5033517067) (lf 963877532305375248) (lf 8560090972305744085012) (lf 5033517067)) (node (lf 6863008549520194945170) (lf 7600842263873569800208) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2040023) (lf 9150404814656219037748) (lf 2040023) (lf 2040023)) (node (lf 68727329366109) (lf 1098983324787834936) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46731190542357) (lf 107214061027368) (lf 882806686598234148) (lf 46731190542357)) (node (lf 66524279119913) (lf 963853888912687128) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852630117) (lf 7896134310629814681664) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 891787497707765768) (lf 3522841) (lf 3522841))) (node (node (lf 10537361555) (lf 878304194132918326) (lf 1098976173398310954) (lf 10537361555)) (node (lf 1441222253865320480) (lf 9150368772665060474908) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13429788193594314358860) (lf 74773166325768) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3342661) (lf 7453367386077380771848) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 1098987168514752524) (lf 4630618117)) (node (lf 57727112241189) (lf 1135026963804553306) (lf 8560199085085080240196) (lf 57727112241189)) (node (lf 13893165199) (lf 1117004865827602472) (lf 13893165199) (lf 13893165199)) (node (lf 16712130775) (lf 127550328922148) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973575) (lf 810731500307120152) (lf 882786898073387028) (lf 1140973575)) (node (lf 11363446580124630417428) (lf 7527091316375616405520) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 137453652033690) (lf 8855355988668131672116) (lf 137453652033690) (lf 137453652033690)) (node (lf 115457138689183988937637950) (lf 909835989198389318) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6641530511650192507012) (lf 113262784528424) (lf 945864778902454308) (lf 6641530511650192507012)) (node (lf 136901614280857) (lf 7527091320773662916632) (lf 136901614280857) (lf 136901614280857)) (node (lf 7986798631) (lf 7896134317226884448332) (lf 7986798631) (lf 7986798631)) (node (lf 3260709) (lf 666607517815701512) (lf 3260709) (lf 3260709))) (node (node (lf 10478164982626875817996) (lf 918841538850160698) (lf 111056849027114) (lf 10478164982626875817996)) (node (lf 112163408068740) (lf 7896071240443822080028) (lf 112163408068740) (lf 112163408068740)) (node (lf 8855513644349823500462) (lf 74774039224328) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375437) (lf 945830694713180168) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10134560903) (lf 89620398759960) (lf 81366679322644) (lf 10134560903)) (node (lf 10994736881380117200906) (lf 7600743184681767469072) (lf 8560235114981610897478) (lf 10994736881380117200906)) (node (lf 102158438002440724053245970) (lf 1117024657037197352) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872496543863466164280) (lf 1044940128051331110) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 9346855575561) (lf 1080971123154092056) (lf 1044916484390486036) (lf 9346855575561)) (node (lf 65424633159703) (lf 9298077826646756917264) (lf 65424633159703) (lf 65424633159703)) (node (lf 105181121517887267174711324) (lf 9150566944242804670516) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3195139) (lf 111063493083210) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 837765199141748782) (lf 127550597431332) (lf 12282159251)) (node (lf 1581243) (lf 8855355973274968883224) (lf 1581243) (lf 1581243)) (node (lf 66527500754985) (lf 9298239989218691383372) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440943) (lf 747672307753074696) (lf 3440943) (lf 3440943))) (node (node (lf 86441664369572614215221262) (lf 963875884313002048) (lf 882803390747803698) (lf 86441664369572614215221262)) (node (lf 7047012421) (lf 8043744272225569259548) (lf 7047012421) (lf 7047012421)) (node (lf 7852679251) (lf 111063492804620) (lf 7852679251) (lf 7852679251)) (node (lf 3424599) (lf 891794094777597964) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1677860873) (lf 783715955024183312) (lf 8560036929110215540756) (lf 1677860873)) (node (lf 16174669969) (lf 783705503087001616) (lf 1044946171472969802) (lf 16174669969)) (node (lf 51132995510293) (lf 9150503890549486485550) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615675) (lf 882803389875388466) (lf 8389615675) (lf 8389615675))) (node (node (lf 5570453523) (lf 864780749122306076) (lf 97859890659364) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 6641530511643681980440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 1135007169977679926) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 134148203970623) (lf 3326221) (lf 3326221))) (node (node (lf 10330428900450345598984) (lf 878301994975412276) (lf 9002839861568947552294) (lf 10330428900450345598984)) (node (lf 16980025501) (lf 819740897712603164) (lf 16980025501) (lf 16980025501)) (node (lf 8255283307) (lf 1117010363385823316) (lf 8255283307) (lf 8255283307)) (node (lf 3440955) (lf 6789203534629336137736) (lf 3440955) (lf 3440955))) (node (node (lf 319523) (lf 1117004868713644108) (lf 7748515317645549535288) (lf 319523)) (node (lf 120410416455883) (lf 98961684070440) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727329415253) (lf 81370236141588) (lf 68727329415253) (lf 68727329415253)) (node (lf 3228003) (lf 127550328438796) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 90119) (lf 3228009) (lf 945847186716147724) (lf 90119)) (node (lf 10773132748219717271556) (lf 963883580894396494) (lf 7453376419664914595896) (lf 10773132748219717271556)) (node (lf 8634004080183119200394) (lf 864791188308672552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528306044981) (lf 891794096455729172) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 684626317392527492) (lf 837759150552727568) (lf 882786895388819476) (lf 684626317392527492)) (node (lf 131954281660560) (lf 918813493921382416) (lf 1098993765584699474) (lf 131954281660560)) (node (lf 12544308438262509879316) (lf 1080959575597416494) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599003) (lf 105015306715186) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013723795) (lf 89620667334684) (lf 127550328487972) (lf 12013723795)) (node (lf 66524279136309) (lf 8043483061248158040088) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990891) (lf 9150503897146556252218) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 1099005860212703295) (lf 3490065) (lf 3490065))) (node (node (lf 101715094446217) (lf 927848737702264884) (lf 9002902911963730853926) (lf 101715094446217)) (node (lf 516155) (lf 963856087935942684) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 9298276023513268551766) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 801715507710803976) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3277173) (lf 891820483057057804) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 138549404860500) (lf 1098979471933538360) (lf 88859811120685952352403462)) (node (lf 13758972100) (lf 105558753935400) (lf 13758972100) (lf 13758972100)) (node (lf 9298276040563618513076) (lf 107764957872164) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 42333143932939) (lf 1116982327450206224) (lf 7453313349478921994260) (lf 42333143932939)) (node (lf 1482805) (lf 6715425569931664982032) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 7527136372163099492404) (lf 1794139) (lf 1794139)) (node (lf 16980590836) (lf 945863686705791044) (lf 16980590836) (lf 16980590836))) (node (node (lf 83418980840616371656237074) (lf 107214597963816) (lf 1044936275599491108) (lf 83418980840616371656237074)) (node (lf 66524279021593) (lf 783709903683698712) (lf 66524279021593) (lf 66524279021593)) (node (lf 6778560549) (lf 1080969471202066496) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 74774038544392) (lf 3490077) (lf 3490077))) (node (node (lf 14698111123) (lf 100066497560630) (lf 101161244229674) (lf 14698111123)) (node (lf 614467) (lf 810733700471226396) (lf 614467) (lf 614467)) (node (lf 7449927727) (lf 801715506838388744) (lf 7449927727) (lf 7449927727)) (node (lf 3375433) (lf 9002893888271801679880) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 115454895603724) (lf 13221568645)) (node (lf 57728185999397) (lf 1135039060579942512) (lf 9002956971651933814852) (lf 57728185999397)) (node (lf 1974479) (lf 1135020364117164072) (lf 1974479) (lf 1974479)) (node (lf 16577650871) (lf 134148203995172) (lf 16577650871) (lf 16577650871))) (node (node (lf 5301985295) (lf 864780748853870616) (lf 8560181044298291658772) (lf 5301985295)) (node (lf 12148170901) (lf 7600923328666862616592) (lf 12148170901) (lf 12148170901)) (node (lf 51133398294557) (lf 8855364995867386429492) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023615) (lf 108858027245638) (lf 2023615) (lf 2023615))) (node (node (lf 810733705035423876) (lf 119859854393384) (lf 945866977925742628) (lf 810733705035423876)) (node (lf 1116998273120764056) (lf 7527109335172172431384) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 15638257831) (lf 963882476215369804) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 74769609555976) (lf 3326247) (lf 3326247))) (node (node (lf 270363) (lf 1080971125435793466) (lf 1099005860212703274) (lf 270363)) (node (lf 6912925767) (lf 918820091528314908) (lf 6912925767) (lf 6912925767)) (node (lf 13577380161132323242088) (lf 12818087948) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440975) (lf 74774039199752) (lf 3440975) (lf 3440975)))) (node (node (node (lf 11208417415) (lf 113260637044803) (lf 909808493555646484) (lf 11208417415)) (node (lf 11142328850567594819598) (lf 9150269686876188377104) (lf 1098987168514932806) (lf 11142328850567594819598)) (node (lf 981902380672499858) (lf 7600869301964008489006) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130793) (lf 105015306240042) (lf 16712130793) (lf 16712130793))) (node (node (lf 1224996691971784716) (lf 85764591607836) (lf 1098959680724369428) (lf 1224996691971784716)) (node (lf 135802102669491) (lf 963849490866536464) (lf 135802102669491) (lf 135802102669491)) (node (lf 876645) (lf 7527136373262611120182) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 115455097012306) (lf 3293443) (lf 3293443))) (node (node (lf 7896026202252887867526) (lf 107214061338670) (lf 1044926379994726438) (lf 7896026202252887867526)) (node (lf 1532061) (lf 8855364980474223640600) (lf 1532061) (lf 1532061)) (node (lf 8121032745) (lf 1117005965339295822) (lf 8121032745) (lf 8121032745)) (node (lf 3309875) (lf 8560036922513145774088) (lf 3309875) (lf 3309875))) (node (node (lf 1564823) (lf 1080971125838446656) (lf 9002902918560800620594) (lf 1564823)) (node (lf 180324605132808) (lf 837765192095219752) (lf 180324605132808) (lf 180324605132808)) (node (lf 16577896691) (lf 6376095756) (lf 16577896691) (lf 16577896691)) (node (lf 3391835) (lf 81371108376588) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260781) (lf 108856349114380) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 1080977171206242382) (lf 891813888537444408) (lf 10773348927598900822020)) (node (lf 51132458688581) (lf 1080963973643681832) (lf 51132458688581) (lf 51132458688581)) (node (lf 112434676557187077582258228) (lf 945837291984273428) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83572548509828) (lf 918823943845543952) (lf 81371108556820) (lf 83572548509828)) (node (lf 63225878454323) (lf 1080943082922639376) (lf 127550597431388) (lf 63225878454323)) (node (lf 12618104422856248573974) (lf 9150666020136072118318) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846119099) (lf 891817741928415288) (lf 16846119099) (lf 16846119099))) (node (node (lf 14161436819) (lf 1080953531236483100) (lf 882803388063301668) (lf 14161436819)) (node (lf 31339772715033) (lf 810731499300388888) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990819) (lf 918839882737614912) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 134148204101727) (lf 3293461) (lf 3293461))) (node (node (lf 828746454143238280) (lf 963869287243235380) (lf 9002956955159259398182) (lf 828746454143238280)) (node (lf 1564859) (lf 1134992876326158364) (lf 1564859) (lf 1564859)) (node (lf 68727060930661) (lf 12818571276) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506497) (lf 7453313342881852227592) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 3375481) (lf 1044942872669356044) (lf 1089541)) (node (lf 819750800901554310) (lf 1080981571400237142) (lf 7453376426261984362564) (lf 819750800901554310)) (node (lf 12322920488879339946054) (lf 1116998268757737512) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1135043461982748852) (lf 111063492804644) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 81000833945388945089052676) (lf 734172511369134104) (lf 828743702544842772) (lf 81000833945388945089052676)) (node (lf 29140480991253) (lf 7600869285471334072336) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 8043645206227906461748) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 1044942872669356095) (lf 1056863) (lf 1056863))) (node (node (lf 86321931657363) (lf 105557613084712) (lf 909834881834975268) (lf 86321931657363)) (node (lf 106115288719541) (lf 7527082313574408159256) (lf 106115288719541) (lf 106115288719541)) (node (lf 134155989721284) (lf 9298122889031309770816) (lf 134155989721284) (lf 134155989721284)) (node (lf 3440927) (lf 666607514460258312) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 1080963977066709046) (lf 107758314094634) (lf 1286173)) (node (lf 1663171) (lf 7084369465202851627036) (lf 1663171) (lf 1663171)) (node (lf 16175194319) (lf 891817738707189768) (lf 16175194319) (lf 16175194319)) (node (lf 3539273) (lf 8560181037701221892104) (lf 3539273) (lf 3539273)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 127550328897548) (lf 2617319431)) (node (lf 10920940888539839889416) (lf 684626310882066448) (lf 1044942872938086468) (lf 10920940888539839889416)) (node (lf 1974417) (lf 136347495596072) (lf 1974417) (lf 1974417)) (node (lf 66528440393785) (lf 882810541465698342) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11745222795) (lf 927831143637172248) (lf 909808494763917332) (lf 11745222795)) (node (lf 16443187381) (lf 9150449830861283524624) (lf 16443187381) (lf 16443187381)) (node (lf 68725718556749) (lf 981883680853753908) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067569) (lf 1098987173548294214) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691175943) (lf 136352529055784) (lf 115454895603748) (lf 3691175943)) (node (lf 11585104751532957909018) (lf 8855301930079440338968) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16577781927) (lf 1135019264605585484) (lf 16577781927) (lf 16577781927)) (node (lf 3522857) (lf 891787497707962376) (lf 3522857) (lf 3522857))) (node (node (lf 221207) (lf 918841539252813888) (lf 828760194145517618) (lf 221207)) (node (lf 98531217821735768159698950) (lf 9150503880653881835548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657395039200706664) (lf 105015306240012) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3227987) (lf 1098953083654602760) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122313) (lf 734170311808974864) (lf 81371108507668) (lf 1122313)) (node (lf 131403384938639) (lf 6641530507245635469328) (lf 945866978596896842) (lf 131403384938639)) (node (lf 51132995625029) (lf 9297969756748374245422) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641238713) (lf 108864469516330) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1187977) (lf 783715955829489692) (lf 882796790993436708) (lf 1187977)) (node (lf 135801968418983) (lf 9150548910053085855760) (lf 135801968418983) (lf 135801968418983)) (node (lf 942187) (lf 9298023804341949300790) (lf 942187) (lf 942187)) (node (lf 3408135) (lf 115455969452114) (lf 3408135) (lf 3408135))) (node (node (lf 18143619751945) (lf 1080959579020197934) (lf 9002812839971183280166) (lf 18143619751945)) (node (lf 12953493661) (lf 1080947480969510936) (lf 12953493661) (lf 12953493661)) (node (lf 1117024664621465828) (lf 9150548944137946316878) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408183) (lf 882780298319052808) (lf 3408183) (lf 3408183))) (node (node (lf 2214830097) (lf 1135014321366990912) (lf 9002956961756329164850) (lf 2214830097)) (node (lf 50033081294923) (lf 1116988373152940072) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577880275) (lf 7248535564) (lf 16577880275) (lf 16577880275)) (node (lf 3244381) (lf 97859890610188) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 882806686598234124) (lf 1335429)) (node (lf 56628003282983) (lf 1135020368882270286) (lf 909828287046959160) (lf 56628003282983)) (node (lf 51132458688525) (lf 918836583665713192) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104933028083) (lf 1044916484390510612) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033271307) (lf 89619862028304) (lf 7305712375291212873748) (lf 5033271307)) (node (lf 92487031301390908245950482) (lf 6715398548333900709904) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650887) (lf 7527091336166825705524) (lf 16577650887) (lf 16577650887)) (node (lf 68727732019293) (lf 101161445851192) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 29139004465171) (lf 1134996726765027356) (lf 1044932977064558628) (lf 29139004465171)) (node (lf 35737953542169) (lf 918817891967893528) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852597349) (lf 9150503900445091135552) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 801715503818178568) (lf 3424537) (lf 3424537))) (node (node (lf 3959660571) (lf 1080971125033140276) (lf 9003056034351061729318) (lf 3959660571)) (node (lf 1441187619047669792) (lf 7600842270470639566876) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 13429734148749317144652) (lf 860268901815189512) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3227973) (lf 828737105475076104) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 108857825738764) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1080983768276009050) (lf 891820485607211076) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 963882476215304232) (lf 16040714443) (lf 16040714443)) (node (lf 7986667575) (lf 12818546724) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887797112474236461060) (lf 783715955561054232) (lf 7748515297854340235284) (lf 9887797112474236461060)) (node (lf 64325255864357) (lf 9150395787665754980368) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407790235) (lf 918833285667848244) (lf 138003407790235) (lf 138003407790235)) (node (lf 974959) (lf 107759388057668) (lf 974959) (lf 974959))) (node (node (lf 99516339658901) (lf 112155286855720) (lf 107759387836452) (lf 99516339658901)) (node (lf 136902151184567) (lf 9150395792063801491480) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047274535) (lf 9298239982621621616704) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 7305577260705321746440) (lf 3178789) (lf 3178789))) (node (node (lf 51129237020685) (lf 1135007172595253302) (lf 108857825738794) (lf 51129237020685)) (node (lf 97926681115943859833552900) (lf 7527136358968959959068) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911055) (lf 74773166784520) (lf 16040911055) (lf 16040911055)) (node (lf 3260747) (lf 8560199052099731406856) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 1099005860212703244) (lf 4765048839)) (node (lf 58827831894059) (lf 6862873421732043227152) (lf 909835982554611782) (lf 58827831894059)) (node (lf 63228026183699) (lf 1135024762163740712) (lf 63228026183699) (lf 63228026183699)) (node (lf 13872528070710259515496) (lf 945860936248999974) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13892968591) (lf 963877532842246168) (lf 8560235087493820203028) (lf 13892968591)) (node (lf 1499191) (lf 7896125277042280857616) (lf 1499191) (lf 1499191)) (node (lf 12839492372788973043788) (lf 8855401024664405458996) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 8657969217) (lf 111063492952138) (lf 8657969217) (lf 8657969217))) (node (node (lf 10268893319) (lf 810743601377476654) (lf 127550328897572) (lf 10268893319)) (node (lf 16845856923) (lf 918817892505059352) (lf 16845856923) (lf 16845856923)) (node (lf 66528037642343) (lf 9298122895628379537484) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326251) (lf 1044909887320260616) (lf 3326251) (lf 3326251))) (node (node (lf 778263) (lf 927848738507571264) (lf 7305793456577180106802) (lf 778263)) (node (lf 1035941177349128326) (lf 1080949679992766492) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974505) (lf 107758515421196) (lf 1974505) (lf 1974505)) (node (lf 3424597) (lf 801722100888010764) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541666164743) (lf 878287698908119056) (lf 6789149498030877360148) (lf 22541666164743)) (node (lf 1974447) (lf 702640712344371216) (lf 1044946171204436042) (lf 1974447)) (node (lf 46734814781461) (lf 7600977388355065577518) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 127550328922154) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 819744752848519196) (lf 1044926379994693668) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 9298239956233342550032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 9298077847537477845046) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 127550328922204) (lf 3244301) (lf 3244301))) (node (node (lf 10330320810210796666888) (lf 1135014320159031342) (lf 828753597075750950) (lf 10330320810210796666888)) (node (lf 16980123805) (lf 9298275989428408090648) (lf 16980123805) (lf 16980123805)) (node (lf 136355549880550) (lf 9298239990318203011150) (lf 136355549880550) (lf 136355549880550)) (node (lf 3277113) (lf 1044909887320309768) (lf 3277113) (lf 3277113))) (node (node (lf 4362346513) (lf 963882483530252364) (lf 1098976173398786098) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 864790088797028392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16309182643) (lf 81370236092436) (lf 16309182643) (lf 16309182643)) (node (lf 3318163) (lf 111055640756236) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 101161244229644) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 131948912214083) (lf 945857084065988664) (lf 88858040197222780681601030)) (node (lf 59928551661581) (lf 1080966172666970152) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028021) (lf 12818137124) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13624270987) (lf 981874338628845584) (lf 801722104780570644) (lf 13624270987)) (node (lf 8929061901273753084066) (lf 783705505637187600) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761433) (lf 9297978767246163886132) (lf 1761433) (lf 1761433)) (node (lf 14020102025499227619436) (lf 1098979471933562936) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 46730922074117) (lf 98966985670696) (lf 891813885987192868) (lf 46730922074117)) (node (lf 66524279119897) (lf 1080947480969150488) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315693637) (lf 8855365002464456196160) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 909801896485683208) (lf 3375389) (lf 3375389))) (node (node (lf 10537361547) (lf 864791194952532022) (lf 882806686598234154) (lf 10537361547)) (node (lf 1581241) (lf 9297942725255005323292) (lf 1581241) (lf 1581241)) (node (lf 1957999) (lf 860278797419986952) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 7748515291257270468616) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 945866977925742604) (lf 2483200005)) (node (lf 31338833174537) (lf 1135026965952036954) (lf 909834884116725828) (lf 31338833174537)) (node (lf 16040714383) (lf 1135019264605519912) (lf 16040714383) (lf 16040714383)) (node (lf 16712130743) (lf 7248273444) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 878300893584719896) (lf 9002893894868871446548) (lf 3154255887)) (node (lf 11363716797751741415444) (lf 7600878292670588829712) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 137453651968154) (lf 9150503893848021368884) (lf 137453651968154) (lf 137453651968154)) (node (lf 2056439) (lf 909835982755938374) (lf 2056439) (lf 2056439))) (node (node (lf 702645114753925252) (lf 10939433000) (lf 108857825738788) (lf 702645114753925252)) (node (lf 864792845495992472) (lf 819738700702728216) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6912794663) (lf 8043708269816829296716) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 8559955857719852957704) (lf 3309861) (lf 3309861))) (node (node (lf 10478164980977407000588) (lf 927848738104918074) (lf 115454895603754) (lf 10478164980977407000588)) (node (lf 1026932878448541828) (lf 8855301932278463594524) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1974385) (lf 1098983321566609416) (lf 1974385) (lf 1974385)) (node (lf 3391821) (lf 8560235080896750436360) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208302727) (lf 95668450910254) (lf 801722100888141844) (lf 11208302727)) (node (lf 1433647) (lf 684626313834856464) (lf 945864780647383110) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1135039055815114792) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259417144) (lf 1044926379995160614) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 18143082815497) (lf 1116982327987077144) (lf 81371108966420) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 927820693713305616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 9150666023434607001652) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 111057922941002) (lf 3219847) (lf 3219847))) (node (node (lf 14429642899) (lf 864786796906020910) (lf 1099005860212703268) (lf 14429642899)) (node (lf 12953542813) (lf 9150503878454858579992) (lf 12953542813) (lf 12953542813)) (node (lf 7047258153) (lf 9298276018015710412876) (lf 7047258153) (lf 7047258153)) (node (lf 3457327) (lf 6789149491433807593480) (lf 3457327) (lf 3457327))) (node (node (lf 1269911) (lf 963877535526600768) (lf 9002893911361545863218) (lf 1269911)) (node (lf 4765294601) (lf 9150548916650155622428) (lf 4765294601) (lf 4765294601)) (node (lf 7852679219) (lf 111057050353676) (lf 7852679219) (lf 7852679219)) (node (lf 3473751) (lf 909808493555515404) (lf 3473751) (lf 3473751)))) (node (node (node (lf 2751602697) (lf 810737552788455440) (lf 747678909252026388) (lf 2751602697)) (node (lf 1581201) (lf 810727101253877776) (lf 9003056054142271029322) (lf 1581201)) (node (lf 64327672045589) (lf 9298077843139431333934) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332411) (lf 909832140035276850) (lf 8255332411) (lf 8255332411))) (node (node (lf 10134659219) (lf 878307490923020316) (lf 101158828195876) (lf 10134659219)) (node (lf 1515577) (lf 7084252369413516525592) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 9150666024534118629430) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 134153237332060) (lf 3375377) (lf 3375377))) (node (node (lf 10330428900450345582600) (lf 864790095440904244) (lf 7453367402570055188518) (lf 10330428900450345582600)) (node (lf 2072733) (lf 864776894657396764) (lf 2072733) (lf 2072733)) (node (lf 7315742795) (lf 1080983764853276756) (lf 7315742795) (lf 7315742795)) (node (lf 3473723) (lf 7231925392399170682888) (lf 3473723) (lf 3473723))) (node (node (lf 352291) (lf 1117004870861127756) (lf 882806688208945208) (lf 352291)) (node (lf 120410282221707) (lf 963869282075574312) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727597867109) (lf 860288693830090772) (lf 68727597867109) (lf 68727597867109)) (node (lf 3260771) (lf 7248052236) (lf 3260771) (lf 3260771)))))))
set_option maxRecDepth 524288 in
private def p38592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf4a1eac3ad07a9101e1d7840688130ebc204446b876211aa950c3af2541460619c9180a62b081498a52fb87224bea2cec2030b394ede02492b4a76b211442186a08e2f20d438b42338aa208ca396c72d03b94ece0e181eaa0f714043134749906a1d223bac7750fc31fe43f04771906a1dc24f5d07b13d54ec63878828a75f153c2a3867484df1b2c13781eaa75b034c067802ca757140c0109326a3030e4431f815905f111a61d88468a0f74eac83d848123014eae23c847520f14ea60f893a7832e06ea9d2c47924814e8e240847924854e860d480c903d51ca63c98728a73f066c340845509594de69bc913120c611cc89943c1808e0f029cec5470ae94e6e2d685ab0a214e661c8815905e920ce41a8832a72f4e5c9cc8b15061a2c429ccc3250626301a9cbc32706220c8c59d5395a72a22d41928930a72b0c9c19188c8a727349c69684551a614e462a38570a71f017c9c6c04501094e2e870924d08ee4a1a9c3c6bf0d4d11a62fb846899db33b49c349eba102463c23b918488d3043c234494f929e27ac19088e0a713077c0c747578f0a1d5a676cced06420c2c6084ced985e0c3c676538796862c841848b50a70b0414235538380320084042537fa6fa4dfa9c0c01d01094dfe02f8234a6fb153c2a586ca852f080414b537b876204142345379a6f241a4237906aa6f311f423b914ea6ef0ec423446f38fee1bca9bac93d11a20c844eb5373919a0c844e75371808a0624045536f85f605640b0808aa6db080c2a38230a58b17343acd2c50eb14dae05f8266a6d314f42f182db26cf13cc11286ed1005414636686030d4116e69b290448b6b16e42da8510a08b07fc04a825ca05340a4822902d08224142822d029208a103c81852bf812a106495f5045882a40a2820c437081540a68229041083640a29b2d2c30de94a96952936526ce32541928c9ca6cf0c2c1898cb2a6cb4a9459b8b2b061a2cb29b1c6cf0d414afe1d38585257e4d729b0c4170826492a9afc03d26b54d760ff809d04b94d6e28f83b68ea3107c28f8581074607fc04a803d04ba1d441db479b8fee1e6a9acc0f9007e0aec23c92e925c204a2387c7f70e1d4d5e16786710316023c3148377068d1c463c28710a6ab3ef47e484751f414d4e20d841d1e4d4d469a8847f08e63f0a9a8cfbd08f23f229a7c4ff0a021a429a6c4f709f21a42317c5510c5d4d2e09181baa69316941c580bf04c94d1e421884510314d16368839aa68714842c081ff012a083c12d9341a5861cda99fd3290d9519a633486caa67b027412d4763907a1d8a99dd33b048a08fc877533ba2e208ec88e5339a67214942909252a67344dc28e9138a66f043c23642df87120b7a119c20300d609ac119533585c618ba999c1a3033e1012998c787265f213c3ac4721908a1c8298dc63526354cb62e6932ba58a1f0a994c6850d061442993c203046518be101862ea64b16242038403004a1a2c288532383a2039a990c199095d4c7e2d285cca63b16941098266a6370e2410985a504ce075417053198d02066c1a75317871e1a3c36543bf80920efa98ac5f7021e0a82989c5e70a2218ec315530389e64c0c2cd53118566120407b812aa61f0c841878ce6907f146c10646f18e7220fc378530d901a1cea985c24904154c2634e84210b354c1e27d84f507ad4c162799303901620f43fd53018d3a11fc309420f83f600ec10752ff8afe165a97ec5810b2d4bd63cb880d905a20323a8d2f50ea11b9637288270c254bee323816505f14be60778088a5ef07ec10747b18f624bd641e8794a5e7006c0098088a5e31ec441e8736a5df148c0208481076d4bb62fa868f05454bae23c80f902554ba629282bb041d4b9e35080e925cb210c4228700a5c704ac970c73d0e1b205438652df8f6220f437a52dd836e108405b52db829a18cc0be92d98cbe4b5e38d87f910714b561c4814b0c6a0b840a3c65f0eda213c41741418d0e12f2047c147002a0502046c08f00220232969c56f25a3199c365459d8a8e0ba403382348b3316742738598a59f15fc20a859aa59b040407f81eaa5971d8c41e8824a59316ec22052a3840a0b2c951474782b20cc40c746ed8dda1d1a3d1c7f70f454ae695c8750a58f1af42e6884d258b213c40b479f907a1ec21e1c3ab07851b6e36d879ea56b0eac95a52c3907a1d421dec3ab077920161cf8346800b0014000858104b51f4637287d08dbf1b7c40247658dca1d923d0c6df0f414b063da882d0f9d4afe1fb86e90ea94af62cd92bb8f624ae641e880aa56f1b3c2e64745907e1d1295ac52d07854ace2eb85728f73040c0a246e98dd21ee23a9c745107e1d4a958c3ab07814abe7f9852b1ff91d0e41e87428e0b04140a24163903e1c120afc15f02c600b2956c16102ba00b20abc15702aa00b2955c1a309794aa605f80e88c5f01ac11a41d983b2074433e83510d461de44278840873b0e141ce46298c5e13e431452a7a54e0c64180831518214a9e9538ced060630ba953c307063a301a952d2a5254e0c7c1838b3aa54f4a94676830516a14a9618c8301062e2d0a951c1030bda0a82950c19f034610228fdd2a1242e107c8fd52a18832104c901529f88f611bc910420b83f6082a94ec45513ed4a6e031806703d54a6694b9299006200d47e85299a52e3cac01d8f10a52f00cc01c803f1e25) (ReplayFast.packedGroup 6 0x337c2b28375196607c436b93ed0f1e1e1c3c687070ef220742e4931f0b9a31b43598369194a065c1a8934304ea4f8455b45c98b9e1ab42e44819997e300c66f856519c6164436785cf1032209c411879127de2eac1b98cb327d607dc59b8ab6a7df337c67185910d9e1354351867d194a4fb41ae8cb2a7db07c49f5c6d707394fa635186b30b954f96226844b08862adc66f8cc900fe07dc36b93df81824f061ce80e926571c1c3c74191a6560dfc0c84b378dae112466493c10b46208441187c90f220e740e581f508662cdc1e2849f19b14f462948574a79f20742e64cd3832e06f20c8cbab18064f3c0c8849f19a633642688cbf089a2adc0f7807f27ca4f149e84191a656300c9ef8ab703de127c03f8cd319b24f4437f87010f861c843df93e5197e02ac1da81bd084606440cc83ed19ba4f9e34384bea7cb110c2258cc919be03049f1c5a3078a10ca9f0c07f01d54f7e9958c03089e337c1ba8cb303e21b5c9e0839d27bb1e4441153cf97564cac6018b3727ba4f7c55b807b03da4f440b1878d268e4f3a9efc44d197e134466953dd966e300c04093dd011a3d529eecc03010203bc7aa53cf86ea32ca9e5c1bb0e2b1c8438a534786420e5a995d3472796338c60193cf093e334c66c84cf197e112c226844319be2adc66486cf0aca4caa9e7cc03166e02049e7808d166e300c1b98cb3068e0c847a553d78e361e3a995c5a301820f142e6932b08654f3e2268cbf099e334a9a3d3cb279e300c9eb934719654d860c181eaa68f0d9c6528ce30cfa1b449a38ab700fe07dc1ce878f0f5a3d5424f818919b2334c0e2885726c14d1e9a38ce2a7b70f141f45347889a4d1c65f53d980ba02229ebcc03166e4f3c6598347064244929e7c37327972eac6718c03279632cc36881f1073a1e3c3c68707103a4f3c9e093d1156d4f560cc867b27a7115425653d181d203ac06080ab1992110c65f53cf80fe4f0455b53cd8aca168c2e653cb9806338c5d593c984fe2adc0f7807f04e60a046368cdf017e1b3c2b2931f278f4d1407453c58f861bfa9e1c0ef01194f06141827519be31b42b2931ea73f16a4133539581d24d142e6537f82c61c929b7c7d10f314dae33d84aca68f113c2248cdf19921b3c2b285910b4617149a386a2a6d31d5c39953618346337202ec05b00ba07aa9afc6e70e614d6e0ea80e8a6474c8c0de535983ba20029a2c70910454cf600d8084a64b19ec4165321818203a298dc10f0bee0a8a988c011003a0512984c6a10a3a1a8a137c39304dd41061d79040a6030e449b752e983fa4da296ec20326fd4b56188931aa55300e496e4ced86264b524a7c51d2601216628e930890af137c9cf485588324d82429c41f26bd21469ca894e909f0e2c9b54845a72e33b2421c385268920fe0fd9358907b0e8c9ad48358b0a4cf2416c4df2641207e01f92e88ff307ec41f47f7875e4c923f4c0412621081e0fd820684cb0e2c132425983fe096212ec1ff04b9096e0ff825a87f70e9c1fd479383ee4aa2170c38905c108960fe8224844307f4110422383fa088a10fc1fd043d089e0fe822684cf0e2c13343f7874e0fda106c1fb041908260fd82088533080414c439b870a0e6a1ccc38507310e5e1c28396876f0e8c1db445d875211721e7c3a5079d11661d4845888b70ea422d44af89be12ba218c4e308611cae3c9872a8f231e4c3c847838f261e0a3a7c7930e9d1c763c9871c8e131e4c38441dd8ff207723ecc7f90fb11c9e3fc87268f831fe43e047c98ff21f223d6c7f90fd11c1e3fc87068f0b1fe43d6471b8ff21c6a007c785001d1d063c287408dfb1e1437e47698f0a1da2373c7f70dcd1fce3fb87f28df71fdc37d47d38fee1f4a40ec81f10391eae40f87aa8ebf207c3af474b903e1d2a3ebc8350fad1dae41a876a8fbb20d43ee47a9906a1ea2413c84510851f9e42287e68f7f21143df477b908a1dea3fec84f0ff91bae42786ea8fcb213c3f247db909e1f6a3e1c84f0f851de642787788edb213c3b64815902a209a3f8c8150fe11dde40a87768fdf20b43f747b5905a1ed237bc82d0ded1cd641e87348db320f436c47cd907a1f3235ec8550d79213642c86bc9007214435e480190ae1af23ffc8530d791ff642686bc89e71ffc27947fb8ffa13ca39ac7fb09e51cce40184f28e63200427941dd8e660772397c73103b91cae39a81dc8ddf1cbc0ee46eb8e56077202cc6ef00b1003e375800e8dcf1b9c00746e38dc6003a370c6e1001d1b7636e800e8db31b64007434f870e0d3a1a8c38706a112b626f84ac891b1384246448b89c2122a247c4e1091d10be271842e8867138c21943f5874e0fd21fcc3a707f10fce1d383f288bf0ea422f43c187560f029c2c3b127094cd62a89334a6bb16149ae5333875e4cca99bc5f7266d4bbe1d192eea77f148410753bd80c24c1a976c20525d94c661c39318877f0eac1df53bb8a564ac29dcc049077909c61c9827087770eac1dd440b875e102a202c3af0809100e1d7840285ef0e4417b42fb87220bea17ec39105f911961d8846486b70e3c1ad4235840608d2118c203046108de1018236853b081414e42a1840a0a82236c3b108d9119e1d88466845f080c11743d9875a0f6217ac39105e90be61c882f8854b0814152429f840a0a7a151c20505450f6e1d683da87af0eb41eb43d3875a)) (q (ReplayFast.packedGroup 6 0x2c52a87c12927621842a86c5ed053d542e206841f077e393aa84c0950169541e37b873aaa0b0e441c6818b0ce20d0aa81c5610321540609492e10ff153fe01f812925c20832a7ec49126f5538624894df8a8a0f62649c10502851dd61c78391071a1dd470e8c931c960a7c98a948529be17b472b8df9192a2fcc731883f02d20c84a7e4c939c3a1dd41c8838d1926398c1588c9517e6538472682450642091c6cf8b2b1cba0624a7a8c991bf2120472754e187221dd41c68e1d1926398c1588bf3067e0d0433994e0a9f3205439e54e19cba09240c68d9e99273874a708e1d0eea0e441c68bf3192614a472e8247049239346cf818d067d324e1c887750726318c1c78c931c3a53e46e58e611c9200ec9df825704aa1cfc39d86fb101a53fc206841f0776393aa7fc38f071a166c05a8693035e0e02a7ec33f1c9953eea738340a9f33874a7bc5211cc153b629683c0a9d3177c30854e38c2220ac3a092f68eeb0e441c694ed067e0bfc70e94e929c619cc0c684a11cba367c12483e117fe18dc0a994bb0eea123aa7ac52b078153ce1c9838d01de53c62eb8286a9df17ac9c254eda9c60e3472694eb094653a2a75d4eb06120c3c59654eb961e0c2c5fb54e9a9c60e441c6819106823934186831117ed539e1c886c7071a19d4a72c18b067d538e70e94e1a9be392c1c8838d05520ac47268e630ce20d02a6fc38f07220a7ca4285ed1bf2398c15d8e1ca9bb0e441c994db80be08baa6cc5a50b95535e1c3867d0ff953563b68786a9a71b5c65fc1f7197d277ea09820a93b70ec44e789d713be278c4ed845507de130c937543b8bea50eaa68c67d0d45533e01f8206a99b18cc32b54cb8db21c2c094543d818e50f2a64c1d1095d531e378820ca98b06ac34784bca9874cac1cd54c1832e52fe33e834ea97b191417e54bb8c6e054c17054b98ee21df2636c4d518d952de3a08732a96b168c2e54725903a1c92a59c63505c152c62b08c608937059424d54af8c66196a93cd02910aa48ec20f92788213043408481eaa95b13341fc54ab8cf613149b154a983ea1b4418b839aa94f1b4433d84c9284552961c781a103d5528e03e9454a903054ca4054a18092050aa4fc351293b1dec3c4549b820617c4151544b8332131c9a545798ffa512a2bbc57709ea15e2991c1ef0e0e1c9c991544da89a039aa23c1ef023601f4a23817ea92352440d3829ca933013c112549780fa05f2a48d31529220a7aa4ac11b03da06eaa49c67b0d4551dea3b81baa5db0a8c97685f7097952462fa84bca91f1afc97682f8a91b057417a548b85ea19041515489800e02d2a43c28b26315216081829ca9070ec41d784baa90318dc16f547f82c606cc071547d803a04f2a3dc60b02464382a0ed41d0f8d1cae39587caa8f34f14074537f81d24dfc0dd54778e4e1e02636c1970cfa31b40de46ef8e2e1bbaa3ac18b011d51ce027853726bd50ce21984310a6a50cc1fc5471816251be37e879ca8db01fc2b28252a8031b9c3aa4117822e5002a35c04500ba00b2a34c0470779519e38b878b0735519627b85070c55518e294862aa8c320742e4545f83e601ec074545d873a06f4a2dc7270f1d516606080e6a8af16fc14347658eca1b8aa2ac14b02f9514e38487aea8a317ac9bd544f8aca01fc2e4934501d551360b1872e8f8b1f9c3e2544b902e172aa24c56500fe4e52a23d41701d15116296862aa887166ca20c6fd102550fe1f7943d8b5210c2a1dc5f10d9550e62d48264a86f1b7c39c5435a5421102a19c6e90e6150c601e80b4a85f1b6439b92f687d31ea41f4542d817e039aa15c6c504e150a60cb867d06a1509e29692b0a84b1b44a11c39d0d4650864138788a83f04d4097802ca83b1f74247541b80fa03a2a0cc11302ed327636b8c9ca82f1c5c381541583a232faa09c7410f39504699786fea81f07940c7540d8d02502e1f784aea8130e6ca03d3d702f950160638432a8071a3c2605401832606ea671c63702a6123a66ec15905f13366060843307c21732664c0bf197f0e7499580e69967169464ed3ed27ba172a38fc7e50e3d31b635187298e52212a601c07f26412eae0cd84ae956f056417d45cf80be4c9a0c8c5cf180606445d58ce31966112c2278447197e2adc664807f03ee030407486ff02c64cbc3e1878d072e0e7418482390d5a3274427843108660e4463683ef078a16c466e8cd90d0e191c3654ce386ea2eae5d58ce2a7ff151c99353c1831a02325d5c5cf1806113c2238ab7199201fc0608bab19661b440fb93c0994b4cac1ce4bab9806173c2258cbf089e2adc2238cc9018232941b98baa994b01fc26a81ef0156038c38081630e421e340de8197194a0d7465993fd8da20e729fdc71502ed4fe60d184bea7ef168c21853f580fe03a29f7c55107b14f7e03f93dea7cb066426693c98cf612ba66fc7ad1091173e60185cf2792337c1bb93e51965337e66f8c0327922eac9f78cb327da1e3440e878f0e0e1b5c0f886930b9e10340c8844d156e159403f85cd0b9203ac2bd93f38a424efc9f8d30d0b354fbe1ba93c98b9e300c9e493e506e632ca9e4cbab1806337c2e78ce30d9e4f2465993ed0f1a20742b285cd0b46110c66453e183aa05d29e4cce32792300a59bc1ab0d1e12fa40cc11d03751fae0bb871d0fd5173e0c888190b9e0dfc5d545cf9806) (q (ReplayFast.packedGroup 6 0x1b6438552c18952117c96083f8aae310d4228556f8e86088aaa1c38f0722550a04dc2890136149c292954505923ae2ab4c50109f215d21f8c3b725ea165a04dd2ef1b86026c6ea83f10eea010c11c82b5041a1cfc39e88150e1e54941c8838d1bd2378407c8477025205a4ab48df10bba4e5c308556982d2559e1c8838d0cda211204dcdd525de0fc46e18775008654940fe8d8f1bc2374caa38df10576026c40f5547871e0e442f682c5053d026e2ee847901f20ea43ba81fd07061cdc39f873d0f9a1c3c40a845d08be4bac09486110c2618cc0a6867b099a06640f686cd0cbe4b6c41c804f0f5a077436c809b095d546e027817301054bbe1c7839125dd539614185729d2311d474843f1871e0e441f892ef858e5212962c4750c210fc66e18dd500860e8c3ba8537047a549496287f90e6e1cfc3cd94e509024bbc1f183dd0f9a1dd40fe8de11b26376407c85dd00c21cd422e845f09120fc41ea84351bb953960218775047a1fe439f870f2a4a0e3c1c88de11be203e423b85ed07c604a41528d9302d2005400e8e56a58b0e3c1c882a705760a7c2f68df09d430e4c1c682869c93160442c4df989520fe26d5d30d0b2d1dd63ba8dab07220e4cab34daf802213d49584dab8eea36bc6d58e490eea37e47504daf9b5e39263ba94dd2a363c0ca8d956b2ad237a42908db9006a392420687751cea4b149df95471d0a53941578e14a9cb546cab48db9006a1484724840d2ad64b141058391048a3a641c693bf054e5392962c0950e6e1cfc39d92c30df6203412d80b10b2e166c2d286cf258a213aab5c5811ce92046ab58810aadb017caaa556b8df654faab4c7752a3638ec6fc8e2b29ba0f846cd4ea187c23a82ab3c23109ea08bc00892b0aacb1d5437d95089b5f36bc3ba5563807e4d8c6cb55618bd64dda724c7751b963922aafc66d0add557607b80f91c465494719555b812a39aaa9ec2b704194d762c2936926b93ac6758851b0a32389a758ceb10a4e38ea724ce492a7a1dd2aacc0fd0db1555ea928ee4aaab01140c48086aaa70c2467d54eba9d62fcaaa8c6550321553e32592a506863a2aaa6c0951c39552e008801d028553ee1c8838d29f5552632a8209286f50dc2b44daf87c636baaa3c38f07220e4c117801d054a14041185545871e0e4475c950d1cf5550e2f682c9053d54f66fc953d1d623b24a6e83df1b7155060a2837f0c5954fe04a80b0aa7b54f46d78daba9ba36aa6d7cdf907ba53746d7553d9bf20f841f18ea09c931dd41c883931c9213d4118553b806a0ac43fc5539a9f2253aa9bc5810e69546e6e58774aa0300441e154ad87220e344225363806a00cc6fa52e58db21cdc1064e6389fe101a724ce490ee9398629282b104191bc6378820a9cb3138c06381dc9ca703dc15795009c9f10a406d85bf08a139362928f089c971cdc39f86d90e1e029c0954e4987220e4c1e18011045d3876373873e9bf30e441c9855100d608da6e5c39107264db26cfc03f056a05cca8047759c92393c72c8e1d1b9600ec3ba87370e7e1cec3cf86fb101a367c20684251cc2394c290951b259e025ca5680b49b3f39247278d9f277237e23bace1d1b961dd415393bf1cc1392672c92e51cb2367c6fc87751c9211ec9b14e499c3a010c2938d9f1bf239243ba82a7076e1e743cc8741102a083416682d31c9a398c1918e4b0c2154d69fe9533a8b606eaa98c09729ef1cfc37d80b4a6c70b4c7314e5781de021a6cfd3631b3e398c23f8e589b3f4d8c72b8e1d007e1dd41538d9f1cb211f4727852d078253dc39f870f024a06dc6e5552d8922547603083d8aa2302742c283f89b3f1dd41678d9eaa17025c05a4d9fa6c639340b98d9f29da393c23e8e58a6c7396470e81fb26c6398c40f93631cc6392c3ba82a70e7a2054a8e53639cae387401f8775054e4d8c6cf94f70e7e1c3c09481732a1553de6cf8e1d007e53dc70e8775054e0834122950b859e39329b1ce1d007e1dd415394ed1c9e149c9b1873f25ed4d8e70e8527007e1e6c1db92e58836398272ec3a50a6a1cd2724ce491c9e3874a858e5d0a361dd4153952d007e4bdc39f870f1cae4d8c0958e5908fe4b9473153639b9654b40db8e58a5cb0b3c29683c12a2139266e58e1d2a16397428d8775054e54b401f92f70e76203439f879b0df61cdc9618e5703f60e8c72480950dce3984a8d934310a6107c82280c5090211f42cd95090b2e02c433e81b507c603a49729362aa5b1dd46fc82cd2a5954be39e88150c1954b63ba82d31c3a542c72e8e4d048e1b1c1c68e630cea19546175511aa16397470e8d9f0492044c0f3838d1c9a063ca88550b9c3a53dc3ba837b2a16398ca95c5290cda18942808574aa1738743ba82a72a1600fc97b873d102a392c72c951d929e3982725c5df2a3a392a72bc0f901ee395ca928e4aaa5314ac1dd552782d20d12a92c38f0722548e08785f7054954862958047078554761c783910bb21774152810f1cad542e6e58df90eea3984a8d8e1d05a6398c29282c71c960a9c9df950b2a3a1cec34e880d0b2e39249df873f0df61cdc961803b2686411404a95090696169405881ef109e06ec3938760aa3f01249dd551daa3638743ba82a7277e542c9f8551b8b023922a8cc2072a2f541c058550b883e393c295950aaa2b0e4c1c694f0aa27205c2e6551182e6) (ReplayFast.packedGroup 6 0x447c8a1913b05c61064878910113e614dc9ae46ed86920b5c3ab86ed1fea26241719129014e43fa4c4c34921f243a4053c581208901e622e848907b244fa007c4f50a261d142ee80f90752029c412882910561f34387845d25d604a4244817307b20f8403c911f0582003a053c4f50a261d142ee80f90752184432a8d9f0faa1c449758129036e01e400782c12249003e65b8989014e003a6cfc5dd01f2117424483d91b3e0f848a14d9f929e0f8489f474581f20ea40fd82bb0492392a2aec5dd01f20ea42ae87451b3e4afe124820d229b1cdc39f873d0f9a1c3c40a94009b3f367c8a6824b04863fc47f591bb85c608d26cfc5dd01f21f546cf845ca29b0ea42ee874501f21c44376812902e63fc4ace82d705c63fac7fac53729311d1615382bb05720a847ff8ff105ae0b8c7f58fed03fa14dc121804f0b024d9a2aec55d05660aec7f7455d8bba03e41d48745048609247f58fef1ffe08d410082d7052e3fb43b187690b022094399855d0c21367e24483d907c23fd23a2c5dd01f20f843a2845d08be122425383d9081240d425490368e8b1f543e68741104a1fe43098fff0d3a3fea36ec0f909f2144c27a802f002a004436e90011e5209243a290150bca0abc10687370f9a117424483d907c240f23a2c0f9200209246cf90250e8a0b045fe474584920a9c15082d705c6402c29b804f044a4b9410546dd81f213e4289802f002a0ea48a691611f9e07ec1248d9f245a46ec8fb92bf054e0a8416b82e32332472429b804f012a08943a286dca57f45840fd8fcf1c97392c10651bb849203e401782af041a1cfc387812b036e4a4a8a6c0f909f2144c0178015229a3d6c8dd93bf0e7e1c3c09581b71f9146ee15382af1f1246ec1518f6b069208f4ad08f7aa3770a9c15a82a105c63e628c3c09708321b6403a80b0a29b13e427b851309ea00bc00a8011230e46ec20c914d2b2e0f848a251bb81f20ea44f983e1228a0f5c1ec8435085212248a680970afe0fdc3dd87b70e22003c3e8807908ba04a42f2911b054e10a4151834922164afc21a914ca30f03e40178015002600441d481fb0492082c6cf87370f3e1f3472582a7055e46ec003804f00a2461c1eb83d90852122422e845b09de129c204959b2b3310641fb5187a422479cacc9186ab3748648f5918d2b330b8c15051bb8f9a1d0c0178015002600441d486d9012a025cacc82a105ae0f848dd83d90912117422d84ed094e0894204918d05c64862accc013002247ac20484a708b612241ec92af87c2479a725c73f0e1e04a403c8e4b18690f1e27c8513005e00541d4959b01f20f1c94a915f20ae3f34957954d83f600bc00a82af056a56648fa922b05c6465c11d804f238e553410552af81f200bc9df873f0e1e04ac0db9290878f03e427b851309ea00bc00a801300220f1c8ae8fcb20aa0aecad185dd01f200bc009801108ba117c24484a707b21024934927d00a2025cacf43c78bba03e427c84f70a2613d41e392af1e4a569c22f84a70812410c254904eab4f0aecad1c7d50e221d0409480810419567e15d81fb0bba03e41d486d9001e1c2c41287d5280304a4308845d02d2568a1e3c0f9075256947ab83c7054e0acc15c9117224e0a8415182e3069243dc88381fd009e160404a940120890f1ead28f570bba03e41e3845d0f9a20944a79156878f56942ee80f9075212241ec914100a2569c4f983c72b3e117c25384092296025c2bf935eab3f1f543e68711104a04a430881692b3d569e2109156ab4b177407c81fb057620fc40f81690e6e1cf43e6881508ba1844ad1c4892b3f192c252559ba1c643948368f3f1fca567c15382b1056e566c84e90ad05460b8c1a4907d211a08ecad0c58104164d04822559f8bba4efc39e88150c261a7486e559d85820a82acdc2a705620a8484e5599854e0abc15091f48937191c24d559789ee13d421a83d72b2b006c203559380864bda95ec0970afe106495e83f6ab2300ec01a8f1aaa0b1dd41c8838d047a08ec19f8341030e19bc6dc4e539b9e394c15382a92a0a374aac6d36f076d394e6f282d30a4e010c3ba8dcd1ca637842f5950529fa374c6ec82d9047214fc02b820d044a4b963a287389ca711bc07e92e49b1f561432d47238e46375267ec5250bbe0834672c2970ec61cda391cdc70136373c6e187231b992ece16786288e4703dc1578d8f0a4e010c1d1877503fa0e4c1c6959125ca2ecc6e982cf1be2177c391823d0a6e394c10687370e7e1cf43b187350e1e1e6c40a829902560edc309825703da1354ac68c7497671dd40fe838f07060e441c9838d05b208e46728c7119d208341a5826104aa0de41bd873f0dce2ecc67e805503e24ff43758786a5cb1dd41c783910726326465192e518d1564623e8de4ab1f07c4a2e558d852e0a6416c834b0fd306f4a2d88428e47149c021877503fa207c2ef80f70e6e1cfc39e87630e1e1e6c40a829705321fa409483b70c26184416c82db069607b426a86cd037a197c4198722a5cb09542938043074607f4109821b25c9562e07e958aaafb1514abe558b8bca117aac4c2d90659561e3388628ab0b1e4441d55838daa196cac0c83b0f220e6aabfc6d5073555f621a83d28133106c41e405383fa0264029800eaaf70b34a82557989ee141c312557785a618a2abac2d30289026e04d8dc6aae7)))) (q (q (ReplayFast.packedGroup 6 0xc9c96d53678a621cd299bc52d2633012495852e38dca1e62960c413076d4afe1db94132b25461e283846ca29b0d241c051438bda0a8a4efc04313be0eda89fc41d076d44ee0818142a2274ec43095101818e50e2867c2fb053d419e36b85a303ee3f76725839a9e731bdc3704e4f8dae0e62725d3cf0f19390ea1086a09c7f017c0454df9820a119a6cfc3b1266d27ce15d820c931301841ea484789aa02ac0f786cf282a5172414c633029a1b54192839b0f161c5c3ee883302fa209624783e10cbd1f56368867b28450fc628f83f08ecf01ac9f743cd82124dda10ec447080d054604b84171bf1016639a809503fe4b0c822825b07521f3436c845f08ba0544062821d079a4c643bd80588ddb1bb415882b31e551bb679882bb1e911566277845e8797011c22983cb26a2011c3768f5b079603e4326840d005e00542ac85d90bca3e247e78fc9036e1d9c3a286f5054e4b0c1518349014e3dea3e9c70d0df11dbe07c81b70952542422f87cd0de9156602386ed1eb607ec1e5864d081a00bc00883a91f9e3f2429087670dea1bec961873f04163dec2c0809504b61cd412f82170a6215623b3c1b72a123dea3a2d2e3277d1c460db8f548ddb0f2c023802f0dda3d6429282bb08f2177407c914d0ab51bb638883cb0dda0f2c23c85dd01f2193420680471eaa10947a8809725811c461e580470c9a1bb42bf84251ea11bb628e86e388f256921e5c049008e3d0c3268f3d08e20f2c7a046dd8fa61d9a1e5c04700923cac2ee852503f6103400883a9084a3ce479e80970afe1a7442c84a92606202c29883ca8c9b014c1dd43cb87521e7c3e6873507f6116421483cb09120f6c79b455d8d0e12e22adc1fb103d014e0238049005e004c1d984530a5a0ee4295800f00a60f249a84559a64e3daa1e4c013005e014c1e4847908e6414a1e4c013005e014c239847922b6004c0178053079211e423992928793004c017805308e611e41e485130ab20924017820b0e76203439f86fb0e6e1e7c93d80798afe10640ec807907ed15661f0847908e6565c9334533885207621e4c0f909f2144c27a83a9252a457c82b8fcd2a9a0f221fbc097083202c21e4d3bf0e6e07ec07c802f07520f248cb804f0db202548e343c980224c9c12f9343238d014e02990e508e24372029c0531e8611c479e4299830a07aa029c4f70a26014c14c83c909ee0fdc23890ce88af068c26043f7880e0f84238843521890a6614c90e7078f11c486f4299853241c4238906a853310642bf80970492082c39b873f0e761e7c37d880d03b202c403cce4f0b2d014e7f484711fc5003e27b851309ea00bc00a801300220ea41e3800f00a601e47f38fd11fd207ec2ee82990e6e1f341fb8fdf0afe1cd429a8fdd07b2122422c84a91fc50fde20484a708b20f8424483d91fb90a661248513041501e627b851309ea0a64873906f00f20f848644079849217741eb83d90852122410583f70e6e43443e6807908110fde04b824904161cdc3cf83f7082e437a1fbc3f50952437a14cc4f70a2613d41d4829920e217741f0906507ae0f64acb842920ce15fc20c81d913e61ba4398855b06a312746a6429985320d441e4d0d3080e10d41f090ca86a30924105873b101a1cfc37d87370f3e07ec1d480970afe10648c383c908ae0fe214cc24904161cec406873703f60ea42ee829906a20f262bf84190e6a15642cb4351849230d421090ce85331774124820b0e7e1fcc39b87cd0812129c22c848907b20f84862869d0842135a0ecc0970afe566203cc4a708b1014e28983a91e823cac7a18f110bba014c9df873d102a184c34e8f3c80a707ec27c8513054e0ac415b8f311e660a8415182e306923cb479785370b024da4053400f89f213dc28984f5005e0054009801101f21b742ee800f2b4a3d6478980530faa1f343ab882500f20a9c1598f4905460d240538f4680f33d642ee894f1ea9014e1d4845d08be122425383d908123d3c7a88535012e15fc20c89f307924d7a007c5dd01f213e427b851309ea1574007805305764afa029c5dd01f2144c27a805305320acc0ec870f0fa64bac0db83e100f10a6627b84f506a21f3c3da83f70832444c203843505310fde27a83e122220f5cacb84292226025c2bf83f686a3117424483d905330f8488841d99052076438587cd1b3d076641485dd0c22193432a864b00a6184c34a894f01f20ea49758129036205a40b583510fa244543b38201052e076414c435188ba122425241d983b214dc2798581220907663aa82e10ede1dcc3bd875f06a2160404a84f304b61b8c29980c504cd014e2ee80f90752390c71f911905661bb414b82990e8a20a430986110d9a19f43268d9f0faa1c449758129036a06c40db816b0d46211c424877103ba0764029865505c11d1638792eb036e4562376c7670ec61f4c4128d9e801f144c27a8745001e092c12186ed225246ec87c46ed8486092c2ee80f909f213dc28984f51c960f8437682a313120b8c993911f04be0f64acb90ff091244840ff883508ba1f4c3aa4e4b89f213d4150823513130b0487646ed8486092c1f083a90dda1d543e9845d08be122425383d90812392a376c349014e262417190fe801f13d428987450bba03e427c84f70752003c15382b905420a8c37687d508ba117c24484a707b210241f08e4b8692) (q (ReplayFast.packedGroup 6 0x50f2b57d4d70f0d5ab617c82f702c24c9a6c7c3252952180c6c7472989a61ca29a5c19726955aae101820505ed58f6b1e8178ad53535c33e880390821a823f3c7e710055a9e2699477a982065ca3b45b78f1e1c9c9d445b38b6e16cab52c6cd0c02196aad1c31724b307d408d95a2816f0c3405b522fa2820f7c89a46ab8a42082a330c0c1283905fe090860902fd197633086ab0cb93ea67d4925907c648bab51c1a303895a8633e969f8c021a82b4ec0d903d5121e3058123090d5a6e304860318a15a666af8609198150fea0687c5287d5a5e0908b84ad2b30d40908bf8ad27031ca0ec15328391ca6350872903755a463058190ad1f180c3008bfca83b0f1431b941cad1b1dc416f568b8ace0faa79ccf3901691c5638a8174ad13008c00e80d8ad0f059417e5685ab9645141f09622ad07054c246567fad0659fc5d4568382360474668567f82422f5aae6c3370ce9572eae595cd2cfe457ab11c1c72c455a0615282d4abff1584aff567f85660aec88b567d9eae0ac47c2567b82d2046cadf541da83a10cab3cc4c307de48eaa05c199281559de355960499af053466b52d782960c4c96b80b6aceb0ed41f55673876a134481655d38046067cae95671829a59a2b37c11d11ad59b625f84b9034e4ddab35d3d711ad59a61e28633091d599e4138830ab9b572c8365145ab9a4512b32c3c52165598e1da84d1023a42e2b23d6470e2559863b882e0acbf0754219512d87c60f8489654c7a98e020ab2ec043076d596e31a83130cbd59663778178acaf042c0f552d7a5ae05f28fdd1fb2046405c208901a8d2b1a543fe56559f963edc20c8f24aca714fc1e75651882220f20d2c1ab034a11aab27c16505f5593621987c30f4d592e021820caadf55bc39b56498c021982934cfcb249e0f7c93440059016204c9618741000a082a0a3c1472975591e3b682e0ac8b41d41589080ac37042cb0d56438fce1e22b20c10908d5584601d96112a7d58fe01d80b32c23541c10552f18ce65842376c6730aed071e3768f43055e3e220e0d2f107f106fe0df81c7038105fe33088390e3605ee0bf81c902f558f60e781baac730aecb1c563b8c9615dab1cc481257d58de616830d181d58d61938b4eac67019c11a5631963e30b41858c0eac5f07d4a04562d856641728a2d14520ca0acc888562b83560d6ab14c06b264d589e1678671068d589620d8ff2a5b318d496c94a2ac471bb47ad56218736561432f559f8c06567ab0fcfb31f9a0f747d3561d80d212641ec561b86a60a8ab0cc07d26a9585e85d95cf21c9585636686030cb5584e31a814b26b15846338852eac174474b058f4a8ea70acc87542238ea6088a99ec01326790fa61f487c6ac1f3d6c1ef9144ac1b0f149ed848f0fb61e9ab05c3df223d57fe36995feac1300cc7a656078c6e58161e2848eac07040c150523787c20f8c91b5601821211b205bc6350cbd02ce05b8001016557fe31a85c50cbe44be419881a9fef3fdc89784191fe53fde20f84111fed57f603083d6abf704ac00580b4abf303dcad846f1806a1bc2889c47922251d1601d8744a6bb0e9c9ae50418b0e4102998c1f72661394e04d8e52aa3708fca8d4cfd856233f2a6ec2d3011d528e0f994a299671b5c6594cc983ee3322a3dc4d328f54b76a6e92dcab8f042cae352bf8a4e4afaad3c51b2b4d56be01d820aaa0b00fcad752c1807a4b02168c2d12a0944fe01e913e9cb30e2c72c543f818e50faa06c19b281950b60fb942ca7ab131c9ea534783e64d1a98ec38b26394c2e01a930a9feb090c7fa5591808656429fec1f127f9214e1d18852906b07fc41a55f7a1f6416c24090eeabeb149c23e92beabe70254af8c58104b557be9668144abdb01140c48142abd701849b855e98a5219b49ce55e78a82150c365558984720aa4ac455e58c6a0b7aaf1c2b505723d6aaf0c50309f615baaefc5670ac22522230c68b08c1577603483d4abb7077c0e244618346118425e55d98b0e102aaebc54907ad575603281eaa6630e5c998884eaba7050c0e255d1819607aaae7c47b09024372ae6d5cd05620abc86555cda12e0aec8f355cbab9647d415d909cab970ac415790e4ab931dd411e82391d311bc611d86f10105394e7298dd4ab8f078cae2d43b0545235e0fa817891ab235446b8510ab8707c40fb81f5149957063f787ceab7f2c2c0908bd8ab7b56f4adf8cab02362d32adfc123023a2cb2adecaff174604845dd55bb88aa131c86a4cd98b4603043c7878d0e0e1f2440e8cd901d116ce2d98510ab7303042d18432ab6f17b431252bf80864afaadac6c10d4d56ce0f88cd2ab63177c14b55af856a08329a0c2cf10091566254855902a1207e0fd881f268220d2ad6c39f06811e8e3d1873eab570b8c1a055a988f218428ddc2e3054200748dd55a784920832a7cd4f90419569601f81288b2720342c9553b849254eaa9bc1ff0a2a54daad1d46702f156861d1847b1c924bd4429559f8c12360aacec39f050d566e081813ca8df0edca3780b4a6ff07bc9bf55998f3e0762ac9c537009e090c111530b8a364c2aaa6c51b041551760c493c28e571cac218538f81de4e3aa1cc1030545083e28d820ea84712a4ac554158bda040c16582a2a7df5424a37883ca79f195c3ffc8330ffd4ec6613830b1819444e2ee911325d54da627c83c2a5b7) (ReplayFast.packedGroup 6 0x34a45758d670d9e07dcbedccd907395f662d282670eb25c7abebc6010c065f566688cc3194a3332be9d27f252212a4945571f8da65c7ab34c1532cd15eb62d4943d2f5a099abe8c4c508aa4a1a652c5a30da615842e6881b10421f7465257cf82b2063abe6c76704e15f2e01f820d2f934b8409257c7a186496c23e9230af8b49242399242994b1f2424740e183ee329407057c38bd61192be0c5a50ff95efe2b0865eaf0f5e1c92856bf8a0a5afabd3d7a70b995ef689785ccaf77168c33057b9898a18049c557b780c20222bdacc4f0ac23132bd9c589080533b62b38ceca0531e2c3c387710ef240a416f57b1868e4beabd7c159068d5eb63e48760825b149c23b80f929fd049e0968003024d5eae0fd823b009e387670e8206aabf1504aaf575b875a5d6abd4c5650b915e9e8978656aa3700cca8d574f8a4e5d3ab81c1f32e0550162d49404ab4f00d4ad353f98d0e4fe2b27c6472c9d58a62a896288edf105c3b7472b89c61caaaa0c2d32a81276e1d789daaeff5dfcbd497a71a2d5ea6184832319e95e9e1888ce6abaf10ecaeb4b7186420c8c5b8575b8a9214425afd75b2f4e2d7c68b57a786460c9c5a457a58482091c87a57a3a2fa08f489557a1a2ee488c11e912496bf0c845af579f8a8214ac2b9579d84a21d243c5579b945e28e422a8a20af33161c20151c5a52a49f48ae90e3103e4712bcbc017003e022abcac5410b795c5e0fa9716af2705f4bc8d3d7072d5e3e02f974aaf1b0edc26b978b8fde1e5abc4c0a1096606b2bc3d28b08ee4392ba0d7872e8241c2bc3c475090241a2b17c6d72c5d02be0db812b001602babc2d00b200208f482b576d861a3032bafd76d2ebe092411d91908a97152c1185717ae2e5baa8d1c57f0b02468abc1c5631c955e0658b8c2306163022b1ec11d2c795dfe61e8c23061a3022bbed77f22525df47ac577faefe5df411c8f68aeff3e5c11d917aaefb091411f90f8aef73ddc9a18f24aeb35d648ca915d04763f2abacd7591eb208f47b4575984925d62b8bd3dd2e2d5c76b8e93eaaef35c741cb5777810205f2bbac47b076d3c7678e83dd1e4949ae1f183df24d55dce2b385651b015dc62b3856516e920a60fa8828ae3b4f74b8e576f88f611bc7e1576d9eca3d5411e8fc4aed73ff411d9008aed3091411d917caecf08fc87d576580ae4d7abb1cf15047a3c92bb0cffd04863faabafd157048643d2baed14f20d611e48ad575b962e30f41928c22a1e7452c12190f2aeb343e4121915ca1e3013c02890f0aeaf428c858847521515d5628d9294aea75d447af8f571e8a09047a54f5f9ebe091c11c8f669ebf3d7c7ca5751aea2092c11f824521ed5d468bc90ed0486449a8bcc249047645e2ba7c51f0a324572ba6c51b0a42149c927574b8a964c9aba4c54b04d64c9a7afc23d1ebd5d1eba3848108ee4882ba3d20508f247f2ba2d5f922d15d0eba18f351e7611d47a15743ae86120423b8fc2ae873e9c23c8f9eae8311dc8aa573f8bbe184a7aecf77047a3d72b9ec8152e7717743095739a262418c23c9138ae6f158cb8857358aca392a378c04f0de158deb1b8c5cae67159c2b28d5aa2cf459c121824921d1459e883823b22cd5cc62ee860cadff17dcb7f5519812a5462b97c03f1e695cb6290820cae57149cb0854438b020254a2180b0ae53147c99c4e4b8dae392c9f65727832e563ab92c11d16b55c4636a971107355c8e36497218212119ab8fc5610b99435686a847521715bd628d961093435bd419289a0ae3b1b5c2e5571b83ea05dab8cc3df20715c5e36b85c6ae2b187c33a55e5a7ba4faa0abc1df03ca028c0ab52798b0e10dc201523fabca40a60e7834e90ab40a493c88550842107491f57138c0652a4b88d5850cb95c3e98d849aae1b015c112481989a62062b06c07d0ac218cc0a6960cae1718cc9ac568d8d725a32b84c59129a15c1eb5c96dd0c555c1630186cd03ee0c6442194afab0a52bab81c1f503da29c2b80ccb5060e33bab7fc10f08d55bf67cc83df24095beeb7d96fd159e0c7c52c56fd862e0c6453356fb83222aac1928a52adf304dc0c7568186c25a02b7bc635061a5b82b29c0572ca55bbe36684e12ddd5bd64d0830d11855bce14594768d5700ec35556f1881e107482156ef8c66180ca6b882f29995bb61e28d10add71b5c1cd56e9820a04fab73c62b0d4d5b9620990bcacf741bc1599118ab7f59ecadf56e38562427ab70c6d52c415b7e2a483d28197032c0b0806cadbb13d4b6e567bacf6048c5b85259829a4962b6ec4f70b795b6e0f896bd28b606e2b66c6c90d825b32b6cc587080d5b5e926929107ba499ab6ac5611f8a5b4e93183df24915b46008801301b15b3e08583530539597e03283d6891f18cc1e2965f091d5b369be8236ad9718ccb5456c9840a2784b1589ba904b0c9441256c7a25e1972b62c11d17f92686464831313410f9e0f9807d07cd5b0e10994ba87cf0f140a694050f8e1c5c3d487dd02ee0f9c23b848aad8315042b956bf803e0f5ab5ec1f107355aee0f888432b0a5a92b5cc5010a0e16f26c7c1f50daa210c2678d8f0f121ac44139050ad6f046cb1e4825829a18cc0fa86d5108658bc3c587dd106620923f3c4e3281a1a043f3563d83da58f41cd56b5823a07d426988432c7b1e2c3c787170e4e58f2b59c31703215ac60dd81b9082e))) (q (ReplayFast.packedGroup 6 0xec1bd81fd1b220e0c1c8838d05920b4c1678e7b1c023a2c1a5834d01ee08e416c829709e2178c36c8055052a06d40b897ca852b07743c78801052a33bc9f58594852b1b44366832a842b0854aa28e271cd6375475a80a725861cdc9df86ab055e0ac41548e011d720b447454215aa8a389c1c7838d1baa00ec10a82af05620aa47008eb91d160b447358eb50a421aac39f873b0df620344bd83810d260a54c1e497b9d6a39ac713803b035e542414ac4211d55085614a87751c4e07f47358dd51d6a556c9df93430e6e085410d821312421b6210ace271baa3ad49df87371cd64d0caad877503fa0e444bd86d9042a2fca14ac39307221dd4713954503fa0034148829518c639ac6ea8eb504ae14849df87370e6a085c5f955459c4e0e3c1c8838d1cf65514a91809b290a0a7c753803b1c02176441f8479057605a4aa794e2b08b03c41c783912a460a741638ea701f23802a65c1fd009e05cca6558438a4236ac3555841871e0e44161829cb07f19b49e856938b525a4ac1ec5810b3560eea209508aecb07fc04a86d88fa71f4c094573b83fa5d92a7cc52529f25cea84dc0f908f2117e2ee845e89cf139c85084752135139e240847723dd088e04a983b09ce1394111825ab077082cab7873709d64b0c12d556faade082a91fc307051618d433e923f105e585291fc76d0ef248fac1cc4c510ad60de03e81768e3f131ca25871f10ad60d616492fab06715141e95829835260a2c18c52d0c49508635094212afd4aae2708443179117a62f485eb255560be42587910739599eac286588caf599c32b582d8a5a0eeac15ceb729da36f2c14c1a700594b6618992d8a80706aca01468d8d161a3428858278e821aaa6b1c4e309be358ac12c017005204fac11d813036e1edc3f884d8b0430fccc069816b03f007409f581da9fa3bbaa9ec2472a79606e2c093f0ab4f0aecad3581389c6137cc09581789be605a22cc4df09c2177422c55c189be13842ee84713036570422c581b89be1a7423884d6b03300749bb536f89be138423a85dd26de20f2c0bc69d09ad4dbe9b7845887e7138c26f857f07e560561239504b027025c1fa5811836e136222dc4df09c203e422d580f87ea60363cf87ecb017041401658098bca0a5ac03c57f07f15eb606397acb00b0e4431f86caa5b707cc03d92da8aa31b5cb7e406b80d615422b5c56d0ad61442bffc63d0ce95feebfd82bb05624252917d3b9038946b68d691b107c23dba889c1b7222544b6bff912d245d600e0c6818b2d09600653f807d161d15462a883d6afff3d5c7a683dd1e9d5ff6040807f14a55fee83182b3221d5fe627f84f70ae95fdea1d829ea9c71494a7156918c025a422f7c5f30bde1b2a898c47122615fd623a914eafe7353c65b86031a995fc669d83c51a8d5fbe2a38234afdb07b40f78a5a8bcf17a42f386caa95f07dc36a94af07354fd60fb93f4a73f031c9cf57e78e421e241cb57e1873607543c58717292d5f760fb830b28ce528aa61c1f7298544be897971eafaf07dc06086d70b464e52bdcc6330cbd5e1e19c8ab6a5bf0fdc96f81d8af0b07dc03d94c3a98603a2a4bc1f3292d4f5e9eb96ea8eb3158c36980bf263e1d6498e562d8d6e173287ed62d21f95c161c88345108a572471244c188c613029f7c41f27dd5bf62d280bf28915b9e1e996df2d371534365541fabce15ba6c4c4f70a0e36226b9d69b1ae54e8eb7e9210a38b11bc23d928aa08315948334d898d0a5b9a6bcd7872746585a6b9c191189e182c6304d698ac2300234dc44d0d3534ce10182708d375f84139869a99b7005c00f8088999707dcb8e4af38ac25b1cb8f469b88865f842258367208210941bf8379094615dc24f825f0c52507c0e295db0346067434d819119965fc42b391c52fae415c8e3934322bd1a6e24f846703c2128c31485772f720a74ae3961b0d8a09ac2ec84f9156e4ac41e082ff005e1a6c5798d7918ae311c6528c5e95e72bccb4d8cdb0ac22a3c616970518a5336e94590e52fa64a442398c4a95e730bc5488c5d188a1b44bf3469b8c5215dcbaf975919b61a7434d97851ad25f742628d3315e635cc6c497e7afce0e626b4c6290ace5fb48e3928b21ca1dbc93f4cdb8c5235e4bf797ed1b06336c6b457ed8c124a2c23990e4af7318a42bb97b9031a0d04a1587672d0950aea1582fcaf7315dc31495cb031e262402391450112017c17a92a72f725fccb4d912b23aa0abc85857b98aee5e84bf785670aca5f742628d88a83f0eac1c9812f030204d495884fd275a4eca820c443093e128cbf0844b06fe41040e28181283d41061bc86290aee0d9c0ef81a3033e0674233941f084e4104ae397ed0ece5ee40c88ccb2fe2159cbeb97872fa95fc65ff8bfb194a3002bdcc6290aee572c8a297f12fe61584bda8c5f2f723162bf9cc55078a3112bf8c5670aca36141e28d74afdf159c6bc541f831606241c9941f04da4ecaa0fc5770726507c13493b2a83f0de41c997ed03d6033c06984272ea60ebca0f8951123e21e44a6892d2e0a250abf6c1e104e15fae03283d4afd31694b8f57e783ee3362bf0c44d2fc15f960fb839cafc71aaca839508afc3112cbefc373050d5ef62b085a52f7a533266dc561194a2bc4697831920cd332e6658cdb194a33826bccaf91a7235e46c597db83ee1b5cbed57dd9b02) (q (ReplayFast.packedGroup 6 0x168c2b19394aed72364a0188c4aec35d84124976aac27126c4d154b5914a158444a85a3075a0ec488a83c5113a126c24f88850ac21b4c439912f2cb548d640e971ea22b0eac1d683b124c648d4237925c9b23291c4e58a17147e292c47289b90b461b4c1c3819b09c6030434081f32c2527beaf08d90911b09cc44649e791f2126c48549e38da6158c96d49dba2b64454156912493af0ebc1d8855c905b61ac48447c5a7ee1f14416488d84ee2232498c0ab19a523fe091860b0e512326286802b09f60eac00c83b1028a18ac6bc488d926261e44eb89e70b462234060987b13b627bc36789e3296a51240f781f311fe1a6c46454b593ce27bc36783ab075e273c2c88fa51f7252d420988210e0e03924f1c07f1119276e1d783b113b615744f149dbb0f6223403f84a713ce61e44eb80c130fe4fdc3e5870901d207bc0f988ff11921a6c24f89dab0ff279c27d8503076215cc2b28fc530fb12a47df587b8042006404458798b760eb41d780d7088161b61d583ad30d961de1d583b130ea490423c90b8b0eb0eb41d8987307ba496c23b90c4b0e74a0c23b90dcb0e3488c1f18f92b0df0eb41d785af088161b693383df249961ae45880210756006443b808700fa5f1cc338fa108ee3cf2c33c47308de3cd2be3c3ab07623cec7de847d1f3d59e61d583b12f8e0ed4c339679141a2824261986988aa4902b3cc3b507560ebc1e296791455619e1d583ad076248cc918847321655f1e1d583ad076227e44f889f708aa0f14be354838346520ac32c3b530c1618e26784c3147d61861d583ad30bf4924c2ecfa130b70f849195855875a0ebc05f80c130a961661d683b102960534c2b52c981ae4b22c2bc9a909362862c2aca052592259ac29d1432636042c0a05749866e18fc1c882f905ee0584ba486caa7ab18fc17b93af2d59200e33d93d50d9a18043f288028be717cc232448b829a1c5c3ee88d708e6122ac28c32706462d4ac27c6cb096247a2c26c29b068d0fa61f49404b0970cd49cc5849866a593abfdcf03083e37a21e4c4250791254ebfd8952b08f0c5c1828c06b08b0c7c5fb580b8bd618b2bf9d67f1612048c59a4b4196825fcc1858305196160262f5846aae9f027c2c5574dae9a5d3c89b851522695fce59a8301169d5f2e1c980cf014207aab4ad695162d2d0664d8b41062e33aaa38c853007a51c2bdfc63f05f9033604b80b0819303340648406ad0f2a141868a80969b2dcc5a6464d8c9a0ef2acbc547297155961888c94a9730564b1954878c8e5a1a4a9c953227147c6ab280a6a3b30a2ca4394b92901003e20f800f084247627bfc3e11efd47b621a806aa3d317bc23551e3813e10e4202509984761aaa2b7c50109f215ba7c1c5d70aed003e20693b9081a003c7c1952921393e0e210840d1f060f840078419081a42641e493b9212d42669dc90988793565c21a83c30022004c73183d680a710d41eb400f881a003c00a83bc801f5f2cbdf806f081a044c20c841f08420f24a9491e3077660b41de800f00a647a28f0c52d0c590f26be597bf0842478cbdf840d02261064a9483c90776014e2069597077a014c8f683e123c10f2603791e9077660b41e483bca3c710349bb849123c654a48f851e387c2478abe5c40d09f20eeabdfc40d08423e0abc3c40d28d13e0ea348f829ae70a9c6b957578c7e5e1a995d32b01c95d1e14d9180ae6718ccbdf55ff862657fab87d70f25f55c2627b85070c595abe1859454ad33036c143568f88f644fab20d43b0549543e2ee80f92a1d58d61349326a7674b340a1814503024ecab16c3530549556e2378527227d03ae022980a81cb03940e580eaaa9f1b4c3c5878d10662074aa2d62d0cbd541e0fb9479818251e4adc549fa7da065ca4f4b73aa0e2c6caa2827f14be0dcc58181ef06ea2dcc36796fcaa8b09cc593550785022dbaa33c6cf2e11504627a85010c594ba62f7964081cf07240734eb9842602fc2d2884f282203a2197c32f2c9d3ad6ba3975699db084c6764eab89fe141c15196ac9d4f5a3c60248cdafe65a44b4c48cb919a232c0164e8b8c66535c41797b89cf7158c1284e6b82f607d4a334d5f8da21b546af4e538756215207ec0fd3011082628d82089c4f1b14bc782fa9c03168ca0e4dd59ca6371a6c8c4fb0a1a24e44ff89f513f628044fc85630c021894be9497b8c024a424a9d7fb23be0abc85f492f8a4e146c90044f1ae6630f42b08c3a865700ec97b950701590b6e191963485a32dd41908d34852b0c845bb421b8a0a13f42b8421589fe13dc2b7417187220574b2b80fb8c7e0be202cc52b0a8a15d202ac38d07220e0c3ba8d9103fa389c10a82a706f20dec7358dd51d6a556c01d8581277e4d0c39b873f04c64b0c3b1825d00aa3ae402c800d1d160b3470080f72b620b6c10d82130dce23ac4978953036a0e5c34c96ae801b16049df87372586097439d880d0e7a1ddc39f86fb0ec64d0c13082630a4200ec11c800c80b3015475c8e271baa08541538eb5277e1cdc2908e6b0b0200ecaad877503fa0e3c1c88e7b2a460b1cc228ea71c020ea42ee84792f560162006c58106960d342ef82d9052e003400480fb25d20a540b881f103da0ca20b8c0ad03ee2eba02ace6b1d6a16046ea955b1c4e085415393bf0e6e4b0c12e873b101a1cf43bb87630eea4d0c13082630a42) (ReplayFast.packedGroup 6 0x1af60cd86bd0cfa61fc50046bd83361af44ffc9ff09aa134451449ff9402134c4fa46bd83361cac1d683b130fe28044fa86cd0c021a84420884b265e1e449fe888d139e258c13f8281112227ec49c988731124c74b0986bc92e70a044e746bd83361cac50089f513ee1b3430084e12d95066e4eb83870e5627fc26f868130fe2894247819b1466112c4b9896b0d7a28824b9c72b070e27fc26f868130fe2894247819b1466112c52584c72bc206bc28684fb12e618acb0c82d330e9586639583ab0762490492485612f35292e26395e1035e00ac1d58019093e292c09f811d30ea42e2519c9f5098e0eb41d887ff093e27dc22a83c524b51ffe44889f5035e00ac01080270032021c465813f023a1bbe03e8f3c891f00ac010802700320eb41d8844d089e27ec3699889146615843f087c9091e27dc24d849f1346232c31a87ff2cb5066e512987f0e560ddc22595e10336129434d89091222242c2b083c52229066e1c389ff0d0261fc5128377089657840cd84df0e560eb41d8849b093e292c37789a98e56226451089a9296b1b4c2b092d88ddf008400c808708520e1ca5a80c103e601f496389b102960c4c37794a2a58f0eac1d683b10ac25b547d1846f1f7d292e26f872b11ba631435ec6d306fb168c35e43778e5600ac0108027003227d44488901310e0df41bb8983139e0c6430486d5298652bc03e89f7093e232a512d87f13fe1a0426f83870e560eb41d8941914962254c3c84470886258c4fd85a50da6158451292c6912b1cac482889513e21a6c22584a511a2284424486d30ac24b64c5a5419889a11244f84a4bb0fe27fc395802107560eb45258a0513e2131c2258a112bc21584b6a92492aaa61d2525d87f0e5661e4223844312c627ec44880bf0b4a1b4c0f794491271290e0fa96ea941311545044a3b8daa0c94b1e496b8e560eb41d8896a94671b4c1d683b131122004512c6330c6a584c4fb4a158b461f9a4ffc72b13fe28e43698a1b075a0ec450a844d08862284af08a0d0ac244541e28a2b0936127c4d692d911b128564ff89f9142a28e450d872b07560ebcaf083b50ac248f420a9248942b28e450d872b075657841da8561249d27fe1d583af089621544fc49b588aa5a0a4b5c6330c6a615a48ac5a30b4a62d4c3c896a8d7b48d435e48a9875a0ec43198635315d1cae39588a9089627fa454c72b089e1cac2238a15144a22a4a419419147522a651288a907562454470c0ab2ce51cae512850d09f6578439586251496238451d9483122a134c4b9c02b075600641d683b12dae61dc09f818926aa61841f183df222923863958a4b0a1a13ec31295e1144a00841d583ad076261a42628a1514662384a0c96d713fe61dc22695552c3222a2395c9d7147661a450a8a3313ae28ecaf08a4312e628940108019075a0ec4a0c89ff089a1cac04389b5093661f2a0cc3ab075e130c1f783b524751cae4708021075600641d6844d1152021c03e872b13933e847d683dd1f891cae22688a903e603040a5838913ae28ec26f8a25098e24541b589c903361cac37584a90e265064be34a33944a0eb41d783b1093e28cc1e2845524aa0fbc92d89ff098e1a6c48a5869abc2289401083ab00320ec4224844313fe130c1da9865010e127cc348a32b19f09d445c58cd8b4a168c45c987911a1632e36997bcb19307b40f98876b1030eb41d886333101420e82e908305624242c63c5611361631628684fb0a12140c1d683b10c6618d446a849b1185630e18d832703216306446850d0056008428183ad2f9e08dc15097532d0a248ac5fce4327f962f631a89aa81c71bfc07158bb89c2137c51558b991a20534504587d87560eb41d898b930fa0f14c5d98bd318201f445298bf115163061d583ad0762238446e98bf8ac25b54254925cb17b0eb41d88fad09523eaac5dc8a114722364b068a3ab0fb143427d85090756140c1d683b111aa28cc44e8a2f145601f42b0987d2da962e628684fb0a12140c1d78fa9078a2354519889d145e01f42b08fb69f530eac1d683af1f515dae1d783b12ed562de2b197b8b16b0eb41d889a509362822c59c3e107c648c2c40c635310125ae1d683b112b6126c4b558b1875a0ec44a2849b124d279e1d683b10c6618d44f358af9456126c4d656c386065b0ac56c563258d62ae36894c2b0ab02e4c2a58a9878a5012c53c6d70b99621e06080bf310d5256a4a945b29513ae60f9807b1d7154cea9997e4a64b0fbc99258a5866a0e5444693ab2731628e4e29403145562860f881990375627e0f88396b13b19ec36886a0b137025c2c2825cb13307bca3b549da93a5302c4bc39f139d592e0fa8396ab1b010c293840f2b1a508a428c2ff2732625442852cb8a4e592a415c5230bbe20aa962d2cb0c2120ae07e876910564b12c4ac63f05ed624e4468966ae7b5cf4407589181de4e0a194c389070a0ca2a17c1fb0076025ca1754b783f614842bf94b725ed277e29389deb11f00d42908dab041562364a283c51279622e293820ab11316942d1988792c661e44f849738b4a168c50a987912e5621636b889510e6168c0fa8fdca6e74dcc49c588383ea0c84b75570d8a7e5c32c40c9b9093628d2c3fc3ab075e2152216c42d2cb161ee47d8919247e23e2446c2751119273e1d583af084e21544e7586b8afe5cea9cac6d30182))))) (q (q (q (ReplayFast.packedGroup 6 0xac1d5813f08ae10b4469976b11ba131cb6a44578056006409f882c885b26a41d583ad07625f1c08e842ba1860f7c85b438986ee127c1d683b109360df4c3f819b0e5600ac0108027003226f44fa88f51346232c1c4814b06260dac480842b098e50643ff442b91ea137c010801930fe00ac01388cb13ea0eb41d783b1120204fc0cc81ed023a433421690c286ef61fc39583ab07620ddc215845713ea27c44fb9879088e258c4fd95e10da61584bde924308f64a0a22bd87f06fa50644eb872b0762110c2258a05112a283450895e1098e1584941442b86ee0df44eb842b088628145048a0c86ef0df44eb872b06ee10ac226844b094a5e6caf0869b08ae329450c44578e5615841be819b07560eb488a88c9078a0dc44b3889d1216273c26397d700de5b52215d87f13ea4a7447a437786fa066c1bb83c506d227121bbc37d13ae62ecc3f872b075a0ebc1d892551d82129492d842b13ea23d426384ab091e0dda215c3b1075a496c1be89d70e56112c34d95e124ba15845108a39098e24421bed87f03361cac1d683af07620df443b842b13962804a018a3f08ae28d422a844b148e57842b083c524b9115e21583b1075e066c4e59403147e115c48c819930fe280443b84e306fa1cac1d6849b093e26e4472838902960c4c0f6811d2cb203045194457885661fc500872b075a0ec4400869b0896126c472844d148e26e4a5a88ac88570df40cd845709a61a0421588f508ae112c1be84d30d2e21dc0cd872b075a0ec44868a3910021a6c2d1849b2ed657fc4d6442b8cf60df4262842a8d2f115c1be84c511ea1a5c269872b0c021b3443b84e30a1a13ec312819b0896578434088a91472168c2b08f07279d1a061d783b12806520c47d445786fa1cac300842b0cf623d428684fb0c4a0eac1d6844b2bc25b5a215c92b0a1a13ec312837d0e56180477e868110ee241421586cd09c6066c1d683af07621a8442087fd0c6618d422b94031152129424d987f13461cac1d783b108965784c6397d29257143427d862506fa1cac3008efd0d0221dc482842b0d9a138c24f896b0cf61a8449588410ffa18ccc5e496b90ee066c1e28967875e0ec4c51492b893e143427d862506fa1cac3008efd0d0221dc482842b0d9a138cc3f86a11082212c3c887fd0c6624ac4fb82ff066a1a6c4e796bd13cd24ae24f837d0a1a13ec312987f03361cac01583ab00320ec4318863319ba27144fb829b0d3605149c54905875a499a428d3ab12560a6c42848f98b465c7a47ad87f03360ebc1d889bd280627e2478c45511db12340e7936a90ef0df428684fb0c4a066c39583af076221dc22584431422578450b89bf0ac21804a0197d3141921de1be850d09f61894c3f819b0e560eac1d683af076226f450089f12806180422389f92bc21314b6b437db0fe27d45128a2907620ebc0cd89c32806286c33d872b0d9a1f9c1d883af0336270ca018a1b09be25acc3f89f50e56112c1be8a208fcf0e141c598928d7b0eb41d886bd08f611d492d46bd875a0ec4930846f24cd1a061d7927a8af310344ff84cf0d02246222bc3ad0762271424d899c846f492481784172479066e39583870d7a115c3668237033624244b59483143613242bc85911442111c50287e70b5221da2bcc23708ae066c35e896b0e561b3448494831436132433e857917561f9442094928af32424a418a1b09be19f41c383ef140a61e42238967144216942bc487784ee259a0cdc23708ae133c39586010a1a13ec0cd862507560ed492642378e56115c28684fb033618941d683b1046e520c47689f513f2180443b849b2fa227da43bc8ed13ea115c11b948303361cac1d783b1134621dc448844f13dd21de91f8983290619f41b789cf061a07dc43b48ed846e0eb41d888010d36112c24d844d11da26a446948ed846e11341d683b11002126c34d94830e56115c4768373139d23b633e8395134221dc0fb81f510e521de30086cd073650843c584c5106622a4b5242378e56115c36686bd120224244f388f9139e08dc458832503ea5604b52423791f2066c1d584570e561af44848601139e143427d8625076225dc47a80210a06127c485887711e223b43a3823691db1af428684fb03361894484872b11f2273c1d583b112ee06344768eb490ef61e413a8987120a21dc03783c52a0e112c488497791ea0b344bb498787560eb41d89879120a0f1493092391f6611bcc3649778056006409f88f9139e115c39586bd1212180428684fb033618941d583ad03124e8c476c32311d923e61b688f4846f23e411b89eb042623b247ac72b0d7a14340cd834900560eb41d882a311ea61ec24d8381314a12924aac9970b46261a22bc6bd03360eb41d8891908ae126cc3f8a0110031a6c2524681a906618a22bc19b0d7a2464a41819b13721af448c8a2906921cac51f84570986280434d844b089a22b42218d9088af28fc22b86d30daa291c446844b088e25dc500943f142d115e340897708ae16a42d28a17088e291a22bc4df08ae62041c388010fc226d451a849f11ca33b44aa4681b1020e1cc3c888d142e0c343408787073607dc0fa88ad11ca09f434d8a47142a2802340c4df08ae0e1c3f287fd281a168c5258a0088af0ebc1d886770d02115c51f4a4b8896291a519c44d11591af635e83ab075e109a512c4431409) (ReplayFast.packedGroup 6 0x3cf21d0c3ab075a0ec421597c684fb066c28684fb0a120eac28183ad0762234c46a88d908aa09f4be386730ce262cc6bc41798032066c01582a70946050c24e850d09f6142428183b11002115c0bc88d311aa048cadd88d913ae18b4a3d88e482f3066c24e80873192046c1d087e71432616444c84e102f201f4c2a87191e7a51fcb2c43a18236066c24e83a113ae21dc51584ab113921de1d59663075a0ec4add89f91142110c03e8a0d10a30f1479b43a1854e143427d83ab076218b4ba1947b0741200622684490032066c01582a70946050c24e882d1002234a416c4490032066c01582a70946050c24e80870a1a13ec1d583ad075e0ec4b3c940313ae0a8c3168eb50ce65a12400c3ab075a0ebc50289f5143224241e2811b218a430420790b28fff1b5cbee472b873e5d4a35ec3e123f10e8603e88ac850b021ca2a408b850a20b43ff872b0042022c281823503360eac00c83ad089e221404488010ce219ccb0f885107421af444c4285850a21da444c0ef2ea521de41688a5011626c43958087033623740a58877139e07d40be849d08921c4c5178a110fb6581a43bc82d04fe2292416c0db0e5600840458019011220b44d8880110ee625c4ad80bf010e066c1ca94c30da2128c4dc837b067d21de0439879111a2694439c1f710824c82416c0190042036c04487ff0e56022c281823503360eac1d6882d0ce219ccb0f885107423ebc7b1823d1e9d21460cd867307563e8c7b0823d1e990e8639587ff0042022c281823507ba3d9c0fe82191f960ec47df84750bba0ebc7db8523074215fc39a879525823c92416c72b0032008406d80890a06021c27d83ab075a3e2c7c683dd25663e523ffc72b0116252c493844f10f61ffc14288b48fff021c0a5949703e61c640b180e9264202e4c37893c8e57066c251872b089e2374040894a8e5721cc41688b48117066c3958333066e273c14283ad0762126c04386710ce621440fa808b145e21dc4a5408b939e07d400c80210116021c3ff8923132221de0a680812f251ffe227808707560eb43ff878b0e2e21cc0bd912d0576587a3ffc9cf03ea1ffa439c08100fa21ea428c72b03360a1419b89cf010e237445a828304ee21cc45c81f700fe1e4c420c1630f1a0e5a3ffc087072d1cae142872b12962374043802109f60eac2818019075a022c2b980810dde3e2a395c2850506066c3958389275661e49c183ad0762126c3ff8801010220b603f88728e574e0c1d683b10936021c28684fb0a12140c0f2986f0ffe20b446a887311a201fc395482d8102200604383ab075a3e2c7c683dd0bae3e523ffd383010e0eb445a887b311a01f47c6472b878a3e32377cf8d07ba3e5234bc087075a10b61ef83e3241909f604383ab075a0ec490491fd07be3e42043c19b09461424281808709f614341d683b104fa22d418488c30936235400c802101160e541d588d3085a1a5c22388d1078a3e6c1da844b26e51a5e216808711a622d400c8021011613ec1d58503076215cc46e85650d033e8c2bccfbf08de3f12216c08711a6142428184fb0a1a0eb41d8827d116a0c24461849b11aa092c03f8873089223441e282830ae64452142c4a3033509f64b9888d010e0bfc01084fb0a0600649d5857304fa022cba988b484fb008400c92f909f625cc2818573139e0bfc286802b09f600641ba836d06e6051431698c0810f09f434b819b010e05a417f84fb0a0610b42b9844d0d0218fc14286ef2e2a4dcc19089410af26192340c0870d02123e13f89ce885b113c043427d84fa0bfc286802b0546123c216819b0c7e140c44696ac850b13ec2818395050a15cc377c19b0c7e140c446867505925ab234bc0ef010d1a061858321124d123e2478923060a249a247c31b061e25f2043c48f2756008400c8169010e0bfc27d85030d02273c14085732ea60eac1d78855084e24e2340c48f275605a417f819b072a0c2c1908287316221ec48e8927091201f41c481e530de4dd4c469405278a1e4a247c16930f222341ca830b06424dd4c58887b078a01f4a83827712950df61f191b884fb0df41858321124e0df418b832112461a041be832102d2066c17f829b312a0eb41d8849b072a0ebca01834910a2251c43d848f30f213ec281801904fa38fc2b9988d1f5211341f793728d030eb41d8849b06fa0c841d7940302d2036c3408429128e25149c18941311a01f422a8faa8d030df418b8321072a0d2424788511245123ec3c893c885b0c8418b8922871318fc17d437d86ba273a1bbc609063252ba0cdc37d30fe066c0158021004e00641bb849f0712234c46288cb2ed60dac226844b027e22c4af084c7010e61d4c30438987120eb41d8837709360df4c3f819b0e5611344de89f511ea268c1b5814b062624040f6811d098e06649e5817887130ddc24f80210032021c1c4837d30fe066c01583ab085a112c4de89f511220dac03e813f08ae619c08e8f3c885b0ddc24f80210032021c1c483ad0762126c1be89d70e5600acaf089a9085a0dac09f8457023a123c51c88a50957131c377448f87560eb42b096d508de42ea216c19b0e56271c247888887130ddc24f837d03361cac01080190712113422595e1010e10b41b589c3138e2224462848f80fa4b1a216c377093e008400c8389089a021c22595e1075a0ec424d819b0e56)) (q (ReplayFast.packedGroup 6 0x1bfc38387c31042217c4e989e50b464f8cb8f89dd093a27a242fc1f301d2058c3c682ff0a125bac368837f148910ae0fb86d7085520b600082730a1a00042258285105a217c24f8881129224ec4a68ca51285220627e85050ae6005c00f808904065d4c17f88811426229c520904113d12206aef88811146283c4f2807f018213ea440d54f1102224c4e9888583ee5baa440cca51136419c4ee487b840a600c0c88985131e32944ca485f840a080c42f8843a90e1292416c4fd0a0a15cc00b801f01124ac4142850f0052128c24e982526ee20b410188432ea621ec17f86712e86287444b8a0320822762416d82509fa14142b982852d7e0814101882d312a18fc199867105fa079469986c1097a5a1448f88f31326262c263975e90fb577c2b28a4090f701fc040886e90bf13f42828573002e007c0448203068a5d4c421c94910f224b445987ff124920b6102820303be0784a154801a8c220da3f3c3230ac600823abc4c710ad1cce04485c68e2b01fc27d45c78406160ebb097631e2514360008275000209dc14284508a130c84bc2428581ae16ec699400180020a142258960876301ec0bd428580020a0c1d8871512be0a14477887d015614244ba86d10a1a0d84b93895c8a1b25d447787150a19142638a895f050a23bc0f8836906f625744ab95b3110a5f9a1d8c2850a1223ba142c4fd002e000422583b10786142c0128447080e25842c1887d003e080c2eb828512365d6403f841508363e722c1c28300010ec61b3895d00020dfc1bc897512ae0ec4141887c876319f438a895f0da207dc4008789104e21ec350400180020ec41bf88ee876300041bd871512be255c0f8896f0dae22141cd87870ef200041b4895d032e160c1a786770761160e38a895f12ae25bc36b820504060a2c4ac83b10d7e0bf40a481592b4622da1d8c00107621a9a000c71512ea220447780010a1b255c286896d010e0e02286c71512be07c44008789104e1e3c393878b0ee222141018199099a19ec4169051292a06ec4b888b705665d5c2508959290225a2000c9750e2a257c44088ef03e22234421878d103a1e1c3bc878f0e4e1e2c41982a7076225bc36b885f03f2080c1b0895d032e5304a14850d0fce22dc198833d1236086c4ac89710ac60a4414986350cb218042ff85830002168410c8e5f29ad000639887330e1e1d5c12d8001012a04a40dc45838b0616342e347e78e2a257c0f888430f1e1c9c0cb87e68a1b1c544af81f110861e3c393820505aa044c28693a8911b220447789750762081417f82d506c225740cb81130e2a257c0f8896509a654d2440c881110a0de44ab48858e2a257c101831706320c0445b89712eae2562440c8810f12209c4ba837906ce25744b789570cfa1c544af86d70052005c4b2860b29561a7c4b68591034625840e2869b0285220638a895f1c9e25ba43dc60b12c90ec61d8887710f60de4477487b876225d42fc871512be22044b6887b1059220638a895f12de0ec44ba85f90dae021c4ae867d0a1a62fa43dc84b0f224ff243bc50f09fa18b2416c4cd3139200638a895f040a080c42194a905fe0c0445b939912b10ec64b7837f11de0dec4ab871512be07c448d85f90e2a257c00f8203002e0c54b9b89710ce2128c33683b08fcf20644b247158e2a0d744ae837505020dcc13f897512de23bc43e867d0d9e065c0f788ff12c905d60f9807b02e915c62eb85708fb7081484982b120c11c561b689568d2f07b438a93a6810f06ac043450d89a62592284c4d112c9140e9f688f689f71b54a614433878a1f0c3ed84330d6e5812255c11d02422e92247c5a30041122e33286ca88af11f423b921a875f18ec2a943ad808e02221d5c6d11c860e621d0d285208e106493742858112011c42a427d80fe510a0cdd5cb07c245120bcc95100fe22aa045c2b129c5021e102868f06b500ae0f881ef1115009eae1839680431b5c7ee40198336128c24e8457074209f40bc808b010e1434015802109f6009c28483ab0a0600641d683af050a633445f88d111aa0f1424596eb03965074461844d066640644659207082647e2245c19b0946115c14288d10a12140c24e84fb0a1a23541e283a10f1e1f24a0298ce850b115c045827d0dae05e42df808703ea5bac3c6881d050a25542e6856512450a16045808704fa07d4b75878d103a1e2c38b819b093a1b5c245817d050a05240a689151356173431f833305f2155416486748917022c043827d03ea5bac3c5819b093a115c0378081091662341d0808709f60eac28183ad23f2539434b448b874211340cd849d04fa021c339988d128a250449c848b30c9115e22483a088573364b7543a1874261e413e808b010e066c251842b310a159443d442b8336128c24e808b04fa1b5c04381f72dd61e2c66c87173172525c46843a184fa0e54a2b808a84fb123c4e783a106da0064010808909f6140c04585bf0ae605e4440856500fe09f21d8ce572ea50e864e7817906da248a13ecf5702f2021c0cd850d00560eac1d783b11f2a3efc7db8fa31f8a11bc254958d131a286c7c2833328060a920bcc1790336128cc4841798336128c24e83af02f2520c13e844d105a394c4fa427d803200ac15381430116021c13e83a130b222641b9807d2c5e273a1d0c3ab02420e84215807d113a1154450442bb0ce) (q (ReplayFast.packedGroup 6 0x3142b88216818b0214102801f0406005cc4a8263018a140c412824510ba1bdc2e3485d803e080c00b80891ed1140e141827f135e267c18a897906f2260c2814825810a000412f82031106209414388cb00fe3d12412c203040a0214875850f005213f400b836d12f20aac156905b2a8243ea37bc0850a1e081401484fd0406005c14682b7056a0aa48b7954120e90a36290803b12f24efc1bd837906da0d8439f873b136e23dc4cf899b0df620349fe87870ef250a414680db050654fc2c889ae851b000412f88830dee0a1a062c26304060814c4a80850002097c8769165200a45ec29080c501b60a344bc93bf06f20db439d88f7050e203437bc0ab0dc316fc97e428d810a080c102916b21da143c01484fd002e0abc15890772a8245f2062c203200a459404a90ed007645ec102916b10c600040fc8883050609fc43e89af133e1bd437d86f70b4a393c961873f0f0e029c9df932f051a099c06286e084c7021410284fd0406005c131882521da45ac8b2900522f600ec42e82618dea1bec961873f04c121f610190ed0076459427e801710bb54fc206841f078645c2412c26306060c243958203115a2222395c87f06da222a2e3c0891e29098e06d8217803e005c044821684c3029c14593be842f080c4b8975282f300044f289ed137627a44ee85a50da6158c2708e8a810b05e44b880850002084c12f8205003e080c282837b06f20db414380ef2ea65d644b785c7059a0b3c04a929904c2267ca43833312e6085a130c00112de098c1019753059e0b34109826112e60ccc00f850504060814000821312de098c1309487042f0f644b785810002085c102887d131a08ec040911722be41b48a0885d11c6237c2ef85ff01ee5cea130c8f72e6a26ba0bcc971010a0004109820311965d4c395896f05fe098c130837b06f20d84141817912e60cf44cf88e5110505e617f8001071608141018991290e0ccc0bc89dd118e27b44f488d1118a13840a697030d9a5c2a0bcc0012b860e5c3c78707133a209445581790f252676000886f132f01fc3c948258da2142444d8825114d2646460899f136e220c3688508931b08147c28f571f9a3cfc7d785210bbe03dc1d2973a92fb081410183333129232e00f801705060222042c01f0a0a080c102897d290e02141cf82ff131a000412f8287132e0d1c4af83d90292336c27e80250a16005c22585d7088e0f0c20397590b8e264446589cc932f336c00084fd004a142c1018505002e5d5c2ba975912de171c225844704c20f0c20387151323107c20c8ff7047a48f238ac88f139a1c544fe498d840608144be9487010a0a0c456898d2eae21ee27e850f0c56112400f850507b221ea4c6c8ad0506080c102897d290e02141cf82ff068e257c0a48449089a00942858407002e13f41e1801f0a0a0f64bcb898d119700a400f8025002e44b411d885512d6232a4c6c00113ba279446389d3010215944c5c3c507d1261e0a0838093071e3440e80010aca255a4bec085073e25d61a0888d894625a2042c001042602144bc888d110625d418a899f06e60a041ae837511ee26bc4cd89b703de1b3c0cb867d11fe269a4bac0850002084c446820312e25d444ba8001042623dc4bc8029002e05144d3812312ef42b411e906092eb000444180bf06e60dfc4cf98ab136d25c62eb84fd12e122360428001042609fc4cf8979062a080c444827f133e0a0c4d786d707321e3440e80010b4a2232042c2050406625404285718506086c4444085840a080c9cc8017003e0214ba984fd312a15c24b9c20504060cc49cc49718a0a15ca4b7c20312db459c7ae8f4692d707d4bc94969873e0cfa4b3d487068925963ba8e3b048238924b1d005047a40824b0c1e30d95257e10282032f7d25760fb839a92b7132499249598da253424abc5a5314d255636997329297146ca9e455183ee15424a3c0c127e92516294955e920b24147af491b8daa246a4a1c04331152506085962c927b148cb474939866a5f3a495c51b302913060d384c0924f040cc2049238032097c00093ac815f00e405746e38a4a1b8a3b7c4730edd05fe18f817e923b00eca8c491b864a496240cc1ed1031246618f8d8e922b0c5cb5b49118da25a82486c6cd2c9100162908004921717ac1e6490983fe4d72482c24522f1240618994a291f707c4a2540b78daa02da47ad1dd001e404a477c2050406052c0a68925290e250a472c71513652376014801702892366091889691a7097c14348d19376065c47e48cf8f1e0e5a464c8ff13b1231633b867b0cfa5b22461c787265e1e3c1c580bf03ee213c45fc2dd03b922e636897e527fa21d245bc0352f5522d617e892491630c8473548ad89fa1414a7248a9889a112c14348a5807a542219bc20504060cda450c19711fd0cde19b9894913b0814101984a91330224bac489591664e6449245718a0a15c2395c2030e55224683782ab223122362aa85cc90bf1b44bf2482d8182530a286d3e128bd0a168bd9229047a44a2000c50d089a0004286844b050a007c00b882d0d36395c139885f1126228c437888b10f2168c2b2888183ea0c84010485f89fa14142b9828510be252449d97db1259217e34d828504065d4c17f885f118e236c21588ce90bf0bfc14281f310be02e40608d33141e274c2cf85650041217e0f9807f01d2) (ReplayFast.packedGroup 6 0x1c561bf87150e6301dc4a8471580021b4466497e50f1e1e243e488270e2a01dc49d471586ce0004a1e8077125224d420c841712b11be6000869b0896236c4518a45132a279405f86d1062e01f4a6146f78b4a008234bc5290c591a3603495d48c4f02ac99140d581aa00b2306c67d114117fe1ab83808bf7148437845c7ae1e01acb2745b78d8a19d22dac1fb1c39038e060814d00fa10cc07145b382420c5c0a6966b072d15c60f9807d0ad74f1cb8f45118092324a281c5470ae503ae2a4969a80330064075444580321a321fec01930510d3600c856a82af00640ab4291803216ca141c0190b69098e00c946a84c300649cd425780324cfa12ac0192625086e00c932882f30064956415f8032057a016c0190059053e00c8510818b1584a664085a5521a7437c86fd102a204c30984ef10b101de062839f02f20b5c03b82cf12e901de0bc82d7018a0e7c17f8085040a080c03b8341068a0a9c1bd82cd02d2053c87d916f201646647329169210200fc9df80f70a42160439b873f0e764b0c387880d014e0494149834d036e086c4f483ab1491086e00081f90c6a086c43289ed0e6a1b342d396a8843700041c586d507320eac3c397c10b29053e0bc82d7018a0e7c03b834502d20d041b0837906f60a9c17f8085000207e4101821b04c227645118a27138221a448386d5073218d42ff85fb0cfa1e2c3c390290ee24cbc3bc80f705c250a40ea814f04aa095c13385a70e621c3c37395a500723faa130c0c5073e05e416b807706820de41bd834505fe021413086350c02245c4f681f10ace5b82130c9e905061e2c3b894bb093e28c210dc0c5073e05e416b807706820b341bc82a705fe0214101907f20b63f4c8398581277e1cdc39d92c3101a029c724821b04c227a448985b70505098615393bf0e76203428e837906f603141cf80010c02165448b89ed0b4a5e0a10dc9d91446241c36a82178b6e0e62056c03f011501de0bc82d7018a0e7c17f8085042e01dc28180ad12d225fc47981f104360e5a056c39f05fe000419e80ad04c222bc0a581f5072e1e2c3c38771265e0b849cf86b712061124998887484c3143c27e850b0a0a07c41cb878b0ee252ec130849d11a9098600081f1072e1e1c997939f0f161dc40a5811d05c2280c35b93310892225a056c8c711fa04744ec4077842e192c0bc80c5073e0bfc042820503f2080c13183fd059a0cf483f908120b641d47e99073277e14742ef803b04c2025439b873d0e764b0c40a880d014e183472482910d3202b443288c711fa1b640a580770d2d02b60bc80c505fe0e643c5878f0e2e1c9c9d488af015a052c0ba43fd84c600a41018017028a25fc479907f2102416c7e9907303e24efc1cb87370e761e3c961880d0e4e029c72493a884c700a400b82a7028a0ff210dc78b0ee252ec250898e842f03140bc82d706f222320bcc179094605e40628085040a080c10b821b21f245b4146907f055e098c2b8408b8bbe022a10dc203018a02140bc82170052005c10d844502863f4a222c085040608148018feb02f2044c15782630889086e0bc80c5010a085c10d8671010a00a400b850302860ff2281c2050406140c87d82af22dd140e102820305761d4a1fec2050406591482d428d8052005c0a1421b82f2031404282170052005c13181430435098e33880c4843702140628179042e00041cf897f05fe22ec0fa83970f0e4cbc9cf89850f161d2438b8203040a25a4a43886112be052410d93bf0e6e1d8c3cf81d904c603f414695f911ad0a3628780290406463c8c6846d07fa464c210898084c74efc39f86fb007600041028203001e458c281953f0b4a4cc210dc0c505fe021410281f9040643a4875905b21f6093404a803901ee01dc3b295b0842f192c1028203054e25f41bc82cd059e230447b8571088a0a34875905b043643ea0bcc0c5073e02140bc89b304c6085c2e3834726820a9c16684448b8f0214101820520063fac28784fd12e60644158862b2015098e0bc8085018a080c10289b30a1e13f487c916d04c625cc0c882b10c564662131c39f068e4d0415382cd0ae1085e0bc85c70002021406282ff073e27a41418787265e4e7c509844904c6085a2e3c0c502f20e7c04282030b8e0d1c313818b20b50a0e7278397148207dc14188a68c4f0644101820521d6143c27e82b321f6189c1bf90f5036e244a2e3c203040a43ac4d982a706f20b3416789731226416c87d88df043703dc2ef851d023a4b14ad84179818a0e7c042820302f20d04153837b059a0b3c4db8571088a0a3487d8601134d05e60bc821a888b08141018feb20063f4c222900a8ae3081410190f922da41fc8cc844581ee11142ad4503840a080c29093bf0e6e1cec3b1880d25fa458cba29072888b177c672421b84060214131821b0ace43da131c0c5073e000412f94f08437007c10180170436085c44c421b803e005c3994217843603141cf800104be22a404284fd004a142c1018017080e0f0c10b8419083e45fa10dc0c5073e000412f8287010a13f41018017088a336c1e18217083e460c1248f60842f03141cf82ff0002223c05f871482f3080c1029487018a0a0c0bc8973043621ea0bcc28304060814a4380c5073e0bfc0428001068e0dec1b081790daa0e643c5878710664cbc9cf8449141e62dc50340c58406)))) (q (q (ReplayFast.packedGroup 6 0x1f4422f43f780721f4c1fb488f8d961a9c1c78380911b3fc489281b720c1222e1ff84ba828f084c188814691130e440ac81ea910f04c409c8922910710cca89487f86625be243ec6cb0d1a575a42dc4d310b521ee293965c90f3248c138472b855a1caa43bd39910eb593c234486f856657e2435c023028521a6434886b21b611ec85b486b88de11c485f4869a1aa4382433c63f2b9921962b183270cb9218e06085a32891218620384050b1212f242ed2a717e606441868bf690b71b34b4f484d83e25f9c47d48258bde58023fed523084a2cda3edc68d07ad000e005800301611f5601d803920c106c607a81b10255135e3f884d6830f03bc0c347c584265eb23ded3bf0076545a3c1c50109f215ca3c0c53f0e691df61cf83448ecb1774a9b47538a0218aa399c01128f91cc602281448ab31e7c3e685588e570b6407e4715a30e102a37cc66f2681061e0c3808c88bf601c005845e8c431494158973e8c3315842b28b8c8c0f146402083b68bc34b2c29394132cb9072e19195528393205c0e581c9086514f631986d3315914ee18e8b808a1f0e3c34480ea895f0bec17e8331054510c61de83bb00224c1a1f7c19907de108c3de87c30fca10c435984ae81c707cc07144fd848e0914b2a445d863e5c4a19bd5c912c90b7e167983485bb59ec15d96e28517188430c814e83730ae40b9950e80ef03e423b845c803f148c23d841b0d3a4b8c41e401780ee21e400b891f06c224a41bc88e906f625441b6892d27fa1e3c3938087126a110c00f413daf5e0bf200bc017088e007a012cff1204a0ac480840178002097c03b8731004a005c4928287037225241ae837312a2169449488e90d9e19f4145819703de04f2147c2bb212504f600080bf07160d3c3be87810efe1e0c3b8875f109e04f40eb86b905bd04f645f884c822f1a1c3534017802e01dc000825f129a0cdc1434025802e01dc102820305fe0094c4a894c804b045c000825f050e1cc403b837506e625244a880250d9e07bc306893e822f01dc08b8301125a0d74494411780ee249200bc077002e0bfc183831f040a080c44a40178002097cace8077022e081414780170c06181c09e8ff1002e181c3019129040a443415987db040643b408b828f00ee007c21492bd22420b7440592c30e86029c145970d086a447a16ec58109fa166c206841f077e447209ec2b123a64044014c00f30361aaa00bc1170002097c10291d522560abc858828700ee0a9c10280290406005c1b9813d27320d74492828b12510a3e102919b21fe0ac48d54117803e111c08b41f98b225de208bc1170373000412f850e822f0a9c43b408783de1354498402bb07a4aeca88401f810e007c1b9802580ee23a200fc001003e169401281171126221c27180c7037222ac367802b0d9e00042d283950e5607e4417828f11060a2ca60877f0ebe4c7443c428f840a080ca43889d066e226c43788a70c660c7cb0a41f9840a080c3bc94d729820a2c4419487066e226c31988a68057065c00080c709c60814101802b11160e743c787871cb24cbca6b814904ce18c416e82fd110506e60cb885b035e00042d2820503f21a4c1ba837b0056222c43f88dd1c961b5c659839d11b214543c787870e4e1f2499781b92d6250f4a0291010b0a14d4a21930300760a3c82f41178002007c2df825f022e143e1ba8286822f007c012808706da07bc03b8929123e25440cb867d0d9e23fc49f4087803e00042df88d2804b06bc00f80870a1e0d741b48117004a27b436b97e50f1e1c9c47d8a268a1f0da44554087810e143c1b0887e8a1f021c34981af022f0d741b087531309021e00f86cf010e0d2400085a507160d7401581171126227c44584e3018e066433d84cd0faa0e743e2858f0f1e1e1c3d687c9265e1ff49b59405220214ec2874117810e045c26689e12fb6282a08bc6cf010e0d2408b89e1118a0664464450f8bc2242208bc001017e1b3c2d281f91996534cbf2858d014a02a43c787870e4e1c1c3e4932f022e1e4c9a48267009e41143aa86e7074a56e44334025810e0da451e401f804a000412f801f01b21be438a8a0f0e66143c000825f06da0a1a287c90f0a7a0e344ca8a450a1e13f400b862d143a4ecca3d453d932a2914451890f03de00042d484e310d60e2c1c089e5010e1b4445c8a3719921e3c3c387890cf6133405280a90e4e1eb43e4932f104e1ff435086a3022e4c249f29405273e14f42ed986a8e671c5437c88a306f60dd44ca89e50e6628742518a41093e182418c94af14591cce451800111b60c5c013878f0e0e01f43c947158df21c5403b837506d21cc4474893b125224b40f784e3032e1ccc055844b12691cce00080bf071632fca2686d511de253425188b28e2b1c54398c07710f11c5637c87650e2a0d84000838b040a080c03b87330e6224a4474893b03ee1b4445c81970cfa138c2d4878f0f0e39643fe81490c62230c45a476586da1c5638a8077123d1d4e00085a909c623cc0f7899907160e044bf8349010e1b449fe89930f1e1e1c3c4867b099a1f543d687c9265e1ff441386a10a3a4f94a0291010a76176c48447158a1e13f43168205003e13f4282801711ba112c1e183d712a645142eb83dd2b951be627e80250a16005c1bf837906e61be42038715111e0f0c42a471586e61c54399c0771259) (q (ReplayFast.packedGroup 6 0x34ce2b38d331a69394e6998c2c9c87585cae7847d252138fe35994249c3b10d473195fc968b0c841848b449b1f1fdc365430b861627a216dc6450b9d0b461688b1f1b1e30b2168c2db05a1375627f84f70ae50a5614a8d3892c700f44b14a2b807600fc7ed4a2594562894674830f1699364628d963e945328a4bc046198c322f8c2b38b8a9b1f0c9462e4d338aca15846174cefa4a211fc9244ce5979a158c5e74cdb802a4e022d4c6d1105906e623c81b8890f134c24344af82b212ba1f3c5a907cd06c601c81b099971484c1e40c58da6031265fc6d72799285601e93ee911717d450a41a98352222a43fc15910fd130634584c093f308444fc400d855a0032649c1ef2a65304e01994ca97570e9ca174803898e200a59fc38d2e092cf668b8d190c02343a59bc327159d072e0e58ce9062234a24a0c94105a9246e58b8c23187a30dc5c0891b17f128a69878a2894ef0c146044a4b98520f1461245d18ba22582524d58b0dba03f2523c2f92d5605e2522ca45148e0c6409d8c3c948f308c18e8d16948b2fe409d8ca6948311cc49d9246947f0c945bf4a3d8806101427f8a3980364c9a51bcc4f184e0c9458d41a58bee069498d4a358d9a5082519c2f505f6081447d4a31a49a28be93383df1f9128b6627976d184d28ae9d88b1a94532d241848b3c944f289c20d841d1bd9289e77c841f1bc928961908309167d288e5e08311175d28867c5841f1f2d287620c921293d327a45a9430b86162c8a32cc6cd0c0619624adcca7196a256c6574a1b8de236d2279c41909e5286650c8f1f08223c9a50cc41f08263ee20afd38b126a4e94434406d82be12440364a17b0e247fa50ac355053d284e050840494234a6c9934a0f86aa0b04ae2488981da2222506c5e728c504ee18a8323032104ce099813b0059282e0a69408941305340be84330e25204640892fc940f1b541cc4a05812a1ef2501c8892c364e62500c775140208fc11c8d9a8ed31da44094a018eea36a411d8e2493ff4cec7c549fda04a1084913428b8b5616b414585b693f75314234899293f31dd49be49f5abba27d24fbc0eb131927d6b1494bd07a527ce1d394b693e34ccc42a49ef849208ec8c545b383ea16ca455c1e311551ed623987b48147077c051817893db375439149e998620c3c67749e79f26488c124912493cb50dc3fc413fa59a04fa4f0c213273d27760c6867485370a6c4af49d98daa5c9a4ebc5e70c49258e0208fd08c87630c3218315063a2d42321c9630321154e321855293a745c488e823d2401273e120824721dd273611c919692c70c9c1918b2c88c7258c7f8414188c605024e5c38f03d52176953885c938f00d4a6349c5971a2df41868b7e938742348e3847f2385270617d984d05f926fea768674937b43cc7a849bb89ea140431249b981420ff420541b9806606e24dbc32706422f02462c68d118a07aa4dac8c92ffe5b9a4d9cb0f162a0c6459049b1846208bc27a950090bb21740c883232ac926be6098c31061a31824d6c4f7077526ae47d8cdc935301f453549a788fe3e824d2c8fb05f9268e08d81909343079c0c7499f8da6197a4cec5230a4e5ca48b0499b8a521a94a0f4999a4063e5c1ef920e932b4d8499e49938d1e58aa472c01b11c926462f79376931f59fcbf98b6e931b1a341ec4985804603624c1c5e70c5613d43244981a53608ba4bfc86110a925e6b36846492e71afc1aa82f886b70a6c1ad497186660a2c33a42b3a25644341599060929b253478e83e32e3125be17d82fd05820d1a479d12911e642ba4b2c63f06665c52468c01111a1257e1988cdc86170c2c6094951a6fa08d24a6d027205e0f8478d493f85d61b2a49dc47d10d124d6434848127150fbe26583ee92630f8c1f09231247211c4919492da07a40cc1ef8f2891df13fc4774929a046406c20a901e924b438c85e83e31e81248e2f783cc923f5b9486849179fb63f9c2088fde922740947ec847f203d243e487847d08fe4812487d1ff0902489a484c47b2155241e07583d69207240c85d8f3f07be431a481c90307c60f7479b49039e6a0f8485948ffa18a42e41ef8f3c91fb42ac9138479243523ee3228641029d23de2c486ca91e70abc8e948ef8a0e1922474c9532c460f8cae548e58046059a471c66b0d95125e24b86ca910f0794443818e91bf3c6480b83df2031237693488dba46e3e941ee8fb086fb46b446d837d1ee1236e1ee83df1eed23660c081ea91ab154c10d48d38c7e19d2468c4f50469232e916922508fe42ba464c6bf0ce9231e56d8ad50c022b72462c49907a9230e296980a918323044618a5302462932461c11d024229ba460ca5f1562046c53b45b98b7254fa3b7d10722963ff48a8876f22ad04460f081e5022122fe10d86a69177168c72548b9861a064245ac1b7116722bc39f44bd87fa12f2222c445097112a62549522915f00e438786fb2bf522b6a7b820691571b0c25f48a7a43606dc80e48a38a4a00fc4f948a18a42149487340cd807603320e0c57f0381051e31a8146913f433415d9146913b50ec150400d812a003244dc4b71133162420544b5896a258244bd79d0735225622284be8edf00e43b748938d0e06b23fdc44b0fa7128c2bb47b581f206dc01c85590e1604aa279c0970f7912a659b8d9e88bf14742bf83a7095217743fd84f30f6a) (ReplayFast.packedGroup 6 0x57741ea850100ca0d62172c2e505ce4c3e1ac896103d54c1e39b92c331354b8e7e6823b232d4b6e124823d1ed54b1e11e8f2ca55358a4117854b00c6110206ac0f907524aa2068c0d101a94b1613f8346a57718d4ac1413d827a0d02956c0ab0b0521ae009886aa553025445b51899f6a08ec8c452a78a4a54bc97b529d90860d121acc1eb06b23f7a8fcc6870be5456eaa78a42a263456c8fc9130a4f712741ea526b98825f6c54552698bde4dea921d4b118bd47168e29242a4cf499c26984d1187d499e5c784cf170144c68989138a487490c2389250a4c3134430c515ba2b65fd4899525da522492423a9282a4b35dbc7cf84711f4d474e8e996ea900320044cf523da492413c2099276a473158c98f5237834612ea918d1391f4e08ec8c2520f821a5e22906cf5b22be090c87d51f988f611bc8aa51dd815603928e9d3dd0b9147460778286854302ac995410b82160a828e1cf1304963ff28d6c3231615224e11889f90d12224a8c7c4f509fe1404a1c89aa912708443ba8231045e26044fc801b003a224a8c5d3531f4a108478d5083848a092c8ab4a17ac3e49ac91c83e124a10f9e50b84a307cd285e1f38a1705020de4841885d07224e6455b97cf0d8a04bc1b395c4a107285c1bf85d72ea6285c1bc862921063a9e6b98ea70321420e84192049447288c8c58319060233ea516d7011a71288e8c58ce9060e34a250bc5d707ce285c140849f088e288c1bd836910ba4e6455b949b2f9d288e21683d52bba063c1bd9310938b288c4e241cb839628b28bccb7f01562a12511ca2306460c245da4a178bae0f9c140844b142e127c22391792efe463c5224a178896175c8d69115142e46e661f8b8109a630d28d6c5d72ea5463e9cc82c72f9d46360f58991013e21828c5c19119560c3464c4f699ed260fa016c68d03d61f6c068802ca30f1514c1f4887910e09c22c9c5930e7545fe08195c4a2f7195428b81b88d7b07dca5343e78bae09dc35e849d0896111c1f3917990aa20b48b643e7889e0f9a35ec5d70d7a112c1408b5f108a111c8b8d0b322db23744a6916b8842107cc2f5167871e53147a2482d87a60f54377c4ff2b291af62eb844f0d7a09dc24e842d088e112c1ea83d3003613fc20391fb07cf5d4c61b8a87162e30cc61a83e717d51af688a85d70502111c225844f2ea620b2216c6bd085a1bba841cf9907c648aa416ca87187a308c58b882d18652cde2348eb496272cdc84149d993b22c4a8b2c493309d18f600e80d9020d18ee31d863ca2c74ddc75a514b8d4a122a8a2c07d162936ae2c08daa921f107c7d043f1883e0fc2484c90f214624248584a2194423c6235ed2010d7a3e2a1f8c03d07e145062c083f0905b1b5403e882c814707940515115a22a2fce5f9841d083e48925f9d0230836407a5a1c0f918252c465888b4317e544669008f8b0492447288bc2772c51445690191ff0842405a887d8951689443613b93269b5714846d592f696e33e6415d8f32946f28dc5b88b4d064e34a2883c5ef08c92cde8838321166d441e52c832314cd43f688782ad22713d2687e82b7055a3d2287ecf8905523d6a87bd1cb223a0ac49024b1196222fca7b2c01107b12d16595891f29d50efe27a83be93d300747b2430b93d22d1418550f593f22842859c06b216543ce02495eea1df3034613830117f943ae2dd97cd259143a635290e393061b2a86dc011003a55d286ad6871521431e78c902104923fc2860d1750476448a25ac4b503d542d62959390a167593c1e995dd0a9a0bea849c5bb212518f631e83d8a127035c1385083949e2a441928a84a0f71b2c07586489ecb006c0d6929a9ec70044c0f4c1191f60bda43ad6ad26d9185630a8f5504723d9230ac245047e43d2307c8752a4513a630a84e90c1d2c466088b21060e2c42608c31f1821390e916912905760ac4857960323a5247e48f8f629657390c83d8b2d06122caa83dc321061e325283ad07704763cca822cf9920835da4895502984723cb2813d29b27fd095e3318256a037070c94d425784ae179c34b50138a52140a801cb210ac22c7a7fbcf930d3a3e5a7efc10705452d0ec61831d1685397e8418e5f055e0aec8ce4f1d8c7e3c727eec83312a93c761418f1c9f73576c17e4f9b9f360f627d9c5912f513ec6ba0973891ab56d446a43fd87fa284a7d7c52525293c7678e82569f57048c0908b009f5328ac97b4f9ba69e03aa7b8c6d325b53da635295e69ecf0e44083948c9ca713d483d4bf38322394c0c88bf306262c3a520c2a32d725712083c1072cad21a6966814282bf057c434847f14813d8e588830116293d7e36386749cbf43f48854e53864e397a699cd331ca53d768569127055e474248fc31b308d245e48b891f0832107c85a4f1d84560eba4e5cf1d13953d162c38402896b12d497449cb965e0c84653410b8216041c4e5829e9ad306442b38d689e6f161c2044b4386062d0a608d8c3060a3042721c31b062a0c0c59d4cefac2e390c6774f1f99562ccc1908bfc9e3b0c6c18a8b489e2b18b447bd6b90bcd161e2c388f69e0f06dca444d8fadb2363a77ec8992bb26012760c11b02f5021623f80848b13161c2c488e28b7316042dc49b38c8626cc76083252d653b06c228c2e9d1760144a84e63862a0c6c5a64e5f86222caa72ccdd3083e3a6a515c0431455))) (q (ReplayFast.packedGroup 6 0x53eca73885d1d323a7428b8cdd833a1dd46d4816901b61bc4712493b8cda2862285c19d0196078c0e244bd99a233542c88cb6833b113c3e980ef033908b6237921c833b032c0ce8135026e03b49d9419d8946032c0ce9389038906760ce8379019506760c280cb06e60d0407681eb0d36032c0d1819d04ea0dfc227929901da18a424f84490a165c84989822d0776193428993cd097a5a146b4422d927608b216dc2f505b6337291ec52127e21aaa910c52b089a0eea3b7c76f20d9482607583d89f3b522430c81231ad10f6ea4394bd07b536be280961b297928662b79462940b49641229130934328647ce49618aee0e441c6948903963a6247ed0a5242211e49044237a47a5bc411b40cb8946032a449c247048a3e8a2fdc43702b5152e220815b814250744b040cb8892524c06580ef02b65f3c9dc80ed07224b3422782752166127ca25844f0aee2534216912d0a9625f412282471f7e3e8c20e846f28d5152e22793390a960ed446e945727dd152e61e8c3b186e3294619415b8892524c0ad93b904fe09d4077849f089e15dc06580db0bf65d4c50087670462152c44984f513ae28122fdc0cb089e15dc24f933928fe0ed42fd842d1b5e27122fdc82d10a9056e2278577292603b413f827501de032c0c79389134205540ad8449118a2604a259753089e15dc99c88fd085a5dfc2fd89c49b5f1344c2f48fdb05a0eec32684f92d02217485488fd08fe48826c7c06b0859286e0638882911319ac22088e3014250fa065c4a301951c561ea8daf07a517ee26883b530bd032e13f80cb0bf60b3c44483408bf7032c226982d031a113c13a8449093e09fc2bb80db059e0d04314940d0d261c52065c44d0196063407682990eea113c2bb816901b617ec3ba8169089e036ca4493dd09e218642688a1b1c6d17ee6dc8f030bf638ea285c1e3089e0d4c52040cb8892032a25ed4952505032ea4981e3089e15dc0c5818d04ea127c930804b0a5e08b442a80a11426101c9e2889b0a1620b427f85070b0e12f40658648845b15dc2788cef28d5032e22781e1031a127c0f1818b00360074065822d28960bac6c7947ca4c3113ca4981e1031a127c0c5929904ea078c2bb83bd0776193400980150a2613dca258407279a0e84a4a926129115256824842125114f36227857701b613c482491c125064a2c9e69288a92709d413f88a8a91b158432e4fb188d20b524f5ceb513d608e47d85489aee65ed299ccc49189e31346528c4085bb0b748fb9161055e439a4cec99d26713a467488e9ca9075b74b60547f97d630cc6049693186d51f642a815f28d734ec6a58d47194a3532a30d1ff08ae42aa8b5c0a1080d1c5646e894d22d61c524f3c66d0aed1c56ba6871492fb25f44f3541d896e1022502ca0511ba2534a0e841f28af1084c2e5455b07a4ae4af9544b879a5ae44c8475389ea1d4aa1fc4b71e6d1c5689695910e2950be343966c927f09ac49f4a03866a4e6455b85f11405509620d89dea8430c0418c8cfe917322e464d541d929a4fbc5025419857255428c1c23923052816896837d129a23745029413885a44b415b8a16a81b1d9c4fa83d30a02586aa04c76704e2424cb6f53f5a7de40bc82a841b209d4fbe9f7924f083a4a3a9f7c421083e49222dcc37d129a16e446e471591ba2534a21837c821b043405084b30e294f9691190ad036e408234ac6952f41261ea628986a7c3488c7c983e124154f7628d85170a2a45829e7d67d1f994f3634e9442a797281c8c8c5612a9d021628e80849f5f0834b968faea2af3f3479f82bb1ead1a568ab8239232117062e08694a78f067c95088ef1e6d2096412968908d94f162598404a7635d7c2c184212eb146ce8d9809520613e767d28f9d08323c6a9bac1f503ee297a44ed37511394eb62f7907aa4bb0d9ca0a51cbab862bfa8e2c47323f946f690282b12395420e1b98379068d27c68e2925c92fb420c7e282471ea90446138811110f125c604a8097237924ee20689f0926b25f44b8445f882a117a0d3c93b126905060d38140a757175c376489b8142226a4a4c017089e2522441c5a3110501b6008806c92ff10344bf453d89c214f2014c521005126d67af89b492e318fc4b8445f88e2117a507c6c1141d24d61d9893492770ecc49d4895912a13e49bd53a59f3211c47c843b1864e0ec29b2cfe320a611e4823425b812a54249b2825a915b00ec456539ba53e48129c8c0a305f11196b7f846508d6521c1348108a61f16ec06b930ea71750e4b018159294931ae63584c318d14d561359752a4b349649aa51899f323e2c23a8f9093df40dc82783e11e4526f602389bd231227bc1e553839e263c4415d8f28875b017c1d652a98c5e4b249545381ac36071244acdf903462252992d32506814df6421834280bb070c02e44b5892a124c25a5375871e0a729b9c0612bad17fe1c0838f0bfd4d7605f84faa6a71a3493d53498576240a9a0c9e9264d3e061ee8f808bff07ac2ff86ca93eb521c4fa533f88860f5245bc095074a03dc45b533b96f202ac5f55331971a02ac5484985a62257bc4c28144a65300dc0208f2a91ef23dc315532591f604f244ad37b1bf2140444a531d892211a280dd29b05d25a7217ec2cd011d05e6108822f0eea406c988414390d6050c0bc810305f920062b08800a6270e441e989f52dce) (q (ReplayFast.packedGroup 6 0x519ea9990e520e2091c98990b0a8135e1c85f8fe9083e439a9fdc3c921a54f4e2eb90e4a79b0a9c1a3539db04e1eea9cdc3c921a60fe620c857f012e52dc91e83f9099a4382982c3e3217d4b3e154806ca1df43bc941925b87c2496a962c491208d4a7e2129528892b17ac24a51fd8ece424cbf59408a36f46dc7ba83df235d08061009558a3ef13d499351f5a3ea4e6c91351f5a3ea486c23a91fea3eb4a7c23891fc947f28fc5c651f38d7e1b1412a51efaad63c0a8ecd01d08e240925e1cbc3196a0dfc5d14bc386f60de41b68bc2993f064464f830d1969352601e946e9a0b35246828cf123b2351a8f5d411275d273e4e789d2a3cf3e641588f7c821750ec08551df8b024c1497e51d5a3aa5a5c5bd51d582365b125d7c14d27f52e4e26794668f8b2ebc5dc87c517253c5e35f89f91e2d46762ee95a8a2df1b541919620a23702040fa86d70aca5e74a5547eb829a07b426393d3023a1faa850c81d089232fc5e250158ea60f5a7c4c05f1d13011c97c49ab8cde15da370c577273a0f9a059c0ef2f6d01b64d5916f223601b411c823d23aa4eac8fa406da2363a24962873f0f364b3c8ef86e1081a21ec0368f8907c60f7c8fa91e70bae02cc27391ef08de47ca273c545020a53f4248846709f21a2cc19843b25a502ce962873f0f36446c96791df0dc2103443d90a108fa47ca036c06d23d64b1439f879b22364b3c8ef86e1081a21ec8fb87370f3e03bc05991f507ba479c030955509ce12444c4842903b24052059c0ef258a1cfc3cd911b259e477c370840d10f6175c9e185770f060224a2e84a126ee139a036d11b259e477c962873f0f361b84206887b23e611f4850806d28ba3e22036c0b3002e4b1439f879b259e477c80a91f32236548c8fa955b23de26ac03783df279a479c00d806500da55f2059d2cf23be446c962873f0f361b84206887b23e611f485090150df6036c06580ef01663e240d78f6327991b8688d91f70a421b8406d9015001e58448ce46e1a2364b3c8ef804323ee1484962873b101a1cfc37d87370f3e405403c91eb2a5e3e2437091e707ba47d4a99c5d72a631f4c9e146e1a58a1cdc3cf901522364b3c8ef80430e7e1bec39d880d23ee148403c91eb001e10d48ce86e108a154be1f183df23ea479c2eb9570a79b0f8c1ef91f5279a479a967d015259e54bca348f88a59f47dc007911b0a424b1439d880d0e6e1e7c21291eb23e6025c96794b7099a601aa97d11b258a1cdc3cf803b0e7e1bec39d880d23ee148403c91eb0792479c1f0952923e9548e88d8527227e0f8c23e8f8907ba548c03091e6a58b446c80a86ab23ed4abe02281892dd126ae8fb92af1f124054a9791f51356467412f911b001e4d0c15392c4aa5f446c9578f891356467412f930b0e6e4b0c41a91eb07c60f848ef83c923cd4abe8fb89ab00be467412f931323aa4be488d8045202a428415a9342935754bc8fa92af278654bc8fa82032c52479c1f08f890b9e536c27a84ff031a26aa957cf892c524abaa97d3ff00ce151c11893ab2a614b162a3952f04624ffc96280672a6303ec7c1552fa23647dc01a952f233a1d5496180950df61cdc058807f0d554b16962839f29e14b160658673258954be12f95f323394b869708126aa474dc4850499581422652a8ccf37004647a212ac6cb0916519412a5517889e352a995d32b1109544eb2796292e1d54469e183e6aa1f0f9c143538b8bda0b2c9c5913aaa0f09dc9ff501ba0362602a80c43100d60f9aa7dc07d150d3d961dd83bd09ea3d92a7bc52b0a0553ae27084df1aa1125e96490930b76125c3b354e7884a4ee2a72d5ed0312336aa71d4ef270a1a0c35354d3af160edaa65cd69046d531e46486a6a96f00eca9895aea8835424a20983c8d2b284c0e242e5af425e9434a410b85ca042a8ddc4f909ea46eaa48d315298a52423b2c3a90ec94f4e0cc93d2a963113c04648ed90721f843d688eca95f464444254ab86420e6aa52c14d292d43a68748628a9470534bbb485f8f22217a0fcc5a303f1456e192915aa93b07cc03e86d5064a526ebf094c2a92b030499084330dfd524e1369722a8fb14dc22f546bad560bdc2f6814ea21f272c6118b17062e2fe212ec58104b928ae88789b292c728ac4b15457862e25aaa25d49d27f950feaf28956a83b01546e98e252e5639a2a06d12513be47fa351c6d10d454f760db88aca06b107c2089034a79b151402953c58d960b9cbfb53b3858e1ee29a4d37b24b14c4e0c693c28113005400e8088a41f016c06c45538922154a877cfbd07963c8a78bc2eb046124c692c893113e1210e2268379108609d4065877d06da0dec1b082c105fe113c78b948702ca58a424d80ed03d6483c42a84f119de43ba421c27501961df416080cb077a0eec00884f5264e210a930c5651b1548761f0903693eb58a44fa4af38b4a2bca877cd4f178e343c6a58d4d2a9e4ff2358c6b12d493e1e9a48a169e2f032c252481f9eee3d5c7db8f3f103e3f3224ac49507992356353938711a9337629b82248a173c5c0078f86833b045c44c86a68193161c06440cb81de142c90e80cb026e113c49d819d243a142c930933713da015450080cb026e0e441c681af01b63ac466e90ef076a58fc71d83e31b3549860ce921d2af6142a90ec50b0312113c3e980cb0a1604dc0ce8391071a) (ReplayFast.packedGroup 6 0x3c0c39b873f0e7602544ef92c32eca1bec40680b502321c92100c77504765fecb088e74816f1dd41088393071a543a006c0612aa9002e06594f0800701541008527008602dc2eb896919362804105873b101a1cf440a873f0f361bec39b92c307f64bbc0898555001a184c20f88530016000c6d088a52a7e00a60f7872480070154293804304161cfc3cd8853083e1cec40686fb0e6e1d8c3a192c3000639a49c880df0e49002e20f85270086082c39f86fb1cce00a445281ef2a7d000e3ba804f07220e3415482d92932087c27584ed0b4e610c14b800b000622b403e8e4b1675184e977805513da37c46e782b10bbe184c6f2400d80aa149c0218a0104161cf43bb87370ec64bbc08985550eea05a449d82d306f20dec0068df11b26373c6e9872b07be56246f08dd90c9615bca7e400d8a4e010c105873b101a1cf43bb873f0f361bec39b874325861dd420f88530de2003406f80290e4a39a473c958905b21804a4c84eb0b351c9620f92fd2be6029c452983d09a61b3c9d38725263d00363ba838307220e346d08d8d1b5236940068dbe8de31bc43ba493b82d2280402a85270aaa1dd474d841f12761bc637896111b4124ee20f85270086082c39f86fb0aaa24ec6d08da91b4a22940f78c629277149c021820b0e7e1e6c429893b083e1bec089855507be037c0148c631d2239a474794e1114a06bc98840298a4e010c105873f0f36214c20f86fb0e6e4b0c7338029014e5a9c4524c638eea0b641548c629d370154293877507220e344f68df11b26373c6e982b10de20b6464a81f718c5326e1c9838d23a125a61c882cd12d2258e0658ea087f7015405b82010bae149c021896304161cdc3cf87630e864bbc3ba8e871b763a6c1ef82d905523b2ca4c80fd09d613b47768297020a1244233800b3066129c214843507f63b724b1c77504763a840778dba840353cc05b80551b8e258ca04820098c70e441c9838d18c63254a1f8c9a92c7107c7204201807a387c100953f0dfa1e7449e8e36840300f43ba838f1b36387c722804f012a54fca0a86f51c4608041ef8e331c561be62f594fc816f53cc02a89630e460e441c9838d016e2804a0486f90b7e0a1c06590268df31dd437c823b1c3e204472046f99b4220446dd40b78df202dca04c0db2a2902de2aa8391071a0bfca0480cb150a2a043398a91140e561405b540987220e34813c67306891be637c899d071a0e4c2eb82870196036ca79872300aa0e448139391083e22a451446f9871a0e4c2eb82870196036ca7986f91402559c9c8c0551cb25072813ce9b1e1a39046dd8e19057212040b990e09b97372c81348758a8e21d29b2c2a705760ac47ec9603202125de4bb907684cb1b5cb5e4091aa7e02c40488264a07743240db903aa60b06dc7e352f981ee01b2969c07f0102296a93bc44f01962c7a421c44f0aee210a8c7c08908d51e061d287808c27147423d869d0c2526061748980a30759843ae4cfd902e4cbc3b692d484cf16941334225832e085c21096da801333f40048224a2cb1d4450a98992a7d43ae00e801525f140e681c8ffca09f027c0688406a073103481c93b91fc940e682183c920721034a348f2500a260b432683bd0776415c8248013002a13dc27c82bb080e4ddc82784290912156c4a7c7370e7a1b6c40a83cf09da253a4d6c9ad080d439e1649142a1cb0ad412294fea087410c20a8419209d4386a7f8009138d410e821842124ed260e362898284030ea410041c18a420702869c1f5295536be06b90ea83d3077c6d740c983d203221acc6c306b1018e031963492c70ecc4b14a0f8d86283a721c2a71c85095e29482569e3b0e4478e446587221192146d6ab2721050e1468142a19745944c849838d8e260a1acc5f506b11416282918e8e0b012438250bf83da07bc0f88a58a1634d9485881a708e64132858c47108fe3f82840c4711e7541c6bae908120e211cc8aa508188e211fc8344965a21e2d7c4b28a28836303d4ab981b086770cec1434fe981562f7a7a1d183226935767a186d70da235727a1cd150d9e3462678cd0f19e2352c56a87ff16ad0fe615d9250834f0fe485f90e7034e107c7f441a7a0e2069c86983f9217e4b4c7a183e321ca3fa487392d31e860fe485f851f275642c412281c121c1069e9698f4307f242fc98290e507be432c2a291ed086a42041e9823b0922069c4ef52d39fd241c41fc90bf21ce147c87080ef2812070496990d2a81341c4a9990e5048e4f0485852d3a0e254cc87283f9217e277c1ee815f2196124421a89888437086c969539b886a57f2982c3f926094246250876687f341c41fc842521a643848738fe9212222840e043f9aa520fe2848c3f92a663d0c29590910476140c84043f99fd24e6c7a183f921a61094a3443f9a0e2439ca0486ab0e6e1e7c872851b07f150269cd8f4301de519a0e0c419012e1aaca0481c0a8cf4e6c7a1907121ca08f41d69080a81315fc20c94b7099a48f29fdc51b0f761e7c3a0880b2a9a159497f539ba1ce43947f490710a2a092498587370f3e0f849cd90caa7a710341de4811883e147c4085091a12242fca048f430bae0f8c8725091a1223fa487385d721ca16049e9907121ce50247a185bf311e0f8420c93fb21954f4e9e994091e8609248385409a8123fa4a3385bf21ce41c4c2185812121)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146c157820d0e7e1bec6d08003266e365ca8481b71b69021601495470107000cc16877504764cdc02a80fd02de386202ac003305a0154985873f0df6103401a80831d02373c0db95091ccd020e98587370f9a000cc168083084a000c2968de52562005436181e31bba12fcc048de108e6508a041c0f7055e4c2c39f870f0a36000c29692b1002a60b401a8775009e1b0c0f18bab01fa3b5c25f81b7301204ac2398ed280ab103401a87750476000c99b82971c2a3a146f482af040e1cfc37d8ef5036e542473a4029813600a402a93131b7d01567868df100aa0a5c7848775047a070477f4055852e3c240018ee107920f84767402981360214014829700aa020c19d8db9006a3c0c8f7820b010a000c1de873b101a0a5c206859b0d3a3bd2041c2970eea07f49e1818702d23854059883f0ab63b247748737074a14fc8f795250e6a177c7424055a6261dd404d823d00aa364c0488d970106228a048c03b0eea08f44938da51cc2020e39d880d1b7636d47248da080ab1dd404d823d010a00a4001803507c20154041809105620fec001892729ce3a1c6e78e81038239fa048c775047a14dc10687370e7a1ce440a86df0ad2030c04880030d86078c95883bd09f2109425f816f270a122476981c11dc905be1008dc281871dd40fe83a90bba5cc4308873508e2163477c4091800638647658eed263213e4a7e408387c200d43ba804f047a14dc04282ff0576569c39b873f0e7a1ce43a186f30df6205436f8ff52b2646742b482a5010605ac0b784890b4a0aec3ba823d07060e8c0588d9101220654061811d0eba1d840ee94e92d1912260018dd91bc212441de845f88861c521d1d3d300050a962df8393071a5a6202ac3e101361dd4027823d010a00a400185610ca20a9402a82bb2b4e271c39b87432b260e8c22583bc87470bfc4b18003071a12245a74055854a19442b0864b07c2026c01a8775009e08f4042802905fe000c1c88393071a01541d1845f06862ca415389c7091325743c787c9280a2d9c22183bc88bf000c0c583fb9b8638141e482011c310e8e325838d1a65015604d800300aa112c9dc40558006370c702805507920802152c64b07220e34a93409b9b8e391414b8e3b0a2e1dd429b8029000607f47208e3708421a7404d84251c5e0e9c2bf845f1c66549471185df2605026e1de8002805300a4720802900060124023802f00a9021614b851b1c99015619d829700061dd40fe8ded1e0636ec70c8f0d009e228c39b83e11d960f2476e83a7012e1b6407b80f91d0e54947764029810a16fc0018049008e00bc00a8013071e0e44225844707f6148419d820b0e6e1cfc39d879f0df620341d1858125fa1224152802909da026c02a8dc289db26b4001409b81ee0cec290820b0e76203497e8737052e000c82184ed0862026a276c775074a015c1f097651b25122600980110eea07f428085d90a0e0f5c3c0840701350fee6cd82971c76000c1f084311c550e8e19d852104161cec406873f0df61cdc3cf82970006373473a8da100f239c41f083c91cdd0cee14b8775047a08ec6dc4085810a1134750408587460a9c00183bb09f213dc3268049002a004c19d80db0892101c455846b1dca3bb46f08ef1010a383219dc3a3054e258c1c9829706762cfc25283790912000c326804908a210a41fd84911dca3bb46f08ef109da38321fdc0030092011c14b83fb1c2a365c1f08e0487f7000c1c78391002a0eec27c82a507f6011c01785191b6a36fc2768dba8a330a5c3ba804f0b4e146471d8ec91dea3ebc4a78f028b4f1dd473c8ecf1c8a22dc03645198a320f84765451989da0f8476244ed836e11fc2108bc687f7000c02382971b2637a41f08dd887471b2400180490d86078c363838d038a223a14bd5152442000a100ce110382382207ec425000502de85f97032395026e75e8ecb0832376203bc18f2959015603c8e088053373c0078e868013149c01e820b0e7e1e6c429841f0e76203437d87372586584401488a48007000c0048de9000608040048db91d6238ec02a803d00ee385497781871d0a0cdc74c82a925961cdc39f873b25861bec40697fb1e064afc73a96110052542203bc0550012000c71d97fb2c723c24aa18e85055e57d477a400980124c4c04d8077040201543ba8d9b1b2e08f46dd841f13be11f46da409b801208040c38dbb0eea080400481871b3608f403b80550d561cfc9ab879b1b6a24f46df40778012080439181871b2500260048e25040236a4001833700aa39644ef83dd1d1e03bc03095551bfe11f474a400980060cdc00480cb016e032c02a85191d4216fc03b8809100e1d0440689431b8e390470f841f25f901de2df80cb0eea14dc02a851907220e342b4864b0312435442e872306f22714055844b2efd002600183370eea14dc02a851904020e441c9838d272e52b448f8b451ebe0024512803d00ee1fe439c83b50dbe15a42df828701b65bd40778da080ef08046cd80550eea289c1648e2305b20b2471182d31bea0a9c02a8391071a0f7471580ef19b601dc4c49561088e110c9bc8cf080ef12242488e3301fa179436e807680131dd429b8055013627b46e380430ff21cdc6f88dcf0e860b64004420180aa000c10083e31bd1080602a80031d620f8c3ba804f006e0e8c71d823b0402037cad78e752ff6) (ReplayFast.packedGroup 6 0x2902067c52d06f613e4353868901620a7c295844b005656d408b83b90a26113400b837507ae10940ab849f123e0a3406743d786f60dd4226840d051a1a4ca6392a511960f5c48981118faa5104088888c87af469c8d5847f210904462c09443247a4fcc03f808d2c4503c629681172b6a00ac353844b06f602c427c8689053e0a341dc844d002e0dd424f8425123e055c067c18f075a044414340b18a5a0dec29586a700561a249c383b909f2113439284af05fe112cada811709f213dc28984f506fe0dd42268287016246ec031822908860f5c06796851956330c55897db19a1033e1eb9685016a033c03f8aab14de2ad455781f10aca123a067c809127502d65fd8bf718025f6c53f40b1889a0dd4225828704be4a64ada811706fe10343498271212621e4067965f081603c423280b5094624845089071216224ec59d91d5016206dc57d49218b065d6413ed45512d902d694c80b5142252242c1975912da09f440f40b5a53241c4858893b167602c4239847f036e186494540b192e25d7c105873f0df602d4058812300ea24842da4b3b834e289c23890dd07c24312513d0d707c2430a49dd351034e420479e44afa7860eb404484ae8e4b14b41bd852b00564e1c1dc844d0e4a0eb49804725a98e1a9c34497cf094a110c2e3428d86ea25d2015c52d270e045c1dc852b09f2144c27a837f06ea11342068693270a4ecc1bd808f028a128c080844b088610942d3893b0e4a5394a3a8269051a5d4c508885d144e4f848ec8b291ad234cc30c83e11c8621348d0802b240d2ca690a9127038248a2520d127235248a49a19020944f4e947c94a2588860f5a508cc4d24d6309a506d83d0b3215844e14a0185c6222a4e9d7db17f5118e5008462939f273c4e949f7881a4c4c4fb8a0d28d2273e4e78f42941b27dc206931328d2274a4fbd31313ed28065068239048e40224fbca0113ee283420f915d048243e2506cffd04823faa500c285083e118a4fbc239048e402420f9194930323340d3400380062602421c00310851256001849493db000c8f94869800621a209fc003027d086e001821a89cf000c273405d800601724cac003132927a600190e884ab000c12a49d78006406a4e3c00326a526fe0019518892f000c24b49ad80064f124cdc0032411042e001810a9113000c44448f7800623da4c8c00321c5263600190f2927f000c49f4985800628424b4c003278d258e00193ac904b000c412496180064c3a25ac00309692576001934092a3000c934493b80062612495c0032195249e001917e9247000c8a5491f8006441a485c0031ed1241e001918c805b000c01648e3800643d246cc0031f352316001907a84af000c12b48b780062642455c0031fbd229600189e8911f000c79b41078006041a2c4c0030b110f3600183cc8b0f000c2c3487d80063d1241fc0031d15202600192e8900f000c4eb47db800627da3e3c00311891ee6001899a8f03000c4c64775800623623b1c00326c11d8600189068ebb000c4a847398006238a39ac00325351cae001887c8e4b000c3ed468d80061a32075c00301d5122e001848a8e47000cbfb46f18006613a36fc00323d11b7600192d08533000c14c46cb80065902364c0032e411b1e00195c48d87000ca0f45ef800617ba2f3c0030bcd1a8e00196e68cd3000cae846518006579a31ec0031215184e001943a8213000c08442638006098a308c0032741179600186688b4f000c966456980061b2a0f5c00303d514fe135978e8a33000c49144ed85961ee20b7c47d02dd12fe2449376895b2ff46688ba71562330c36981ef10c5122600196b90bdd0fee15482b5213a42541ee909687ef0aa415a909c8283008ca32862b0282102a1d3c2b7034d0e8e0018a41004618f21c9c8f3111a0e46290820b261a332a1c7c5a327c610cc3e388170fba59dc2e5438d83e6506a1c1c1f52d5d0cee5a4807b18450cde0f781f11692032c56242a5835e0a945ab8fab165d0a9608d811d196d0a5e0018f1484031a9c34394e283cf10d441641e38006124448541dd8006032c9ec41bd894618920cac5d729ed061e0018a0c82df11ec0d3412b84d64ffa07ec0492b35030e266867b033207c43c787890e4e1eb441398a1037a4f2425686a320a203e41fb40b38ace45ba04dc03b0a425102048c5dd08f203e4a00408583e64f5ca4b40779a1e34ac2c88d2680ab2dcc014cafb02462c3a001c2970052000c02a80771ebd020e495873d102a0ad432a847f0d3a13a202ac00300aa020c04294688107020c048829700520cdc0f3818f295a37fc74e8da908fe258458d844f00fa2a2a041c00300ef0214c164055812200a400181e71d2a020c02a809b29da01da02ac0911c2238dc014829700060e3c1c886c7137e3d7c30f8db500aa185c14f40838122384471b82970052000c3638083137e3d7c6da954300a9020e71b8003013614b4adb94ed010636d204dc0911c220a5c77a80291d2a38dc495873d102a0ad428d8eff2832195416a919d2aad024600193b9010b0e4c1c688a88053000c0149547010a388ca768e411b8e000c99b8d9b26c637d4aae82971c7614b43ba81fd0d86078c28a83e11c560f249588e2f097e00541d380970afe6024a3985e51c65021604280292a8e000c99b829729da60b419d8db92ac6365c6d28d93081a)) (q (ReplayFast.packedGroup 6 0xe4c34d86950196114424f836f026e4eac2ea87252b8e0ef4326980321de32dc66784c919a916ae06881c507261a6c34a80cb093e0dbc09b84a306fe4e24a3483790c52057c42a8629119a5fc461a8d4d196e0c7490843d181a21b9a1b7c6c9123e10fc22885b106dd0e4e06896a286df5c8cb448466846f1954a1b894a826f127c09b81e1087a0cba09bc0d1038a127c1bf81a1034604dc1e9934f0d4504de06881df093e0dfc0d081a311b201840c782ff0d3600441de86c903ce128c22381372af2057c1b78135127208da1b7c69b00220ef442a4137893e0dfc0d081a311b20f4421d844701a2077c030818f05fe1a6c00883bd0d92079c3b384a30196005c09b814f100e184c0af89a510aa04d411bc36f072504de21d844701a2077c24f837f0342068c46c8061031e0bfc34d8011077a1b240f384a309f24d34462887f127218a4376815f026a522411b41358946032c30240d183860342097c447050d034624f87b509fe1e0409a812f0eea032c00b80d10d364ee40c48181026e128c1bf84510b56241c39247b58196005c34d812f026a1dd482780d12772062c0c4813709460dfc22895010e4b18a42eb8855119a285a388c03f2f924bda35eccab196e33546678ab1097a1af2373c1e1038918166878d4d1a9652bc56a4531940e07dc010878b0d6e20cc32c432f8d1a0f52129c32f164e094c298860504a51b7e0a6838e8c0b0cbc5f68e6306da31a2298cc7506422fb21d8c1d50719094e29880b5153e03041978b2703e6094c03e8a09076114c66408531088631e2298c32f164e02d454f82530a6231d403e849d190a529438c8163103a47745cc837f19160a046438fb317d914c605a8a9f065e2c9c0f98253072e1e2c38b94a507631274642432f8946094e64486df164e02d454f807d0c0a32040608531071a1c0c38b87dd0e9220cc480967118e232145f68567064e0ec412982510cba0aec108832f18d102ce0fb80b28dbf14c4644860517da0a0464386d3190202d454f8c8708a2218c34d81ef173114c63028c8918ea1b5405a8a9f1902030429894c300fe2fb2302c605088e321a302c60518ea0db43028c7517da16fc2bb8c890ac231a418e839f016a2a7c5f6807f1f2a110ca34902127de31e2302c0b5153e3224a57853186462fb205ac44f019602d42988275164e321c1908a430f1a207465f8449190114c613a8bec895f168c64e4465889231021e3c251077308444b743939a0a32da1a1c5690d0e21f217bc6cf18d90a3639a875c84573344acf8d80835b180c915419b81020c6c76040b584fe09d463a40b18bae26aa015c0b10056112c05a8a190cc65e7c0b3c6a50ad102d630f857680570dec058802b016a4ac40cd8425089a005c24e80150026185c251836906fe50bc22181ad02ce0a0c4914167802e00548a180112da21a940f5825502ce5d2cc4a419da07649920cdc0b10ce202d20abc52127e2082a078c3d507a600748a194bc816b02c499b8443089600ac226801706fe0dd4206869329da27b4a13862b28ca23dc01785e70bda09ac99282f726aa217450880b51eba18640918393210902c61bd802b256200540588117068502c61bf80b10336023c07894f5127600ac958801500264a64226801706ea0da408b86a72b6a22fc36381ad0d0a055c221819d089608ac24e85768457005400881670a8a151c2989071094a07ac33996d11456097c14788cb11fa0d341598051047655ba078c36901e20dfc01592b1002a045c00981ad0d4e531c015844d002e22fcada92b1002600440cd837508860a3419f40f186fe02c40cd808f00564ac400a8117068641c40fd83c1127642c4017844d06ea1034349822b03225ff410380f10e7e1cec40683b9023a230408c88bd00ea029437343b9834e228450683c721b10d0eada86de845700ac958801507820dfc0cd808f06ea110cada86c72d0a01ac38a948706864a94147419b816200ac226801706ea1034251844b0886109498c92b10782045c35395b5117e127c00a86890e2a17cc363893b0ff623540cd907125321a4c0c88d690772181497b87370e764b0c40682871386097c115883519960d0442e9216816300ac226837f0162128c225844326324ac435395b5002a1a241bd86c708c9123ebea819088cb15dca4495cb095a06421ebc7111e250ee60d3927f20ae4a443da928a856745d4802907722e61ed48bb40b186f602c2147c2b3051e069c1d7c2af00d90a3e158828e869b14841a640b18056113400b837f01624ac40088013002a045c35395b5117e1a2436381ad089a005c342815706ea110c14697b109490a363418017119249ec78e89d7075d055e2a39487182219cc25241119e824c1479340cf832e0d3a058c02b089a005c1ba840d0d261a9c45f8683111602c4a7a8547051a055c22584432a3e2d145088e5f2c46033c72190410a3a04421a6c51d2255055e058844d0d4e1a0c34283751f06005c1a683b8816311341ba844b01620ee2078cafd1786527453740cfa04a4d947f840b18d4e112c445868300560dfc1ba844d011e0f0495896850022110c0ab927b068500ae1ba844d09f214ac29686a70d1200ac225837b01620a7c06780f102ae0d0c9e1849d0772117cb4243b999562ac46688b330ffe32620abc37b0d4e1a2414f94c7254a0a1ca44825f2b96) (q (ReplayFast.packedGroup 6 0x147400c83f5007a107c9b783b70f321fc435e8ee700320fd4006804d007a147420f83b70f321fc435e879d0e821e549618e39277e0a9c1588e8326360d240538e7287eb0064026800d09ce13ac2cc842507ea044c28543f589ce13ac2cc84251db20fd422c459989d60064026800d2772166470986bd0fe2203c7248dfc8b33003402684eb0b3238e415d86048b330064026800d0d7a1fd43f88741101e156c7248e208a1738c476c8e0b0d7a142c2ad445989ce0064026800d0b323b5422c87cf0fde1af476c459989d610941e4952928d2193477585991b6513ae00c804d001a13ac2108eac89d73ab4c0b87f1101e392473644e780320034026851d0d76138c0e681db0d5e15fc20c81d90f761e7c37e87411016139c2758e2889cf106427181d90f6e1fc4c0b87d108b2139a275c0cd0d5651242cb44e79dce38e427181d90f761d0437e84190076156c9df950b1c260a9c0d7870487a3138c270965280331a6c275800d009a3ab41e8803d083e4dbc773801909ce36da00cc0ef0031139e1ef83e31d8e3bdc2eb84e68033005c9578189267a017400c46e78832107c75246e18ec64f0a34dc4eb009a003434d860b0c0b138c71c93bf0e6e1e7c0ec86048d3713ac006804d0a3a138c95e86059db210941e4929f28d23b1c77b83e11b6d16661f08ec289d70034026851d09c61a7423d847108fe0fd47548e0f29ce4af476a43f5809a1084006869d0a3a138c1fa84eb0b32381c1e4869a8b33138ca73931909f253f495e8ebe89d713847518e03021a12442138df9022e355a1fac69d0a3a18147018e2908421a7401d86bb09c607340ed84e107ea3acc9d58e8d056e4efc9f987370e7613ac27786db101a4a9c1e78599000e01442b587bc87eb00ec28e80571ca20f841fa8dac8c0b181421294e7253e51a470b83e11b31181627186050d374af4705460589c6547c30292bd1c611816271803b257a3b6c02b8e5507ea0f846d843f581de55b2026c00d09c6137c27086051d6e1a6c77d847108fe3bbc70d931929ce547c9dc84f91dbe3c1420694fd012e0fd476687b30a6a1e841e783e1009a4dc46de469b8c0a3adc34d8ecd07923b7c77d8097001a138c26f84170d1a0fd470d87b700921f44958845909f2607234dc69b1e0a181475b8efb0dce3b7c21286e08dcf003427184df012e105c34683f51c361edc3e887f108b213641f08eef035e4abc6de46e1a8d20f846de468d812e138c26f868c8d37181475b84e309be547c70d8efb253e3b7c04b868d882e603c34d4605801a148c3708ecd0dce3bbc0868edf0c0a11ec77d410d892210d41ea810d0d191b9e373800c8dc300343708eef0dcf11d422c87d10f3224f477d46e187be36f477d800d09be24f420e847b0f321fc426c81af036e4abc70d46bd8842605a34dc4df082e604234ac4df1b6236dc20b98228c870f746ed46058826604c3d892c08bcb12440f3450b8e821fd21e8c47b0902384a006cf0f1c8e00341e88ebb0a160f7c768450b9be6003401a84e30a163b8c0ec92df0f7601fcc13450b801a0f4475d83e31e16151421a91ed07a639947808491047650942378ef2882310441f943d19be60f44785852b0a164a7c771450b801a138c0ec87bb0bae140c3a090991cc90f4600684e326161cdc3cf83e103b23b441e48ee2801b37040778dc107a2003478594f51d761034780931328ba3a7c0d382b52be900366f9800d1d7610947808ee3038208f4285400d9e0237cc2f2873f0f36214c0b783dd001a3b422f2c6051be50f466e083d12a663c2a1e8cdc11be60f4475d841f0bca1816355824726263a7a2f2c7370f3e604c77183dd1da238742d5c09f13290f466f9803b0a42548478583d11dc60f2476880570a170eb473240578a6a138c270823d00ae082c3d183ce87a354847858df309c607643dd8741075a1aac11e8e64872701f41c6941702ed0cae2238d0c842b460c42740fb968a03ec4d941a181de032c0d0827f06f22caa0d0c27f089a032c1bc86430c7e09d40d0844f05fe08546e588750f06586a10ac0ed01960de44e583670c8618fc13a81a105fe05c47558215130a4c9cb5692a10022586c9b48854842b0d9c1bc80db035e0bfc28088ab042a091c1258f13052a3d6210ac32b1eae3c947e58f770a42025410a432b85fe09148ae8ffd052b10844be42159eae142c79282a90655068622682ff06fe085422781a107120794c4a837906ce1e0c45541a185fe0684bbe421585fe5d4a0d0c0cb089e0b445af859130a20a520cfd5ab04d6179209bd60f227104d6a2e86e081a3068409b869b01a20e4c1de8013077613dc20492c9088e032cbef40d18342111c065869b093e0e4c1b780d109460dfc0e2837906ce0dcc0cf862902be04d493c84092b8e08541bf84a30c520684223839301a21a6c06594892b961af209ac0d101961a6c24f839306de0dfc25183790c52057c0e281e106e60f440ac81a1088e04dc9648441026a389cbe7413585fe04d21e8c1a1088e032c34d849f07260dbc06884a306fe0dcc0e2837912d218a40af8a23026b215409a41a186fe03441bc81c503421a6c06585ab094618a41e8849f07260dbc09b81af0c0a057c1de83bb2a52193428984f9115641c40c6893b02d22cec87798030e2211fc97c460586fe128c1bc86290b56063406881c50342) (ReplayFast.packedGroup 6 0x19b431582a700a60b2c3d28741277e38e2165c00d07a257a472d40eb80a2015c709846f1c1e076c70380cd01d6385a121c6db07a257a46fd41db821a06920ebc90b2a5506960ed80510032015c26f81a51db2382c0db847d09b21fc43cc88531dbd0696028801900ae00f40d2841107e906960288057001a0b2c709846f1c1e069470b83e31b320f741218e06834b076c02b83b3001a075cbe18427093e0692165c1db00ae0ecc00684df08fa11dc77382cb1dee54ac0eb837f2f86109c24f972517950b2e02b800d07c636dc1ee8ec7048712444c4843d03c5075e2f585292a5619b49f38687285e1b0c24985d083a70e743c78707071907360668ef680a7014402b8e1b08fa3bea028c4e309be13840eb805100a6127c6b54053801a075c02985eb093e4dea029c05303ae014408980d10aba127c121405180a2110c0eb80d100a60034165849f28a21574089800d0bf21ad40e981cd0d5e13846a392ab0e52355a165c05303b5014622181d701a2032c00c849f00a1076e02b81db0031075e0eb805300ae0ecc21341d780a6015c00c81d703b7104c20e8ed883af044c0d28053001a0dac91b85e926f64fe4169849d0c51069627184df039a075c0ed8d3f16b611241c98ad880a70694029844708860b2c2248113001a07340eb81db09c20fcc1bf82d30c5212745ac839315ad0fce0d28053088e110c165836ba9ba0032165c00d0bf21aec35c86af09c2127c2518d531aaa1584bd34053801a0b4c0294243801a17e435a84e303a6073435784e11ac22f4c3948d7080a7069400684e309c2014c04780cb093e128c5708d3d198a35bc314844b06ea35b468e8319295d014e00682630486014c02b83b309c613841bf80d10c525c2424e93572a562d944358407198a11349c68ae1085a01f489682a91b4d098e98880d12a95090e121927b0c51090e1bf808f094640520d2c0570032107c20e8efa80a7069400680570766505416585ed254608141218011008a014c31f82630c5a1a24c028587086e0984bad82832f2a2372131c00d0a523c141f18dbc80a70b2c2f694630ea6014c46e4243a82a0d9c27641a5801a015c00c841f0486505416581a5298a0dac20d80130886003427184df09c2098a1b5c00d09c6137c2708439013e098e2058d6b093a51920d2c00d00ae006420f8243282a0d2416585ed0206081401e94ef034a0ffc13183f3035e47c41b58da30d2e0f8c73b43f3801a17b49bd82cb093e023a121c00d282a4a8c12183f30026027c20dd38b09d90fce2f6810325464dec32383f3086e1bc21f9c587080d090e27184df298a53ac69f8435093503361ee80578032015c0758243081a003421283f329da03321fac4591c350336006933707ea382c70d80cd1bed0fd61fa869508b2106c71c868d1c61116677d868d1dbd106e26f80cd26163b6439f81b70fe613621fac00d0a5a4ac400a83f51db238e40668efa87eb003423983f508b217ac9bb849108360f84c1580cd1b61116676a80cd1ddd106e76680cd1d7d0fd60068d9d1c6a0f842f59377092238b21f9cedb1e0a033471e4243801a60b402b40eb8bae279c00640578032015c7598eb70bae003429485730bae003429485031ca215dc2a28ea307a21e943a0800d0cde3a3471482390d55015e75b801900ae1cf40758dad1c521aac12393131d1903ae39e930b1c51015e3e883f31d4a3adc7568019048636b407780eb1d4638a402b93c11d19015e29a85150842138c270803b048e553402b87370e7e394436d86fb2ada0f3c7838e028487003427183e11d4610d48f6810d1ca23aa4121840f1c064d5c74690b325460fd460543f387da0fca207c47308b503ae00683f32736103c35280ea87e700641f98eb6881f003421a939b131212744dd43f585b239f21f9cea50dce38a4066c4e303b21e7c40587bb0e821bf435d81cd03b61abc29086ab019a512497f405189be13845ee94eb01562bb200cc00d0032371402893371bad01466f780510836379a028c05107e63652028c00d00a254ac1f18dea87e70064a2e8dc4826b03bca7240518d2601446e484df10f61e6426b8de680a300341f981350a5201446f543f3801a17ac1f94135876600646e2800d00a237ac33693570269014602883f39bc611bc6f3405180323714a7e8642803300346f380191bd654ac3498def00a2375c050c02b3059014626f847d0082147c20d978c803300646ed805107ba375a028c00d29da0f846ca401980323654019800d07c6375cc1683c9081a377c6e48def27f60fca00ccde7001a1384a768dd708fa006430387950f9a116c6f184911312110c6a34019801a53b46eb840d081e377c70e8435013e02843e3400d8032379c00c83f51b8a37bc22c800d09c6138423f84e71bbe10941e4929f28d2376c6f58d951b920144ad382bb129d0fd600c84db1bc637bc22c800d27720fd46f344db88b200646f7800d09be37242758d9528d210342128de71bbe1a741f987b7255e1fc40d784da89d7006422c951f1bd601246f7800d09be13ac20684251bbe379c1f9869d0f761edc3a087f12a76136c6e881af276513ae9dc8459803211646eb44e7882a608222cc00d0032379c23d84590086372222cc00d0a4600646f78de70836534cc0b441188221ec4b2843f5881a5702026c55b057622ca00cc00d009a)))) (q (q (ReplayFast.packedGroup 6 0x48b41a681c125fe14ec8204053a44e002428d824900a60f2490c9025036e105ca5b405387c24842004c50b001254cc79940098a16014c00490608a17014c85190ad0a160f8c799450b8a1642948558fd900a6428c20e852901de42b428a90ab1fb2014c851841d084e023425184f08a53418429491ed12ee277a28ac50b214a42ac7ec80532146107483085d7215e42b41f18f330a2a07044ef90a70a5347b429445158bae445c4bb450ba1563f6402990a3083a418485783dd215a3e0c33689090a15014e7ec9061215642bc02981c1214e109485790611fb242ac02981c1214e0f248529529215a14541f08f3280a7014c2eb855280a742b428a80528aa714ac28194f520e914ee2df85028a534dcc0308435273642ac1ea855308de42a228ad0af28d242ac21290a701de0eb44bb81c120c1002685780092146242428a850ba57e142c8424515883e3f62004c5d70a52428c2aa8fd9210a42bc004823b0a0641da285c909034e41848518043051e0a2443d879d0f2e1bf44068ccb0d3a45947ec44ed854e18a46b9808f034d13ae30581a685c3084c42786b705c10a3644596cf0519139e331858700a100de01e803700863c4a255c4ab05e22dc2255cf4b2bc63caa1dcd85116460c94618437191a62d12189c14d03e601f4a4a42798626113c5398b81095609e45e486330ace01fc0598bb704f62e541b8898b17890dc622383138956192c5c08ce5179a0c4c13c8bc90c66267c41d879106e22edc1dc8a7313c613ac58043b9979a0c4c2558279179218cc3258b8119ca267c41d879106e209fc5db437186262214521851514e50c4e25584ed07722f341898bb709562e0418e8ba506e215645e843b98ae60c4e27384aa84f312ac1898bb7093e2c0413c844f293a29ca13cc49f09562f341898bb716020c9413c8bb10c8e05943258b810772446a189c53b09560c4c24f84ec862712ac24f8b0105022f3428588390e361c1c5c0949703aa517a13cc279093e2c0213cc4ab0c6a0c4c2c98bcd0ac252d44cf8a7310761e445218bb704f212ac1898593179a18d42b0899f105e1db499792d51701164e25585930daa15ca2c9c4ab089e29cc96c85671701162e25889be8a2b032c580427984f22e52255cbcf0956128c580844f14e601f40f9849d179205342278a73088e52545e244ab979e128c5808bcd09562e0428a8a73179a2edc36b832103ea154488d8863172a08448498bc48a2b12ac5db86d709462c0486990a10f1912ae5c0827f0a2a2f445e384a316020dc45d2831b0956023c539807b011a159479993ab1e7d15ce1408bb68ab314545e785bf09d5151640e97a88a2b145429dc27f14e514562518b0117021b3c0f996fd04e62e52285c561291a142c5e8890d178d142e5e3860906e22e92275c4eb179a032c1398a73172a02fcbf497d9103608444198955179261245d88759170113ae1b684ea89db2c041938b8089d714ec5d244e786462e02272c2112125138ebd1922a89c3090487d413f8eea04fa26fc3c52c9a0f9226dc3cd02bd1366224844f04ea520a26bc14d1105125e0fb958288e314d47d6445b8baa15a222cc39f0582259a20dc52111461a742c9441382de5092208c73d09de1b9201ac0352e5d0e9e01f83a6881f156437a950a87ff11c423981a6874f228c39f870f0e6e1f3415d94f92136133497542f1856a0e9a12ac41f13bd0816291977482834bd466540dba17242f42108fda805f050420785ed0592586c352820501de1044076914303d60594178956102ce113c4a2872b0692036c224844d22ce60b442a80a3005e16e20eecfa130ce3e7a0a0c5ed05920da4151814130a60dd41ff837f081e1a9410281dd020e478c42a8cdb04aa60140b389ad0b16191c177864500a25d4c48d42558baa10fc13683a283bb17b41648369054600540a0801d0046614c1ba83ff2c361a9410281dd04aa104c143849708a1104e2ea8277135a0fd41f3441181da041a207c2c9081d0956204927909ee09520a0c2c90282103e1b4950c8283110c1ff842706d20b242f682a330a605021ffc5ed05920da41518015284d0fd64fc93268283008c2058efd09ee05021f9c2ef0a9e08d400e86ca850710ec1e94261889e005c130400184be000414143d18026574a1e7c4210135001e00385c086d7001c9ac42cb800e535a148c007289909be003872c8487001c39741db800e1baa0e6c61b0c460a420d2c26f11c503ae39a8234819b489c89282b1239d015e464883e80a7092479940518a52179c0a74019856a05cc07c847329fd00360449560800f014c00c805709be03ac20e8007001a06dc26c87ed0fe21f343cc840f10a60694766810d1ddd00360288057001a381c0e68d9907c6461c70b40078032015c028800d019a001c70b8e1b10a6090c3ca40078032015c20e84e309be13840db84d90fda1fd43f886db0dfa1e6489f84e5079e001ca1840eb80a6015c00c80eb039a3b1c1ee8ef705961b6c3ca88531df507360d2800d086a0184aeb93bd24f61d842f38d630d0e1892075cdb71c72014470980570a4e07340758e97048a54120e6c0511c26014c0d2801900ae00f439b873f0f9a1e6c1ef845b076e3b1c773840d0bc903ae98593ab1ded014e02b80eb08fa11dc77381db1d8e073402b80eb08fa11dc77381db1d8e00342f580190a52) (q (ReplayFast.packedGroup 6 0x148e30085228bd7113c2238b550bd62d2452d851510e517ae2eb844f14b62d240fb8b1712ca2d84368844727be2d5225dd64327f909ee22383bb09ee0ef40098407002a1934c1693b90bd630d42ea952928d202bc2ed827b01a2127c9c48279116e12ec87784c7187109ee61a844f150e145423184a5127609ecb6884b48bd751a4a949753077a0eec00884f522190a9615280088bd329dc5fc45db893a0ef400a83bb09f24ddca94982d0cea18fc46485b70c9a51a425193b9015e1a9c2ed90ef0bd25a045978cb7198242c449d84d3075a020403e8d908bd30a9c44e96848bb744f48a883e11ea50bde2c882f68ba30ae415b906e8b8307dc0f98b4e8b734e6432094388b6b16d46758cb1060e34d22dad421117116c60f881f714dd16be25d84b903be523a2d6c6a50eba24fc1fa4599908a10b22c9c2ad1fdd161635f897305f20b1c4934037806e56447a680311fe515fe2f589788adf112ca34455383ee0e5c3c7870726421e4c63342038b6216b42d78a392db1033610180cc88af3ccc157c2af08ae3df2235c48908d50426b4481088a4f16140a845238da260bcc4e450d8ac2106a22bc2c90bda00bc31642c383160b0a1dbc5c9268a477212bc08f2b7a002211ac6292d22069a101c2ff0566276a0bac0890e6104ae988937080cf518422b91c480a3019c02897ee8147297c5b78b4d20ce2d8a028c2ed02ba0594acb80a30256014411a817500ce16742aa93ff216a15bc12f9163016a0b546688b3315622ff46668f71032104ae03395068147019ca83959702ea019c0a480a302562ccc66893ff04be09cc05a8cab010a2ac2095c0672fde12740ae8051046a16743c194f722c5028e028823500ce167416a82ed2fdd0146028806727fe09dca7b405180ce5fbc033812b05e6151c10180510b0e028c11a95972786012a11ac06727fe09dc809854700ce4ffc13b823505da059416b825f2b2e4e3c0ba859d2c3a547c3c1937b2c76582c9d188df13324d0c8cf919b105646920c3d1e71e9505d62a38067046a0bb49ff82a70b3a09ac0c3828f054e019c9ff826b030e05d42a3823505da52e42ce81e510d2023c7f890ff225601240d7809521ee4454066847b0a4635220bac54700ce08d4176815d02ca52e49ff82a70b3a07941358187051e21a402490f702ea22dc8fa41878a8e080c12b818682eb019c9ff85472972149c02183b30b3a05d439f879b222a0eda0bac5530422155413b89430a1a01fc0ba4573a3ea0acc8984559838607aa2a9c2a72a964ffc13982a72a964ffc13a8a8b14be0c6c1088ac92a0e446c286417584ea09443a6874b0e361c1c3c6817514be290c1398ac882eb044c4428b4d02ea07cc9ad450d854e552c9ff82750422044c2aa8c4d16de2ba473181f300f609443a6871b0e0e143229dc04326510106020803f2c1114a63fb8a13080a5e64ba781ea8a2b4b4ca7d8b168a274d141c6450ba69e1942274c6d50da2362a26ed7fd300100ce15d82f10065049601c84dd024a02942da44dd8e1a1cf4a674473aa72228a161c103058652820e2c133038902ce31980b286e30dc44d94463987a2c5ca4e8c228837410c947440f8ad20d5436343ad87fe4a2c23f90d6874f0ffc946847f21b10b9692f928907c23f02057d52927720e9c172982d075a19349469289015e51a47e040afa2a609248a9904b21b211fc0db82bb11461cfc38786fb024e0f24939841700fa02ba1d6c3a705ca193494243a789223d92172d469305a1934a94843108520eec27a83bd00220f6424883ad0a260b947fc83c9228e453c34e92bc85cb60b43269529086210a41dd84f5077a00441ec8491075a4ee494c83c905ca0e9c20792711f6a433444f926f261611fc45a43a785ca412496290b1074d103e0ec84190f761d049fd855b21ad0eb68aa928b209a3f0c98583c90e6e566493a43a79ff241347f08f2107921a7415d82492b4e40fc39e857f102a106c2b084e885cb0b9420a8421079240fa172d04708320f2493742b3856e4b3a142c8a5046907f659a85911671014e5918b1f0b222c5a026c4a126ed011ec1d92fc800f001c7f880470012001c07783ad29ea118c80f901d08e60e9ca768032808f002400380ef075a53b401990230ab61cf440a901f08fe1a7431090112dfe11a4a34964f0ff9001e07783ad29ea01bc00494ed0066011c2929469081a10940038285244a485c0db94b6800f002415d80390ab61cfc37d8007115e542c23f9212800f00242ad873b101a1cdc3cf82bb0a4a00e40db81b527ca3a4c8bb82e5242614dc2bf84f313e6076497f923d0bb64c842e180070dfd011e8949469084a011cbc394ed006603bca7a8009224e4494446912108fe1a7404b83c109f2013466d846b094e601cc0684dc809b0f0427c804729da03bca7a804d17b64e1c4ee8bd90ace2e12026d6a3231d011e02393d329da014c07783ad29ea00cca348425001207f490d847f009907f6004803901f2177423c81fd05761d1415981b727ca14dc4f9921283fb449489390ed224207f4a3e404d914e01348914053808e0024a768033077a487c23c8039084a408c90b921f244a03e40db840e806700cc7cc8009244e53d407783ad09c644ac01f922d204a27f48d581b72fc500ce89580090066489c029922b0a5640940db929f2432105ca8586fd1026) (ReplayFast.packedGroup 6 0x91479243e5a0724152081c103294203440a2430b82c6477217bc39f00110a3e33e83aa844b135431341ddabe64ae4724419f85c6222c0cf41c5851e1a5415b84e282c34b8c9064109821211aa02ad1d500a904ce0f780ab05ed039e19185630fce0e6c35b966681c7038c1bf80e301ce08941f281c5099e30c40688b231526068c00b840d245e02341da807d293a074c24e8c570c4605342238c5f050e02142dd80d706160c5c25a81eb180a077491b8161080204ca0e2c3e5044a038c06880e71636309c54581c5293a074a0e2cc51093a312461386d11516034458d81a3002e0c4cbee8c41181a111c62685910c56144c18b85bb01ae2ff425a81eb246e058420081c487cb0dcc0714225844a31442618c5a844b133c2648c4a83f30c7c0e940e78196113c13f822501ce0f942678c4d1636309c51b81f503f211921f2c44f2485039e112855501c6032c20680e72786127462884490986316c0d1922f065e45b2112c27f089e08940e9849d0892039c6288c5f1862315c62386d7076a0f142d183e50f4e1ea43e1881b085e10542e240e788921274065844f099e02d46268b1b189231042c880e6844b09fc065844f0c96089426780b5189a2c6c6138a370b4a1644b8b422584fe032c2278c5f1646456c61840e3881a038c9338b8509aa3142071c4c109a2038c22780cb089209fc6138c4d18822c6c36b837b06d212bc5fe91d518360c5c112434f936610b2073c0c70dbd038e1ba84c109a2132c0718a8b184e3134055849703a65224a4e8b1b093e3124a578633061a0c645fe83651836065c9f68e4b0f1e1e1c35980e70ef229241a74497984e31342518b1b00fa4cac18b855c81c7309c6258a8b0156038c58d84a3093e074c624863306f62ff408b8319092d038ea4e81d3093a312407184471881125e2fc84968abb0dec5fe44c1970a130c5c484c1094615740478afb23aa1a1c5c2840d076a4f0c2bf89a9089212743788b830d4659945c3457f8de23cd22aec61f022d13060e98b8509862e2420683b50dd62bec06586f106f62dec30484c1031a0224af68117222a036c01782ab11e9130620686f1093e1a1c37a855d285e13042bf88b72ad20a0c50b46f5881a1bc424f81e7022e242c8b646f1b05a045a375cb85076a074c20681690dd602344d4837b02d22e145bd91d5011e18240d3982d1e691bae0e9844f1716186413f915b16fd0fee21683fb2259039e3f08707091a075407346e789aa1fa2365d18b0d9519a633481328dcb10f422846db86662392365cf23121e3f1a361ca8504262a6235ec0b904e11aee44a92368d73522c55b45b98b720bea180cc9f145a0c0418c8d008d6b1a7488941df80fa0e34a2983ea8007077c0014549807a20420adc58702b513a636b84e8850715241414035808600d219bc1ed066d06c60ff91de8127024c0d845ef8bde20922a5c1e10a951abe0f088888d370acc8de45fb8b0e17ea16dc15905b512d625a8518892b079424a466d89c2090424089ce89c70ab415c905e89c3138c336824709c10906004869b048e090482d469ba0da08e483e46978012449c15d922a8d2b069c03682ab051d1a3634690dd217611bc86b468daf8a11f4c39466faa3a1d9c1f3459383ca22aa012c0250566164c800466d939a457a320d05520724fd2316ca4f01562bea312cb230c472a4c623831318ad074e0e986410c4a2c843118c4f024213b41b981d28c4b188c63081d3019603441408a91171a31740f786cf06da0644627860d06ba3082311c37503a7074c6178c5d0dae313c3168c610c4a034459081f5073a198c3118c3c8cc7164426786439c7e5c72316cc2f03a6317436b837f171a4fb43c7862d187a13443138a9101962c8448a837b032118b661781d318ba0dfc5c693ed03e2188e61781d318ba1b5c22684431522336462241d3985e188c5c6827717de113c54880bf06fe318436880d1164207dc0e9462384ee188c630844b187a113c0d79331185e1b445488cc917dd188e3168c2f088e31142278a91035e4cc413b8bef285a1bfc3e198a918aa0dec24f862313660d1c04780088c830db40c8462d889630f2312cc61185e2e3462e862d01962c8431281f1287e09d45f7462d98ba30bc54897db108e31142218c3c8c4b2e346178c6118ba07d431284f109aa164471f8c9c8c4b30bc6308625089a2a42312cc5d2fb6211c3128c448c5701f4c5581d50109189622184f08c472c844d18b8c8c432c7c03e8a8e8c0f020453245eb80fe2bea289c253017e144ca6c442ba7fa516c40c42a58bd62d741528b1704ea2c942d28607169210ac2248b548857159465f8e4b104609e43c881a11c9d0a963038b490bd62d741528b610d9e296c0fb842b162e14541438b5f221e28a42b2855110c60c5431f8b550b7615a433b97e50f161e3c3c687490e0e207407285c90bd62d741bc8361212609e45a38211293e4d0c127442b8c0e296c2f58b5d169210ac5aa81f7054a2d843678b170a2a0a1c2b284e589ca225a30dc21104e1181e13f837314b609e40f7860680eb01d405e94c28c0f17ac5ae82a516c21b3c1398b172dfa2c92152c37b0c0e0dd45af83470549181e1ba837b221e181c152c37f04f2023c15246078ce20dec1bf82792b6a0dd45a4910f067e2cbcc02868716b621345ab46058da648e22f5c2810bd5))) (q (ReplayFast.packedGroup 6 0x13245eb8ae900f60c840fb837f1b061b441cd878f0e0e011407244c9899204bc57480ab0d29132620683950cd1011657486a90dbe35941908bd706fe360c03d8443025e01142648d7e808b04bc03d81692d460de402293b90d9513260fb86d107361e3c3d684c90cf6529c20c94c931551aa657480ab025e1aa436fc07b03ee4c8235bc9470d53110c6b2469586422ba40fb884115d201ec072466995d2349c0978443268e35943c78707128d137e05586e687d30844144989486130de45eb829b06420c8c1848b6f1b0233e4ba391811a120a24a25837b1b050e3e05a80cb043e175c2aa838f16de2d8c4ab80c710421f249f1849d16d50e3e05a85d70aaa0e3c6b2849d1af60f141f4808105350f76190829a871f087c05a855512ae169441088810f92310405a849d018e4f8c624421f8bae087c56485770aaa349c0658b4d016a1694226812f0892346c06384d9093a3494c19814d09be38041e2838f19d240d403b863f0685087e33485d71a4e110c68d85a30182087c5a683dd06261274692421f8946127c10f8d288cd3175c33487d3169919a603e8169278604bc311d5290d95188635486b30b99059e16781670701187e06893b28a231444068870487ab12441ea45c599de285c481848108fe616c50b89a7120515fe1bf94748ad75d7c2c184171379142632a83e11e5108d6349823489cb0bfc25582f1026e0ae483283df20c5099604788c1001104be132856b1a1e30d409782a5064209dc13a8d4b15aa1b5c042835183aa1422132c56b1a1e04bc61a82a5064207d4040825304ca528c6a384e31a96113c56a949d06a1138e2b286f684cb1c6438b81630f161e4c132951715a904be2b58d0f01962b540fb8c3509463534271957f0f1e1c1c4a38d3b025e032c56a856b1a1e30d425184e303ee3534abf878f0e0e251c69d856700fe1b54272456b986a09fc140827315aa352c129807f017e16942bf82a506e609e40f7856b094635322bfc27f15aa09cc12982811a9630d40f996fd0d9e0dd46a745718ae2020403f8a5e8ae32a2c03e8b1a8abb0784a1a42c5858a561a289c5131f023e12289c3df07c64792276c5f702e90d9657f91ad15f50996c418265054a034413c436381a21cc21adc28105370d8c626829b163e0d6c1b28c0109da30b4a54878b0e2e0c5c090862102f513b6276837317150d961ad829b163e31341b6837906c230b45c58571183d0d6e62f837b18be0a6c1bf808f163e31345c5811d06b630b4600831700120da41b284c718b2589c08b436585360d6c58f8c2d18020c5c1ad8c2d05362c7c6268c5f06fe2e2c08e8363151e07cc60f97e727510d6e62f837f09da2e2a14dc29b01a22e2a14dc4a309da074c616829b183e0d8c5478c4d06b6317c269891110be212a1adc4ed185a128c0e9835b0632144a1adc4a303a613b461686d50536307c24f8c530c6631341b18a8f03de0e6cb5d95830f1e317c2fc87ad022e1d5c62c429b893e314c25181d30c6631341b18a8f03de0a6c600860909da30b418c958285370d9462f849f18a6128c0e98633189a13b461696bb2c6e200c14d8c590d7e06ac1ad451386f63002276c363151e07bc1ba836d06ba317c6008c1f09da074c366860d189913b627684a3163d13b61ae8c1f06da30041ba8c5f06c62a3c0f78169023613b424e8621189a314c2698baf269513b6600811b02d206bc276436386c609fc6164363989a49dc28981d30aba0dfc62f8363180224642268c3a86c715742bf8363183d15fe2bf8c0f0a26074c2ae837f18be180493b80cb072a0b440fa89490cfa560c51a8633098a314c62c81652d46068c30886688aff144c0e9855d06fe317c300927701960e5416881f52575157693b851303a62e2c2268c3b01c628ea289c3950a261274077855c8ae3065c215455d98a6313493b80cb089211346218c3b078a038c1da855d2c6242cc7d6923302e64ee4862455da4161c548ff45138a261274629451385fe49dc0a6855d0a261e2c3f187170ae2235c6718c0f066630040908c4c8ae30f142248c428abb592c93b4513a4ee07d43c8871d07361b4462f837f189a59bc5c544e3986a0c8c6a642d985b228da1eecd290ae22d3216cc0cb05b22bac2218adf093e329457342d98886127c16c806f0b7e4ce4a4483232fae359a16cc0cb15920b6406083dc85b3032c56480d1177607bc03782d907bb110c68d42d99a52168c2b5421f994a34920bac49130325382096c04f25ca087a04bd5611f6101b606880cb02e9017616d94da808b011472b805d0e6501868b080611d12494c9e18169031206340d3922d05e201b4096928d2a664a541ee926d2a5a12442808989087a0f32036d3c3031a48b4123953325290186a2e805f23320184936805b278605a40c68763245a08e41788097245a0bc411c81a7133a494ca82812d0e6e4a343a1970d05ae0b6403685f712824c5204bd469084a51740d39059252606dca34840d2502025c45644c18a425d5224bcf2b09023d6a232d3b9305a02bc13a827f019654a41dd83bd28d213d427b84f90022004c00a8449264e101cba98465092e26cc0049695095f038c9f04497877a00541dd84f90c9a12742ed937708d7038c1d0446585aa5a041b0860f093624d42524029a3aa00a220ac5590e650f561e983d50a026062200d1c3048e) (q (ReplayFast.packedGroup 6 0x113423282fd01da09fc22480ef01960e9c8b8884487d315842b281d2874f03bc8b6849d089a0c3e0f3885485fb0bf4076844d08ca445217ec0ed04ea09fc224844d01de032c22782a505fa34546118d0d010215947ca85770c823e3424e96ec85fb07d417e829b18f6350404080c71412354c187932f0f0e55fc24e8d5a861f4e7c4f082112c9e33ca17ec1f514861e3c3c687c9103a0bf46198beb3152255c61b849d09e10bf62718cbf18ed0a3e8ac8fff083a44da0e1c0cb10fa161c20388e50c21041604082a481db19ec13a8449089a03bc227849d0ce219cc07693b9015e0eec32683bd09ea13dc0088013002a4c9c20384bf020a04bc49d90b120e2070c92d830e83870e9c1d6824907c2070492a41058ad611aa076c67b093a09d4224844f01da03bc226844904fe09d4082866b0ce2127406583e90b12032443e9167080e45ac0f5861f2d461b6c1c041058ce619c424e80cb089e0b3417e81c310d6271c082897f126204ba082c105097d03b6076828e8cf7032c13f8347059a0b3c33d4695940a47d233dc27f019619ea286c29b01c614340e9467b90860d1a32fc5910c85190624e98328c3f045c224844d2f661a9a303d4110ce917ce92c812e8bd30b34402456d858e1392275c52b0ae9139630f913a8993043c04b4489a28a2a12200d14922b210647fd43e982be215409743dd883e51c21ebccdf31390f3e358885a870f175c6ea434d912244a2188c2b50552427a187d52925050a56a34830f04f60c4414a8f5908423d52188cfcb08423f1214ad469061e09ec1888247052a3e5a188d46904f602bc0718fad28d209ec07180af27c216fc28d982d0a6a0c447e4430f84f602bc18480e3061d0c4615b9548861f190490e8f22861310048634305824213aa17bcf1f1cc62c6c18b8c2685435d9c82042938c0e0a6a147c489079907f60fe82a484df0a942f4831b061e325a121c627119d019e0338008845707dc0f88a788433168c99693f68083010483141ed8b4a1b4c2e641dd85022d7a0e7ca151ed902b61e592b0801702b40e7837506f6002c1a3856d050e1364056837b06ea002c1a381cf06fe4db41b48547300a1a1c4ae400b839e0dd400541cf815a09dc37640ad8bae0dfc295837b06ea07742bb81cf04ea127408b86a7094617cc12b808f1d6a02b20eec37506f614ac1bf85d72a623e0c0e78275022e12743b386a7094607742f9808f02be02b465541dd8946023c27241cf89f24ffc9b693d5003a0da415141b18c7e4db20cdc15f025d052698692f681c34ee4c16893a815b1a9c33b837f06f60da4251869326ea011405a93eb0f0e1de42b8808d011e192c07080ad1eb615c404692971e260f5c7aa8f591e8e108428e944081c33cf40d38f41050e097c78881dd1e5d02b60568fcf1f923dec79481b7079d02b605682bb174e033c65140b586e60db41ca84a3169a02d44608149008a0dd40cd86cf03e603845c24149808a0e542518b4d06ea02d40cd86cf118207cc08d814883372f6c08d8cd4816b128c0478375073e002405a8cd51cc6314205ac39f0946023c00480b5174e398c5c240b5808a1b3c2518395169a07b405a8ab102932ff4070c2732dfa094a05ac39509462d341cf808f0012398c182839509462d340228a8b181a07b41ae82731836544c1298387032e31242d280bf029a090c137875f0ef6213c1f494be808b02d425180e105360114668819b036102d602280b50432073a05acd81008a08646c1822b0c52066c5eb804519a2038414d831d0292129c05a8ae9051e0cd491691ab204a0d3404a85810156165c1f8812f101648143cf9807084a4862147c04519a2038467c923f099105260a4821986ea03820a4c19b008a3344070829b0292128c0d8c98f011e398c17b41499afe066c5eb8d83099a011411586290aee522494840e1808a334414d80b515d2066c5eb81ef1a4e0c541cb878f0e0e03844a38d650cbe07bc150839681c302d40a48ae8808b03840228d7b07ba360414d831106f6360c1b6819b17ae349c9fe878b0ee202d4574878729760864a408789104e1de43c787270cf61b3450f83611a1219f4043942912b20a4c98481b0808b011424f8b6e808b0a6c05a804481c30a6c05a830906da03820dfd3db28a64c82070ccf906620f746c0837b1b061b340cd8bd7016a2ba469393fd0f1e1c9c33d828f2b1e06fc0e8811301c201bcbe7428f86f6360c33d819b17ae349c14d83dd1b020c8c36680b515d207bc055828f06c23422147d3fd0f12209c3c387790f1e1c9c33e944b051e50a49d394d1261221bc3b492fc8cf7066c5eb8d2727fa1e3c383829b016a2ba426a86b7025d197e221812e89930d7468443dd853602d4251830996de0116022836d1a4d073e0cd822b0c52023c4c781a68337066c0688b6e83370dcc69380b5008a0a6a0a4c07f053502d60cd8d8304fe349c36880cb16de07d418480b505360e6c040878b0f0e1c5c4198779294635ec1ee8d81291233b40be88970cbe33e40a481cf042218c44e094871a120a24a5f43dd8336360c184827f1a4e0a6c0658b6f03ea1b441cd878b0e2e528c24e8d7a8613032c18484c919a10c26184827f1a4d066e0658b6f04fe349c1ee837b04fe349c1bf8bd719a2032c5b781f5072e1e2c38b819b053519a6047898f00111326731829a808b) (ReplayFast.packedGroup 6 0x3be36280ee87e71b141f9406180c23f3a231c4630f9d03c603580f0872707cc1c942378a2e08da049c03901251616360858488e70aec23941879e92061a00cc245003103ee17f80fa86770cec2e9487182e64392408c81128d5104629093bf08224fca437c74d00fe2c8a24dc4b5093516d608780ee8557072c2da8903080a1a34155950290db4bec24f92a490d301143f98cc32fb632aa245c5bb2d99000624580010471217e24985b8901f023c4078234874f593c43b83a7094911c62388fc48b5b16fc7e38f551b563dd229dc5830b5a0c22020c26b047100d629d80350081213e37a871b0ac2410a099c03f029103260648132828303240a0422b819208aa244c0c909110a4e06482928c5b032431646e581925672132c0c904c902d606480b48213032408446c381921b0a35dc0c90dc9005e00b86ba8b6303242d8462581921892425c0c92d11137606484dc8147032405144e7802e139a421c0c92fbd0dbe064836e9083032450841cd802e07322b8c0c90ae10e8e06483a2816f032405b44ad819212b210dc017043516ae06485aa907f005c46a45ef819217ba41ec017182120d60649178905f0324463402d802e00b2415c017137114560648514904b03245894819802e3c72409c0c925e50a2e00b828a9023005c47d4445802e1112407c0c91181009e0648026900f0324bf6480381925c0a3ffc0c92df5036606480d88ffb032452f47fb819229923fbc0c910e11fd6064886c8fe7032455847f181922aa23f7c0c915711fb60648aaa8fd3032455347e381922aca3eac0c914a51f4e0648a8c8fa3032453e47cf81922a1a3e3c0c914fd1ef60648a808f77032453547b781922a123dac0c915851ece0648a828f63032452b414f802e053a3d3c0c914d91e960648a968f47032454a47a181922a923cec0c915351e660648a988f270324544477b81922b923bac0c9157d1da60648ae08ec30324571475f81922a723acc0c914b91d5e0648ac68e9b0324534474b81922bba3a2c0c915bd1d060648a8a8e670324575473181922b22397c0c915cd1cb60648acc8e570324569472981922af2392c0c915b51c6e0648ab48e2b0324527470d81922b5a382c0c915411bf60648a508def032455146f581922ab2376c0c914dd1bae0648a608dcf032452a46e18192299a36fc0c915251b6e0648af88d6f032455d46b1819229c2354c0c914f119ee0648a4c8cdb032453d466781922b02324c0c915e919060648af68c3f032452c461181922b2a2fdc0c9159d176e0648a7488a3032422845d381922b122b7c0c915e115ae0648ad08a27032456e45078192298a282c0c915b1005e0648016828718fc0a141498292332a26cc4d9047e091482d44d9a0523caa260d12b049248aa25fd11d0576481223ac5030017075c00542a1811a27fc23a975303ae43048c4408daea6075c1508f99011a3d6a150d769054104ce14d8bf9180a29fc5bd813317e90d36494842114390c4647983110699125e1608a008817161c2058443111d06c60d8887489274c44282932686330c5418c81d2889f01fc9ae44058a26476c7bf91d6857f092415f435186a205f21fec3f302b506f6bb89002830707dc13a4141884e1142044c1411079017e484956100cd003613b800d0ade111c227805f00b603642d5885480bf111c225856f29620034249849f1312128c3b1805f0022004c88a8855080e101444d89fb09fe141cbfc858707ea4fd432489f705b6074c071865521ce5b5a02fd4b10ec6111c225856f001a124c24f89890306128c2278017222a21542d58407080a0ff44fd84ff09ee141cbfc858700be4fd432489f70d72074c071837b0caa06f4b6b400da962127c0c4856f0896113c097800d02be175404488b6801b111c2b794b10312127c225812f001a128c140849304ee113c979977f241e0b6c370835321cd124e2278088801b113c484800d00cd1196033812e86cb0d944db8a3e82070124081444d81565162224c67d10b510ce3b383d90a9a2ada20fc9c92da60f8cc2d441d82e60e3e15a81b708fe4b8445142099286081c104803b205d0bf628d89e4806700cc00442878a4a130211cc0c9050d03be24988b6809b013433689eb1f060f9c2279511011212842e988b6809b19b402682fd2a6203bc1c782391ec21204796438f892e3d32077c2fd01de48c217ec245047e57da077c497011b08e47b5404d8cda27ac1c78783001203bc17e808d011201321d3d64f08d262521c7c5770cd903be00480ef05fb27fc240904485c714042a390ce84ff17ec8b54275abca17220e7ccfd0c09070e7cb8f8b039e3c620d0c2a71f963c947db84f31ead05b642a8427025d03b68ac8ffb083e44ca075c2e32d09032e07584f507750326076827504fe112422680ef0196113c17e80c9054a28a45af90b3093a176c0b68965025e070c0d08081064209e44e484d31a31070e6ae8c2318662fac61b81f5018e05342198787073905b6076844d019609fc5af85db089228a424e82a504ea03bc227855503ae4f54097846924b202040b6829b184630cc5f58c370dae286a064c449089a113c1d385772a520324333849d03862152064c44f074e15dc226844901da54a426c849d04ea075c9ea84690c7e09fc20e80c922ce05c4363838f058e057a20ec3a7089a54a442a43a781da))))) (q (q (q (ReplayFast.packedGroup 6 0x34413c8219029a128c0978d170246159c304865d107220ec3ec874f04a208441b48d19090e08d4229864d031251d4150414d81c20a942518a4481c3174c61181f3029634441898d0d02fa345c01482931a2a3574b7e8c7301ae16ecbe685d3029634441898d0d03e60a4c68a8c2302fa345c0148d5d2dfa31cc2dd80d70aca05a49e1807b029a12d409780e10d0105362e9814b1a220c4c68681f305263454611817d1a2e00a46ae96fd18e616ec06b92c902d254a43c18dd5029a15740f583cd025e09c49e185470b3a139c34a414d8526174c0a58d11062634340f98d15184605f468b80291aba5bf463985bb00f609e484982110a8e140c27382e1029a18fcc0293170cee344c3f5812e829b052c688814d02d2174c6738a290c6e0cea170c5d3184601ec0b493c3029634441898d0d052607cc68a817d1a2e00a46ae96fd18e6424c10885bb029a0e04170832b19ce28a419dd64729490cae31f9805066604bc2c5869485c318c42b4934d096217ca149c5d302963444189832a82fb174c0a58d110626343461189e3088e34520a5c49f054a052c68a849d1a2e2d7c0be414b893a127c2e98c23029605943238d170656159c1528b5f00fe03041c687030e920f1a0edc279066e4e9c681417d8726174a0b5c7030dfe1dc499782e08297339c24f8a29029612741a2414b854a052c2e981f3067605f4389876d093a4f0c68b94b529663454108811b84f60f9a049c11d02d6046c04981da848734542e98d5d0da600a468b421986e232c412187ed05262e8c0f784650fda00a40c8824306e232c4369856107de0304015842707da0862232ccb50d9e218c5fb43ef86e2090c214845085272fdc1b88cb106fe32d436787ed01a22cb40f98863048732a414983ef0fda03445d181ef005232d41b88cb10886329c2c880ab04850fbe1b88cb107de15945fb43ef965a1fb403e8443194e0dc465887ed005232d42c885c910361ea4b3a8caa852732a41f7829313650fbe654819106e232c43f6839305262cb21c9c5610da60e4c411883b2a890e4e384871d071a0754a4b42938526110c6534293832210340688ba306e232c42b0829286e31fb41b88b2d088e32a41898cad093a1fb41b88b2d00fa07cc2238ca926421c0441386ff0fca1c0c3eb8717062632b42258ca70baa06444808c950c8e15a41c9837f196a32ac31483b52d22133c241864d24990e4e33b8ba3072632bc3438cb510b632aa1c9c4cb28150dc61b8844719510dc63f680d1174607bc1b88cb50896175465380ab09aa113437f87010fca1c843df895b19a632846559317076a108c1f689930b6a500a1b8c7ed089603446538ba3195602ac1da844719522384060982d07de045c6574293994e1fb40558cab11c254a41f24243a89e2fda085d16d1206253413c81b7083d028e88a846480db023c036933707ce4c443a9910c80530dec251810b014600a41bf8001093a045c0478243005656d448f815f169a0114bed844316c5090e047849d054a090cade8aff169a02ac2688fe284870a9405b82ff072e1e2c3a487d704862c2457e8b0516062c1c22a83b50986121424182bb28da2bea121c24309a2132c5b6410b814619ac01484a3021600042258447022e0a9443e88548217028c25186730cd60bfc014837f0002023c2258447015e0ef4a3480150baa103cb428277165a13742a940a3894600a41bf8001011e028c152810b093a058ca94953105260c6e0af91f90d4d0a4e2b886ca821700042eb94c68147112c1bf808f0052000401581630aaa042c48484430145042e0b1802b093a0dfc047802900020a4c08595bd165a2d340d3815f055a4f0c2348f31061701fc2444293811e01145a0815f08ea0e9a085c1630aaa0dfc04780b7005200049f586d70f1a20742e6810b0b3e2c0c08b891f02bd058e00094c682170004725859f022e247c0af82f68053042c1bf8803093a058c0148bbf177a0c4c0a68bb9088609e41bd8bbb076a01f440181692b7a05dc38c87ab07d615945bf402980fa05a41bf837b05261e2c3c787170e0e0e340ea945712d65c6c5d3832100510a4e1cb93eb062e2ea20b1c49d02160dfc401829306160dec0b1811d10e5058e03e831b0e06058c38b878d2e364fac66b431b80fa0e3499091dd03aa5c6c38b878b27d6331c2218cbc86170a4c03e837f100605a418d81d501820decade8ca902ee110c38c830b194d0c6e149849d06fe0dec0b48cad2b7a05341c94293893a01f4153811b052617bc18d837107260534614437186fe05a40478803000202e40ea80c102ee1c640b191dd221e0dc408b86c88bdf0a4c1bf8169054e023c24e807d1006000476094470e3202e406081172b6a1a9c0b188090d1247741b88d03025e344438f8d1286e300ac221815f1a350a4e03e9457062e0754a23410b80fa05a41bf800106f609dc14984472786023c25596230cd61754085884b081d0a4e2eb827706f601f40b4837f0002045c24e844727860a4c04785d50aa617bc49d8caa85270bfc1b8426180fe0a4a000c3750d4a098430b861d0001098630b861d04c2248a376c6ed17522e445d08eb916f521ce43a8873025d21d6655804527da1e3c38384a316661fcc03e91dc90e7110c43440b5850202d235cc1590d7108de12382368a2f4cec3e8444d83de113213fc58704fd) (q (ReplayFast.packedGroup 6 0x4fcc6d5873f017e19fc2e186fb04ce00e49da875a808f3c647cc80470012156c39d880d1eda39247c94047807a3e2c0248f991e32069429081fb2a3e011c7ca8905041e1cdc2b68f7d1eda177c2c0934304be58a472e8f8c834b3c64290803d1f1600ec35581b30e6e1cfc39d879f0df620340da92b5036206920e1c581007a3e2c210885900723e649db8008836b1aac39f86fb1eda00f47c5804900123e4c2108038836700f47c584251f2607047c741b19f3200f47c594e71f263fdc00484ab084201420d2c0791f1d014623f8410807306dc01c9508808f0a9c2728186807b3e5c1d98f8b007a011c23e8f92808f00f47c58f191eda16040d28f9903ae3e5404a851f1442214c1f8875103860f743ca87970b8606d40db92c3101a57ccc1e80bf0cfa4b9a01ec1a51f32075c7c58a21007a3d2c028890513bd00f67c58f191eda160401e851f1442011caf9825b2586202cc1e84d31f25011e7c58f6d0a3e2884023880b03624bf2023c1a51f32075c7ca8f191eda3e2c28f8a21008e15242b296111e95011e7b68f19012a4b0c12e8009034a3e641a494151efa0d2c7c5803d03ae147c51080bf0362011c21686f926fe11bc7c841b1801206947cc82d304be075c7ca85bf10860fa4251808e834b3c647b68f8b2b423e4a028cf8b14423c640d285bf0362075c02885471f32018cb1c80091eda076c12f823926da4ffc2bb836d036610520edd5f326861d54961879b101621ec3058cca83633e542b2939d085a47b403585331f1d06965108f191f163d2c7b6803d0a3e025497e8047228236ac40581af054e048c96180092be60974047931104be0d24249822e81930564036818e80bb0db402e964f0502076c06481e103ca0e2417a82fb0aee1afc2f887db06e60d74151801521d60ef408540c980ba3d9c501828103b609cc1b9837506ba0324c4a914311561e0c46940c9a78615dcba9829b03a603242b081a506223d7418f8052834b4f0c2bb97531ece450c1d186c70956145421b850c80bb0a040ed82010ece0db402e82ed036206940f0961b06a6571c1ac84f90a7e09ac1fa8843002208720d2c28106da017417681b105de08043b381db03d6069403182690d8213d4421840f002a43ac10ec3c3021506c63c185472c36018c0f5405d850209cc02e81b10aed01760ed827300ba4f0c1b982010ece0874085405d82b201740c7421d86ba0dd41b9827306da0a040ed8f89305a24e40e293d509ba35a40648fcb1f2a630c0fe420186da4bec0b2864704020d542fa85c712c2544a100d2fb02ca191c2b481a504660d4cb8741db80da06fe1b9836d011d06ce068975706ba09cc1b684928273410c1f2841b082e49f2036c18b003f0624068849f003e04e425181b304f6046c3b3806d025e3e0c50b88cd040224c20d9c189093e04e49dc83e70ece007c131885522da5fe42a393ff29725f2c10e417d9b1221549c395b503ce10e40df4139a77204e4251801f031206cc0ed817c836704e400f82632772062424f94df01dd05f60d9817c830310e442a417d8272007c13184a3093e06040be41db943245b20c0d3b929be079ca65417da77204e425181891f0645b209cc01f0302128c0c4849f02721bd465e8cb9032205f40ed8c65017e632cbec88cd04220da42dc41db8312007c22884a30272127c0c0817d04c610cc0ed812f277216ec4a8869517f1076e9dc8a190c5210b41ba8a4482fb064465c8cbd04c611440be85f90ea651944c198cb07b2319406b85bb037f152c0f5417d997a32e40c88c9702a606fc2b0812f04c64ee40be8577126106fe319845312a212342cf92350fbd05f6a6f828312a227c209cc12f003e098c9dc81810946062424f80d1027205f4a4281bf07b20a0c3a989510ae506fe0688189093e007c2518263027204bc13c93b908a206cca288a190c5227a4352841f086e122c26384b92ea630e20d9c18909464ee42bb941282fb09e413193b906ba05f41b4812f0c5223349d18a3109a60c020bec3d905061aec287854d0bfd04e600f8189093e098c21993b9094604e431488cd0aee285a0a6cf83225a10b446e837d006e04ec1c841399f06504c896842d005e04c61548404805b102c4778408803f128c7c1801f09464ee40c4849f05a600b4077812f12621d9c1f384f081df0c3c8b6402d93e24fd4097401f829a0604251813102724ee40c4849f01a203bc234895f26f6140427c85750bb2558423382a7006e045c0be802d142e23744a6841f225a45b432786530caa1a74417801f27e609e46ab8cf703de3abc7d1857b0afa06cc0a980dd06d500b6233802d0ece19bc259975310aa13c461f8279025e134c4bd417d82fa1d9cba981d282fb00dc50b88dd083e44b434e92a6829b128c09893b90312127c0a6846701de4dec234895f0a0213e43458575085a0a0c4b1414da772445409782d323e9052e849823881c3052c68880e1054a128c68b8c230ace174c03f80d104f20cdc0a68243088e06fc686414d81c20a942518d17025e05f40a688391846159c0a58d112f720dec522414d82963444319814d0ba6308c03f80e1054a034413c83370e4e1f843c287072d1603a40ea848d08de11dc0ed417d825e052c6888d170c66308c2b3814d1a06038415280d104f2346459e86cd0cae11220a6c3610ba6308c03f80e1054a) (ReplayFast.packedGroup 6 0x3442eb8447004e0e7c08585d507aa1a8c0af86bf0d12059a035c05700da009c1cf806b01c20bfc0688279066e0e6c3c488270f1e1c1c3c58833088e0b3c1b081a7025e20bc03c84d3079e085c68340799a8a251c61f406b9766260202bc05701e203ac03c82790a2a0dfc152802705fe4f0c070834703ea01ac6af839b0f161c5c1a840f180f209e428a837f054a009c17f812f01e2144c02b80e103ea1b441cd8e6b0f16048438b86f507060ccc39440f1804e03c41cf80e081e30a940f9807904f214541bf8447004e0bfc0788d450da262ac1cd81d5280d03c60608313315612746ab40eb80f209e428a837f088e009c17f85bf18661f3c61f80c106b662ac0704079854a201c02b851501c2009c17f812f023a5e440bd406b8bae000c3e781a10ace1c9202bc39f004f08cc013827b088e0a0402b803d0a2a007c09780a3031e1254484405780ae128c064977e80af03841528b5f0642127461987cf062630da013c003004e07841a69224804f000c42a9529000604e401380030496038c20080270496038c057805707c2499202bc0af305a08cc9dc9299004e092c07182f100ae000c20c83e124ad015e11980570a6a40da02bc5bf046e0bf4284903c804f08cc00185bf134254a4b2a802709fa146c071982d277212ac94c87f90e6e1cfc39d879f0df6203402b82371e52018403c8fba80af000c11989a1015e54a4238402783f63d62001c4470005006e2b393b101d60642006c30b0f6e020430f4003801a000c2eb806b00361df424e882d04ee08bc1f682ff05020de402b93c32762038c4f78517106a009c3c787c9287a03c45c1401b8bae0fb400682ff0502000c1bc827700ae01ac9e182cd05820ccc4fa810b0036521c9d8814680373c5c2c384070026006c8fb83c2828f038c0e989ef0c5a20d4a4e88290fa501ae006800304ee0dec1bc828105fe0fb4198833d045e127c11985d700ae01ac0a381ab0f1e1c1c3e481b10f4e2e5c4a38b78836350f45c18bd5089e176a0d5ca0707321b445f241478f8a2dfa035c06b028e06ac3ab92ad184906aea1e97ad0f961c2422686c30d6d051e5f492ad0f3101ae0f883970f161e3c3ee87070f9201aca1e844d0dee1c14b3487a480d703c42c1806b01561d7a078c0e30c4e1e4a035c58301561d843b487750ace1b540a3405781c209e40f883970f1e1c1c3e4805718ee30cc4cb872a80af50f45f58c030f3900362eb800304660a04006803707ce01ac02b84a301e245b411982a70a2a0384152812f12ca16b4190837924cd03c6119803d222a145202bc233001a0f9c03585d700ae034400f810a80af08cc00683e700d6175c216916d03b9003614085d700060fb413d83c9001a08440d5805704ee0de41b0837b052a06d407881b10ace08c20dac64b104a0d941dc807f00fa02ac26a89d9091106ae11981b527724e2406540578bae0034101800329ce60b416a8057142606ac1fe4057b05a1cd402b81d3043a0a52006c2330bae000cba994e7305a0b54121820f03a6127414586751192601431c83bd08d225040064243893e4e241de84690019083e001827b0466175cba980e307920ecc14083ed06f20a5405b84890daa0e743c787c1084618b419293e0801b004c43040038bae08cc001820f04f60f24006803d01e2090c0da81b109ba0f84a73982d0066447a121c003041e00341e4823304f609dc4d89753095d00360018281046600342ea86bf048621742518b4484870a04c0281b51365083e001828104660f9c1078277001a08bc17982ef019203ea107c0030466083a08dc54f0b9d03c680c83e120410036006828108b621f413f84b1130d00362eb8003001a03c41f3811b2ea60f2414080d1048626cc5a2982d11a5090e071800d27c103c60788003001a4ccc14080d106fe01ac13b898523d60d3a078c277266628f44c283bf2d45000e00180d10006090cad6815901e2100c27f84f70a5103c6001824304b20da4ad68159046601b408b849f305a02c4078810a84b30e7c12195ad0702264c34782e708b5090e1cf80030672090c12c825d070252444c9425d84b2000408b42598b12100a121c0d100070e7c1a3833f0c7e161c203886b073e0d1c19f863f0b0e101c011887d000617541a19317081e3ee41c0400384ee3c5c2c382770006101c8b5809f03d508c628b97ad170602ac3c9422f84621bbc1174233a626003205ec0bd01d10876040807f0dc1083e6c783e6840318bc2cc41fb9e2610647a841e1869a24a420b92168387179cc1841b5889603220d9c2b527b906c69148421244506969e1803c82a3097c139914d04b100ee01e9533000f001c01d81510012405c0db91fe82a3517401e403b800e405c003803d222a47fc88e803b240624bc8cf85812a12510412d86fb0d261a7412f873f240a1aac9df89cf054e50442e740518d3a0aec0284007807a517400340478576002201ecf971e9600f47c580470a5a3c647b68581012a069412f95f126861d5415386e908ae00f47c593b70a2210947c98f9102a23e3a0d2cf6d008e00f47c581a5266e00220d2c04703ae3e5401e8f8b1e3206947c784250366083c39f873b0df620340e18f92834b011c0eb8f95034a17e404696291f1a14d41088f190366083c0d89306836700f47c5852d055d06c620c85810076083c9a184f313e6))) (q (ReplayFast.packedGroup 6 0x50ac1f680b901a60044bac827d0a7500460e9829b0da6196c41c883b0f921e449fb8c25313e2e0a005c37f00160044251849f0052010c01683750886004c352802f0d4602841bd830f03ae09b442e863d085a04d4004806706920dc47ae40a180860282009c00b0022010c016844306ea00a424f837f0d4e045c05184271132226c009809f027e0c6c1bd81c506d1028e35386892b6a0dec3914043a7322adc0179386805b010c00881a100da00a424f84a30146051421c85ab0ec600b425b811706f626420a2c855025e028418d40a3aa660684ada843f086e18f402fc855025e0bf43464043802206840368029093e128c0649389281e063c0aa80430d4a00bc0eb863d0fb6028c0e6843700be0dd4155405f80be47ec09740a3893e032425180a186f627a2021c01100da00a424f86a7063647e403680c90946028c1ba81ca8053127c251802b28d24ee4c1680af077a1bc40d080c9281e56d4009802d088100460148043002254a40b1837b136601745884011814200a41bd80110002127418d80b505ed02861bf80a080870dfc02180a186f6023a021c04300560044000849d063500461ba80290022002cb2784a480870dd40b6802986fe0dd41bd80b7011e09941ac825700120e5c01491912b7e0642008c37b2549002e005837f0c5e010c00086a505a227e43ae92dd2c660044a13837521b610b40c7884480870dd435386890d0a045cada9387001618bc1bf804308864aa44df84090026008c409837b06b605141de829d0cea0aac05140438d4e1a2408b93870c5e068401580431f06053424f91f906f621742168135014105367c193c30401010e1bf93af0509002e021816502b2129400094c7275e56d4005821a8087010c17c802f0d4e16140a681172dfe0dd4050822d00560eec0d083bd09ea00440099327081602bc964422d85f200bc0af8571007a05b61bd82f6829b0be408b96ff031e028608b88131f12102c0af816c808718c436293870c7e1914177864727a20284252837b06ea010c1e740898ace0e02021c40d0ece4f442fc837f0d260afc0218089026a43acab0868d07590226098814d0431010e90092232452449c0218063235214641168088857f0dc418082e105e607c418c8009072e560ca2e878b03a600f43b582be879f0dd403680c921d655840518a4527ea0c2c1df8380826304c489640ed81da1084b12432f91360cba1e4c2ff10d909660918258878f0f1c426878b02ce06447ee8cb8878f55fcb75817a86ef14146a88d5906ee32ea15cd06d0572457a1e1d5f306da0e420d6c56303590efe9bc868d048e019a1d6c2d900890e8e1fc90ba82af1a7401f847309de055a1a9d3a305624732195c32b0ace0d4a1d0c3ad21ba4a4437192828723097c078438d8c5248aa1c4c1f5293509c613880f087070a6c071865e87030fa414d400380061bb21b8c0031f39052e001814a86d7000c427426180060982020c00300810da600188688557000c155435b800611d20a0c003028108ae001822a83fb000c0fe4045800601121acc0030cd10a6e001829a86a7000c9304109800604221a8c0030d7506f600181bc869f000c2e0434d800613a21a5c003131d014e00180528693000c24743438006210a19dc003108101de0018076852f000c14b4331800612b2195c00324850c7e0018d5c8623000c25e421b8006086a187c0032e0d0c2e00194888603000c69942fd800613c2179c0031ad10b9e001878285c3000c30c42d180061ee2157c0032b3d0aa600193928547000c2de42a180061fea14ac00317510a4e0018d0a8517000c66342818006347a13dc0031ae909de0018b7484cf000c396425d80061c6a12cc0030d51092e0018bbe8487000c59a4239800633aa11bc0031a6908ce0018d148463000c584422f800634c210ec003191d085e0018648841f000c3204203800633820fdc0031b0907860018cfe83bb000c5a741b5800634b20d8c00317c50686001845082f7000c6ad4167800632f20a3c0031a6d04e60018d768243000c6c540f1800608e206fc0df28ed03ae00186e480f302fc05d95f080d7000c168405785e217448b04027a41a4b6c0b040038896000a00dc86f01021892001c0030036215402b401b804e01ac02b85d700060e7c03c9313015e062c07583410baa60b405981390036038a075c02700f24c4c19880570bae03ac9d883bd11a20eea075c5d500f2015c00180e30167127c1de864d002a22dc1d040798baa009c035839f068e0b041a280af0776129494e84f500c6126a035c0570466175c001849d10aa0ef41dd864d0022005427a84f926ee01ac88693b080d7000c235405780ae128c223802700ae0e7c0688279066e08cc035811301c20bfc24f812f024601e41cd878b106602cc3e787250e1a159cbdc40b3804e015c1cf80e101a209e419b82ff00d6044c119807907361e3c383849f01d603c461980b31a7903c60138057073e03840688279066e0bfc1cd878f0e0e08cc24f894717f21d1c13b947e81d7074c4a38d4280f3127c35686d50e4a350c6aa81910cc21d1c67a406b804e015c1cf80e100d61b546af81d30e4a111c036812f1a8608cc24f807900fe3554218885080d7015c2eb844700da08cc24f806b025e01e41de83bb305a1934218801509f2045c2368a27127501e60368233093e) (q (ReplayFast.packedGroup 6 0x5c30580430a0e13141d5849d0ffd010e005874d06f2005c24e8042809b002c3a6867d06ce1ec2021c6e1002e0d9c3d8801b247e1b9c23096a328725ec200bc0430542164415286eb06ce1ec430f84430eb20f142d183790036182c0268507002e0fb421787c3102e32fc38a404d898a0f5c42b40438dd60d9c3d8804d00861d62026c2a108860a942678b9310921eb4c1c8507034648bc1da924a80870a8436786eb0c3e0a842d185cb03925c72010c5650e29005e00b96a280370134022801b0432000c0c8804d0ac2010c0058bfd00fe00840688ba70662110c0978311076d0086026801b00422d32026c04d00be006c10c8003032201542b0969100ba002c3148b7b1f06134c948405f80360864001819100aa1584b48800b0c52010c03f8f831f9a4c4c9e190eb06c633bc7c484e0809b017400d82190006064402a86d30086002c5d681ef009a5bf41398c6e80bb006c1b9821880ab010c02a80d10486006c10c80030016080cb48862927863e0c14d807b05e63f3202ac01b0432000c00582032d2218a414a84d3003608640018f8305e64a42010c01b0432000c0c88043008a0e4c1938bfc80370084021801b13a6110c00d800b180a006c5fe80210086006c0fb866317f101360058c0480430a6c00dc0430016006c010820302ce1b4403f804d0946090c1908388809b010c03f800b040607dc0c8813b293a13ec12181d101a2137c14a4021808607dc1ca8021032204ecabf87e70f16167c3a4807f1cf613ec10880b904e1008601080430dae128c26e94c303aa006c005804d010a07f2026c021008622142a2878c8043128c190801b001613749e182a503fa15943118fca8037010c0fb801b02760c8401086d70886008402184a310c62cc2010c4a30485006e021801b0886159403f80208037110c021807f00360086021800b040616a4145401b808601fc0fb85510dae221466c802118ce225c00d94c28097167c35e40438086000c10c804b02d201343e3832109ba0692026c2ff00161fbc02180030432012c0fa816904ba1b3c26e8a0b093a1f8a025c04309461f52021c04d00aa1f1c021819104ba002c3f787a307161694025835d0fe2544c33e853d0fc501563e3819104ba1fa402681cf0f450136139804280970e7c021c2190322002c3f780430b621fccb48821904ba002c3f786cf01ce1f1a021c0d10ffe1f5410c819104ba4644521402d822a3ce2014c0730179008e03f80e4803702e42cf861a802b44bc4aa40139e7e3e8c2408fcc80070db425181bf09464f0c05a839f093a000c00d8023005200542218373002500a633a85b70c72247c49d84dd038a0d7414f40238006128c9e180b5073e1274005866503ae5c24a0897c30046179c2b491e10d220efc1af835700aa1e04481402383ae128c9e1849d050600a422185bb305a008a014c00b28225c2413982a28037000c25193c3016a0e7c24e800b0c7e017422190b30036075cb8494112f8600740b8802909f214b41df80430d825d2401690e680876014348802d86be0154481402b84d60a8a014d4112e12053c14b881104d6179a00dc63f10ce0e1c01484f5275e142c32883551079000e25193c3016a0e7c24e800b000618fc02e801b10ce0e1c01484f5275e15040f48a33107a4c5c0ae92ec80530b9c959801d0a56136a00dc63f2822006c0d494c5003a05c48a185af148e1094025401d83ca018c17d401b8c7a018c1d3400389464f0c05a839f093a000c0d08015003660b400e863d01ae10f4011c3430215007603380ef04dd006e1cf849d094602d40018015034252449e188c90cea16dc31c966d087212d449d81c509b900560d081d72a520b9c484815f04de06041e64003a922128c9e180b5073e12740058443000615540eb82e7002a057c9bb83cd0046007405c80d904d20714026829b17fe30145878bfb0d9e135a00ac2e72776071400a84dd26ee24ea001c443292202d41cf849d0016006ca0883d30006230c29684250889000e20684a3278602d41cf974d12062374202841f225a0fec1be813301ee134c38883730005006e22184a32786232433a89b50c7259b421285c4800709cc0014013a786002c047801309ba24ec48f94930211004e047801312764c54b11401380360c14a3d85eb0cf5004684980ea8017004400580290946004c01681a10056062c98980f100960504134837b053236241a08229105500b60098029093e128c008800b088603c46d7826906f60a641a082eb04fd00a6005801127560e7c07880410052589c13486a7093a0dec3418767067e0ba440c81eb25e200ac35781a080530dec402401186f60044005839f093a19cc014802b08860004353852f084e0cbc41f402982960682008c01100160d1c009c39f00150046005839f0016004435381170026068401584271132226c04f82988027127c00886a723f20dfc08b95b5270e002c0c28d890afe0bfc221909300260ef400a8a0f005202bca9484430c9a045c0c6854b053210e4059980305ca064410c8c6b08421b54664836a805304bc13c80e1066e0f1c1bb401388860c6c0be812e8023002c24f857f03ae0044221982d002660b40eb843d03ce078c02f4013888606342bf837f021500460d081d70056002cba6840d005e17e40c2818d05fe0dfc3498341115204f412f8631084e) (ReplayFast.packedGroup 6 0x3061cf803c810301fc04080168177098414d40b780fe008c1278099a6863dda03bc0611e820aec7ac403385e200ca02ac8932231010e0068319016500ee08e80b880571b3c2c88042802704649af400d80aa002c05b8013001a034403f856b0e621ac40158f830bf6180424f8611018a20c441384490f6a0d8400d8085063a048c0d6818b046900ae251800d801a004e00984a3278601dc02a80b70aca00ec01583b3093a110c04c847d08f611bc05d8f3f1f9a51447df40bb85ce075c9a481a681331cc45a68d250626346a03bc055016e159401d80130056128c9e18fc501e23f1c24e81d71f92103412f83b31eaa47f48db81db1e4500ee02a80b70aca02dc070802b00160ed401d8077007e34aa03bc02b01c20ed4398403b805603841da821f005603841da803b278603445dd403b805603841da803a8027004c03b80e100560ed46944077802602dc2fd800b1a721b3c02a8099178203445a881f300ed026600980b70bf6002c69c86cf00aa07bc03bc8630886348201fc591076d004e01583b306023e0c00993f501c1004e00993c3093e4c4c01f802b0766034487583011f0602dc03b8cef2ac21a3203bcbbb05b24f9201fd45d0027004c01580b7007e01dc5a68a3707261cc203bcf830602002c7e2847b2aee3f3201fc01300560c047c1805501a2127c0c580bb2ea603c4134826b0b4e22dc2bc401386023e0c79f807702d20154193803d1eae00fc7e58521068e0a9c97b873f0f3602dc015801301323f12009c3b3064e00f40b48f831e7e002c0098481058a219494e883b04221d3c73d407786023e0c79f802b00ee034424f80bb08fa3f1205dc3011f0602dc0058bbb1a5634946528d1b08863f1426a80e080ef00ac1808f831f8a11f45a6403b9f96002c03b402b816e015401593c303124c4c251849f00763e0c180802d249e44d485d82b5205e016e078825f268646c2016cf8328d20f04a768e891f120b6427c805b048213841e6847908fe4a0a015c0b700aa15940158fa11f8a4eac0ca8615007900ae05b80c70056030402a856507d6110c3d4881b005a1d5c2d192b6805b02dc02a8565018e00ac06083eb0f52206c3d7871d0e12110c20692b701ca168c4e889d5169607cc0ef80bd03aa02ec0bb8d1b01a6047c01640c180aa02dc2b2800b0ad62d4c0ef80c1019d00ae02a80b7018e002c251849f1f0600ac69c8d2f194a033e2218d22805715947d184a30016110c7e5869d1f9a26ecabc8bb3038600ac04640c7816e015407080c70aca0fac3d787a90e12206c7d980b7001601542b580e508425ea2063c0b700aa3e84a9485651f8902de005805504ce051c03f80b7045e031c1198045076a133c06793c30466099c7d093b92d463c8c055824a819f128c0058147018e08cc022826700aa01fc11b83010d9a1804b3a87ab106e2434a66806b093e06d2063c0c708860a0406b80cf093a0c02067c0c703ba099c1a793c308860a0402a807f0016051c02280d7093a08dc7c186cd25ae18040bf80cf0471035e0ee8267062606d2069c4d3023a3f1479e8f8303ae0b9ca8f849d2691031e221828104ce015403f800b028e0344251824b1f060c0424f81b5008a0f14269926313123f1205bc04504ce015403f800b028e131405b93c3018e3e0c1808fc4818f02dc0ee93c30016051c26284a704ce015403f849d036a0aa4189828108860dbc7de40b78946002c0a384c5094e08dc18086cd0c02127c0da82a9299a18cc47640b386f2006a02ac0b7018e1edc14d80b301a630a402a8b152c1a110c612405581a630a414d80b30c960c0436980d116fe309c30084d3299a20e441887e10f5a209c02a8449185627ec60a40d3893e1edc14d80b30c960c047c186d3162a12249e194b5180e309c300817f019f3f3416f801a818f0a6c059864b06023e0c61180e30b224a3a059c29b001630c40638c230b22038c059848927863f1a063c7b701662c540f981d3053612742218489184a292ca3c40c381763ce205cc1f3076260da05bc00b186102d61b0801a8167128c0e940a3824608d2050c4b502bd027e2108050813b0bc415c40898c96022202bd0f70d3643f2023c0572252011c916405d85a6002c02e40858016128c314407ba48a3e9492790bd22f6494a039c2d5038a006a033c92b02bd017e00d98c303f10176001862880ab18cc478404389aa0894410884927d100860058b76802f008428380430ffa005c22a849d0dd5005e005874d00ba187c00b80550042141c33d819909764daa021c05d00861b8430f80170042141c33d805f01864ff202fc0170c3e008428386e1016e0154291405d802e1ff41ba874d00060db440740558042141c00b867b099a010a010c2a100161d3436780210dfa169425380170cf61fd43fb805500360db430f80b727fa32cca1f878f0f0e163c2c8858d0f924cbc3bc82a508861d640639101287a02741b094330f6219e416585e3019d015600b800b0e9a0a8401086fd0e2a015430f80b7062a138a02ac2a100061b8430285630c060c74b63404d86da006a010c0210087002c3a64021802e19ec15080210b221354139861f016e190a010c2a1054a110c3ac85a3002e19ec02180030c3e0084725404388861d6400b867b05421b8447c88230f224ff4139861e802f0dcc3fe800b0e9a0de400d861f009a)))) (q (q (ReplayFast.packedGroup 6 0x10c005834d03a65f943c78707128e039401680ab03622f940438bd4805b005401580f1001a002c1a697e50f1e1c1c07281d3128e1e3440e878b0e9207dc7c1802101a2010c01f82a704be01740c1804b0422225c05b824f017643ac016934300b6025c8e084772119017613d844302f5010e0e9800b07d20cac170830b042e4ff4269878f0e0e189c4a382fd088609ea015c02101a2002c015832b06da010c18583710469010e010802b002a0fa4089804300bd00ae1cf802b0086008400a81d31f060db4139805d02f25d4202ec05d01a20db41ae801b290a04ac9e7405f81a2002c10b812103620784022836d06ba134c0f7801b2de60a4a021c02101a20db40ac833504e60d7442f402b8042002c7c1802b066a0db401fc01b0c52027434b402b80560db4010801501a2002c00d803f1b0e2f7c0518d7c807f002c314801b002a3e0c221803f0e66011467d97bb1acd00fe67784252b9612a41d090708057013400a81d3001600ac67a817b1aaa010c1398c7c805700540e9802101a2002c015827300d600fc10b80ab036100fe02f8043007d01ae7f4874a805700540e9802101a2002c015805f00d6010c139803f8dee2e7401f8c9080d71d2c6c38bdf03de1644a27405f8cce2ed4680803f80fe00fa021c5a50606054cb6182130c6e1dcc10a881d256e1b6a015c01503a6085c0fd81e1004609cc181815302d6087200ac02101a2002c7c180890056005414d836d00360c7415780450c5248ac98994751f9a069c03f8258802b00ac010804300be09cc24f80d106da006c18e800b002a01d45cd8ca50c662e5c035880080eb0db400d860306da006c18e8af2802b2e7c5f085a50029017e02186d3005600840058f8300be01fc0f793952dfa0db4139801b00ea0c74641849f191a255441c870723ba110c63f407580360c741cf80850359017e021802b0042002c1b6827300360c7402f87a100ea127c2b740758b4a006c18e801480bf00ac1b6801b0112002c7c18603073e0e32021c02b0112008400580430dbe0db4139801b0fa216941ae87b3093e5bbc3e94043805609cc010802b00160db402180c51d4e632c24f8c5680870db400d804303de1b4c1ae805f17ce1834129405f8c0607bc36998cb093e30743068c4880870224068800b0f762e3c1b6827300362de40f68603017e206cc6597d910662e1c108984916fa18d418386588057022401080d1001603c4006804300ea00ac02f87bb171e5f5c5c1808783ee09d4035c591088609e202fc02b004203c40218075001a1b5404480d100160c8c0d5878b0f1e1e343a48707103a022c47c82112126176c0fb804a805700340f8802101e2010c03a86d5073a1e2c3a480870422022c05a94af008600840788075001a07c436a839d0f161d2404480870422022c05a878f0e0e47743c6881d0c421e2441388bb00160bfc015806b0176216c02f8443187d02ee16c812e816b1e24413800b0dbe02d403587b308921d0205ac00b0dbe1e2c4198089121a1d02045c3231cf5021e00681f10daa0e743c6881d0f1e1c1c3c58833011222ec005909300961dec3c98323121a1d12025c5cd009603a203ac00d0daa0224068800b053608ac191839b112e1e2c3c7821110661c1c0438947212601d409c40878646002c03a820e8087003436a8089004203440058043053608ac03f83230736083c3c5883300eb2434022404380860bfc9e5800c808701bc0068021008601fca57802b8042010c015800d0daa0224005830d00d65f94bed81830f12209c02f8443019230242c889ae80d7003418c80b480bf30646238449067500ae24f800d01a22e1c65294af170600ac4e24043801a022402183231c9e127c005878b106625542b7890d0e5d010e006808901a21eec45d81f10f265bdc3de802b88860322010c00b00be008405d808107d2074c1b6800d0056005c412806a8057017c0108f83010202ec1f481d306da01d400686d3001652740fb886f010e010c1b293fd005633640674087801648a483380d300a501d6006808103a602ec1f482ff295e0204005801700d71b7c0fa97110c0215c2010c02106da017a010c06b03a6017c15393c3001603c4006834d004207d4190803d07361e2c3c787870f121d2439387070ef2209c03a83e90656085c4a3827b210617a41b0909303624a6414982110cfa065ca258087285209342158dab01161a7a03ad3c300d6074c0068021064200f41a282d700be07d4005834d01e2097c1538f83112e3f2c7ab821108b20c840fa839b0f161c5ca51874b03f607d41908897110201d49958539277e4b941134021801600341a681d3037a005c010827703ee218c5b48443054a00fc2c88b0b0086474a035c05f054e4f0c7c180891f963d5c03580f104be5dea035d3c30182017c063808900160e54192832300860ee4035882506ca211cbeb80ce81a7110c58c40cf9632110c23140c786da003202fc0c72786017c402803c818f017c00d800b017602041f481d3018e003406780170a6221ba067c07d08ba1b7a063c08103a602ec02f801b001609cc067807d0fa2031c36f40cf8102074c05d800b10de2c34063c60315e5017e00d93c300163e0c17f89b300be2c4413981bd06ba544c06380bb010221bc0e98b0d163a180cc6540c79eae0adc15a8fcd00ba3cfa062c27317e1) (q (ReplayFast.packedGroup 6 0x10b400c8a171206020c20f40578032236c901807b09221322029c2bb075d01460058289262a12840af8c0d29023122025c3f71eb9010e0d9924a80770cf4010401980564f0a00ac3971c9e08aa005c01900160054006804b00a20a6c36b807d0711002e029840d002a012c00681f500160a6c9f58057007623ac4738043170900ee025800d002a014c14d81f527d6110c3c787070f161c5c01d833a80af0a6c0fa93eb0f1e1c1c3c58717171e00ec6284053802a012c00681f500160a6c9f5878f00ae2e3c0298c3e80af003402581f5002a0e0c13c893712660a6c9f5878f0e4e1e2c3b587870dae0e1402b805926460294054805b00e203740498c9331424e9c0c98c39182e1b641b089930e6e006c88782890d560af202dc00d009607d400a838305364fac3c7870701d20744215812e80b3003402581f50706002c8dc4057801a012c0fa83830536002c8dc864280a7038c3134015802a012c00680530e8212743e985b30165014e025800d00161b7c3dd805700361d04215819700a5015e18b96b50e81005600a81d280a70d843d94051862e02ca025c00b0042000c006804b0536005c00697db01a5012e00b81f716460a6c02982a501c6190a021c78f0e0e1e2c38b81f7017218ac0b98115023e03a407280bd018500c6836907d04763cfa016c36d01e100a60ac800712720b6c71390eb0052046c207402986ba1ae2009c56500fe07dc36b93fd0b1e1634269878f0f12392c99187270e0e209c35985a1014a02a401480e90d4207442fe80130375008e078801980060082008d51f2756075c00882a700e60654a7a83610c1e008c0d3802d006240048128f29209a148400c9052806306540eb8011054e547c9d5807306c2183c01181a729ea00c47ad912b21f6442c8aa8095075203e48388c12806306540eb8011054e547c9d5807306c2183c01181a7005a53d404692990a5600c494f927503824a1a018c2070e7e1bcc39b80ad0a4200c48be8019232500c607c83a9009e5d948d58173024a546a016c06120b245848e4928d01aa4662011c011054e53d4a8f9299032a4eac0eb807306c2183c011852525ee1cf440a873f0e1e1cdc3e682890a5615549589529081a00b4018804300a202448df852525ee1cfc37d8737258604cc6d59343014e542434c94c10efe207498f4043881a4a6400484d900863cec01f9088808710341e5803f21161a741ff8410807f149497b873b101a1cfc37d87372586052448e80a72a12392406f4031805a54a42068011054e53d4a8f9299032a4eac0eb807306c2183c011852500623f540a4869d1fc500c6206852525ee1cf440a873f0e1e1cdc3e68091200e4074790823f02ae411a016c011054e53d4a8f9299032a4eac0eb807306c2183c011852525ee1cf440a873f0e1e1cdc3e6802d1fce0244825402da75653d40eb951f032a0044153929900e60d8430780230a4a4bdc39b879f005a4364847929f21a2149c86f402da75653d40eb951f032a5df400882a7253201cc1b0860f0046149497b873d102a1cfc38787370f9a024490f8fc102e60e3c9424023a756547c00882a7032a53d401191291eb23ffc87c906f2212454c04a83a908f22d0a011c1d729ea14ac0118f13015a3d4a011c51d29ea547c94c93ab00220a9c0118ff11fa23fb47fc81b902e607fc2c083a908f2177407c864b025213ac9b3870a80471474a7a951f25324eac0eb8011054e0654011905d20d241ac838869d2e7a3922011c51d0046453c88281ff012a449407c8479075206e40b9864b0252016438590f10db1008e28e869d084206dc35a94412205004629592b32756547c0eb80730a02150400883550dba3e0a008c5430b260b8a003c03101a2001c00884a50932008c1a885588047001c008803101a21294248849904c6575c0058629005a57ac213836708860dcc8f6892707b60f249be802323ea15c2018c00704c6023c24f933f00d900b600380af263213d41318a24804b0a1c10540078056023c01593c3003606bc01683b300924ee498c951f284e040ca50840d09ea13e408080ff06e607ac07880fb00c6097c01f8007019a009417a97530062390c21291a31652096c1f091a0807f0d1c0a1833e805b00ac9e181af007e00b49d5841f225a237450b916d129a1a7404d837c805b00fc01593c30036010c173802d06ce50e2021c02b278600fca09801a807f00ac9e1801b03ae4d5c92e803e805b061c02b83df005a0acc1a9403f826210b2016c1372c160ab4888402b89460082011c03d24b2072a008c4a3093a004401182d300563d8c03480650ab100aea6f88c91335008e005826329be0f6431d860680231d9c1668263002249ea010c021093e008401181891f0600ac078801503a600b48fe80230042097c00680d12ea60c24134804b054e010c01f807f1f9602647ab404b82762634216402d8046062c01040238096002c015800d069a00b417f83990f1e1c1c078825f002a074c01080d11f062ecc021803f00fe008c7e58f571eee455c9a1404b801600ac006834d005a0bfc1cc878d103a1e3c383878b0e9203c400a81d3004203440378043007e09440fb89470422424c025827a805b00ac006801503a600840688043007e01fc016403f8016085c36d866d0e6622ec0f887610cc6110c392402d8042034400a802b001a) (ReplayFast.packedGroup 6 0xa6014839f01e200fc12f800f00360b3400c9299059e0a1c97b8737258600f41358005005e0ccc05781a10d5e032a017c0af073e03c413582690efa0bac17481eb0342056c96440298076003e153800700520044058800e805300fc0178028801f000402982dd073e069c07882b104be003c01a403b8076006a020c01b0076002a012c025003500f600c896d2eb257cc2c140358002014c4a98e5f05ba069c15881db1fad00a600080192b9609240e3400580520a9c002840d00320db4078825f007e00c400881d72b22267497b87372586010c95f82a701e2097c01880210002075c03982e70022006424e937b0d2900c600c8309006a00c401e403f8056002a012c007004900a60028028807300641238249007900a600d80190042128c0058033000600f4004c315001900169d580eb0032001415382cd059e4a6414392f70e6e4b0c004802923fa1274010402984be00644a688dd2be60df2004c019059a4a6415382cf050e4bdc39d880d0e7e1bec075825f081a00e401084a300161094004881f0aca00a201cc021094600ce040800a800b03ac2068007000a00be3388020800b006c12f80010032588cae582871cbe0b74124930b000a60f42c0800b01a21cdc34992c302a100a697e92ff1ee5003e0078fd6804b00040e281d7009500768cf95f32405002679381112a123de2000c0090bda00bc0004009803a00bc00d8009073e00cc1b9827306ba03f40149484803b00bc00e85ed000300248f0800128890076078825f0012004401c8287005e006c00c82c300824a644ba82d7004a455c00e82bb02c2415c8cb91c7009e088a00ec01d00ad009600c92990022011c15d802700160a6c01284a30e6e074c96187430aae014401f82210091011e00c929900220074005829b004a128c39b81d325861d0c2ab8047044241fcaf9907280af3f9483e812d2b5d014600c80772b264662024d5f322d1011e00c93831fea3f4a01fc01927063fd48054039805e006c0048033009215b201ac019048e09147bb93431f9500be160836d01e20b241b08021001200442db802f07e619d2018c019061209249149343235100be00c8905110e002a00ec01900620924963400980120b1c0034009807200bc162803f0072075c16485ed2c36006c01785f90032011c0468009051a0bb417781eb003a000c729400980320c2401a800d01e20c5412f803d00122fcc12492292352160412d809500fe048c1ee403f8072075c01f804780720b24042800a807300e402382c100364eac02c933500b2006402883e327ea015c4ef80310576009a02bd31d1af1014600c86cb22ae01444ef8027047a58e47964051a63a5d0a023c039008e0142020c39f05820102023c39f0582006c0238249047603c41d1819f00b5014601c8057073e0b0417f8f830016003419c80d1002a53540284041808256ac24b873880b7461415d907880af00e4160801b0746006401a899d04161cdc3a1804700b24cd402b82bb206646140278cdd05ae4c5492383a901f25d948da40578582006c02c93350746006401a899d04161cdc0238925034e015c83c405980323e1a02bc7430582013c29b8cdd05ae4c5485b8765210d011e00c8f3505763e9a01cc019007212ac1788009008e0aec25f90250032015c82084c11f06020484893a280af006412a93a307c63ad4276922a80ab3c6c7d295f31edd00e601c801b133a3ea439b873f25861e6c021805700aa09145f9802b0209015600c86cb0032015202bc40d10f6008402b8081048a128459b40578032103402ac02110f65d0c24e84688087010c122901724060f0c8cf404380323c6c7d283c31edd00fe00c80548073015c00c8035133a083439f879b007200fc0218059122e1b2c1ef81a1086a23fc20990c880b3069c00c8035033608142fb817511fd010e01f8039003200d44ce820d0e7a1ddc39f870f0e6e4b0c02b8043222a0ed4365885507be05cc43881a10652438409380f501e610d40f780ab0522067403c900e808700640cd96392bea17dc0ba8a30807f0a2402d8043217a036c01f404380b6010c01c8019006a2674106873d0eee1cfc38787370f3e4b0c0d08059222a21540b98439086e0ca4083806710e2438409380f501e607bc055829100f2403202cc42900b207640cd810f2dfe5a8c13c81b7247610dc495405980ba40ca021d253240640c420e924a8073006401a899d041a1cfc3cd8289081a109c01c887b02de057c0868a2f2c7223fa01cc427081a006401a899d041a1cfc37d87372586006c02c810d00b6010c01f805f0072027c1e191ae807328c401c91b480bf0064496805d82ae40b2021d203217a40c48d9804280b7006478d8fa51e6a3e9c04f8fa080b3006401a899d041a1cf440a873f0e1e1cdc3e6815f00b2016c01f805d240a405c04f940c807f006401a803e80bb21c407c92472056027c920405b8032016c79a403f834e3f6c01f908680b700647d386e31f3d016692990bd0122491202bc01b00ae016467793f50bc1016600c83e30d9600644ef9743021e025c2488a172c72240a02bc05724a2493c81790bb013e492202bc01904121cf43bb805700b6068402c8351086a10ec42a80a1025d016e46d9253240642f47d2865500f605cc19685e509220b5c25440578036015c2138059086a26d401040598032))) (q (ReplayFast.packedGroup 4 0x134c4be4007801e0064af992c310161d543cd81ff0b0200dc003801d04b6147c42985970026166a002d3ab00090026004800a803f47f4011400180023d1a00ec0011e99006e0008f5680330004789401580023d3a007c0011eb1001e00080ed051d0016989839f0002006400282a7001e001c3388015225a23a4003849d0506184c9c04015801e001400c802b0cd619c41538007093a5a8c00a8d9f00025a8c1e8938120e2102c2ec804500361594005401b80021dba007c02b001d00660158005054e023c0158005054e006200ac0152d090066000800b00663d5c79585650695005622f80ae801f4f34002d313073e0104078825f001a006c17f82cf06f200543c587490076001410897590b0625b401395f32586202c724975e800b000417f80330499000600c800b000a0a9c0078001000e02140394019801e001401c82a70049001600780010052075c03980050032007c0054019803200a40088005001e00040eb80732b22267497b87372586006c1b6800d06f600b412f8113003a00bc18f802109460a9401988b0805f0044007801917e60914365401d801e006402a8245003a405a014c00f003600b412f8031007d003e9d5839f01e2097c007801b059a006494c8379059e00fc002828725ee1cdc961803d00520084199862f0215) (q (ReplayFast.packedGroup 1 0x84026802b2786002c040800f00320e4400095f32586202c0068005034a0c8400b85810166127400f8015074a001c008801b0abe15942ca80450462) (ReplayFast.packedGroup 0 0x21000600ac00580050002002404081a48003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38592 : (runProg 6 (evenMask 217) (s38592,get4 s38592 0) p38592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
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
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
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
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h84 h86 h88 h94 h100 h104 h106 h108 h112
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s38592 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R (R Z6916 u70 70) u82 82),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4620,Z7649,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,(R Z5232 u84 84),Z1912,Z1912⟩,⟨Z2977,Z6130,Z2977,Z2977⟩⟩,⟨⟨(R u36 Z161 36),Z3996,Z7067,(R u36 Z161 36)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4771 u84 84),(R Z7817 u118 118),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2156,(R Z5481 u106 106),Z2156,Z2156⟩,⟨(R u63 Z3140 63),(R Z6434 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4156,(R (R Z7193 u82 82) u85 85),(R u65 Z437 65)⟩,⟨Z1395,Z4912,Z1395,Z1395⟩,⟨(R u113 Z2531 113),Z5652,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3393,(R Z6699 u110 110),Z3393,Z3393⟩⟩,⟨⟨(R u108 Z595 108),Z4386,Z7356,(R u108 Z595 108)⟩,⟨(R u94 Z1549 94),(R Z5064 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2707 49),(R Z5850 u106 106),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,Z6809,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3831,(R Z6979 u70 70),(R u65 Z27 65)⟩,⟨Z939,(R Z4664 u106 106),Z7677,Z939⟩,⟨Z1944,(R Z5256 u84 84),Z1944,Z1944⟩,⟨Z3006,(R (R Z6175 u82 82) u85 85),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z238 65),Z4032,Z7106,(R u65 Z238 65)⟩,⟨Z1285,Z4807,Z1285,Z1285⟩,⟨(R u108 Z2278 108),Z5521,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3200 u30 30),Z6534,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z475,(R Z4199 u84 84),(R Z7230 u82 82),Z475⟩,⟨Z1411,(R Z4935 u84 84),Z1411,Z1411⟩,⟨(R u49 Z2548 49),Z5730,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R Z6725 u70 70),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z647 79),Z4428,(R Z7425 u85 85),(R u79 Z647 79)⟩,⟨Z1659,Z5102,Z1659,Z1659⟩,⟨(R u63 Z2811 63),(R Z5970 u85 85),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3644,(R Z6844 u110 110),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R (R Z7012 u70 70) u110 110),(R u1 Z44 1)⟩,⟨Z979,Z4722,(R Z7755 u110 110),Z979⟩,⟨(R Z2029 u111 111),(R (R Z5285 u84 84) u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3057 127),(R (R Z6226 u82 82) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4070,Z7137,(R u15 Z309 15)⟩,⟨(R u94 Z1315 94),Z4836,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2347 u111 111),Z5558,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3254 127),Z6577,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4228 u84 84) u106 106),(R Z7262 u82 82),(R Z508 u106 106)⟩,⟨(R Z1442 u84 84),Z4988,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2621 113),Z5793,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,(R Z6746 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R Z697 u30 30),(R Z4486 u106 106),(R Z7476 u85 85),(R Z697 u30 30)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5146,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2860,Z6027,Z2860,Z2860⟩,⟨Z3677,(R Z6872 u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3919,(R Z7041 u82 82),(R u65 Z118 65)⟩,⟨Z1141,Z4745,Z7786,Z1141⟩,⟨Z2121,(R Z5312 u84 84),Z2121,Z2121⟩,⟨(R Z3097 u44 44),(R Z6286 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z374 u24 24),Z4116,(R Z7169 u110 110),(R Z374 u24 24)⟩,⟨Z1366,Z4877,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5585,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,Z6626,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z555 79),Z4334,(R (R Z7292 u82 82) u118 118),(R u79 Z555 79)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z5028,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u36 Z2664 36),(R Z5817 u106 106),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3542,Z6769,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z748 79),Z4534,Z7599,(R u79 Z748 79)⟩,⟨(R u36 Z1828 36),Z5182,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2926 49),(R Z6078 u70 70),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3722,(R Z6895 u70 70),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R Z6929 u70 70),(R u1 Z9 1)⟩,⟨(R Z886 u22 22),Z4628,Z7654,(R Z886 u22 22)⟩,⟨Z1922,(R Z5238 u84 84),Z1922,Z1922⟩,⟨Z2981,Z6138,Z2981,Z2981⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4004,(R Z7076 u85 85),(R (R Z190 u84 84) u100 100)⟩,⟨Z1235,(R Z4776 u84 84),(R Z7840 u118 118),Z1235⟩,⟨Z2189,(R Z5492 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3154 127),Z6446,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4164 u106 106),(R (R (R Z7200 u82 82) u85 85) u118 118),(R u65 Z447 65)⟩,⟨Z1399,Z4918,Z1399,Z1399⟩,⟨(R u113 Z2535 113),(R Z5690 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3399,Z6706,Z3399,Z3399⟩⟩,⟨⟨(R u108 Z606 108),(R Z4393 u106 106),Z7371,(R u108 Z606 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5068 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2743 113),Z5866,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3615,Z6817,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3848,(R Z6993 u70 70),(R u65 Z31 65)⟩,⟨Z960,(R Z4672 u106 106),(R Z7685 u118 118),Z960⟩,⟨Z1977,(R Z5262 u84 84),Z1977,Z1977⟩,⟨(R Z3014 u106 106),(R Z6195 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z258,Z4044,Z7112,Z258⟩,⟨Z1290,Z4814,Z1290,Z1290⟩,⟨Z2300,Z5534,Z2300,Z2300⟩,⟨(R u63 Z3232 63),Z6547,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z483,(R Z4206 u84 84),(R (R Z7236 u82 82) u118 118),Z483⟩,⟨Z1415,Z4963,Z1415,Z1415⟩,⟨(R u113 Z2569 113),(R Z5736 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,(R Z6730 u70 70),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z659 79),(R Z4444 u106 106),(R Z7431 u85 85),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5112,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2826 63),Z5982,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3654,Z6848,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R Z7024 u70 70),(R u65 Z70 65)⟩,⟨Z986,Z4730,(R Z7763 u110 110),Z986⟩,⟨(R u112 (R u104 Z2065 104) 112),(R (R Z5292 u84 84) u106 106),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨Z3068,(R Z6234 u85 85),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z328 79),Z4080,(R Z7143 u118 118),(R u79 Z328 79)⟩,⟨(R u94 Z1321 94),(R Z4852 u106 106),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2356,Z5564,Z2356,Z2356⟩,⟨(R u127 Z3261 127),Z6590,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z512,(R Z4242 u84 84),(R (R Z7268 u82 82) u110 110),Z512⟩,⟨Z1447,Z5003,Z1447,Z1447⟩,⟨(R u113 Z2632 113),(R Z5797 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,(R Z6751 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z727 15),Z4508,(R (R Z7488 u85 85) u118 118),(R u15 Z727 15)⟩,⟨(R u36 Z1774 36),Z5159,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6035 u70 70) u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3686,(R Z6880 u110 110),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3947 u106 106),(R Z7047 u82 82),(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),Z4750,(R Z7794 u118 118),(R u88 Z1161 88)⟩,⟨(R Z2133 u106 106),(R Z5424 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3106,(R Z6302 u85 85),Z3106,Z3106⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4122 u84 84),(R (R Z7173 u82 82) u85 85),(R (R Z378 u24 24) u40 40)⟩,⟨Z1375,(R Z4886 u106 106),Z1375,Z1375⟩,⟨(R u49 Z2511 49),(R Z5601 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,Z6662,Z3326,Z3326⟩⟩,⟨⟨Z565,Z4346,(R Z7306 u85 85),Z565⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5034,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2669,(R Z5822 u106 106),Z2669,Z2669⟩,⟨Z3561,(R Z6777 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z754 79),Z4546,Z7606,(R u79 Z754 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z5211 u84 84),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2943 113),(R Z6090 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3739,(R Z6900 u70 70),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R Z6959 u70 70),(R u65 Z19 65)⟩,⟨Z917,Z4640,Z7659,Z917⟩,⟨Z1930,(R Z5245 u84 84),Z1930,Z1930⟩,⟨Z2989,(R Z6154 u110 110),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z195 1),Z4016,(R Z7081 u85 85),(R u1 Z195 1)⟩,⟨Z1247,(R Z4782 u84 84),(R Z7850 u110 110),Z1247⟩,⟨(R u108 Z2217 108),Z5508,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3175,Z6470,Z3175,Z3175⟩⟩,⟨⟨Z455,Z4180,(R Z7218 u82 82),Z455⟩,⟨Z1403,(R Z4924 u84 84),Z1403,Z1403⟩,⟨(R u113 Z2540 113),Z5719,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R Z6713 u70 70),Z3420,Z3420⟩⟩,⟨⟨Z618,Z4400,(R Z7392 u110 110),Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5088,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2767,Z5915,Z2767,Z2767⟩,⟨Z3619,Z6823,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R (R Z6999 u70 70) u118 118),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),Z4686,Z7735,(R Z965 u84 84)⟩,⟨(R Z2001 u40 40),(R Z5267 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3018,(R Z6203 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z270 u22 22),Z4052,Z7117,(R Z270 u22 22)⟩,⟨Z1297,(R Z4819 u106 106),Z1297,Z1297⟩,⟨Z2338,Z5539,Z2338,Z2338⟩,⟨(R u63 Z3237 63),Z6558,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z488,(R Z4212 u84 84),(R Z7251 u82 82),Z488⟩,⟨Z1423,Z4971,Z1423,Z1423⟩,⟨Z2594,Z5744,Z2594,Z2594⟩,⟨Z3464,Z6735,Z3464,Z3464⟩⟩,⟨⟨Z676,Z4460,(R Z7450 u85 85),Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5118,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2841 127),Z5999,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3661,(R Z6854 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R (R (R Z7032 u70 70) u110 110) u118 118),(R u1 Z92 1)⟩,⟨(R Z995 u24 24),Z4736,Z7767,(R Z995 u24 24)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R (R Z5297 u84 84) u106 106),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3082,Z6255,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z341 79),Z4092,(R Z7150 u118 118),(R u79 Z341 79)⟩,⟨Z1330,Z4858,Z1330,Z1330⟩,⟨Z2366,(R Z5569 u106 106),Z2366,Z2366⟩,⟨(R u63 Z3268 63),Z6599,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4250 u84 84),(R Z7280 u82 82),(R u15 Z530 15)⟩,⟨(R Z1471 u30 30),Z5010,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2636 113),Z5802,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3517,(R Z6756 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z732 15),Z4521,Z7575,(R u15 Z732 15)⟩,⟨Z1810,Z5164,Z1810,Z1810⟩,⟨(R u104 Z2891 104),(R Z6051 u70 70),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3703,(R (R Z6884 u70 70) u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z146,Z3975,(R Z7052 u82 82),Z146⟩,⟨(R Z1181 u85 85),Z4757,Z7805,(R Z1181 u85 85)⟩,⟨Z2142,(R Z5436 u106 106),Z2142,Z2142⟩,⟨(R u108 Z3113 108),(R Z6318 u85 85),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z406,Z4132,(R Z7179 u82 82),Z406⟩,⟨Z1383,Z4893,Z1383,Z1383⟩,⟨(R u49 Z2521 49),(R Z5618 u106 106),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3352,Z6670,Z3352,Z3352⟩⟩,⟨⟨Z577,Z4362,Z7333,Z577⟩,⟨(R u94 Z1539 94),(R Z5040 u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2695 u84 84),Z5827,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3575,(R Z6784 u85 85),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z761 15),Z4592,(R Z7627 u110 110),(R u15 Z761 15)⟩,⟨Z1879,(R Z5221 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2953 113),(R Z6098 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3746,(R (R Z6905 u70 70) u82 82),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R Z6973 u70 70),(R u65 Z23 65)⟩,⟨Z926,(R Z4652 u106 106),Z7666,Z926⟩,⟨Z1934,(R Z5250 u84 84),Z1934,Z1934⟩,⟨Z2995,(R Z6162 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z206 1),(R Z4024 u106 106),Z7099,(R u1 Z206 1)⟩,⟨Z1260,Z4802,Z1260,Z1260⟩,⟨(R u108 Z2224 108),(R Z5514 u106 106),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3188,Z6482,Z3188,Z3188⟩⟩,⟨⟨Z466,Z4188,(R (R Z7225 u82 82) u118 118),Z466⟩,⟨Z1407,(R Z4929 u84 84),Z1407,Z1407⟩,⟨(R u49 Z2544 49),Z5724,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3436,(R Z6719 u70 70),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z622 15),Z4418,(R Z7397 u118 118),(R u15 Z622 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5095 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R Z2777 u22 22),Z5959,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3637,Z6828,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R Z7006 u70 70),(R u1 Z40 1)⟩,⟨Z972,Z4700,Z7740,Z972⟩,⟨(R u104 Z2007 104),(R Z5280 u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3045 127),(R (R Z6219 u82 82) u110 110),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,Z4064,(R Z7133 u110 110),Z300⟩,⟨Z1304,Z4825,Z1304,Z1304⟩,⟨(R (R Z2342 u110 110) u111 111),Z5553,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3242 63),Z6566,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z499,(R Z4220 u84 84),(R Z7256 u82 82),Z499⟩,⟨Z1430,Z4978,Z1430,Z1430⟩,⟨(R u49 Z2607 49),Z5752,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3489,Z6740,Z3489,Z3489⟩⟩,⟨⟨(R Z692 u30 30),Z4468,(R Z7458 u85 85),(R Z692 u30 30)⟩,⟨Z1757,Z5140,Z1757,Z1757⟩,⟨(R u127 Z2850 127),Z6018,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3668,(R Z6861 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z113,Z3886,(R (R Z7036 u70 70) u118 118),Z113⟩,⟨(R Z1045 u22 22),Z4740,Z7773,(R Z1045 u22 22)⟩,⟨Z2104,(R Z5304 u84 84),Z2104,Z2104⟩,⟨Z3093,(R Z6278 u110 110),Z3093,Z3093⟩⟩,⟨⟨Z349,Z4104,(R Z7161 u118 118),Z349⟩,⟨Z1343,Z4871,Z1343,Z1343⟩,⟨(R Z2370 u48 48),Z5575,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3317,(R Z6615 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z544 79),Z4318,(R (R (R Z7288 u82 82) u110 110) u118 118),(R u79 Z544 79)⟩,⟨Z1492,Z5023,Z1492,Z1492⟩,⟨(R u36 Z2653 36),Z5809,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3536,(R (R Z6762 u82 82) u118 118),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z738 15),(R Z4526 u106 106),(R Z7593 u110 110),(R u15 Z738 15)⟩,⟨(R Z1815 u100 100),(R Z5176 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2912,(R Z6066 u70 70),Z2912,Z2912⟩,⟨Z3713,(R Z6889 u70 70),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z3982 u84 84),Z7058,(R u36 Z150 36)⟩,⟨(R u88 Z1216 88),Z4765,(R (R Z7813 u110 110) u118 118),(R u88 Z1216 88)⟩,⟨Z2146,(R Z5474 u106 106),Z2146,Z2146⟩,⟨(R u63 Z3125 63),(R Z6346 u85 85),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4140,(R (R Z7186 u82 82) u118 118),(R u1 Z415 1)⟩,⟨Z1390,Z4903,Z1390,Z1390⟩,⟨(R u113 Z2527 113),(R Z5635 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,(R (R Z6694 u110 110) u118 118),Z3376,Z3376⟩⟩,⟨⟨(R Z588 u44 44),Z4370,Z7340,(R Z588 u44 44)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5058 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R (R Z2699 u84 84) u100 100),Z5837,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3589,(R (R Z6791 u85 85) u118 118),Z3589,Z3589⟩⟩,⟨⟨Z811,Z4604,Z7643,Z811⟩,⟨Z1896,(R Z5226 u84 84),Z1896,Z1896⟩,⟨Z2965,Z6106,Z2965,Z2965⟩,⟨Z3763,(R (R Z6911 u70 70) u82 82),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R Z6919 u70 70),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4622 u106 106),(R Z7650 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1918,(R Z5233 u84 84),Z1918,Z1918⟩,⟨Z2978,Z6131,Z2978,Z2978⟩⟩,⟨⟨Z162,Z3998,(R Z7069 u85 85),Z162⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4772 u84 84),(R Z7837 u110 110),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2157 u44 44),Z5487,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3151 127),(R Z6435 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4158,(R (R Z7196 u82 82) u85 85),(R u65 Z440 65)⟩,⟨Z1396,(R Z4914 u106 106),Z1396,Z1396⟩,⟨(R u113 Z2532 113),Z5654,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,(R Z6702 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u108 Z600 108),Z4388,Z7359,(R u108 Z600 108)⟩,⟨Z1553,(R Z5065 u84 84),Z1553,Z1553⟩,⟨(R u49 Z2713 49),(R Z5851 u106 106),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3596,(R Z6814 u110 110),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R (R Z6980 u70 70) u118 118),(R u65 Z28 65)⟩,⟨Z940,(R Z4666 u106 106),(R Z7682 u110 110),Z940⟩,⟨(R Z1946 u40 40),(R Z5259 u84 84),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z3009,(R Z6182 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4038,Z7108,(R (R Z244 u70 70) u85 85)⟩,⟨Z1286,Z4811,Z1286,Z1286⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z5525 u106 106),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R Z3201 u30 30),Z6535,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z478,(R Z4200 u84 84),(R Z7232 u82 82),Z478⟩,⟨Z1412,(R Z4936 u84 84),Z1412,Z1412⟩,⟨(R u49 Z2549 49),Z5731,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3454,(R (R Z6727 u70 70) u110 110),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z648 79),Z4436,(R Z7426 u85 85),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5104,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2814 63),(R Z5971 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3649,Z6845,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R Z7013 u70 70),(R u1 Z45 1)⟩,⟨Z980,Z4724,Z7756,Z980⟩,⟨(R u112 (R u104 Z2058 104) 112),(R Z5289 u84 84),(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u127 Z3061 127),(R (R Z6227 u82 82) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4072,Z7139,(R u15 Z314 15)⟩,⟨Z1317,Z4838,Z1317,Z1317⟩,⟨Z2353,(R Z5559 u106 106),Z2353,Z2353⟩,⟨(R u127 Z3256 127),Z6579,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4230 u84 84),(R (R Z7263 u82 82) u118 118),(R Z509 u106 106)⟩,⟨Z1443,Z4989,Z1443,Z1443⟩,⟨(R u113 Z2622 113),Z5794,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,Z6747,Z3498,Z3498⟩⟩,⟨⟨(R u94 Z703 94),(R Z4488 u106 106),(R (R Z7483 u85 85) u110 110),(R u94 Z703 94)⟩,⟨(R Z1763 u106 106),Z5147,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2870,(R Z6030 u70 70),Z2870,Z2870⟩,⟨Z3680,Z6873,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3923,(R Z7043 u82 82),(R u65 Z126 65)⟩,⟨Z1142,Z4746,(R Z7791 u110 110),Z1142⟩,⟨Z2128,Z5418,Z2128,Z2128⟩,⟨Z3099,Z6290,Z3099,Z3099⟩⟩,⟨⟨(R Z375 u40 40),Z4118,(R Z7170 u118 118),(R Z375 u40 40)⟩,⟨Z1369,Z4881,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5586,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3323,Z6627,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z556 79),Z4336,(R Z7294 u85 85),(R u79 Z556 79)⟩,⟨(R u94 Z1532 94),(R Z5029 u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2665,(R Z5818 u106 106),Z2665,Z2665⟩,⟨Z3553,Z6770,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z749 79),Z4536,(R Z7601 u110 110),(R u79 Z749 79)⟩,⟨(R u36 Z1834 36),Z5190,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2927 49),(R Z6079 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3724,(R (R Z6897 u70 70) u110 110),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3810,(R Z6931 u70 70),(R u1 Z12 1)⟩,⟨(R Z887 u22 22),Z4630,(R Z7656 u110 110),(R Z887 u22 22)⟩,⟨Z1923,(R Z5239 u84 84),Z1923,Z1923⟩,⟨Z2984,Z6139,Z2984,Z2984⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4006,(R (R Z7078 u85 85) u110 110),(R (R Z191 u84 84) u100 100)⟩,⟨Z1236,(R (R Z4777 u84 84) u106 106),Z7841,Z1236⟩,⟨(R Z2211 u44 44),(R Z5493 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3162 127),Z6454,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4168,(R (R Z7201 u82 82) u85 85),(R u65 Z449 65)⟩,⟨Z1400,Z4919,Z1400,Z1400⟩,⟨(R u113 Z2536 113),Z5705,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,Z6707,Z3412,Z3412⟩⟩,⟨⟨(R u108 Z607 108),(R Z4394 u106 106),Z7374,(R u108 Z607 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5070 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2750 u85 85) u118 118),Z5872,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3616,Z6819,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3849,(R Z6995 u70 70),(R u65 Z32 65)⟩,⟨Z961,Z4676,Z7686,Z961⟩,⟨Z1989,(R Z5263 u84 84),Z1989,Z1989⟩,⟨(R Z3015 u106 106),(R Z6198 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z262,Z4046,(R Z7114 u110 110),Z262⟩,⟨Z1291,Z4815,Z1291,Z1291⟩,⟨Z2303,(R Z5535 u106 106),Z2303,Z2303⟩,⟨(R u63 Z3233 63),(R Z6554 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z484,(R Z4208 u84 84),(R Z7237 u82 82),Z484⟩,⟨Z1416,Z4966,Z1416,Z1416⟩,⟨(R u113 Z2570 113),(R Z5737 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,(R Z6731 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z660 79),Z4448,(R Z7433 u85 85),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5113,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2834 127),Z5990,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3656,Z6850,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3879,(R (R Z7025 u70 70) u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨Z990,Z4732,(R (R Z7764 u110 110) u118 118),Z990⟩,⟨(R u112 (R u104 Z2070 104) 112),(R (R Z5293 u84 84) u106 106),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨Z3071,Z6242,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z331 79),Z4086,Z7144,(R u79 Z331 79)⟩,⟨Z1324,Z4853,Z1324,Z1324⟩,⟨Z2357,Z5565,Z2357,Z2357⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z6594 u118 118),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4244 u84 84),(R Z7269 u82 82),(R u15 Z518 15)⟩,⟨Z1464,Z5004,Z1464,Z1464⟩,⟨(R u113 Z2633 113),(R Z5799 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3512,(R Z6752 u82 82),Z3512,Z3512⟩⟩,⟨⟨(R u15 Z728 15),Z4512,Z7568,(R u15 Z728 15)⟩,⟨Z1782,Z5160,Z1782,Z1782⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6038 u70 70),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3688,(R Z6881 u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3963,(R (R Z7049 u82 82) u110 110),(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),(R Z4751 u84 84),Z7795,(R u88 Z1162 88)⟩,⟨(R Z2134 u106 106),Z5426,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3107 108),(R Z6310 u85 85),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4123 u84 84),(R Z7175 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1376,(R Z4887 u106 106),Z1376,Z1376⟩,⟨(R u49 Z2514 49),Z5605,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,Z6663,Z3327,Z3327⟩⟩,⟨⟨Z567,Z4348,Z7320,Z567⟩,⟨(R u94 Z1536 94),(R Z5036 u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2678,Z5823,Z2678,Z2678⟩,⟨Z3566,Z6778,Z3566,Z3566⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z4548,Z7611,(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z5213 u84 84),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u113 Z2946 113),(R Z6091 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3741,(R (R Z6901 u70 70) u82 82),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R Z6961 u70 70),(R u65 Z20 65)⟩,⟨Z922,Z4642,(R Z7663 u110 110),Z922⟩,⟨Z1931,(R Z5246 u84 84),Z1931,Z1931⟩,⟨Z2990,(R Z6155 u110 110),Z2990,Z2990⟩⟩,⟨⟨(R u1 Z199 1),Z4018,Z7095,(R u1 Z199 1)⟩,⟨Z1248,(R Z4783 u84 84),(R (R Z7851 u110 110) u118 118),Z1248⟩,⟨(R u108 Z2218 108),Z5509,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3177,(R Z6477 u110 110),Z3177,Z3177⟩⟩,⟨⟨Z459,Z4182,(R Z7219 u82 82),Z459⟩,⟨Z1404,(R Z4925 u84 84),Z1404,Z1404⟩,⟨Z2541,Z5720,Z2541,Z2541⟩,⟨Z3432,(R (R Z6714 u70 70) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z619 15),Z4402,(R Z7394 u110 110),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5091,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2774,(R Z5954 u70 70),Z2774,Z2774⟩,⟨Z3620,(R Z6825 u110 110),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R Z7000 u70 70),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),Z4688,(R Z7737 u110 110),(R Z966 u84 84)⟩,⟨(R Z2002 u40 40),(R Z5277 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3024 63),(R Z6210 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4054 u84 84),Z7128,(R Z271 u22 22)⟩,⟨Z1298,Z4820,Z1298,Z1298⟩,⟨Z2339,Z5540,Z2339,Z2339⟩,⟨(R u63 Z3238 63),Z6559,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z491,(R Z4217 u84 84),(R (R Z7253 u82 82) u110 110),Z491⟩,⟨Z1424,(R Z4972 u106 106),Z1424,Z1424⟩,⟨(R u49 Z2595 49),Z5745,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,Z6736,Z3465,Z3465⟩⟩,⟨⟨Z680,Z4462,(R (R Z7451 u85 85) u118 118),Z680⟩,⟨Z1712,(R Z5120 u106 106),Z1712,Z1712⟩,⟨(R u127 Z2846 127),Z6007,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3663,Z6855,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3883,(R (R Z7033 u70 70) u110 110),(R u1 Z100 1)⟩,⟨(R Z996 u24 24),Z4737,(R Z7768 u118 118),(R Z996 u24 24)⟩,⟨Z2083,(R Z5300 u84 84),Z2083,Z2083⟩,⟨Z3084,Z6262,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z343 79),(R Z4096 u106 106),Z7151,(R u79 Z343 79)⟩,⟨(R u94 Z1333 94),Z4868,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2367,(R Z5570 u106 106),Z2367,Z2367⟩,⟨(R u63 Z3269 63),Z6606,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4251 u84 84),(R (R Z7281 u82 82) u118 118),(R u15 Z531 15)⟩,⟨(R u94 Z1479 94),Z5011,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2645,Z5804,Z2645,Z2645⟩,⟨Z3519,(R Z6758 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z734 15),Z4522,(R Z7576 u118 118),(R u15 Z734 15)⟩,⟨(R Z1812 u100 100),Z5166,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u88 Z2892 88),(R Z6054 u70 70),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3704,(R Z6885 u70 70),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z147,Z3976,(R Z7053 u85 85),Z147⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4759,(R Z7806 u118 118),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2143,Z5455,Z2143,Z2143⟩,⟨(R u108 Z3117 108),(R (R Z6335 u85 85) u110 110),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z408 1),Z4134,(R Z7180 u82 82),(R u1 Z408 1)⟩,⟨Z1387,Z4896,Z1387,Z1387⟩,⟨(R u49 Z2524 49),Z5622,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3357,Z6671,Z3357,Z3357⟩⟩,⟨⟨Z579,Z4364,Z7335,Z579⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5041 u106 106),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R (R Z2696 u84 84) u100 100),Z5830,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3577,(R Z6785 u85 85),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z763 15),(R Z4593 u106 106),(R Z7629 u110 110),(R u15 Z763 15)⟩,⟨Z1892,(R Z5222 u84 84),Z1892,Z1892⟩,⟨(R u113 Z2955 113),(R Z6099 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3747,(R (R Z6907 u70 70) u82 82),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R Z6974 u70 70),(R u65 Z24 65)⟩,⟨Z934,(R Z4656 u106 106),(R Z7674 u110 110),Z934⟩,⟨Z1941,(R (R Z5251 u84 84) u106 106),Z1941,Z1941⟩,⟨Z2998,(R Z6163 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z207 1),Z4026,Z7101,(R u1 Z207 1)⟩,⟨Z1262,Z4804,Z1262,Z1262⟩,⟨(R Z2241 u111 111),Z5518,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3191,(R Z6486 u118 118),Z3191,Z3191⟩⟩,⟨⟨Z471,(R Z4194 u84 84),(R Z7226 u82 82),Z471⟩,⟨Z1408,(R (R Z4930 u84 84) u106 106),Z1408,Z1408⟩,⟨(R u49 Z2545 49),(R Z5725 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,(R Z6721 u70 70),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z634 15),Z4422,(R Z7411 u85 85),(R u15 Z634 15)⟩,⟨(R Z1629 u30 30),Z5096,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2778 u22 22),(R Z5962 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3639,Z6839,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3864,(R (R Z7007 u70 70) u118 118),(R u1 Z41 1)⟩,⟨Z973,Z4704,(R Z7744 u110 110),Z973⟩,⟨(R u104 Z2009 104),(R Z5282 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3049 127),(R Z6222 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4066,Z7134,(R u15 Z302 15)⟩,⟨Z1308,Z4827,Z1308,Z1308⟩,⟨(R (R Z2343 u110 110) u111 111),Z5554,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u63 Z3244 63),Z6567,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z502,(R Z4222 u84 84),(R Z7257 u82 82),Z502⟩,⟨Z1433,Z4980,Z1433,Z1433⟩,⟨(R u49 Z2608 49),(R Z5789 u106 106),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3491,Z6742,Z3491,Z3491⟩⟩,⟨⟨(R Z694 u30 30),Z4470,(R Z7460 u85 85),(R Z694 u30 30)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5141 u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u127 Z2852 127),(R Z6022 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3670,Z6862,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3895,(R Z7037 u82 82),(R u65 Z115 65)⟩,⟨(R Z1046 u22 22),Z4742,(R Z7783 u110 110),(R Z1046 u22 22)⟩,⟨Z2105,(R Z5306 u84 84),Z2105,Z2105⟩,⟨(R Z3094 u44 44),(R Z6279 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z353,Z4110,Z7162,Z353⟩,⟨Z1356,Z4874,Z1356,Z1356⟩,⟨(R Z2372 u48 48),Z5576,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3318,Z6619,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z545 79),Z4320,(R (R Z7289 u82 82) u110 110),(R u79 Z545 79)⟩,⟨(R Z1499 u85 85),Z5024,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u36 Z2655 36),Z5814,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3538,(R Z6763 u82 82),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z739 15),(R Z4528 u106 106),Z7594,(R u15 Z739 15)⟩,⟨Z1817,(R Z5177 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2914 49),(R Z6067 u70 70),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3716,(R Z6891 u70 70),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z158,(R Z3984 u84 84),Z7062,Z158⟩,⟨(R u88 Z1217 88),Z4766,(R Z7814 u110 110),(R u88 Z1217 88)⟩,⟨Z2153,Z5478,Z2153,Z2153⟩,⟨(R u63 Z3127 63),Z6410,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4144,(R Z7187 u82 82),(R u1 Z420 1)⟩,⟨Z1392,(R Z4904 u84 84),Z1392,Z1392⟩,⟨(R u113 Z2528 113),(R Z5636 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,(R (R Z6695 u110 110) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R Z589 u44 44),Z4371,(R Z7341 u118 118),(R Z589 u44 44)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5059 u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2701 49),(R Z5840 u106 106),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3591,(R Z6792 u85 85),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4612,Z7644,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R Z5227 u84 84),Z1897,Z1897⟩,⟨Z2966,Z6107,Z2966,Z2966⟩,⟨Z3765,(R (R (R Z6913 u70 70) u82 82) u110 110),Z3765,Z3765⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3794,(R Z6920 u70 70),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4624 u106 106),Z7651,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1919,(R Z5234 u84 84),Z1919,Z1919⟩,⟨Z2979,Z6134,Z2979,Z2979⟩⟩,⟨⟨(R Z188 u84 84),Z4000,(R Z7070 u85 85),(R Z188 u84 84)⟩,⟨(R u88 Z1228 88),(R Z4773 u84 84),(R (R Z7838 u110 110) u118 118),(R u88 Z1228 88)⟩,⟨(R Z2158 u44 44),(R Z5488 u106 106),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3152 127),Z6438,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4160,(R (R (R Z7198 u82 82) u85 85) u110 110),(R u65 Z441 65)⟩,⟨Z1397,Z4915,Z1397,Z1397⟩,⟨(R u113 Z2533 113),(R Z5673 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,(R Z6703 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u108 Z601 108),Z4390,Z7361,(R u108 Z601 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5066 u84 84) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2719 49),Z5860,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,Z6815,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3842,(R Z6981 u70 70),(R u65 Z29 65)⟩,⟨Z941,(R Z4668 u106 106),(R (R Z7683 u110 110) u118 118),Z941⟩,⟨(R u104 Z1951 104),(R Z5260 u84 84),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z3012 u106 106),(R Z6186 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z249,Z4040,Z7109,Z249⟩,⟨Z1287,Z4812,Z1287,Z1287⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),Z5530,(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨(R u94 Z3210 94),Z6539,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z480,(R Z4202 u84 84),(R (R Z7234 u82 82) u110 110),Z480⟩,⟨Z1413,Z4957,Z1413,Z1413⟩,⟨(R u49 Z2550 49),(R Z5732 u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,(R Z6728 u70 70),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z656 79),Z4440,(R Z7428 u85 85),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5106,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2815 63),Z5978,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3651,(R Z6846 u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R (R Z7014 u70 70) u118 118),(R u65 Z63 65)⟩,⟨Z984,Z4726,(R Z7757 u118 118),Z984⟩,⟨(R u104 Z2059 104),(R Z5290 u84 84),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z3062 127),(R Z6230 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4076,(R Z7141 u110 110),(R u15 Z317 15)⟩,⟨Z1318,Z4850,Z1318,Z1318⟩,⟨Z2354,Z5560,Z2354,Z2354⟩,⟨(R u127 Z3257 127),(R Z6586 u110 110),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4232 u84 84),(R Z7264 u82 82),(R Z510 u106 106)⟩,⟨(R Z1445 u84 84),Z4990,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2623 113),Z5795,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3500,(R Z6748 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),Z4492,(R (R Z7486 u85 85) u118 118),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨(R u36 Z1770 36),Z5157,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2880 u40 40),(R Z6031 u70 70),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3682,(R Z6878 u110 110),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3931,(R Z7044 u82 82),(R u65 Z127 65)⟩,⟨(R Z1153 u24 24),Z4748,(R (R Z7792 u110 110) u118 118),(R Z1153 u24 24)⟩,⟨(R Z2130 u106 106),Z5422,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u108 Z3100 108),Z6291,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4120,Z7171,(R (R Z376 u24 24) u40 40)⟩,⟨Z1370,Z4882,Z1370,Z1370⟩,⟨(R u49 Z2509 49),(R Z5591 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R Z6658 u110 110),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z557 79),(R Z4342 u106 106),(R Z7295 u85 85),(R u79 Z557 79)⟩,⟨(R u94 Z1533 94),Z5030,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u36 Z2666 36),(R Z5820 u106 106),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3559,(R Z6775 u110 110),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z751 79),Z4542,Z7602,(R u79 Z751 79)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),Z5192,(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u49 Z2932 49),(R (R Z6086 u70 70) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3733,(R Z6898 u70 70),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3813,(R (R Z6936 u70 70) u85 85),(R u1 Z16 1)⟩,⟨Z888,Z4632,Z7657,Z888⟩,⟨Z1924,(R (R Z5240 u84 84) u106 106),Z1924,Z1924⟩,⟨Z2987,Z6146,Z2987,Z2987⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4008,(R Z7079 u85 85),(R (R Z192 u84 84) u100 100)⟩,⟨Z1241,(R Z4778 u84 84),(R Z7842 u118 118),Z1241⟩,⟨(R Z2212 u44 44),Z5498,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3164 127),Z6455,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4172,(R Z7215 u82 82),(R u65 Z450 65)⟩,⟨Z1401,(R Z4922 u84 84),Z1401,Z1401⟩,⟨(R u113 Z2537 113),Z5717,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R Z6710 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u108 Z611 108),(R Z4396 u106 106),Z7376,(R u108 Z611 108)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5071 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2755,Z5875,Z2755,Z2755⟩,⟨Z3617,Z6820,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R (R Z6997 u70 70) u110 110),(R u65 Z34 65)⟩,⟨Z963,Z4682,(R Z7687 u118 118),Z963⟩,⟨Z1990,(R Z5265 u84 84),Z1990,Z1990⟩,⟨(R Z3016 u106 106),(R Z6199 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z268 u22 22),Z4048,Z7115,(R Z268 u22 22)⟩,⟨Z1292,Z4817,Z1292,Z1292⟩,⟨Z2318,Z5536,Z2318,Z2318⟩,⟨(R u63 Z3234 63),(R Z6555 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z485,(R Z4210 u84 84),(R Z7248 u82 82),Z485⟩,⟨Z1418,Z4968,Z1418,Z1418⟩,⟨(R u113 Z2575 113),Z5740,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3462,Z6732,Z3462,Z3462⟩⟩,⟨⟨Z669,Z4452,(R Z7444 u85 85),Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5114,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2837 127),Z5991,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3658,(R Z6852 u110 110),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z88,Z3880,(R Z7026 u70 70),Z88⟩,⟨(R Z991 u24 24),Z4733,(R Z7765 u110 110),(R Z991 u24 24)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R (R Z5295 u84 84) u106 106),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨Z3073,Z6246,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z335 79),Z4088,Z7146,(R u79 Z335 79)⟩,⟨(R u94 Z1326 94),Z4856,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2358,(R Z5566 u106 106),Z2358,Z2358⟩,⟨(R u63 Z3265 63),(R Z6595 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4246 u84 84),(R Z7271 u82 82),(R u15 Z519 15)⟩,⟨Z1465,(R Z5005 u106 106),Z1465,Z1465⟩,⟨(R u113 Z2634 113),(R Z5800 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3514,(R Z6754 u82 82),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z730 15),Z4518,Z7569,(R u15 Z730 15)⟩,⟨Z1785,Z5162,Z1785,Z1785⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6042 u70 70) u85 85),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3697,Z6882,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z139,Z3973,(R Z7050 u82 82),Z139⟩,⟨(R u88 Z1165 88),Z4753,(R Z7796 u118 118),(R u88 Z1165 88)⟩,⟨Z2135,Z5429,Z2135,Z2135⟩,⟨(R u108 Z3111 108),(R Z6311 u85 85),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4124 u84 84),(R Z7176 u82 82),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1381,Z4889,Z1381,Z1381⟩,⟨(R u49 Z2515 49),Z5606,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3328,(R Z6666 u118 118),Z3328,Z3328⟩⟩,⟨⟨Z573,Z4350,(R Z7330 u118 118),Z573⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5037 u106 106),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨Z2684,Z5825,Z2684,Z2684⟩,⟨Z3572,(R Z6781 u85 85),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z759 15),Z4550,Z7620,(R u15 Z759 15)⟩,⟨Z1871,(R (R Z5215 u84 84) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2947 113),(R (R Z6094 u70 70) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3742,(R (R (R Z6902 u70 70) u82 82) u85 85),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z6970 u70 70),(R u65 Z21 65)⟩,⟨Z923,Z4644,Z7664,Z923⟩,⟨Z1932,(R Z5247 u84 84),Z1932,Z1932⟩,⟨Z2991,Z6158,Z2991,Z2991⟩⟩,⟨⟨(R u1 Z200 1),Z4020,Z7097,(R u1 Z200 1)⟩,⟨Z1254,Z4799,(R Z7852 u118 118),Z1254⟩,⟨(R u108 Z2219 108),Z5510,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3182,(R Z6478 u110 110),Z3182,Z3182⟩⟩,⟨⟨Z463,Z4184,(R (R Z7223 u82 82) u110 110),Z463⟩,⟨Z1405,(R Z4926 u84 84),Z1405,Z1405⟩,⟨(R u49 Z2542 49),Z5722,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3433,(R Z6715 u70 70),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z620 15),Z4410,(R Z7395 u118 118),(R u15 Z620 15)⟩,⟨Z1606,Z5093,Z1606,Z1606⟩,⟨(R Z2775 u22 22),(R Z5955 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3632,Z6826,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R Z7001 u70 70),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),Z4692,Z7738,(R Z967 u84 84)⟩,⟨(R u104 Z2004 104),(R (R Z5278 u84 84) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3025 63),(R Z6211 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4056 u84 84),Z7129,(R Z272 u22 22)⟩,⟨Z1302,Z4823,Z1302,Z1302⟩,⟨Z2340,Z5541,Z2340,Z2340⟩,⟨(R u63 Z3239 63),(R Z6562 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z496,(R Z4218 u84 84),(R Z7254 u82 82),Z496⟩,⟨Z1426,Z4976,Z1426,Z1426⟩,⟨(R u49 Z2597 49),Z5750,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3467,Z6738,Z3467,Z3467⟩⟩,⟨⟨Z682,Z4464,(R Z7452 u85 85),Z682⟩,⟨(R u36 Z1723 36),Z5125,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u127 Z2847 127),(R Z6014 u110 110),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3665,Z6857,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3884,(R (R Z7034 u70 70) u118 118),(R u1 Z102 1)⟩,⟨Z1037,Z4738,Z7770,Z1037⟩,⟨Z2084,(R Z5301 u84 84),Z2084,Z2084⟩,⟨Z3086,Z6263,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z344 79),Z4098,(R Z7159 u110 110),(R u79 Z344 79)⟩,⟨(R Z1338 u82 82),(R Z4869 u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2368,(R Z5571 u106 106),Z2368,Z2368⟩,⟨(R u63 Z3271 63),Z6607,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4252 u84 84),(R Z7282 u82 82),(R u79 Z539 79)⟩,⟨(R u94 Z1480 94),Z5021,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2647,Z5805,Z2647,Z2647⟩,⟨Z3524,(R (R Z6760 u82 82) u110 110),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z735 15),Z4523,Z7577,(R u15 Z735 15)⟩,⟨(R Z1813 u100 100),Z5170,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6062 u70 70),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3706,(R (R Z6886 u70 70) u85 85),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3978,Z7055,(R u36 Z148 36)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4760,Z7807,(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2144,(R Z5457 u106 106),Z2144,Z2144⟩,⟨(R Z3119 u128 128),(R Z6338 u85 85),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z411 1),Z4136,(R (R Z7184 u82 82) u110 110),(R u1 Z411 1)⟩,⟨Z1388,Z4901,Z1388,Z1388⟩,⟨(R u113 Z2525 113),Z5623,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R Z6690 u110 110),Z3372,Z3372⟩⟩,⟨⟨Z586,Z4366,Z7337,Z586⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5054,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R (R Z2697 u84 84) u100 100),Z5835,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3578,(R (R Z6789 u85 85) u110 110),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z764 15),(R Z4596 u106 106),Z7631,(R u15 Z764 15)⟩,⟨Z1893,(R Z5223 u84 84),Z1893,Z1893⟩,⟨(R u113 Z2956 113),(R Z6102 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3749,(R (R Z6908 u70 70) u82 82),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R Z6976 u70 70),(R u65 Z25 65)⟩,⟨Z936,(R Z4662 u106 106),Z7675,Z936⟩,⟨Z1942,(R Z5252 u84 84),Z1942,Z1942⟩,⟨Z3002,(R Z6170 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z213 1),Z4028,Z7104,(R u1 Z213 1)⟩,⟨Z1282,Z4805,Z1282,Z1282⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5519,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨Z3194,Z6490,Z3194,Z3194⟩⟩,⟨⟨Z472,(R Z4196 u84 84),(R Z7228 u82 82),Z472⟩,⟨Z1409,(R Z4931 u84 84),Z1409,Z1409⟩,⟨(R u49 Z2546 49),Z5726,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,(R Z6722 u70 70),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z645 79),Z4424,(R Z7422 u85 85),(R u79 Z645 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5100,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2779 u22 22),(R Z5963 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3641,Z6840,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R Z7008 u70 70),(R u1 Z42 1)⟩,⟨Z974,Z4706,Z7745,Z974⟩,⟨(R u104 Z2010 104),(R Z5283 u84 84),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3050 127),(R Z6223 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4067,(R Z7135 u118 118),(R u15 Z305 15)⟩,⟨(R Z1309 u30 30),Z4829,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R (R Z2344 u110 110) u111 111),Z5556,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u63 Z3247 63),Z6570,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z506,(R Z4224 u84 84),(R Z7259 u82 82),Z506⟩,⟨Z1436,Z4982,Z1436,Z1436⟩,⟨(R u49 Z2609 49),Z5790,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3493,(R Z6744 u110 110),Z3493,Z3493⟩⟩,⟨⟨(R Z695 u30 30),Z4480,(R (R Z7464 u85 85) u110 110),(R Z695 u30 30)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5142,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2855,(R Z6023 u118 118),Z2855,Z2855⟩,⟨Z3671,(R Z6870 u110 110),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3899,(R (R Z7038 u82 82) u85 85),(R u65 Z116 65)⟩,⟨(R Z1048 u22 22),Z4743,Z7784,(R Z1048 u22 22)⟩,⟨Z2107,(R Z5310 u84 84),Z2107,Z2107⟩,⟨(R Z3095 u44 44),Z6282,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z354,Z4112,(R Z7167 u110 110),Z354⟩,⟨Z1361,Z4875,Z1361,Z1361⟩,⟨Z2373,Z5579,Z2373,Z2373⟩,⟨Z3319,(R Z6622 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z550 79),Z4322,(R (R Z7290 u82 82) u118 118),(R u79 Z550 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5026,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2656,Z5815,Z2656,Z2656⟩,⟨Z3539,(R Z6764 u85 85),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z741 15),Z4530,(R Z7595 u118 118),(R u15 Z741 15)⟩,⟨(R u36 Z1821 36),Z5178,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2920 49),(R Z6070 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3719,(R Z6892 u70 70),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3990,Z7065,(R u36 Z159 36)⟩,⟨(R u88 Z1218 88),(R Z4769 u84 84),(R Z7815 u118 118),(R u88 Z1218 88)⟩,⟨Z2154,Z5479,Z2154,Z2154⟩,⟨(R u63 Z3128 63),Z6411,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4146,(R (R Z7189 u82 82) u85 85),(R u1 Z426 1)⟩,⟨Z1393,Z4907,Z1393,Z1393⟩,⟨(R u113 Z2529 113),(R Z5637 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,(R Z6697 u110 110),Z3380,Z3380⟩⟩,⟨⟨(R Z590 u44 44),Z4372,Z7342,(R Z590 u44 44)⟩,⟨(R u94 Z1545 94),(R Z5060 u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2705 49),(R Z5841 u106 106),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3593,Z6806,Z3593,Z3593⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4614,Z7646,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1899,(R (R Z5228 u84 84) u106 106),Z1899,Z1899⟩,⟨Z2971,(R Z6111 u85 85),Z2971,Z2971⟩,⟨Z3769,(R (R Z6914 u70 70) u82 82),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R Z6926 u70 70),(R u1 Z8 1)⟩,⟨(R Z885 u22 22),Z4626,Z7652,(R Z885 u22 22)⟩,⟨Z1920,(R Z5236 u84 84),Z1920,Z1920⟩,⟨Z2980,Z6135,Z2980,Z2980⟩⟩,⟨⟨(R Z189 u100 100),Z4002,(R Z7072 u85 85),(R Z189 u100 100)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4775 u84 84),(R Z7839 u110 110),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2159 u44 44),(R Z5491 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3153 127),(R Z6442 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4162 u106 106),(R (R Z7199 u82 82) u85 85),(R u65 Z446 65)⟩,⟨Z1398,Z4916,Z1398,Z1398⟩,⟨(R u113 Z2534 113),Z5678,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,Z6705,Z3397,Z3397⟩⟩,⟨⟨Z605,Z4392,Z7369,Z605⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5067 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),Z5862,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R Z6816 u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3847,(R Z6992 u70 70),(R u65 Z30 65)⟩,⟨Z943,(R Z4670 u106 106),(R Z7684 u110 110),Z943⟩,⟨(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R Z5261 u84 84) u106 106),(R (R (R Z1975 u70 70) u110 110) u118 118),(R (R (R Z1975 u70 70) u110 110) u118 118)⟩,⟨Z3013,(R Z6194 u82 82),Z3013,Z3013⟩⟩,⟨⟨Z256,Z4042,Z7110,Z256⟩,⟨Z1288,Z4813,Z1288,Z1288⟩,⟨Z2295,Z5533,Z2295,Z2295⟩,⟨(R (R (R Z3224 u110 110) u118 118) u128 128),Z6546,(R (R (R Z3224 u110 110) u118 118) u128 128),(R (R (R Z3224 u110 110) u118 118) u128 128)⟩⟩,⟨⟨Z482,(R Z4204 u84 84),(R Z7235 u82 82),Z482⟩,⟨Z1414,(R Z4959 u106 106),Z1414,Z1414⟩,⟨(R u49 Z2551 49),(R Z5735 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,(R (R Z6729 u70 70) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z657 79),(R Z4442 u106 106),(R (R Z7430 u85 85) u110 110),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5108 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2824 63),Z5979,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3652,Z6847,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R (R Z7023 u70 70) u110 110),(R u65 Z65 65)⟩,⟨Z985,Z4728,Z7758,Z985⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z5291 u84 84),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u127 Z3063 127),(R Z6231 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4078,Z7142,(R u15 Z320 15)⟩,⟨(R u94 Z1320 94),Z4851,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2355,Z5563,Z2355,Z2355⟩,⟨(R u127 Z3259 127),(R Z6587 u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4236 u84 84),(R Z7266 u82 82),(R Z511 u106 106)⟩,⟨(R Z1446 u84 84),Z4993,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2624 113),(R Z5796 u106 106),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,(R (R Z6749 u82 82) u85 85),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z726 15),Z4504,(R Z7487 u85 85),(R u15 Z726 15)⟩,⟨(R u36 Z1773 36),(R Z5158 u106 106),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2881 u24 24),(R (R Z6034 u70 70) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3683,(R (R Z6879 u110 110) u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3943,(R Z7045 u82 82),(R u65 Z128 65)⟩,⟨(R Z1154 u24 24),Z4749,(R Z7793 u110 110),(R Z1154 u24 24)⟩,⟨(R Z2131 u106 106),Z5423,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u108 Z3105 108),(R Z6298 u85 85),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4121 u84 84),(R Z7172 u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1371,(R Z4883 u106 106),Z1371,Z1371⟩,⟨(R u49 Z2510 49),Z5599,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,(R Z6659 u110 110),Z3325,Z3325⟩⟩,⟨⟨Z562,(R Z4344 u106 106),(R Z7304 u85 85),Z562⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5033,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u36 Z2667 36),(R Z5821 u106 106),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3560,Z6776,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z752 79),Z4544,Z7604,(R u79 Z752 79)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z5210 u84 84),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u113 Z2940 113),(R (R Z6087 u70 70) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3735,(R (R Z6899 u70 70) u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3814,(R (R Z6937 u70 70) u85 85),(R u1 Z18 1)⟩,⟨(R Z889 u22 22),Z4638,(R Z7658 u118 118),(R Z889 u22 22)⟩,⟨Z1929,(R Z5244 u84 84),Z1929,Z1929⟩,⟨Z2988,Z6147,Z2988,Z2988⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z4014,(R (R Z7080 u85 85) u118 118),(R (R Z193 u84 84) u100 100)⟩,⟨Z1242,(R Z4781 u84 84),(R (R Z7849 u110 110) u118 118),Z1242⟩,⟨(R Z2214 u44 44),Z5506,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3166 127),Z6458,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4178,(R Z7217 u82 82),(R u65 Z452 65)⟩,⟨Z1402,(R Z4923 u84 84),Z1402,Z1402⟩,⟨(R u113 Z2538 113),(R Z5718 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R Z6711 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R Z612 u80 80),Z4398,Z7387,(R Z612 u80 80)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5072 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2764,(R Z5879 u70 70),Z2764,Z2764⟩,⟨Z3618,Z6821,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,Z3858,(R Z6998 u70 70),Z35⟩,⟨(R Z964 u84 84),Z4684,Z7733,(R Z964 u84 84)⟩,⟨(R Z1998 u40 40),(R Z5266 u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z3017 u106 106),(R Z6202 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z269,Z4050,(R Z7116 u118 118),Z269⟩,⟨Z1296,Z4818,Z1296,Z1296⟩,⟨Z2319,Z5537,Z2319,Z2319⟩,⟨(R u63 Z3235 63),Z6557,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z486,(R Z4211 u84 84),(R Z7249 u82 82),Z486⟩,⟨Z1421,Z4970,Z1421,Z1421⟩,⟨(R (R Z2593 u82 82) u118 118),Z5742,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3463,(R Z6733 u85 85),Z3463,Z3463⟩⟩,⟨⟨Z671,Z4458,(R (R Z7449 u85 85) u110 110),Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5116,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2840 127),Z5994,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3660,Z6853,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R (R Z7031 u70 70) u110 110),(R u1 Z91 1)⟩,⟨(R Z993 u24 24),(R Z4734 u84 84),(R Z7766 u118 118),(R Z993 u24 24)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R (R Z5296 u84 84) u106 106),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z3075,Z6254,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z340 79),Z4090,(R Z7148 u110 110),(R u79 Z340 79)⟩,⟨(R u94 Z1327 94),Z4857,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2365,(R Z5567 u106 106),Z2365,Z2365⟩,⟨(R u63 Z3266 63),Z6598,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4248 u84 84),(R (R Z7279 u82 82) u110 110),(R u15 Z529 15)⟩,⟨(R Z1470 u30 30),Z5009,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2635 113),(R Z5801 u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3515,(R Z6755 u82 82),Z3515,Z3515⟩⟩,⟨⟨(R u15 Z731 15),Z4520,(R Z7574 u110 110),(R u15 Z731 15)⟩,⟨Z1791,Z5163,Z1791,Z1791⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6050 u70 70),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3701,(R Z6883 u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z141,Z3974,(R (R Z7051 u82 82) u118 118),Z141⟩,⟨Z1174,Z4754,(R Z7804 u110 110),Z1174⟩,⟨Z2141,Z5430,Z2141,Z2141⟩,⟨Z3112,(R Z6314 u85 85),Z3112,Z3112⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4130,(R Z7178 u82 82),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1382,Z4892,Z1382,Z1382⟩,⟨(R u49 Z2518 49),Z5607,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3342,(R Z6667 u118 118),Z3342,Z3342⟩⟩,⟨⟨Z576,Z4358,Z7331,Z576⟩,⟨(R u94 Z1538 94),(R Z5039 u106 106),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R Z2694 u100 100),Z5826,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3574,(R Z6783 u85 85),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z760 15),Z4552,Z7622,(R u15 Z760 15)⟩,⟨Z1873,(R Z5220 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2952 113),(R (R Z6095 u70 70) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3745,(R (R Z6904 u70 70) u82 82),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R Z6972 u70 70),(R u65 Z22 65)⟩,⟨Z924,Z4648,(R Z7665 u118 118),Z924⟩,⟨Z1933,(R Z5249 u84 84),Z1933,Z1933⟩,⟨Z2992,Z6159,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z201 1),(R Z4022 u106 106),Z7098,(R u1 Z201 1)⟩,⟨Z1259,Z4800,Z1259,Z1259⟩,⟨(R u108 Z2223 108),Z5512,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3185,(R Z6479 u110 110),Z3185,Z3185⟩⟩,⟨⟨Z465,Z4186,(R Z7224 u82 82),Z465⟩,⟨Z1406,(R Z4928 u84 84),Z1406,Z1406⟩,⟨(R u49 Z2543 49),Z5723,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,(R Z6718 u70 70),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z621 15),Z4412,Z7396,(R u15 Z621 15)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5094,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2776 u22 22),Z5958,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3635,(R Z6827 u118 118),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R (R Z7005 u70 70) u110 110),(R u1 Z39 1)⟩,⟨Z969,Z4698,(R Z7739 u118 118),Z969⟩,⟨(R u104 Z2006 104),(R Z5279 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3037 63),(R (R Z6218 u82 82) u110 110),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z273 u22 22),Z4062,Z7131,(R Z273 u22 22)⟩,⟨Z1303,Z4824,Z1303,Z1303⟩,⟨Z2341,(R Z5552 u106 106),Z2341,Z2341⟩,⟨(R u63 Z3241 63),(R Z6563 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z497,(R Z4219 u84 84),(R (R Z7255 u82 82) u118 118),Z497⟩,⟨Z1427,Z4977,Z1427,Z1427⟩,⟨(R u49 Z2598 49),Z5751,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,Z6739,Z3488,Z3488⟩⟩,⟨⟨Z689,Z4466,(R (R Z7457 u85 85) u110 110),Z689⟩,⟨Z1737,Z5139,Z1737,Z1737⟩,⟨(R u127 Z2849 127),(R Z6015 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3666,Z6860,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,(R Z7035 u70 70),(R u1 Z104 1)⟩,⟨Z1038,Z4739,(R Z7772 u110 110),Z1038⟩,⟨Z2102,(R Z5302 u84 84),Z2102,Z2102⟩,⟨(R Z3092 u44 44),Z6270,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z346 79),Z4100,Z7160,(R u79 Z346 79)⟩,⟨Z1341,Z4870,Z1341,Z1341⟩,⟨(R Z2369 u48 48),Z5574,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3273 63),(R Z6614 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4314,(R (R Z7287 u82 82) u110 110),(R u79 Z543 79)⟩,⟨(R u94 Z1483 94),(R Z5022 u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2652,Z5806,Z2652,Z2652⟩,⟨Z3525,(R Z6761 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z737 15),Z4524,Z7588,(R u15 Z737 15)⟩,⟨(R Z1814 u100 100),(R Z5175 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6063 u70 70),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3710,(R Z6888 u70 70),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z149,Z3980,Z7056,Z149⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4761 u106 106),(R Z7812 u110 110),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2145,Z5473,Z2145,Z2145⟩,⟨Z3124,(R Z6339 u85 85),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z414 1),Z4138,(R Z7185 u82 82),(R u1 Z414 1)⟩,⟨Z1389,Z4902,Z1389,Z1389⟩,⟨(R u113 Z2526 113),Z5624,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z6691 u110 110),Z3375,Z3375⟩⟩,⟨⟨(R Z587 u44 44),Z4368,(R Z7339 u110 110),(R Z587 u44 44)⟩,⟨(R u94 Z1542 94),Z5056,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R (R Z2698 u84 84) u100 100),Z5836,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3585,(R Z6790 u85 85),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z766 15),Z4600,(R Z7632 u118 118),(R u15 Z766 15)⟩,⟨Z1894,(R Z5224 u84 84),Z1894,Z1894⟩,⟨(R u113 Z2958 113),(R Z6103 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3756,(R (R Z6909 u70 70) u82 82),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R (R Z6978 u70 70) u110 110),(R u65 Z26 65)⟩,⟨Z938,(R Z4663 u106 106),(R Z7676 u118 118),Z938⟩,⟨Z1943,(R Z5255 u84 84),Z1943,Z1943⟩,⟨Z3004,(R (R Z6174 u82 82) u85 85),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z233 65),Z4030,(R Z7105 u118 118),(R u65 Z233 65)⟩,⟨Z1283,(R Z4806 u106 106),Z1283,Z1283⟩,⟨(R u112 (R u108 Z2275 108) 112),Z5520,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R Z3199 u30 30),Z6491,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z474,(R Z4198 u84 84),(R Z7229 u82 82),Z474⟩,⟨Z1410,(R Z4934 u84 84),Z1410,Z1410⟩,⟨(R u49 Z2547 49),Z5729,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3451,(R Z6723 u70 70),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z646 79),Z4426,(R Z7424 u85 85),(R u79 Z646 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5101,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2806,Z5966,Z2806,Z2806⟩,⟨Z3642,Z6842,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z7010 u70 70),(R u1 Z43 1)⟩,⟨Z978,Z4708,(R Z7746 u118 118),Z978⟩,⟨(R u104 Z2013 104),(R Z5284 u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z3051 127),(R (R Z6225 u82 82) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4068,Z7136,(R u15 Z308 15)⟩,⟨(R Z1314 u30 30),Z4830,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R (R Z2345 u110 110) u111 111),Z5557,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u127 Z3253 127),Z6571,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4226 u84 84) u106 106),(R (R Z7261 u82 82) u110 110),(R Z507 u106 106)⟩,⟨(R Z1441 u84 84),(R Z4984 u106 106),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u49 Z2610 49),Z5791,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,Z6745,Z3495,Z3495⟩⟩,⟨⟨(R Z696 u30 30),Z4484,(R (R Z7475 u85 85) u110 110),(R Z696 u30 30)⟩,⟨(R Z1761 u100 100),Z5145,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2859,Z6026,Z2859,Z2859⟩,⟨Z3672,Z6871,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3915,(R Z7040 u82 82),(R u65 Z117 65)⟩,⟨Z1129,(R Z4744 u106 106),(R Z7785 u118 118),Z1129⟩,⟨Z2108,(R Z5311 u84 84),Z2108,Z2108⟩,⟨(R Z3096 u44 44),Z6283,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z364,Z4114,(R (R Z7168 u110 110) u118 118),Z364⟩,⟨Z1364,(R Z4876 u106 106),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5584,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z6623 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z551 79),Z4326,(R Z7291 u82 82),(R u79 Z551 79)⟩,⟨(R u94 Z1529 94),Z5027,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u36 Z2663 36),Z5816,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3540,Z6767,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z747 79),Z4532,Z7596,(R u79 Z747 79)⟩,⟨(R u36 Z1822 36),Z5181,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2921 49),(R Z6071 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3721,(R Z6893 u70 70),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3994,(R Z7066 u118 118),(R u36 Z160 36)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4770 u84 84),Z7816,(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2155,Z5480,Z2155,Z2155⟩,⟨(R u63 Z3137 63),Z6418,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4148,(R (R Z7190 u82 82) u85 85),(R u65 Z434 65)⟩,⟨Z1394,Z4910,Z1394,Z1394⟩,⟨(R u113 Z2530 113),Z5650,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,(R Z6698 u110 110),Z3392,Z3392⟩⟩,⟨⟨(R Z591 u44 44),Z4378,Z7354,(R Z591 u44 44)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5062 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2706 49),(R Z5844 u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3594,Z6808,Z3594,Z3594⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4616,(R Z7648 u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1906,(R Z5229 u84 84),Z1906,Z1906⟩,⟨Z2976,Z6122,Z2976,Z2976⟩,⟨Z3771,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3771,Z3771⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38592 ok38592)
