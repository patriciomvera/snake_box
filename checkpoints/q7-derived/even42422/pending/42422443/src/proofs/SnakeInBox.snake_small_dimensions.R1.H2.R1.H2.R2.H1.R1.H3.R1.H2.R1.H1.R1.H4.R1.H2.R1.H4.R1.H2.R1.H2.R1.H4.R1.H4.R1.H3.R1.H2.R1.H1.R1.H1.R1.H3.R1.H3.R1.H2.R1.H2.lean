import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s22424 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 92364077334544) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 7600923345159537033262) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412365) (lf 1004406082942500914) (lf 53331750412365) (lf 53331750412365)) (node (lf 138555311210682) (lf 846758099712180244) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 24740957921293) (lf 963883575726948368) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583637521) (lf 1008916274136842312) (lf 7583637521) (lf 7583637521)) (node (lf 48934106587207) (lf 122609640079442) (lf 48934106587207) (lf 48934106587207)) (node (lf 3178773) (lf 891816085010481188) (lf 3178773) (lf 3178773))) (node (node (lf 954848892909928580) (lf 783718697629237288) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 76972189384712) (lf 103916399583387) (lf 103916399583387)) (node (lf 778327) (lf 114354578292744) (lf 778327) (lf 778327)) (node (lf 3195211) (lf 7453376416366379712562) (lf 3195211) (lf 3195211))) (node (node (lf 221199) (lf 864791188308672556) (lf 221199) (lf 221199)) (node (lf 98530627489893313900199942) (lf 936830092729516052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211053) (lf 76972793561100) (lf 7584211053) (lf 7584211053)) (node (lf 3342701) (lf 108859436630086) (lf 3342701) (lf 3342701)))) (node (node (node (lf 80273610948740) (lf 117653515894800) (lf 80273610948740) (lf 80273610948740)) (node (lf 3020251173) (lf 954873077803057204) (lf 3020251173) (lf 3020251173)) (node (lf 53331750363153) (lf 103360469073980) (lf 53331750363153) (lf 53331750363153)) (node (lf 1056887) (lf 936830093601931284) (lf 1056887) (lf 1056887))) (node (node (lf 5301985295) (lf 756690504405811228) (lf 5301985295) (lf 5301985295)) (node (lf 29140480991253) (lf 963883575726948428) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691792317210438565960) (lf 7248535640) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3178789) (lf 114355115524132) (lf 3178789) (lf 3178789))) (node (node (lf 12349259924) (lf 1116985074618105896) (lf 12349259924) (lf 12349259924)) (node (lf 35738221977629) (lf 115455096930312) (lf 35738221977629) (lf 35738221977629)) (node (lf 876647) (lf 891810587452260360) (lf 876647) (lf 876647)) (node (lf 3260753) (lf 936846586813218866) (lf 3260753) (lf 3260753))) (node (node (lf 2214830097) (lf 927847081589604396) (lf 2214830097) (lf 2214830097)) (node (lf 57729796874249) (lf 93464864047140) (lf 57729796874249) (lf 57729796874249)) (node (lf 111830139851395719213236274) (lf 828739303156154380) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3473785) (lf 114356994768976) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11208351879) (lf 1008901980485435408) (lf 11208351879) (lf 11208351879)) (node (lf 33538124849165) (lf 7379562422871689527354) (lf 33538124849165) (lf 33538124849165)) (node (lf 1728595) (lf 108858631249990) (lf 1728595) (lf 1728595)) (node (lf 8658067553) (lf 936839987327189028) (lf 8658067553) (lf 8658067553))) (node (node (lf 1204243) (lf 9150485866255372320796) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 1080983764853276748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 14966227048) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162419) (lf 846767996390572070) (lf 3162419) (lf 3162419))) (node (node (lf 14698111123) (lf 8265069178910537269288) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198940) (lf 1004393985764278284) (lf 138551150198940) (lf 138551150198940)) (node (lf 66528037642281) (lf 108858899480584) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293529) (lf 909828286778523704) (lf 3293529) (lf 3293529))) (node (node (lf 29140078370853) (lf 116553870311468) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410416439435) (lf 12818513956) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986667575) (lf 76973599293452) (lf 7986667575) (lf 7986667575)) (lf 3506559))) (node (node (node (lf 5033271307) (lf 1080969471201902608) (lf 5033271307) (lf 5033271307)) (node (lf 3154485265) (lf 7896161332227578953792) (lf 3154485265) (lf 3154485265)) (node (lf 1744981) (lf 122609103339594) (lf 1744981) (lf 1744981)) (node (lf 3326211) (lf 909824986230177828) (lf 3326211) (lf 3326211))) (node (node (lf 14161436819) (lf 9298239962830412316700) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 8043744303011894837332) (lf 12953526455) (lf 12953526455)) (node (lf 105181121531399715726983244) (lf 801722100888010760) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3350935) (lf 846770195682263082) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 1080959575597105196) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624304800) (lf 105012756545548) (lf 106115624304800) (lf 106115624304800)) (node (lf 68727060930637) (lf 6567707499954620760076) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539297) (lf 103361878360124) (lf 3539297) (lf 3539297))) (node (node (lf 100067236438150) (lf 1080981565829988396) (lf 100067236438150) (lf 100067236438150)) (node (lf 12249124497688531386380) (lf 122606687289382) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 113643749955258445145505848) (lf 6567806583544469602324) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1080969471201927232)))) (node (node (node (node (lf 548869) (lf 1080956277062172688) (lf 548869) (lf 548869)) (node (lf 1507497) (lf 8855301942174068244526) (lf 1507497) (lf 1507497)) (node (lf 62127843434569) (lf 105015306551346) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727329366109) (lf 7453376399873705295892) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 80999653353768227677749252) (lf 981902372551442448) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 32439284441139) (lf 7896161336625625464904) (lf 32439284441139) (lf 32439284441139)) (node (lf 999917328870719638) (lf 115455701016658) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293461) (lf 103361341259812) (lf 3293461) (lf 3293461))) (node (node (lf 5838921751) (lf 7379481348182792060968) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 14965571592) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 7248052232) (lf 1827031) (lf 1827031)) (node (lf 3342667) (lf 891810589734125618) (lf 3342667) (lf 3342667))) (node (node (lf 1319067) (lf 981884780365135916) (lf 1319067) (lf 1319067)) (node (lf 113812943986823) (lf 990896931314827284) (lf 113812943986823) (lf 113812943986823)) (node (lf 8657969261) (lf 747674511205515276) (lf 8657969261) (lf 8657969261)) (node (lf 3424627) (lf 990902974870650954) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483101701) (lf 136347495268368) (lf 2483101701) (lf 2483101701)) (node (lf 33538124898341) (lf 119852807847988) (lf 33538124898341) (lf 33538124898341)) (node (lf 101553310987325458780586000) (lf 909835982755938374) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 115457138689183988937637950) (lf 81371108933652) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13892706439) (lf 85767007600668) (lf 13892706439) (lf 13892706439)) (node (lf 31339638464533) (lf 963886874261880908) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398278219) (lf 14966227032) (lf 51133398278219) (lf 51133398278219)) (node (lf 3309861) (lf 115455700910116) (lf 3309861) (lf 3309861))) (node (node (lf 1946378259) (lf 7896071247040891846696) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311901) (lf 122610311200776) (lf 68723839311901) (lf 68723839311901)) (node (lf 13060808272824844697634) (lf 97862440861704) (lf 13060808272824844697634) (lf 13060808272824844697634)) (node (lf 3195219) (lf 945853786067976242) (lf 3195219) (lf 3195219))) (node (node (lf 6509830161) (lf 1080969471201902636) (lf 6509830161) (lf 6509830161)) (node (lf 14027399367) (lf 101161445556260) (lf 14027399367) (lf 14027399367)) (node (lf 68727597867093) (lf 846753702739410956) (lf 68727597867093) (lf 68727597867093)) (node (lf 3219847) (lf 115456506396754) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13356032135) (lf 105557411659792) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 9150485882748046737466) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 108859436556358) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8658034753) (lf 91266713174052) (lf 8658034753) (lf 8658034753))) (node (node (lf 5570207763) (lf 1008892084881031196) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669491) (lf 1117015860944044108) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398229021) (lf 666609712007053320) (lf 51133398229021) (lf 51133398229021)) (node (lf 3506485) (lf 936839989743452198) (lf 3506485) (lf 3506485))) (node (node (lf 1286173) (lf 9298239969427482083368) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 1004406080392364044) (lf 516151) (lf 516151)) (node (lf 13282196226605860044840) (lf 115454627168264) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178845) (lf 990893079266000952) (lf 3178845) (lf 3178845))) (node (node (lf 10773132748219717271556) (lf 136347495530540) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14631395466) (lf 122610311200804) (lf 14631395466) (lf 14631395466)) (node (lf 136356019486902) (lf 76973599457292) (lf 136356019486902) (lf 136356019486902)) (lf 92363473387560))) (node (node (node (lf 10403029131) (lf 927851479636181008) (lf 10403029131) (lf 10403029131)) (node (lf 7583686697) (lf 9298113881832055013440) (lf 7583686697) (lf 7583686697)) (node (lf 64327672045651) (lf 111058459811914) (lf 64327672045651) (lf 64327672045651)) (node (lf 3211529) (lf 990889780730806308) (lf 3211529) (lf 3211529))) (node (node (lf 29139004465157) (lf 837761893560320040) (lf 29139004465157) (lf 29139004465157)) (node (lf 16711688377) (lf 9298140914424935563348) (lf 16711688377) (lf 16711688377)) (node (lf 123709890977949) (lf 81369766199304) (lf 123709890977949) (lf 123709890977949)) (node (lf 3506497) (lf 909820591002435626) (lf 3506497) (lf 3506497))) (node (node (lf 103914654638221) (lf 102258474123308) (lf 103914654638221) (lf 103914654638221)) (node (lf 680003) (lf 76973599350796) (lf 680003) (lf 680003)) (node (lf 13429734148749316948012) (lf 666609716570521612) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3309923) (lf 103361878491196) (lf 3309923) (lf 3309923))) (node (node (lf 57727112241189) (lf 1117012562409111596) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 105014501474342) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712122552) (lf 7453286327881157722132) (lf 16712122552) (lf 16712122552)) (lf 138546787221571)))) (node (node (node (node (lf 286739) (lf 3490021392) (lf 286739) (lf 286739)) (node (lf 90068884532267570048622626) (lf 8855337970971087274030) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62127843434513) (lf 105015306715186) (lf 62127843434513) (lf 62127843434513)) (node (lf 114852675792889672121417788) (lf 891794097865015316) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9463480452) (lf 1008926169741606928) (lf 9463480452) (lf 9463480452)) (node (lf 12483739827) (lf 8043744296414825070664) (lf 12483739827) (lf 12483739827)) (node (lf 48934106603593) (lf 115461539659858) (lf 48934106603593) (lf 48934106603593)) (node (lf 3440925) (lf 108857557303332) (lf 3440925) (lf 3440925))) (node (node (lf 1761431) (lf 8264925063722461151272) (lf 1761431) (lf 1761431)) (node (lf 35738222026805) (lf 105015306240008) (lf 35738222026805) (lf 35738222026805)) (node (lf 106390194929471084095537232) (lf 91266444738568) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3408207) (lf 909824987169898546) (lf 3408207) (lf 3408207))) (node (node (lf 1826977) (lf 864793387331960876) (lf 1826977) (lf 1826977)) (node (lf 117661570228358) (lf 81370840555540) (lf 117661570228358) (lf 117661570228358)) (node (lf 1974510) (lf 7674611223571009454092) (lf 1974510) (lf 1974510)) (node (lf 3277173) (lf 111057923014730) (lf 3277173) (lf 3277173)))) (node (node (node (lf 10000375941) (lf 837765192095219728) (lf 10000375941) (lf 10000375941)) (node (lf 59927477723179) (lf 1135023662652096564) (lf 59927477723179) (lf 59927477723179)) (node (lf 132505178595529) (lf 1004418178912763974) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023663) (lf 81371109064724) (lf 2023663) (lf 2023663))) (node (node (lf 1140973577) (lf 7084333436405832597532) (lf 1140973577) (lf 1140973577)) (node (lf 64325524299813) (lf 1117009263874179148) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733439131) (lf 122610311331932) (lf 121510733439131) (lf 121510733439131)) (node (lf 3309863) (lf 7785349156) (lf 3309863) (lf 3309863))) (node (node (lf 3959644179) (lf 7896107275837910876200) (lf 3959644179) (lf 3959644179)) (node (lf 68723570745373) (lf 12818677768) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047274535) (lf 936849882931986440) (lf 7047274535) (lf 7047274535)) (node (lf 3342675) (lf 990889781536456754) (lf 3342675) (lf 3342675))) (node (node (lf 15100813469) (lf 927851479636181036) (lf 15100813469) (lf 15100813469)) (node (lf 58829174317131) (lf 122608834625572) (lf 58829174317131) (lf 58829174317131)) (node (lf 13724936103172250681428) (lf 891789699013197836) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3441021) (lf 7785480280) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740061023700435124228) (lf 864791188308672528) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 96218744414351) (lf 8043681241621995257920) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953392339) (lf 945866978798223434) (lf 120410953392339) (lf 120410953392339)) (node (lf 3187075) (lf 846770192460890148) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 7896134290838605381660) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 8265096221399022469198) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555767837) (lf 909804095508938760) (lf 53332555767837) (lf 53332555767837)) (node (lf 3473719) (lf 91267250618406) (lf 3473719) (lf 3473719))) (node (node (lf 85837127537679366701088780) (lf 864786790262095916) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 936825694683004940) (lf 1564855) (lf 1564855)) (node (lf 8255283307) (lf 7248478216) (lf 8255283307) (lf 8255283307)) (node (lf 3342685) (lf 990893080071340088) (lf 3342685) (lf 3342685))) (node (node (lf 88859811084653856798556166) (lf 1117005965339246636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625469003) (lf 7248535588) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528306077785) (lf 909808493555646484) (lf 66528306077785) (lf 66528306077785)) (lf 105557613084716))) (node (node (node (lf 13624270987) (lf 1080973869248479248) (lf 13624270987) (lf 13624270987)) (node (lf 4362444841) (lf 9298122889031309770816) (lf 4362444841) (lf 4362444841)) (node (lf 64327403610133) (lf 122609505861712) (lf 64327403610133) (lf 64327403610133)) (node (lf 3244301) (lf 846777889042399268) (lf 3244301) (lf 3244301))) (node (node (lf 10182981059645083369476) (lf 927833887449907240) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 67624059232307) (lf 9150566962934502342742) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218709) (lf 81371645247496) (lf 139103322218709) (lf 139103322218709)) (node (lf 3211591) (lf 93465736839210) (lf 3211591) (lf 3211591))) (node (node (lf 121508719730837) (lf 113254932578348) (lf 121508719730837) (lf 121508719730837)) (node (lf 1745029) (lf 765693306889125908) (lf 1745029) (lf 1745029)) (node (lf 7584211023) (lf 747674506507878412) (lf 7584211023) (lf 7584211023)) (node (lf 3228009) (lf 936857581124190278) (lf 3228009) (lf 3228009))) (node (node (lf 3825541157) (lf 1117024657037197356) (lf 3825541157) (lf 3825541157)) (node (lf 114912858300559) (lf 936842187357421610) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389615723) (lf 8117369114535909539860) (lf 8389615723) (lf 8389615723)) (lf 1116978477548142608)))) (node (node (node (node (lf 1204357) (lf 109955994976272) (lf 1204357) (lf 1204357)) (node (lf 12483674283) (lf 963875879145439284) (lf 12483674283) (lf 12483674283)) (node (lf 62128917192781) (lf 122607492825138) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980590780) (lf 909808496374530068) (lf 16980590780) (lf 16980590780))) (node (node (lf 1171471) (lf 756690502258327580) (lf 1171471) (lf 1171471)) (node (lf 64325255864371) (lf 8855446071655795523656) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526963769429) (lf 122610311200856) (lf 66526963769429) (lf 66526963769429)) (node (lf 3359007) (lf 111056580591652) (lf 3359007) (lf 3359007))) (node (node (lf 12416376981) (lf 837761893560385576) (lf 12416376981) (lf 12416376981)) (node (lf 68723570860085) (lf 122608834625544) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709958095056) (lf 936842186350477320) (lf 123709958095056) (lf 123709958095056)) (node (lf 3539279) (lf 7748569357542543196210) (lf 3539279) (lf 3539279))) (node (node (lf 1237135) (lf 1116994970222805036) (lf 1237135) (lf 1237135)) (node (lf 48933166964745) (lf 105014500835364) (lf 48933166964745) (lf 48933166964745)) (node (lf 8255348851) (lf 765688910251900940) (lf 8255348851) (lf 8255348851)) (node (lf 3375481) (lf 114356189331536) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2617319431) (lf 927837185984806928) (lf 2617319431) (lf 2617319431)) (node (lf 7315234853) (lf 7822284278442500816950) (lf 7315234853) (lf 7315234853)) (node (lf 123159329751240) (lf 990900776048754758) (lf 123159329751240) (lf 123159329751240)) (node (lf 1958079) (lf 801731996492808228) (lf 1958079) (lf 1958079))) (node (node (lf 5435957261) (lf 1134992876326256668) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 1080981565829988428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029609626) (lf 7248609375) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326251) (lf 7785512996) (lf 3326251) (lf 3326251))) (node (node (lf 10537361547) (lf 927833887450169384) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021021) (lf 14966226952) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129454243913) (lf 103361072824328) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424599) (lf 846777892800528440) (lf 3424599) (lf 3424599))) (node (node (lf 303139) (lf 1008916274136809516) (lf 303139) (lf 303139)) (node (lf 99740291233317385855918146) (lf 114355585286180) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2023543) (lf 945832895347048460) (lf 2023543) (lf 2023543)) (lf 3383707))) (node (node (node (lf 9740205152083120300038) (lf 954868679756480528) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1071961176664260750) (lf 954868679756578880) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 981902380739747986) (lf 990902975072010314) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 3260675) (lf 93465468026916) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 8855401011470265925660) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 8265105228598277226574) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718556749) (lf 76973598670856) (lf 68725718556749) (lf 68725718556749)) (node (lf 3391803) (lf 801734199945347114) (lf 3391803) (lf 3391803))) (node (node (lf 85837127663781805736230924) (lf 954858784151683116) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788228421268288241696) (lf 122604942458892) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68727060930667) (lf 7785480200) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440993) (lf 936852083566051388) (lf 3440993) (lf 3440993))) (node (node (lf 100617059360903) (lf 1117009263874179116) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132727140365) (lf 14966226980) (lf 51132727140365) (lf 51132727140365)) (node (lf 113643749955258445950943320) (lf 81371108507668) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 131948912074796))) (node (node (node (lf 1155085) (lf 123151745384464) (lf 1155085) (lf 1155085)) (node (lf 7583834157) (lf 927851479636213832) (lf 7583834157) (lf 7583834157)) (node (lf 121510330785941) (lf 114356457824336) (lf 121510330785941) (lf 121510330785941)) (node (lf 3408145) (lf 101160975794212) (lf 3408145) (lf 3408145))) (node (node (lf 14295408787) (lf 1008898681950535720) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550600218) (lf 9150593986731289870426) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008927827197329564) (lf 101158828146696) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3342663) (lf 7674692309255023198258) (lf 3342663) (lf 3342663))) (node (node (lf 8117414157133615939724) (lf 131948911951916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 56630151028807) (lf 1004406080929234964) (lf 56630151028807) (lf 56630151028807)) (node (lf 16040714415) (lf 846753699786424332) (lf 16040714415) (lf 16040714415)) (node (lf 3178861) (lf 108858631192646) (lf 3178861) (lf 3178861))) (node (node (lf 57728185999397) (lf 7084369475098456277038) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125265038) (lf 105014769844266) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8255135803) (lf 828743702544842772) (lf 8255135803) (lf 8255135803)) (lf 819747494782369808))))) (node (node (node (node (node (lf 90117) (lf 927833887449874448) (lf 90117) (lf 90117)) (node (lf 12349415590) (lf 7822284274044454305838) (lf 12349415590) (lf 12349415590)) (node (lf 62127843434573) (lf 891817741525762098) (lf 62127843434573) (lf 62127843434573)) (node (lf 2072701) (lf 846758100785922068) (lf 2072701) (lf 2072701))) (node (node (lf 42333143965709) (lf 1008919572671741968) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583834129) (lf 1080973869248512072) (lf 7583834129) (lf 7583834129)) (node (lf 48934106488855) (lf 990907373118521426) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 936852081955274788) (lf 3195157) (lf 3195157))) (node (node (lf 1237015) (lf 6715398561528040243240) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 81370235961352) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 5905874952) (lf 778319) (lf 778319)) (node (lf 3244363) (lf 7748524321546269409330) (lf 3244363) (lf 3244363))) (node (node (lf 778267) (lf 900819985864507436) (lf 778267) (lf 778267)) (node (lf 98531217785703672605851654) (lf 945837291984273428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211049) (lf 76973061996556) (lf 7584211049) (lf 7584211049)) (node (lf 3285391) (lf 936859780147445834) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 119852807585808) (lf 1089541) (lf 1089541)) (node (lf 4094009387) (lf 963880277192015924) (lf 4094009387) (lf 4094009387)) (node (lf 62127843385361) (lf 122608163684412) (lf 62127843385361) (lf 62127843385361)) (node (lf 1007735) (lf 936830094138802196) (lf 1007735) (lf 1007735))) (node (node (lf 11745222795) (lf 783712100156801052) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412517) (lf 981897974504865868) (lf 64324987412517) (lf 64324987412517)) (node (lf 12691900407449987498068) (lf 14966161496) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3195173) (lf 114356189265956) (lf 3195173) (lf 3195173))) (node (node (lf 12349341846) (lf 7379517376979811090472) (lf 12349341846) (lf 12349341846)) (node (lf 68723839311925) (lf 6376062984) (lf 68723839311925) (lf 68723839311925)) (node (lf 942183) (lf 909824986230177800) (lf 942183) (lf 942183)) (node (lf 3293521) (lf 945853784188928050) (lf 3293521) (lf 3293521))) (node (node (lf 4362346525) (lf 954868679756480556) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745161) (lf 122606955348004) (lf 57730333745161) (lf 57730333745161)) (node (lf 68727597867123) (lf 828739304229896204) (lf 68727597867123) (lf 68727597867123)) (node (lf 3506553) (lf 115455700959314) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13355835527) (lf 1080959575597105168) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723173) (lf 7822284280641524072506) (lf 59927477723173) (lf 59927477723173)) (node (lf 50033618231379) (lf 108858899685446) (lf 50033618231379) (lf 50033618231379)) (node (lf 8658067521) (lf 91265370996772) (lf 8658067521) (lf 8658067521))) (node (node (lf 1543675923) (lf 927827290380402716) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 1117012562409111628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 12818743404) (lf 53332555816989) (lf 53332555816989)) (node (lf 3375413) (lf 891803992664358950) (lf 3375413) (lf 3375413))) (node (node (lf 12550627467) (lf 8855364989270316662824) (lf 12550627467) (lf 12550627467)) (node (lf 138551351550108) (lf 1004396184787566604) (lf 138551351550108) (lf 138551351550108)) (node (lf 62129453998121) (lf 111057654333448) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342681) (lf 936849883469054008) (lf 3342681) (lf 3342681))) (node (node (lf 88253503491431971867082756) (lf 119852807847980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14631420107) (lf 6376063012) (lf 14631420107) (lf 14631420107)) (node (lf 16712130775) (lf 990868890815528972) (lf 16712130775) (lf 16712130775)) (lf 3539327))) (node (node (node (lf 2885902347) (lf 1116998268757737488) (lf 2885902347) (lf 2885902347)) (node (lf 7583686701) (lf 8043735284817523802176) (lf 7583686701) (lf 7583686701)) (node (lf 51133264076883) (lf 111063493083210) (lf 51133264076883) (lf 51133264076883)) (node (lf 3350935) (lf 936846584397053988) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 783718697226567720) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639145) (lf 8265105231896812109908) (lf 12416639145) (lf 12416639145)) (node (lf 105181121531399715726917660) (lf 828743699054886920) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3375425) (lf 891806191687614506) (lf 3375425) (lf 3375425))) (node (node (lf 88521223348365) (lf 1116988373152940076) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272032) (lf 76972794044428) (lf 106115624272032) (lf 106115624272032)) (node (lf 62129722466349) (lf 6936642381429482881036) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162467) (lf 990895279094595644) (lf 3162467) (lf 3162467))) (node (node (lf 1384489) (lf 1117010363385823276) (lf 1384489) (lf 1384489)) (node (lf 12249124504285802504204) (lf 1004423674323501094) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 113643749955257345633878072) (lf 6936741465019331723284) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 954873077803057187)))) (node (node (node (node (lf 90119) (lf 1116985074618007568) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 9150449847353957941294) (lf 1400875) (lf 1400875)) (node (lf 44535523123217) (lf 1004423675128807474) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727329366077) (lf 891794095985967124) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 81000834017446539126980612) (lf 1008923970718318608) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 63225878470707) (lf 8043735289215570313288) (lf 63225878470707) (lf 63225878470707)) (node (lf 1108007568553951382) (lf 122609640210514) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326229) (lf 103361878130724) (lf 3326229) (lf 3326229))) (node (node (lf 1237139) (lf 783718699239850024) (lf 1237139) (lf 1237139)) (node (lf 9224227824150619963546) (lf 105014500835336) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 7784923144) (lf 1827023) (lf 1827023)) (node (lf 3391821) (lf 891810590539431986) (lf 3391821) (lf 3391821))) (node (node (lf 1319063) (lf 1008906378532012076) (lf 1319063) (lf 1319063)) (node (lf 117661570236615) (lf 990873288258060308) (lf 117661570236615) (lf 117661570236615)) (node (lf 7584194641) (lf 747674511742386188) (lf 7584194641) (lf 7584194641)) (node (lf 3539315) (lf 111057654448202) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1409392645) (lf 138546786959376) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 123151745384500) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901283135817486237712) (lf 1004413780866187334) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056439) (lf 81371645804564) (lf 2056439) (lf 2056439))) (node (node (lf 13892968591) (lf 1080949679992438812) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864357) (lf 981901273039798348) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357961242) (lf 120953259155548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326245) (lf 115456506216484) (lf 3326245) (lf 3326245))) (node (node (lf 1946378251) (lf 8855301938875533361192) (lf 1946378251) (lf 1946378251)) (node (lf 33538661785629) (lf 6979837960) (lf 33538661785629) (lf 33538661785629)) (node (lf 7449944167) (lf 990889780730806280) (lf 7449944167) (lf 7449944167)) (node (lf 3227987) (lf 990889780731117618) (lf 3227987) (lf 3227987))) (node (node (lf 6510092321) (lf 1116998268757737516) (lf 6510092321) (lf 6510092321)) (node (lf 13960290502) (lf 122608163455012) (lf 13960290502) (lf 13960290502)) (node (lf 68727597867061) (lf 846753703007846412) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375485) (lf 120953259130968) (lf 3375485) (lf 3375485)))) (node (node (node (lf 891803995751956615) (lf 116553870114832) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 3154468903) (lf 981886979388571706) (lf 3154468903) (lf 3154468903)) (node (lf 102158438002440724053245970) (lf 122608835002438) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8657969249) (lf 91267250044964) (lf 8657969249) (lf 8657969249))) (node (node (lf 3422740499) (lf 1080949679992700956) (lf 3422740499) (lf 3422740499)) (node (lf 101717107859607) (lf 1135030259721961548) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 76968229961736) (lf 68725718605853) (lf 68725718605853)) (node (lf 3359031) (lf 91266445148198) (lf 3359031) (lf 3359031))) (node (node (lf 33537050976269) (lf 95661001654316) (lf 33537050976269) (lf 33537050976269)) (node (lf 516143) (lf 891789698409218060) (lf 516143) (lf 516143)) (node (lf 13282160193960348811304) (lf 115455700910088) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3244381) (lf 101162049798200) (lf 3244381) (lf 3244381))) (node (node (lf 10773132750418740527108) (lf 963883575726948396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 119860593516682) (lf 12818645028) (lf 119860593516682) (lf 119860593516682)) (node (lf 2039929) (lf 801722100888141844) (lf 2039929) (lf 2039929)) (lf 783718697226534947))) (node (node (node (lf 11476770955) (lf 954873077803057168) (lf 11476770955) (lf 11476770955)) (node (lf 4362461201) (lf 8043744292016778559552) (lf 4362461201) (lf 4362461201)) (node (lf 64327135158293) (lf 122609103437898) (lf 64327135158293) (lf 64327135158293)) (node (lf 3293449) (lf 97863514603556) (lf 3293449) (lf 3293449))) (node (node (lf 46732801187861) (lf 864783491727196200) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622825) (lf 8855446078252865290324) (lf 16711622825) (lf 16711622825)) (node (lf 139103053766869) (lf 990873288056143880) (lf 139103053766869) (lf 139103053766869)) (node (lf 3522881) (lf 936842187961401386) (lf 3522881) (lf 3522881))) (node (node (lf 121506840682637) (lf 105557411659820) (lf 121506840682637) (lf 121506840682637)) (node (lf 1745097) (lf 122604942688268) (lf 1745097) (lf 1745097)) (node (lf 13429788191944845393964) (lf 666609717644263436) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3342691) (lf 103361878523964) (lf 3342691) (lf 3342691))) (node (node (lf 2751782921) (lf 1080987063388209196) (lf 2751782921) (lf 2751782921)) (node (lf 100949364644900102929432590) (lf 122606687518758) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712122552) (lf 7674647256766074994708) (lf 16712122552) (lf 16712122552)) (lf 756690501989793808)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059182366736) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 900819985864507444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750395977) (lf 97864320016434) (lf 53331750395977) (lf 53331750395977)) (node (lf 114852675792886373586534460) (lf 909808494495481876) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10470137994) (lf 1080987063388209168) (lf 10470137994) (lf 10470137994)) (node (lf 12215279762) (lf 9150548940839411433544) (lf 12215279762) (lf 12215279762)) (node (lf 66526426882133) (lf 115456506323026) (lf 66526426882133) (lf 66526426882133)) (node (lf 3473693) (lf 108858631045156) (lf 3473693) (lf 3473693))) (node (node (lf 14429642899) (lf 8855220874082240544808) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 122607492284424) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095537184) (lf 91266713174024) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3440975) (lf 8117477217419641045042) (lf 3440975) (lf 3440975))) (node (node (lf 1269911) (lf 900822184887795756) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 81371108990996) (lf 1646665) (lf 1646665)) (node (lf 16175186128) (lf 765688908372852748) (lf 16175186128) (lf 16175186128)) (node (lf 3309941) (lf 111058459885642) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1155205) (lf 864786790262095888) (lf 1155205) (lf 1155205)) (node (lf 59926403964941) (lf 1008923970718318644) (lf 59926403964941) (lf 59926403964941)) (node (lf 132506252353743) (lf 108864469663814) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023647) (lf 81371645935636) (lf 2023647) (lf 2023647))) (node (node (lf 18143082815497) (lf 864776894657495068) (lf 18143082815497) (lf 18143082815497)) (node (lf 64325524299797) (lf 1135023662652096588) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855819) (lf 120954064461916) (lf 138003407855819) (lf 138003407855819)) (node (lf 3326247) (lf 120953259130916) (lf 3326247) (lf 3326247))) (node (node (lf 3959644171) (lf 8043681228427855724584) (lf 3959644171) (lf 3959644171)) (node (lf 95509714830349899516968988) (lf 7248535560) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7449927751) (lf 101160975794184) (lf 7449927751) (lf 7449927751)) (node (lf 3490133) (lf 990889782341763122) (lf 3490133) (lf 3490133))) (node (node (lf 1581217) (lf 954873077803057196) (lf 1581217) (lf 1581217)) (node (lf 43435877294091) (lf 111063492804644) (lf 43435877294091) (lf 43435877294091)) (node (lf 13724918087124272185396) (lf 909804097522712588) (lf 13724918087124272185396) (lf 13724918087124272185396)) (node (lf 3506557) (lf 7785513048) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9740205138888510980100) (lf 900825483422728208) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 131403384971431) (lf 8855337980866691924032) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410819158163) (lf 1004418179181199434) (lf 120410819158163) (lf 120410819158163)) (node (lf 3195139) (lf 891806189405683748) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 7896161312436369653788) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 8855392031758801862734) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057741) (lf 990868890009567240) (lf 68725987057741) (lf 68725987057741)) (node (lf 3506487) (lf 801734198066298922) (lf 3506487) (lf 3506487))) (node (node (lf 85837127663781805736280084) (lf 900815587817930796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 945832893937762316) (lf 1564847) (lf 1564847)) (node (lf 7315742795) (lf 7785349128) (lf 7315742795) (lf 7315742795)) (node (lf 3318163) (lf 101162855268408) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120682653817520134) (lf 963886874261880876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458688525) (lf 14966161444) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528306077753) (lf 936830091722522644) (lf 66528306077753) (lf 66528306077753)) (lf 123151745122339))) (node (node (node (lf 11476885643) (lf 1117002666804314128) (lf 11476885643) (lf 11476885643)) (node (lf 3020234769) (lf 8855446067257749012544) (lf 3020234769) (lf 3020234769)) (node (lf 64327672045589) (lf 990906273606893648) (lf 64327672045589) (lf 64327672045589)) (node (lf 3293453) (lf 891813885987192868) (lf 3293453) (lf 3293453))) (node (node (lf 83418980840616371454885892) (lf 954855485616783400) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 67623924949035) (lf 9298140915524447191126) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890928797) (lf 91262015537160) (lf 123709890928797) (lf 123709890928797)) (node (lf 3227975) (lf 93465736970282) (lf 3227975) (lf 3227975))) (node (node (lf 121508719730829) (lf 116553870114860) (lf 121508719730829) (lf 121508719730829)) (node (lf 14228717700) (lf 801722101760671764) (lf 14228717700) (lf 14228717700)) (node (lf 7449731119) (lf 765688905285795852) (lf 7449731119) (lf 7449731119)) (node (lf 3260777) (lf 936857581392625734) (lf 3260777) (lf 3260777))) (node (node (lf 2751766537) (lf 1135039055815114796) (lf 2751766537) (lf 2751766537)) (node (lf 131405666967751) (lf 105014769680426) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389615707) (lf 801722104512135188) (lf 8389615707) (lf 8389615707)) (lf 92361929850896)))) (node (node (node (node (lf 1138823) (lf 5100634128) (lf 1138823) (lf 1138823)) (node (lf 11678343306) (lf 1080969471201902644) (lf 11678343306) (lf 11678343306)) (node (lf 53331750395921) (lf 101161445818424) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104999932092) (lf 936830092259754004) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 3154255887) (lf 6420223628153316507676) (lf 3154255887) (lf 3154255887)) (node (lf 33538661834789) (lf 9150593976835685220424) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426865737) (lf 12818645080) (lf 66526426865737) (lf 66526426865737)) (node (lf 3408159) (lf 111057654333476) (lf 3408159) (lf 3408159))) (node (node (lf 12416458901) (lf 864783491727261736) (lf 12416458901) (lf 12416458901)) (node (lf 33539064438813) (lf 111057050353672) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709958095008) (lf 93465468026888) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178833) (lf 936846584934170674) (lf 3178833) (lf 3178833))) (node (node (lf 1564823) (lf 1135009369000722476) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 91265840758820) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852679251) (lf 801717706465624076) (lf 7852679251) (lf 7852679251)) (node (lf 3408249) (lf 114356994637904) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4764803079) (lf 954858784151683088) (lf 4764803079) (lf 4764803079)) (node (lf 4094009357) (lf 7896071254737473241142) (lf 4094009357) (lf 4094009357)) (node (lf 131955422773448) (lf 1004423676470984774) (lf 131955422773448) (lf 131955422773448)) (node (lf 1126035162746568894) (lf 846767993437601828) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 2214731785) (lf 864776895462899740) (lf 2214731785) (lf 2214731785)) (node (lf 93091568025198314593222676) (lf 1117010363385823308) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810525) (lf 14966161512) (lf 1810525) (lf 1810525)) (node (lf 3359023) (lf 7453286337776762372134) (lf 3359023) (lf 3359023))) (node (node (lf 12550643867) (lf 981877083783921704) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472861) (lf 666609717040283660) (lf 139101174472861) (lf 139101174472861)) (node (lf 66527500755017) (lf 103361878130696) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178841) (lf 891813887195267128) (lf 3178841) (lf 3178841))) (node (node (lf 319523) (lf 1080973869248479276) (lf 319523) (lf 319523)) (node (lf 99740291179273090748661770) (lf 115461539381284) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147507) (lf 990868890010189836) (lf 8121147507) (lf 8121147507)) (lf 3408255))) (node (node (node (lf 9740205152083120300036) (lf 963875879145439248) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1071961176664227982) (lf 981890277923455040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117661972979858) (lf 1004423676739420234) (lf 117661972979858) (lf 117661972979858)) (node (lf 3285391) (lf 93465736462372) (lf 3285391) (lf 3285391))) (node (node (lf 14161207443) (lf 9298122869240100470812) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119913) (lf 9150548944137946316878) (lf 66524279119913) (lf 66524279119913)) (node (lf 51132995575837) (lf 81366276538376) (lf 51132995575837) (lf 51132995575837)) (node (lf 3440955) (lf 828755795830571050) (lf 3440955) (lf 3440955))) (node (node (lf 103914386186389) (lf 963865983540641836) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 990868890211549196) (lf 106115557171361) (lf 106115557171361)) (node (lf 62129722712141) (lf 7785512968) (lf 62129722712141) (lf 62129722712141)) (node (lf 3473761) (lf 936852084371357756) (lf 3473761) (lf 3473761))) (node (node (lf 100067236446375) (lf 1135023662652096556) (lf 100067236446375) (lf 100067236446375)) (node (lf 59928820162573) (lf 860285396503117862) (lf 59928820162573) (lf 59928820162573)) (node (lf 113643749955258445950943288) (lf 81371645378580) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 864786790262095907))) (node (node (node (lf 15944059559947) (lf 131948912148496) (lf 15944059559947) (lf 15944059559947)) (node (lf 7583670289) (lf 954873077803089992) (lf 7583670289) (lf 7583670289)) (node (lf 14295916693) (lf 122609506025552) (lf 14295916693) (lf 14295916693)) (node (lf 3457297) (lf 101162049536036) (lf 3457297) (lf 3457297))) (node (node (lf 10537312389) (lf 1080956277062205480) (lf 10537312389) (lf 10537312389)) (node (lf 103916399648939) (lf 9298167939321234718810) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135028616763703452) (lf 103358119837704) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375433) (lf 846774592386596914) (lf 3375433) (lf 3375433))) (node (node (lf 270363) (lf 136347495333932) (lf 270363) (lf 270363)) (node (lf 47833655336967) (lf 891794096455729172) (lf 47833655336967) (lf 47833655336967)) (node (lf 131957436039342) (lf 891789696731217932) (lf 131957436039342) (lf 131957436039342)) (node (lf 3195245) (lf 108859436499014) (lf 3195245) (lf 3195245))) (node (node (lf 57727112224777) (lf 7084387489496965791790) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 122606955888682) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980599003) (lf 7305757411287486660628) (lf 16980599003) (lf 16980599003)) (lf 837761893560287248))))) (node (node (node (node (node (lf 155653) (lf 981877083783626768) (lf 155653) (lf 155653)) (node (lf 12349415590) (lf 8043645202929371578414) (lf 12349415590) (lf 12349415590)) (node (lf 44535523155985) (lf 936846585403932722) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727732084845) (lf 846758101054357524) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 42334217707533) (lf 1080977167783411728) (lf 42334217707533) (lf 42334217707533)) (node (lf 11216124835161132335144) (lf 1117002666804346952) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 103367511432038939215151126) (lf 1004423677276291154) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227925) (lf 103359999082532) (lf 3227925) (lf 3227925))) (node (node (lf 3691175955) (lf 6862972514117985091624) (lf 3691175955) (lf 3691175955)) (node (lf 7010609527555859234970) (lf 12818087944) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 120952453365768) (lf 1843423) (lf 1843423)) (node (lf 3260747) (lf 891810588660383794) (lf 3260747) (lf 3260747))) (node (node (lf 778263) (lf 100060658843692) (lf 778263) (lf 778263)) (node (lf 98531217821732469624815622) (lf 81370236518420) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722695761) (lf 76973598867468) (lf 62129722695761) (lf 62129722695761)) (node (lf 3457393) (lf 936859780415881290) (lf 3457393) (lf 3457393)))) (node (node (node (lf 872488965) (lf 123151745122320) (lf 872488965) (lf 872488965)) (node (lf 3020251149) (lf 1135017065582231604) (lf 3020251149) (lf 3020251149)) (node (lf 62128917192721) (lf 103361073111100) (lf 62128917192721) (lf 62128917192721)) (node (lf 1007727) (lf 945837292588253204) (lf 1007727) (lf 1007727))) (node (node (lf 13892706443) (lf 85765396987932) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 1008919572671742028) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691900407449987498056) (lf 12818743384) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3227941) (lf 114356457701412) (lf 3227941) (lf 3227941))) (node (node (lf 12349341844) (lf 7379535391378320605224) (lf 12349341844) (lf 12349341844)) (node (lf 35738221912093) (lf 14965997576) (lf 35738221912093) (lf 35738221912093)) (node (lf 942187) (lf 936846584397053960) (lf 942187) (lf 942187)) (node (lf 3342673) (lf 8117513246216660074546) (lf 3342673) (lf 3342673))) (node (node (lf 6509830173) (lf 963875879145439276) (lf 6509830173) (lf 6509830173)) (node (lf 99135754527527676485877768) (lf 105015306240036) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528306159669) (lf 828739304498331660) (lf 66528306159669) (lf 66528306159669)) (node (lf 3539321) (lf 115456506265682) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11208417415) (lf 1116988373152940048) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 7896071256936496496698) (lf 59926403915789) (lf 59926403915789)) (node (lf 63228026183699) (lf 122608834936902) (lf 63228026183699) (lf 63228026183699)) (node (lf 8658034801) (lf 990883183660941348) (lf 8658034801) (lf 8658034801))) (node (node (lf 1812111379) (lf 963856087936237596) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 1135026961187029068) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 7785513055) (lf 68725718605909) (lf 68725718605909)) (node (lf 3391797) (lf 909818391173873702) (lf 3391797) (lf 3391797))) (node (node (lf 14698373275) (lf 8855446054063609479208) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 801717705861644300) (lf 532543) (lf 532543)) (node (lf 66527500509225) (lf 114356189265928) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359067) (lf 936849884542795832) (lf 3359067) (lf 3359067))) (node (node (lf 10773132750418941878306) (lf 123151745384492) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 119860593516682) (lf 14965997604) (lf 119860593516682) (lf 119860593516682)) (node (lf 16712130743) (lf 76973062553612) (lf 16712130743) (lf 16712130743)) (lf 864776894858919964))) (node (node (node (lf 5033517067) (lf 1135012667535654928) (lf 5033517067) (lf 5033517067)) (node (lf 4362461225) (lf 8855392024062220468288) (lf 4362461225) (lf 4362461225)) (node (lf 64327403610195) (lf 111057922941002) (lf 64327403610195) (lf 64327403610195)) (node (lf 3457287) (lf 945853783786012708) (lf 3457287) (lf 3457287))) (node (node (lf 1220629) (lf 92362466754600) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 8265123246295321624660) (lf 16711622839) (lf 16711622839)) (node (lf 123709890978005) (lf 846758097832804360) (lf 123709890978005) (lf 123709890978005)) (node (lf 3408193) (lf 7674755355251759988778) (lf 3408193) (lf 3408193))) (node (node (lf 103914654638229) (lf 1135002771930857516) (lf 103914654638229) (lf 103914654638229)) (node (lf 581699) (lf 76973062479884) (lf 581699) (lf 581699)) (node (lf 68726792233005) (lf 7305577262904345001996) (lf 68726792233005) (lf 68726792233005)) (node (lf 3195235) (lf 990895279363031100) (lf 3195235) (lf 3195235))) (node (node (lf 2751782949) (lf 1008926169741606956) (lf 2751782949) (lf 2751782949)) (node (lf 1695823) (lf 105014501376038) (lf 1695823) (lf 1695823)) (node (lf 2040054) (lf 765693307761541140) (lf 2040054) (lf 2040054)) (lf 1117002666804314147)))) (node (node (node (node (lf 155655) (lf 1134999473395925008) (lf 155655) (lf 155655)) (node (lf 32438747504683) (lf 9298023799943902789678) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 105015306682418) (lf 62128917192783) (lf 62128917192783)) (node (lf 114852675792889672658419772) (lf 891794097059708948) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 81000834017453136196747268) (lf 1080981565829988368) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 92487031301390908245950482) (lf 9150539933640156676168) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108007568553853078) (lf 115455969452114) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3375389) (lf 909835981346619428) (lf 3375389) (lf 3375389))) (node (node (lf 1237127) (lf 7600842277067709333544) (lf 1237127) (lf 1237127)) (node (lf 9224227823600260169882) (lf 122606686879752) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 846767993437601800) (lf 1843297) (lf 1843297)) (node (lf 3490125) (lf 7674755359649806499890) (lf 3490125) (lf 3490125))) (node (node (lf 1319055) (lf 1080963973643681836) (lf 1319055) (lf 1319055)) (node (lf 113263121064070) (lf 1004423673115541524) (lf 113263121064070) (lf 113263121064070)) (node (lf 7584161873) (lf 6567806579146423091212) (lf 7584161873) (lf 7584161873)) (node (lf 3178869) (lf 111058459754570) (lf 3178869) (lf 3178869)))) (node (node (node (lf 2483134469) (lf 95661001654288) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964965) (lf 963886874261880884) (lf 59926403964965) (lf 59926403964965)) (node (lf 101553901350691461298454544) (lf 945864786217418822) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056431) (lf 990873288862040084) (lf 2056431) (lf 2056431))) (node (node (lf 927837190347636870) (lf 1116978477548273692) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 64325255864341) (lf 1008922871206674508) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357895706) (lf 122610311299164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3162407) (lf 6980042788) (lf 3162407) (lf 3162407))) (node (node (lf 3959660571) (lf 9298023796645367906344) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810925) (lf 12818645000) (lf 68723570810925) (lf 68723570810925)) (node (lf 7986815079) (lf 97863514603528) (lf 7986815079) (lf 7986815079)) (node (lf 3277139) (lf 97863514914866) (lf 3277139) (lf 3277139))) (node (node (lf 1319069) (lf 1135012667535654956) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 108864469516324) (lf 1663051) (lf 1663051)) (node (lf 66528305913909) (lf 846753703544717324) (lf 66528305913909) (lf 66528305913909)) (node (lf 3391869) (lf 120953527566424) (lf 3391869) (lf 3391869)))) (node (node (node (lf 40133315338247) (lf 131948911951888) (lf 40133315338247) (lf 40133315338247)) (node (lf 7449468967) (lf 7822320312737077985344) (lf 7449468967) (lf 7449468967)) (node (lf 102158438020455122562727954) (lf 936859779543466058) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8657838145) (lf 801734195516096548) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570453523) (lf 1116978477548535836) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 1117024657037197388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555767885) (lf 765688905285599240) (lf 53332555767885) (lf 53332555767885)) (node (lf 3408183) (lf 990883184466690086) (lf 3408183) (lf 3408183))) (node (node (lf 51129237020685) (lf 819750793317302316) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581247) (lf 1004411577950584844) (lf 1581247) (lf 1581247)) (node (lf 13282196222757367775272) (lf 120952453791752) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3277149) (lf 101162318233656) (lf 3277149) (lf 3277149))) (node (node (lf 1368103) (lf 1008919572671741996) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 6980100132) (lf 51132727140427) (lf 51132727140427)) (node (lf 66528440393817) (lf 846758097832935444) (lf 66528440393817) (lf 66528440393817)) (lf 783718698635870248))) (node (node (node (lf 13624254603) (lf 963880277192015888) (lf 13624254603) (lf 13624254603)) (node (lf 7583834159) (lf 8855401031261475225664) (lf 7583834159) (lf 7583834159)) (node (lf 64327672078421) (lf 945870277333106768) (lf 64327672078421) (lf 64327672078421)) (node (lf 3326217) (lf 97863783039012) (lf 3326217) (lf 3326217))) (node (node (lf 10182981046450943836164) (lf 900812289283031080) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1116998273120780456) (lf 8265123247394833252438) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 121510733455517) (lf 81370839941128) (lf 121510733455517) (lf 121510733455517)) (node (lf 3547567) (lf 936842188229836842) (lf 3547567) (lf 3547567))) (node (node (lf 103914386137229) (lf 109955995041836) (lf 103914386137229) (lf 103914386137229)) (node (lf 14295834757) (lf 81370236092436) (lf 14295834757) (lf 14295834757)) (node (lf 13429788193594314162220) (lf 666609717912698892) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3178857) (lf 909835982286176326) (lf 3178857) (lf 3178857))) (node (node (lf 7046766631) (lf 1117015860944044076) (lf 7046766631) (lf 7046766631)) (node (lf 114912858300615) (lf 860285396771553322) (lf 114912858300615) (lf 114912858300615)) (node (lf 2039992) (lf 7748434233061047418900) (lf 2039992) (lf 2039992)) (lf 85764859985936)))) (node (node (node (node (lf 1106053) (lf 102258474057744) (lf 1106053) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 900825483422728244) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843418185) (lf 105015306780722) (lf 62127843418185) (lf 62127843418185)) (node (lf 139105067049149) (lf 909808495569223700) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85771370446980) (lf 1117015860944044048) (lf 85771370446980) (lf 85771370446980)) (node (lf 12483715218) (lf 9298122893429356281928) (lf 12483715218) (lf 12483715218)) (node (lf 66526963769431) (lf 122609640308818) (lf 66526963769431) (lf 66526963769431)) (node (lf 3490077) (lf 108858899480612) (lf 3490077) (lf 3490077))) (node (node (lf 14429642887) (lf 9150368779262130241576) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504365) (lf 108864469516296) (lf 33539064504365) (lf 33539064504365)) (node (lf 106390194929471084095471648) (lf 91267250044936) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457359) (lf 909824988243640370) (lf 3457359) (lf 3457359))) (node (node (lf 1564827) (lf 1008908577555300396) (lf 1564827) (lf 1564827)) (node (lf 57729796874311) (lf 81371645861908) (lf 57729796874311) (lf 57729796874311)) (node (lf 1974480) (lf 765688909446594572) (lf 1974480) (lf 1974480)) (node (lf 3342709) (lf 111058459918410) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1220741) (lf 900815587817930768) (lf 1220741) (lf 1220741)) (node (lf 4094009381) (lf 1135039055815114804) (lf 4094009381) (lf 4094009381)) (node (lf 132506252353737) (lf 108858027212870) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023615) (lf 81371645968404) (lf 2023615) (lf 2023615))) (node (node (lf 1140957193) (lf 85767007666204) (lf 1140957193) (lf 1140957193)) (node (lf 64324987297813) (lf 981902372551442508) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675210) (lf 122610311397468) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162411) (lf 7248609316) (lf 3162411) (lf 3162411))) (node (node (lf 6107389979) (lf 8855337967672552390696) (lf 6107389979) (lf 6107389979)) (node (lf 106115557187741) (lf 12818743304) (lf 106115557187741) (lf 106115557187741)) (node (lf 7986798663) (lf 101162049536008) (lf 7986798663) (lf 7986798663)) (node (lf 3359063) (lf 97864320352306) (lf 3359063) (lf 3359063))) (node (node (lf 1843361) (lf 963880277192015916) (lf 1843361) (lf 1843361)) (node (lf 58829979623499) (lf 111057050353700) (lf 58829979623499) (lf 58829979623499)) (node (lf 13724936101522781667380) (lf 936825695286984716) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 3539325) (lf 120954064535644) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760605864921497911300) (lf 105558217064464) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 855780147877691534) (lf 9150485886046581620800) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953375891) (lf 111057050468426) (lf 120410953375891) (lf 120410953375891)) (node (lf 3219847) (lf 936842186350477348) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 8043744272225569259548) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 9150539936938691559502) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555702301) (lf 76972793364488) (lf 53332555702301) (lf 53332555702301)) (node (lf 3522871) (lf 8117369126630537445418) (lf 3522871) (lf 3522871))) (node (node (lf 85837127663781805736280076) (lf 95662612267052) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 1004418175020449804) (lf 1581121) (lf 1581121)) (node (lf 7315742763) (lf 120953259130888) (lf 7315742763) (lf 7315742763)) (node (lf 3375457) (lf 891816087292264508) (lf 3375457) (lf 3375457))) (node (node (lf 100617059377319) (lf 1008922871206674476) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710733) (lf 12818743332) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528305946681) (lf 81369766330388) (lf 66528305946681) (lf 66528305946681)) (lf 123151745310764))) (node (node (node (lf 13624500363) (lf 113254932774928) (lf 13624500363) (lf 13624500363)) (node (lf 7583670313) (lf 9150666030031676768320) (lf 7583670313) (lf 7583670313)) (node (lf 12544308438262711230484) (lf 1004423677142073424) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3326221) (lf 909828284765110308) (lf 3326221) (lf 3326221))) (node (node (lf 10182981059645553156100) (lf 963862685005742120) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 94905178124558541550665770) (lf 9150593984532266614870) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139103322218653) (lf 93461307228168) (lf 139103322218653) (lf 139103322218653)) (node (lf 3260743) (lf 93466273873962) (lf 3260743) (lf 3260743))) (node (node (lf 6936696433977169445004) (lf 119852807651372) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630279) (lf 801722103908155412) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 801717702841630732) (lf 16175194319) (lf 16175194319)) (node (lf 3309929) (lf 945864779305205830) (lf 3309929) (lf 3309929))) (node (node (lf 7046766629) (lf 1135043453861691436) (lf 7046766629) (lf 7046766629)) (node (lf 8191291231262545068174) (lf 122606955724842) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389615675) (lf 801722104780570644) (lf 8389615675) (lf 8389615675)) (lf 783718697226534928)))) (node (node (node (node (lf 1204359) (lf 113254932512784) (lf 1204359) (lf 1204359)) (node (lf 12483649674) (lf 1116998268757737524) (lf 12483649674) (lf 12483649674)) (node (lf 62127843418129) (lf 101162049855544) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980345020) (lf 8117504222524730900500) (lf 16980345020) (lf 16980345020))) (node (node (lf 5301739535) (lf 756690502795198492) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834773) (lf 9298276015816687157320) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769417) (lf 6980100184) (lf 66526963769417) (lf 66526963769417)) (node (lf 3490079) (lf 111057922768932) (lf 3490079) (lf 3490079))) (node (node (lf 10738647188) (lf 900812289283096616) (lf 10738647188) (lf 10738647188)) (node (lf 68723570860061) (lf 122609103093768) (lf 68723570860061) (lf 68723570860061)) (node (lf 1013431976714698912) (lf 93465736462344) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211601) (lf 8117504239017405317170) (lf 3211601) (lf 3211601))) (node (node (lf 1826967) (lf 900825483422728236) (lf 1826967) (lf 1826967)) (node (lf 57730333810761) (lf 122606686879780) (lf 57730333810761) (lf 57730333810761)) (node (lf 7852679219) (lf 801717706734059532) (lf 7852679219) (lf 7852679219)) (node (lf 3424633) (lf 990906274210873424) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4765048839) (lf 963865983540641808) (lf 4765048839) (lf 4765048839)) (node (lf 7315365933) (lf 7822320307239519846454) (lf 7315365933) (lf 7315365933)) (node (lf 131956429430990) (lf 108858631045183) (lf 131956429430990) (lf 131956429430990)) (node (lf 8658067577) (lf 891803990382395428) (lf 8658067577) (lf 8658067577))) (node (node (lf 5435957257) (lf 9298023790048298139676) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 1135024762163740748) (lf 1499191) (lf 1499191)) (node (lf 53332555817045) (lf 12818743400) (lf 53332555817045) (lf 53332555817045)) (node (lf 3211569) (lf 801732000116785190) (lf 3211569) (lf 3211569))) (node (node (lf 14698127515) (lf 1008898681950797864) (lf 14698127515) (lf 14698127515)) (node (lf 105565801365660) (lf 76972189581324) (lf 105565801365660) (lf 105565801365660)) (node (lf 66527500754985) (lf 945864778902454280) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211609) (lf 891813888269008952) (lf 3211609) (lf 3211609))) (node (node (lf 352291) (lf 1117002666804314156) (lf 352291) (lf 352291)) (node (lf 99740291233316286277107722) (lf 115455096930340) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8121147479) (lf 76972793987084) (lf 8121147479) (lf 8121147479)) (lf 3441023))) (node (node (node (lf 1138699) (lf 981890277923356688) (lf 1138699) (lf 1138699)) (node (lf 3154485289) (lf 1008911876090331200) (lf 3154485289) (lf 3154485289)) (node (lf 119860996235410) (lf 111063493050442) (lf 119860996235410) (lf 119860996235410)) (node (lf 3293443) (lf 93466273333284) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 9150593952646429409308) (lf 12013756563) (lf 12013756563)) (node (lf 66524816023593) (lf 9298122896727891165262) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718556701) (lf 747678904554258440) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522875) (lf 7453331375972059414570) (lf 3522875) (lf 3522875))) (node (node (lf 121506572230805) (lf 981880382318559276) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115624304824) (lf 1004423672578670604) (lf 106115624304824) (lf 106115624304824)) (node (lf 68726792478797) (lf 666609713080860684) (lf 68726792478797) (lf 68726792478797)) (node (lf 3490145) (lf 945859282820808764) (lf 3490145) (lf 3490145))) (node (node (lf 95668787273862) (lf 981902372551442476) (lf 95668787273862) (lf 95668787273862)) (node (lf 59929625468941) (lf 1004418176765280294) (lf 59929625468941) (lf 59929625468941)) (node (lf 113643749955258445950812216) (lf 747678909252026388) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 864786790463569966))) (node (node (node (lf 42332338626571) (lf 136347495530512) (lf 42332338626571) (lf 42332338626571)) (node (lf 4362412049) (lf 963880277192048712) (lf 4362412049) (lf 4362412049)) (node (lf 14832803989) (lf 114356994695248) (lf 14832803989) (lf 14832803989)) (node (lf 3490065) (lf 101162317971492) (lf 3490065) (lf 3490065))) (node (node (lf 14295474325) (lf 1116985074618040360) (lf 14295474325) (lf 14295474325)) (node (lf 103916399648923) (lf 9298276025712291807322) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 108856349065224) (lf 794719) (lf 794719)) (node (lf 3490121) (lf 846774593460338738) (lf 3490121) (lf 3490121))) (node (node (lf 270359) (lf 138546787024940) (lf 270359) (lf 270359)) (node (lf 56630687883271) (lf 909808494965243924) (lf 56630687883271) (lf 56630687883271)) (node (lf 1974385) (lf 936825693676011532) (lf 1974385) (lf 1974385)) (node (lf 3244397) (lf 990900776652734534) (lf 3244397) (lf 3244397))) (node (node (lf 7046897705) (lf 7379562416274619760686) (lf 7046897705) (lf 7046897705)) (node (lf 1712209) (lf 105014769909802) (lf 1712209) (lf 1712209)) (node (lf 16980598971) (lf 7453331363877431509012) (lf 16980598971) (lf 16980598971)) (lf 864783491727163408))))) (node (node (node (node (node (lf 286725) (lf 1008898681950502928) (lf 286725) (lf 286725)) (node (lf 1384614) (lf 8265006131814288850990) (lf 1384614) (lf 1384614)) (node (lf 53331750412361) (lf 945860937054306354) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926889558125) (lf 846758101591228436) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 42334217805837) (lf 1080980466318344208) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 8265069196502723313736) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 115461539561554) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3277077) (lf 103361072824356) (lf 3277077) (lf 3277077))) (node (node (lf 5838659603) (lf 7084333443002902364200) (lf 5838659603) (lf 5838659603)) (node (lf 9224227824150620029098) (lf 6375637000) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 6979616776) (lf 1827035) (lf 1827035)) (node (lf 3293515) (lf 8117459203021131530290) (lf 3293515) (lf 3293515))) (node (node (lf 86441664369572614215221262) (lf 927841584031383596) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393167559) (lf 122605479329812) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584194665) (lf 747674510937079820) (lf 7584194665) (lf 7584194665)) (node (lf 3482023) (lf 945866979402203210) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 131948911886352) (lf 1409359877) (lf 1409359877)) (node (lf 7315234859) (lf 116553870311476) (lf 7315234859) (lf 7315234859)) (node (lf 101553901350691461298487368) (lf 122608163913788) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 974959) (lf 81370840498196) (lf 974959) (lf 974959))) (node (node (lf 11745222791) (lf 864776894657429532) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286613) (lf 1080977167783411788) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 7785406552) (lf 1794139) (lf 1794139)) (node (lf 3260709) (lf 114356994572324) (lf 3260709) (lf 3260709))) (node (node (lf 1269787) (lf 7379562412976084877352) (lf 1269787) (lf 1269787)) (node (lf 68723839311917) (lf 120952655151112) (lf 68723839311917) (lf 68723839311917)) (node (lf 942115) (lf 945853783786012680) (lf 942115) (lf 942115)) (node (lf 3162451) (lf 945853785262669874) (lf 3162451) (lf 3162451))) (node (node (lf 4362346513) (lf 1008911876090232876) (lf 4362346513) (lf 4362346513)) (node (lf 12101532535098593320968) (lf 122607492284452) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 64329148440629) (lf 828739305035202572) (lf 64329148440629) (lf 64329148440629)) (node (lf 3187075) (lf 990907373722501202) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355901063) (lf 1135002771930857488) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723149) (lf 7822320309438543102010) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020456222141603906) (lf 108864469893190) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8658034785) (lf 91266444738596) (lf 8658034785) (lf 8658034785))) (node (node (lf 3422724115) (lf 981870486714155036) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 1080987063388209228) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398294557) (lf 14966227052) (lf 51133398294557) (lf 51133398294557)) (node (lf 3424565) (lf 936839988938145830) (lf 3424565) (lf 3424565))) (node (node (lf 8043618171440365453450) (lf 9150666016837537234984) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 846753702135431180) (lf 516155) (lf 516155)) (node (lf 13282196226605860044872) (lf 114356457701384) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3391835) (lf 945857082723811384) (lf 3391835) (lf 3391835))) (node (node (lf 10773096719422698307588) (lf 131948912148524) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13826089098) (lf 120952655151140) (lf 13826089098) (lf 13826089098)) (node (lf 16577650871) (lf 76973599424524) (lf 16577650871) (lf 16577650871)) (lf 92361929850915))) (node (node (node (lf 9597722763) (lf 109956263641104) (lf 9597722763) (lf 9597722763)) (node (lf 3154452497) (lf 9150539929242110165056) (lf 3154452497) (lf 3154452497)) (node (lf 48933972369429) (lf 122609103372362) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178761) (lf 97862440861732) (lf 3178761) (lf 3178761))) (node (node (lf 29139004465171) (lf 819747494782402600) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526441) (lf 9150566961834990714964) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218715) (lf 909808493555515400) (lf 139103322218715) (lf 139103322218715)) (node (lf 3440961) (lf 909820590465564714) (lf 3440961) (lf 3440961))) (node (node (lf 121506840682645) (lf 100059182432300) (lf 121506840682645) (lf 121506840682645)) (node (lf 614467) (lf 122604942622732) (lf 614467) (lf 614467)) (node (lf 13429788193594314407980) (lf 7453151215494289850380) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260771) (lf 103361341620284) (lf 3260771) (lf 3260771))) (node (node (lf 22542605918217) (lf 1080983764853276716) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139655) (lf 122606687453222) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712122552) (lf 7305712375291212873748) (lf 16712122552) (lf 16712122552)) (lf 116553870311459)))) (node (node (node (node (lf 155659) (lf 95660598984720) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 7896107279136445759534) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412305) (lf 97863514972210) (lf 53331750412305) (lf 53331750412305)) (node (lf 114852675792889672658288700) (lf 891794097328144404) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85771370446980) (lf 1135024762163740688) (lf 85771370446980) (lf 85771370446980)) (node (lf 102266796662930) (lf 9298113886230101524552) (lf 102266796662930) (lf 102266796662930)) (node (lf 53332287348821) (lf 122609640243282) (lf 53332287348821) (lf 53332287348821)) (node (lf 3391773) (lf 936857579513495588) (lf 3391773) (lf 3391773))) (node (node (lf 1499287) (lf 7822203205952626606120) (lf 1499287) (lf 1499287)) (node (lf 1548349) (lf 105014769303560) (lf 1548349) (lf 1548349)) (node (lf 53332555800657) (lf 990883183660941320) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359055) (lf 7748542335944778924082) (lf 3359055) (lf 3359055))) (node (node (lf 1564833) (lf 1116992771199516716) (lf 1564833) (lf 1564833)) (node (lf 117661167575174) (lf 105013293416468) (lf 117661167575174) (lf 117661167575174)) (node (lf 111225898279995991999184976) (lf 6936741460621285212172) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3195253) (lf 990902975675990090) (lf 3195253) (lf 3195253)))) (node (node (node (lf 2483200005) (lf 819750793317302288) (lf 2483200005) (lf 2483200005)) (node (lf 33538124898317) (lf 1008922871206674484) (lf 33538124898317) (lf 33538124898317)) (node (lf 123709085573321) (lf 945864779774967878) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056415) (lf 990873289667346452) (lf 2056415) (lf 2056415))) (node (node (lf 9346855575561) (lf 1134992876326191132) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661720085) (lf 1080980466318344268) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733439179) (lf 120953527591004) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211559) (lf 7248478244) (lf 3211559) (lf 3211559))) (node (node (lf 6107144219) (lf 7822320299542938452008) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 6980100104) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274567) (lf 97864319909896) (lf 7047274567) (lf 7047274567)) (node (lf 3293523) (lf 97864320221234) (lf 3293523) (lf 3293523))) (node (node (lf 12953329821) (lf 109956263641132) (lf 12953329821) (lf 12953329821)) (node (lf 50033081294923) (lf 108858027065380) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727329169461) (lf 891789697939456012) (lf 68727329169461) (lf 68727329169461)) (node (lf 3416479) (lf 7248609368) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926016521) (lf 136347495333904) (lf 40134926016521) (lf 40134926016521)) (node (lf 91277957943849737030778894) (lf 7896107289032050409536) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438020456222074355730) (lf 1004417079669555274) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 3162371) (lf 828755793682972708) (lf 3162371) (lf 3162371))) (node (node (lf 82814444134824463330082835) (lf 1134992876326453276) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515577) (lf 7896161339924160348238) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 891789696731021320) (lf 68725987057749) (lf 68725987057749)) (node (lf 3424567) (lf 91267250585638) (lf 3424567) (lf 3424567))) (node (node (lf 85835946946058649289785356) (lf 837765192095219756) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 1004413776973873164) (lf 1564859) (lf 1564859)) (node (lf 13282196226605859799080) (lf 6980042760) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3293533) (lf 101162855104568) (lf 3293533) (lf 3293533))) (node (node (lf 30239724216359) (lf 1080977167783411756) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162635) (lf 12818677796) (lf 59928820162635) (lf 59928820162635)) (node (lf 70926621122649) (lf 891794094777729044) (lf 70926621122649) (lf 70926621122649)) (lf 105557411594275))) (node (node (node (lf 11476787339) (lf 1008916274136809488) (lf 11476787339) (lf 11476787339)) (node (lf 7583686673) (lf 9150548936441364922432) (lf 7583686673) (lf 7583686673)) (node (lf 51133264076821) (lf 114355585351760) (lf 51133264076821) (lf 51133264076821)) (node (lf 3178765) (lf 97864319909924) (lf 3178765) (lf 3178765))) (node (node (lf 10182981059645553156114) (lf 92364077367336) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1531963) (lf 8855419057754612645974) (lf 1531963) (lf 1531963)) (node (lf 139103053766813) (lf 81371108376584) (lf 139103053766813) (lf 139103053766813)) (node (lf 3162439) (lf 936842188766707754) (lf 3162439) (lf 3162439))) (node (node (lf 121506572181645) (lf 5100699692) (lf 121506572181645) (lf 121506572181645)) (node (lf 1646725) (lf 122605478903828) (lf 1646725) (lf 1646725)) (node (lf 1957999) (lf 666609718449569804) (lf 1957999) (lf 1957999)) (node (lf 3211625) (lf 909835983359918150) (lf 3211625) (lf 3211625))) (node (node (lf 57727112241161) (lf 1135030259721961516) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967755) (lf 909832139498405930) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389615731) (lf 801722103438393364) (lf 8389615731) (lf 8389615731)) (lf 783712100156669968)))) (node (node (node (node (lf 1138821) (lf 105557411594256) (lf 1138821) (lf 1138821)) (node (lf 102816082649227) (lf 954868679756480564) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535388905489) (lf 97864320278578) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980590812) (lf 909808495837659156) (lf 16980590812) (lf 16980590812))) (node (node (lf 10470137988) (lf 1117024657037197328) (lf 10470137988) (lf 10470137988)) (node (lf 102266796662930) (lf 9150566955237920948296) (lf 102266796662930) (lf 102266796662930)) (node (lf 66526426882121) (lf 120952655151192) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522845) (lf 108859436351524) (lf 3522845) (lf 3522845))) (node (node (lf 14429905047) (lf 9297942731852075089960) (lf 14429905047) (lf 14429905047)) (node (lf 33539064504349) (lf 108858027065352) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471083827036192) (lf 891806189405683720) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3490127) (lf 909824989048946738) (lf 3490127) (lf 3490127))) (node (node (lf 1826971) (lf 1080966172666970156) (lf 1826971) (lf 1826971)) (node (lf 57730333745223) (lf 122605479559188) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986913395) (lf 765688909715030028) (lf 7986913395) (lf 7986913395)) (node (lf 3252619) (lf 945870277937086544) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 95662612267024) (lf 1105927) (lf 1105927)) (node (lf 3020201997) (lf 7379562420672666271798) (lf 3020201997) (lf 3020201997)) (node (lf 1080987069898670280) (lf 122608834773062) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1958111) (lf 765703198936973348) (lf 1958111) (lf 1958111))) (node (node (lf 44531361882121) (lf 1080949679992504348) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337380) (lf 1008923970718318668) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675162) (lf 12818677864) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309867) (lf 7785480228) (lf 3309867) (lf 3309867))) (node (node (lf 10537361555) (lf 9150485872852442087464) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472891) (lf 7785406472) (lf 139101174472891) (lf 139101174472891)) (node (lf 6912794663) (lf 101162854842376) (lf 6912794663) (lf 6912794663)) (node (lf 3408215) (lf 97864320385074) (lf 3408215) (lf 3408215))) (node (node (lf 15101075617) (lf 981894675969933356) (lf 15101075617) (lf 15101075617)) (node (lf 50032947060747) (lf 122609103093796) (lf 50032947060747) (lf 50032947060747)) (node (lf 13724936103172250435636) (lf 945832894541742092) (lf 13724936103172250435636) (lf 13724936103172250435636)) (node (lf 3359103) (lf 7785513064) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740205152082650513412) (lf 927847081589604368) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664260774) (lf 9298059838636526469184) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119861130461395) (lf 122609103208522) (lf 119861130461395) (lf 119861130461395)) (node (lf 3252619) (lf 93464394285092) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 8265105201110486532124) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 8043744299713359953998) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057693) (lf 76973061799944) (lf 68725987057693) (lf 68725987057693)) (node (lf 3359035) (lf 801734199408476202) (lf 3359035) (lf 3359035))) (node (node (lf 85837127663780156267462668) (lf 927837185984806956) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575929) (lf 76972190007308) (lf 4362575929) (lf 4362575929)) (node (lf 7181262891) (lf 7248609288) (lf 7181262891) (lf 7181262891)) (node (lf 3408225) (lf 909830485801779260) (lf 3408225) (lf 3408225))) (node (node (lf 96218610196615) (lf 1080980466318344236) (lf 96218610196615) (lf 96218610196615)) (node (lf 59929625501773) (lf 7785406500) (lf 59929625501773) (lf 59929625501773)) (node (lf 66527500640313) (lf 81370840072212) (lf 66527500640313) (lf 66527500640313)) (lf 131948911886371))) (node (node (node (lf 7453250302387237781643) (lf 117653516156944) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362444817) (lf 9298239982621621616704) (lf 4362444817) (lf 4362444817)) (node (lf 14832804051) (lf 114356189388880) (lf 14832804051) (lf 14832804051)) (node (lf 3375377) (lf 936849882931986468) (lf 3375377) (lf 3375377))) (node (node (lf 10537312403) (lf 981877083783659560) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 8855446081551400173658) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1135030266232520916) (lf 97859890610184) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3293511) (lf 828760194950823986) (lf 3293511) (lf 3293511))) (node (node (lf 8117288054694580748428) (lf 123151745187884) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 47834058006599) (lf 1004400583371014164) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194287) (lf 828739301008506892) (lf 16175194287) (lf 16175194287)) (node (lf 3342697) (lf 945864780378947654) (lf 3342697) (lf 3342697))) (node (node (lf 31338833158153) (lf 864786790262145070) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297806) (lf 105014769811498) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255332443) (lf 801722105317441556) (lf 8255332443) (lf 8255332443)) (lf 92362466721808)))) (node (node (node (node (lf 1204363) (lf 116553870049296) (lf 1204363) (lf 1204363)) (node (lf 102266259726474) (lf 1135012667535654964) (lf 102266259726474) (lf 102266259726474)) (node (lf 62128917192777) (lf 936852082962071612) (lf 62128917192777) (lf 62128917192777)) (node (lf 1056891) (lf 936830093333495828) (lf 1056891) (lf 1056891))) (node (node (lf 5301723147) (lf 6862945485923151052828) (lf 5301723147) (lf 5301723147)) (node (lf 64325524299827) (lf 954876376337989708) (lf 64325524299827) (lf 64325524299827)) (node (lf 103972048137830297584173128) (lf 14966128728) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3522847) (lf 111058459639844) (lf 3522847) (lf 3522847))) (node (node (lf 101165808402580) (lf 1080956277062271016) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738221977645) (lf 114355585286152) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709957996704) (lf 93466273333256) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244369) (lf 936846586007912498) (lf 3244369) (lf 3244369))) (node (node (lf 8191210140627507527822) (lf 105558217064492) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933703852041) (lf 105014769303588) (lf 48933703852041) (lf 48933703852041)) (node (lf 7718199347) (lf 801717707270930444) (lf 7718199347) (lf 7718199347)) (node (lf 3449251) (lf 114356457898064) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79187223900077411688054791) (lf 981880382318559248) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 7315234829) (lf 9150485880549023481910) (lf 7315234829) (lf 7315234829)) (node (lf 131956429430984) (lf 108864469794886) (lf 131956429430984) (lf 131956429430984)) (node (lf 8658067569) (lf 909818389160312868) (lf 8658067569) (lf 8658067569))) (node (node (lf 82209907356971112272592904) (lf 900805692481929244) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407855654) (lf 1008926169741606988) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555817037) (lf 7785480287) (lf 53332555817037) (lf 53332555817037)) (node (lf 3244337) (lf 801732000922091558) (lf 3244337) (lf 3244337))) (node (node (lf 12550627475) (lf 1080956277062467624) (lf 12550627475) (lf 12550627475)) (node (lf 138551351550138) (lf 122604942032908) (lf 138551351550138) (lf 138551351550138)) (node (lf 66528037642313) (lf 108858631045128) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277145) (lf 909828285704781880) (lf 3277145) (lf 3277145))) (node (node (lf 417827) (lf 113254932774956) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 122609640030244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 76973062422540) (lf 8121147447) (lf 8121147447)) (lf 3473791))) (node (node (node (lf 2885787659) (lf 1008911876090232848) (lf 2885787659) (lf 2885787659)) (node (lf 4362461229) (lf 8855365002464456196160) (lf 4362461229) (lf 4362461229)) (node (lf 119861130453138) (lf 111057654505546) (lf 119861130453138) (lf 119861130453138)) (node (lf 3318163) (lf 891810587452260388) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 9150666010240467468316) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719529) (lf 8855446074954330406990) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725718491165) (lf 765693303332175880) (lf 68725718491165) (lf 68725718491165)) (node (lf 3277117) (lf 846770195413827626) (lf 3277117) (lf 3277117))) (node (node (lf 103914386186381) (lf 1008901980485435436) (lf 103914386186381) (lf 103914386186381)) (node (lf 869299194305118368) (lf 76972793782284) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 68726792478765) (lf 6272559594774731063308) (lf 68726792478765) (lf 68726792478765)) (node (lf 3514795) (lf 103361073053756) (lf 3514795) (lf 3514795))) (node (node (lf 100066833784966) (lf 1008923970718318636) (lf 100066833784966) (lf 100066833784966)) (node (lf 12249052440094493458444) (lf 105014501244966) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 113643491687329514818043960) (lf 747678909788897300) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 900825483422752832))) (node (node (node (lf 42333143932939) (lf 954876376337989648) (lf 42333143932939) (lf 42333143932939)) (node (lf 7583834153) (lf 981894675969966152) (lf 7583834153) (lf 7583834153)) (node (lf 1761367) (lf 115455096979538) (lf 1761367) (lf 1761367)) (node (lf 3391763) (lf 101162854842404) (lf 3391763) (lf 3391763))) (node (node (lf 14295408773) (lf 1134999473395957800) (lf 14295408773) (lf 14295408773)) (node (lf 138001394393267) (lf 9150666047623862812768) (lf 138001394393267) (lf 138001394393267)) (node (lf 778331) (lf 111055640756232) (lf 778331) (lf 778331)) (node (lf 3162443) (lf 846774594265645106) (lf 3162443) (lf 3162443))) (node (node (lf 221207) (lf 837769590141796396) (lf 221207) (lf 221207)) (node (lf 98531217821735768226848834) (lf 1004413777510744084) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129856946281) (lf 76971719819276) (lf 62129856946281) (lf 62129856946281)) (node (lf 3260781) (lf 108858899759174) (lf 3260781) (lf 3260781))) (node (node (lf 7046766601) (lf 864786791067549742) (lf 7046766601) (lf 7046766601)) (node (lf 44535523156041) (lf 846774592856358962) (lf 44535523156041) (lf 44535523156041)) (node (lf 16846119099) (lf 7674692292762348781588) (lf 16846119099) (lf 16846119099)) (lf 900812289282998288))))))
set_option maxRecDepth 524288 in
private def p22424 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14a233fc7690a51061e34e81868ccb1a7c0c346618d32061a067c67f019d00fe332803e80271984009465d8cba004a32cc6590025194e32980128c9f193c00942f7868e0bda17cc34705f112ae27f84aa890b140424244878a02121a1f5c50307d50ef61b383bc87730d9c1dc444d86d21132289c4fd0a25144627e8510a0e706ac83944358a0a10d2824c509209141661a79058a06b06a481a50458aae41127a5c1b11e953d361a38f4c9e870d947a14fcf89de3f3a12bc35304ad0fee28583fa896b141c25a43f58a160fd21fcc50b07f10c361a7830c860f0d3c1834305869e0c12246c5090919122e284848a859b0d441664fcb869e3f2a244c50909110d761a6835c8a37141428d44b78a0e12da25cc5070971146628285188a3b141428e5039835e40e27f9c5091fe524864bd892104e6213a841c0d702011a6e34d818681a3035c0689049204d1a263a9868901e14206088811c8d9f1e7c367507f8aee164283ec1ad023941ee0d78360a0f306cc1b05077a0821e4a1c8c049072141d605380a3004141ce27e864d0a2541c6278851aa0471064811506f84e609d443044d18c8e12642689067034a1d840a986978dda1a5a836d06d0fe609e4404506d84ee0a0c47d506b826a17e422184aa8a2f13f428b50698eb21e763cf879ca0cf13f40d284d10a2536e66dc8d6f08ce3702832c62b0c2d418e0da811ea0c3038422d505f8a0a417a184c34f0611417e0da851a8d731b8435c505d81ae1172146c1bf0519416e06b845aa0b317f418450578a5e00ec82ac54d00ae414e3ba866b8ea619aa828c52903a6198c3b5430b869e0c2a827c0750439413627a843ea06318f42d5860e84b70d4c12d420f837a017c107451f837a017c10a4435886a147a32fc23300be0f5432f466f8aaa06f402f9031042a1ad4337504b9a2607b46ab50498222122a32fc3670aae197c82250478312064c08e5045837a019410a5043819200bc15a846b0cb63fd2820c7530d111a2e370868aa07f03ac0a9503d8932144a1afc34d036e0d7a81dc1b706c140e619d8360a06f190c1ac503589fa192c2128514a06700a432b503180be4062817c6b50d4140b62ce8471018e03c414686c10d0140ae23880f0a053019410946c18f4e1b02092c505036e147a090c1210316049222fc0e108bd0b061a482c0a04f010c0558390a04b01b41e25023884a103443a46bb8f721aea810c4fd0a2a0544347c757012f1ebc34740938126005c04b501f80da0f1a1b1c34d06c5407609784ac87ef142c05583f6a02b01b41e450018dd21d763af875c9e9f043c0d982e102453d362fc813505ed3d2e28284f30a353d260db83629e8f03841494f438a6e00f41c24f3f83ce39e60e38d3380aa1df635186698f5219a2259c4b31e95195e0dc82b10486072a32ac031011d194600d808e8a77052427d44b39a6639e40fd86551e9a08e40e386a50cae1df435086510ec612cc79f8553037217b47a782090b0e23f42b385a90b4623cc80a836b0a7623b279dc4a70c0613ea76dc03102da025a6d0c0310fd305bc04b46ef82e6025232ac0291cf112ce76d8f4f0caa0d941b48f3b1e8e3d341e483c7095e12cc1f68f491e8618241eb86170fd1195676d8d331cf23d341e386551b4200cc76d80908cab0f940fd8245038e1a8435186510caa1bbc38e90011e8610ae1d083db0855400680083ed07363cea7ffd0090d4910ae05b858508553fee0fd81c69db734cc0368da1004a01d476d8fff037a017400f801b1e9e39e47a681fb0aaa071c35086a50ca2195c3b186710efa40647a1901b1e9240747a383690b3614a42978f3b07523fea80ec4771ff9406e30483dd0ad5406601283db016e022a80bc1f50442071a80ac3670aa614a2809c60908e616d2808c1b9005a09140e5500f8aa615a2806c1b9056208a40e5500b8366047a804c7970ef9401e15890058c1616d2801c1f5038d40061f283ed1e7614bc01d83829fff08cc7a64ffd895e11727fdc3ed07193fe62ff82949fef11ac06480f29feb0ad40e54ff38b8e045c2454ff186d2166c064844c8cf31eb43d786789fdf03cc7f6c6a70d0f1e0c343465b8d4e196c34380f09fd73fac11c823719ad3fae665823f1a113fa6282851e80070f3c0014fe382363f6608c819e8d6701d41e340d38a42152a068c0d301a2067a356cfe30d590fde2bc83f684b30d4c12c40098a1615e41fd40038012000c7ec46638cc61aca37bc7530ded1bfe3d386fe9fcf19443774fe58dde3f8e3d3876c8d6b1e9c35a47018de21c02003c007000615541094fe18222067a396c65b0e593f7e00480011fbb14bc1c1476f8caa1dba7edc54d0a4616c2378c6550de13f662a983ba8e0f1c0c3cb872a8cbf0eec32f86b68d5f1ea4357425586a6095232fc65f0e0d3f5e3d386ac9fab14c42a64fd38eb619ee3c3867a9fa30434085802086c30d341b04fcf8bf604f425b4fcd8092077a7e5c335035e0d827e4c0d505253f1e11c82370442365a7e2ceaf047e35fa7e1ceb9047e36127e0c1ad1f7f043c09141c78372071a54cca991f7e3f04540842510cd3f0620f840915492a6654c8ac710f610845414a99882e2a6420d8870882f104c20b83ff11053efe20a841908062a1a7dec041008a067a57ccaf90932124c5764af995f2123c5784fbb806204027dcc1ab06b1) (q (ReplayFast.packedGroup 6 0xb4416087970d961b8a86ac5bf05120b4c15f4573814215ca869c6310b21434632387b8a19f13042f98641034a426c19790c2a18b06a404e90cf0a2d42ee01481f7055642e602b90b58efa0722858c1450bfe12da0aac641218904ae03f812b02a9422609685f505ed416621d8fe8a07f06a42108516a043170408482c29f8b0cc418e89969ecb1b3c36d4f498db21daa6d2c6ab0d3134d6810861299f333e40ff81f31cf533e669a81f519f1189e3ac875b0f3a1e142f086270b1d1d8636a876095ff08fc11c8d80959b3ad411b8dc485f304b418e85f505f128767e28239046e36fa06fc5bd0bb9036e06f80db033d194600a865091bf0d3c09d819e871302a42ba838891bb04ec18543f98af202ac1fc48ad821242e217cc6d705f121a6200841b082621a244ac13b20b1096e09784c7207d061e08485c1030e1b4c16041d9814e076412d47f181f203fc010448b88a2122a347c03903a519862bc90ba8c231a3c44a87f10c222b342b08335207618fc427827b0cc2134c81a8a1d0eae17cc3c586130b5e27644f484ed1ec918465668561109e09ec30884d309b227b47a589d88c2309ec1a6863f115a3d244cc90c70bea0b7c308898f0f560a2436b8f4d211227a2456c27b133227b42fa8a1c912b29d44f882730f6a251a347c68f10fb218c53a87f184f626aa347c84f069a237c34787f1112a2bfc7a447f18fe221f426f85610c7e06944568757012e1e2c30988dd15ff0b9c40582751051237643e87f1012620a40438159055a3692456c1a50832426a347c8df069a213c3478f4905ce431a347c8ad11ba2bfc56685610106068431f827b0cc240d450e868f0eb21d5c311817f0d9e025c3c581590c26263c15682a5058122b613d88ac95ff42d48634acd84f6272246ecacd11ba137c5644acd89ae134c46648df869a213c44b88df15fe3d244f882732161237e44b88df159a137c04181a10836190484d8757012e1e2c0ac809313e215941398613128e0ab41738da4a19f0fa4866c7150eb5432e1448f4ca19303541474117822e1232863c28104f623f2862c5132187408430750c18daa1e2285fd0210a2942f683a825aa17702ac12d50b98b820b0285bc3f7209e04a2091c123024203fc7e847398e721c4a332c6650e3142d616f83628d2f1a5c0aa466184f627b2166c3470dae198417b8103050e0b32859c76f0d3d42c61738946a06f11447f94129815640da073c0e7025142be0d88434a15b04f4274817887130e241fc50ab85c20d7a09bc13702720082854c1110919429e3a38710a14b19d43c050a3875e15ce2b983e8a143153484fc76f0d454276374875d0a2d426e26b86410a293f862848fe0a1331e2c372509781f603dc01047398e72121a844c4e90a35026604c8181211140a62289048943b192c814903492f700cc1b94921843a0952427c84f12f6248413b87b514394256273851a895b17e41d784aca12702841f550918976417a3dac1b30f6904a609481528f6b0b9c1b146978d2e1ed2847c2451b21364e6c982451de106360c68199023942360d88fe8a11715c41f4468f834a1a3a1fac38707e9422617c820b04b1421e33e86e8a10b13d481e468fa06a1a3c0aa5071822241be072811ca0d7400428a411f821e047a82bc06d0129410e0aa868f0a2940f60d8851a874b0ddc1d244ab888612aa33bc70f0ced40de2bc8258a05b1c3c1f546938cf61a4a815c0fd023940a630890218f161d5a80ec34d1e913fd635c86989fbb197433f4fb983660d8a79fc1870ed11f0e2ba85928f83038414a47bf8f16184a068c35301a11ef61cd90568f7706fc81647b9834a40823dbc0291e7d1ebe013902a8f5b191c81e47a98a0a41c23d3c27120dd1e7e27f906a8cdf08cc3374797868a40da3c8c1b920851e1e2ab90288ebf13fc80e475386ca3f72399c02f1fe9070e0dc81c2842306f41084215837a0852109c1bd04250efe1b383be8a2b13f428a437f86ca0dfa1c2c36507090b0e1a482c283a706ec0e941d1837607421ddc36707750afe1a482be85eb0d1c17a424f8696093a0e4c1b9039107160dc81c4839706e40e546ed868a3ee21acc34506b1112e1b4844a87030d941c0438386ca0e0a223c369088d113e1b4844e88930da422444ad89fe12b21f4c50307d1199637686648dd71bb437546dd8dda1b7236ac6ed0da9061e3af81868e2f1d7c39946958ebe1a52386c75f0e191bf63af87168cfb1d7c33e46e18ebe1bf2009c6e100251aae37086aa8ceb1b8433a466d8dc219b232ec7530cb91d3e3a9874e8e831d4c3a047238ea61c8a339c7530ce51cbe3a9872e807f1e1c01f47858f0e1e1238ac7870e291d8e3cf87628d8f1e7c36347398f3e1ce2067c7af019d1e2e3d787ac8e8f1ebc3a3470b8f5e1c2a36cc7af0db11b163d786c48ecb1ee43b246618f7219823a2c7b90e891cd63dc87348e1f1ee438746d78f721b5a365c7b90d951e0e3c187908e9b1e0c3a6473f8f061cfa36fc7830dbd1d2e3cb874a8e3f1e5c38f47038f2e1c0a35fc7970d7d19c63cb86708e7b1ea439e471d8f521c7235ec7a90d791a763d3869c8c9f1e9c32747278f4e1c9a314c7bf0c511e263e186288ed71eec31447698f8218a23b3c7bd0c511d963db86288b431e2c2d047638f121682294c7670a511a7e3b285288d3b1d8c29446998ed6) (ReplayFast.packedGroup 6 0x367a329c52f07361532153c0c91b0a07ec87d8da71b922f7c0fd82af05260a546d682bd058a0bec6c58d990a6200e411681d317e6071a079c0c9004600641b480f31d72356c0dc81fb21f63d4c1538f3710960abc14982951ed60af416282fb1da23bd4298803900be074c357865290972f7c75c42a783f6008c88240f3804600641538d0b181a032468590110d5241040798a270106212a606c24505420abc6978d3b18660a5468a82ef05f607a46068d1e98670aa414982c51a6d19be337837e854f03240118019002e00541b4865f054e06e412281fb038e1a8435490410cd619cc61f8c331f360e8c53d805b010603b261fc06107aa193c045804d14f530ce4d983a307363e34616cbf91ef50a9e32f80c91d620a9c75383a307aa3a7c1e483c717f2129c1f28e97090200ec382c7530cdf443422442a78cbe3a9c064836914f61f9c1cd8e97071a0e3c1f683e508fe3a7c030855307761c24382868b00261cb401c844b1c9603c42cf82a71cdd197e1ed83a114f50a9e1f28293052a0b141778e7f054e3a2c17d8e5d0cde197c75383ed1d3d30561ea83ba98230b141494c0987361d4a603c023003200546048c071f620324011859b1f5e3ab46de81b9048a0ad46088733089a1aa435384a720821e0c7fb85b52026052430184fb1f55304615a8bd597aa1cc2604ce311c66375c6768d6b181211fc1c78e0d0902389a604ce2718120e3c54483991c1930362aa81c7205e147a604c59b08823fcc60690110d421c9c22580cd181130361518c09852637ca603c441180e0e3c23f8ff3182230346048fb6982330246e34c0d8192302475b8c0d0cb7196c8084c0d85420a4c79a4c098192166c22587310d1603c415282b5052639aa603cc071b623a4c7bf8f81048a1e42603c0c90902301c1cc8d571ab2341c66a859b0372091422591010e65301e24084411512300e088848897fb119c2328e3297f30fb41c6801b078d2fde0188bad975a04025f9c6af0d452fbe257905c97db03342cf844c8f4b1bac3d24bd58d1603c25e7c6890f252f0600c801f01212eee00c8bad803e023a5d2c46b0b3640125cfc245038d2e262aa901a966b3ffc2b44b3187361ef2596c52f0b0a0e542a54b1580aa414c2a547018b1a152a001c3e700061c047ef4a0984c209dc5044b118a5e152a587c26f0ad119fe37b867e9617155c7fa9044952701fc3274a8791c609ac4754a49805e07dc85c47e5816a01522aec55d0d391ef601d80568c6b0f943a943518076442a10fc03b180d066e2c3854a831f2c2c87f834f06a20d4c0ed81e103c600dc00d801d043e0a5c3f2818f07260dac0cd8c47197a30545ea8cc317fa0d9429781bf0052155411681c70d423f9c34e83850b3e11fc22d8c9083370e4c1a78351052e0d4c10f819b18062e946068bed18220d9429781b90052155411681c70d423f9c34e83850b362a1a0cdc393069e0d4414b819b0c6a06fc2ce8a93091a116c58787bd175a119461647bd8ba20d3c1a9821f0a5e1ef42a68b9f14921db2587c59d187e2f2c64380290546120423280cd03922c16880844a952730cc64d83650b3a06fc1c9834f06a6087c2978a931fce1a74524875317f20f942a983c717dd2a4e3508bc1150b00a415181c8949314bc1b28a84831f2c2c87f835306a2076c0f181e1069e006c10f801d052e1f9401b801506e6063c64d8c33069e0d4c10f8bf317820e6c0148ca5037a14bc1b28a4918120a8c0e486a1150b3f9c34e87530aae15541f283c718c529262ce8c088fcb2cd45988b15165a2c145878b110aaa0d9429781b9045a1674151869d0d4207120c7c34f06a6087c0f190ff031e2cd45988b15165a2c145878b110aaa0d9429783970ba206e42ce90b30a99063e87f8a850c6a066c2468461069e0d4c10f81e3175a0e640c787e50a5e17445ea8cc317fa00a42c39017213e152a3f2cbcb196e2fdc014822d0517442c0e3418f873218d42f2834f0336063c1a88a930fca292451f84810516321c23d811c85170e641b2834f06a6087c297854d0eda3f9c3a983e5078e2e2460a8cc317fa0a2c5d9c5550d392e261cc852f0a9a1dcc3c187bd17762ecc5e78ba508f611dc1e8910317111ef601487bc975b30fc5d68c03188e00a42ce82a30ba216cc5f4cb9903912a1631a85e5033612348888be9187e311c1d185d115092fa60c7839914fa2a145f4849508fa146c54051118c6a179459a8b15165a17441cb8a84a21f41dc3d75103854a440a886c72d0de9428685081c8a2171df402b51098efa071a883c5d10f79441606382a117bd440e2ce90eea2031cbc3544c078cce015a543c47f08b6301a437c65d0d5121a64348417150e101443750ff86a20d4c87ec04903c143ee01782a917bd43e600d81e0a1ef0fb435950f58a5e0dfa879c4af202943c6030808ca1df174423885b2a1db40242b350eb90c6098450550e98b0e15a2873c5871099439617585eaa1c705bc82b46718ce21a92870c16f1f752c2e1038b0aa1bf0e6c297803b070943760178bde97cb167c066844a97bf196c0e44bdb839616cc5ccc7830d4d2c2e5858be5173200a45ef834d17b60d4c1d181fb0392246c48086a90cd609ac02d4be98336063c08e4bdba1ba2f6c5cc82a317d143761a783510521436e1918796a1b30d1c2fa8764a1af0c4c08485c10512))) (q (ReplayFast.packedGroup 6 0x11946ea408d87aa154c03081fb048a071c35086a90d4a1bfc3399009054e0ef480c808d0ad215ac1f284a7098a05242be8603087613ec70e40f39ade11946b4407f8046006400b801506d21104603807f01e6052c6b68d5d1ade06e42cd81bb0d421a9c35a8fe70e4e1e0c8038d6304720dec6b385530d3a14bc6b2838f08fe11146b083b51abe41147f982ef052d0ed600c82fb1fe60a5a1bdc3c9078e129c1f284470fc611fc1c78d64837707ec32b8a85038e358c6b0822d06f6357a0a5c369029638d46ec859b037207ec0dd8e0f073600ec53d83b50cce1a8402a8085038d0ed62978fe70d3a1f8c1d883e5078e385a0ddc1fb0b360e3c23f84451bea0eec1da86a11c2e1c9c0dd83c8888b07ec2cd80cd160a2a121dac1fb0372166c1b483bb0d421a9c3938783088a111c1da869d0a62377428f82ab05260b146fc451f8b661744714444594f60e8c71443bb838e09041158e051bca0dee17d82948297197c0a5837b1bb6374c1dd8dcf17f237441ea8a7b074637521ddc59b073629ec1ea8dd107920f1c25383e50fc61bd43968447090237521bdc65f03f609140e386a11fce0dec71183bb1c320f1c1f683e50fc638421ddc1fb048a071c35290090d5219cc35086ff03720da4030855307aa30fc294844507790dee0fd8245038e1a8c3b786a520121a840dc83690b360dec294851f077514a62a983d50d3a15a429c8a7a87771104704838f1fe60a4a1bdc59b03f609140e386a90cd61a843938fe707920f1c25383e5089a111c006847f071e30243f283a31c15052e0a586a106f607ec5cf437b8cbe376c6e98dcb0b3603341bd8dd107920f1c1f684a707ca373c5f6852f073600ec39486f107050dee030855307aa29ec1cd8dcf071a0e3c1f2847f07761c1c225414b86d21c9c0a58ddb1b96166c0df80cd17da112c253847f07920e3c6e88dcf00c200ec327414b8e4e0da40dc81fb048a071c3548673029637dc0668bed187e129c1e48e18829709140fd81c70d461dbc0dc86ff0cbe0da42cd814b054637ac1bd8de70a3f14bc1cd869d14f6156c2a5437b871a2fe41f28de9054f01842a98c148297166c12281fb038e1a9c3c186a90ce606e42d985d1029637ba0ddc4a7088d052e3938369019a2fb461f84a70792384a079c36919de336c6788cc9048a166c07990110d421aa435386b50e4e19cc3c185b5200e180c3048ce519d6052c6708bed094e0f2427d8ce7029201841ea808c82970a5417782fb0a3e337a079c1b905460ac41558ce119ca338c1498295058a0bbc17d8cdd19be14c42aa8ff50a3d01fe0118019002e005406480f30b3601fc0dd8d091996052c67d82a70e621c9c35c878d06f60a9467b829505de0bec28f8cf486f7166c8778d02854f0da4225844d08fe129c1c783c919fa33fc29780610aa60f5453d87e706f63f720ddc59b01920da40dc82b50376335c153844b089a11fc253838f0792333c668852f0aa612a42948cd30f061a1c2da8ff70c0614ea153c2b503721cc439687270d561e340e487330b6a16cc29e855f0a5106ee15a81b90b3606ec39887270d161aac3c68ff703921ccc2d98545010e29ea0ddc1bb0b360324225847f071e35042408d5083770ad42cd80c920221a8435486a70e4e41043c1844d1fee16d48779013094e052430184fb1a9901fe2cd80c906d206ec153807f03720ad40fd81c90d421aa43538727208219cc3c1844d0f5e3fdc2da84a70292053430183c909f63eb47c48245187d01fe2cd80c906d2198c34c81bf054a1a3c820872f0f5e3fdc5ef839b007629ec03f865c8d33197c73186990e521cac37887030d5e0f5473083c707da0f9472f87e38a5e0e6c01d83828d5f197c7318a7b0736397c1c68bf907ca3984030855307751a66225844d08fe129c1c783c91cbe1abc730468f8f26289a331c59b019239b415286630f26212a331c0c920821ebc75742a7854e198c0f1820103de1a3c73e8b311c911a3e2cd80c902960a4c14a81ef04021a64347414b85662e940a5879320823fda347c3690fc61adc397844b089a11fc253838f07921a3a3f1cbf3058a33e234cc39b007629ec1ea869907920f1c25383e5089a44343a946999cea0b1471f4663854e166c0648369179e0acc1568293052a198c37c87310eee112c226847f094e0e3c1e4868f0a5e0e6c01d83830a961f8c53d83af0d32156c74e468f85de39cc7408e951d1a0b1417d83d51c7a394c3f3853104662c2a331c2ef057a1ae4331868f17e60b1473e8e710a3e0bec7274bf385de392428f8e3b05f638da28fc5550466147a5efc44b08fe0e3c7484bcf81922f3c1538a278b360324425d0ef17aa166c064844b089a11fc253838f07923abc74c8e910d5f0f541cd8a7a854f032415a81fb17bd06ee2cd80c906d21abc0dd884b03f6072435086a90d4e1c9c8208783089a1ebc7fb85b5094e052430184cb054d212e1b4859b0376212c5134b31858a077a513c59b01921cc4225847f071e35ec1cd8a2090970da42cd81bb01921a2c3d78d7e8d1f14c434741bb856a0acc1568293052a360c6bc8d77057a0b1417d8d711ae606ec29881ef0072155482846af8d5e0a9415a8d748d5f07fc2cd80c901e21a0434186870e4e19a4353844b039211fc1c78b311af50a9e27d8dba81e7008c00c80f31b0a33640fd82a7220a) (q (ReplayFast.packedGroup 6 0x2e3464c46b9805e0ad435c49418b3a0a3246ac2b5054a2e9a462c5090a0e13542618ab4897f14142848507118a235425f88d68def100c4a043d38fc61bdc3544395872a142428583d2872b2c341ca83a316590e5658683d9072a2aee014819b04721ddc3558ffa872b142428583948a7b035408043d98a6214bc586853d03f60f6229ec19d032241bc2978531160a0f640148abb0a6214bc1bd853d0e5e2b8458c85230ba208e40e386a70f062b6c57e847d10952ec60fd81c88cd319a43414b9d805e03c258cc52f0a622c14297853108ca11b458c8afd171b17fc3974b198a12142c5ee839118612c36284850b16320e445864a8583f62a1229ec5090a1614f25c4c06b01210f66284850b07b12dfe035821a969f05b47dd4b4d807242e25a1c1f509ed1c060fa870095eb2d0c1e58b4e95e306f45d94ae798ce12a464745598ab2151a570c5310a5e2cb256dc6090b612aee284850b0a6214bc1ca47b780721eda440c24504562fea1bdc7e706f61cbc23e8a9b0c5e18644404a9b8a0a141c54d4ab1805a08dc8014a9b82e213e2460c6ff054d0746298803903de0742445c5050a1610f21cacc4507222f9a001c395000517fe23c85fe87b314c429783d3973a0e445d8437b80f206440cb837b171a2dfc0bb83d3172e13dc2828633170e17942e88a9b119a130c564437b95b60f641bd83d3111618cc28385e511822aec55884a908c62b9a558cc9508da2ac255dc50515362b2407e84c311992a6e2838ac291830f4c2838c8109522b0a1bdcadb07b20f4c44584f706f623042e88c8109522a6c283862f01fa231c26b861715892a6e2828507157d23062828507195232542548abf0a12141c24a8ab486f71414284850706f632a464a846315c10dee27b862f0ba23204234837a87b313dc635850f07b2174462b450f8c6617921eccc6b1116314c23484f718ae222c62983d90a1e23041d18b1c918314142838a9715362a3426180fd1181143e28285090a0e0ea4615848115e22bd425f8aba87b3315c2828c4f07b2143c56446658cca0fa25a0c5050a1610e2596c5090a162f841c88c3695c312a4572849515c12c16284850b17d60e446254adb98b62c1427b8cb50c66222c64285e51932174456d83a316512b6e57e85090a162b6c2408c3b07222f8c594803903de415256dc5090a0e142c5788adb075e2aea582c02516512bf6284850b0a6214bc57dcbe3072230ea57cc0d505292ba6283850b20492b663ce8766944f3f9c393844b0892148c1d7837e8e0f00f429b83828d73166c3838ff68d5f41a42f044f78a0a141c3578a2709ee13e435c872e909718bc282850709ee212c27c4a278d5e23446458cc119761f9c630862f0a0e32b430b84690952182457446af91a2322c6608cbb0fce3184357862f0a0a18cc2838c9f0bca1cbc23e8cad0c2e12a43048afd092a2bea468c19d0322222c08e48b5945622d42618a28911711ec2ff488984662e22440c5050a0e13da1e5c5070a1601d41e5484b82e618623f3c5070a160f0a3f2c5090a0e117a3d6c2fb06791c1e83b85b48d7318bc0b886188d5f141428485070a161ae456c8aed0d5e2ada35cc19d03221ae408e85090a162a8438386d9193e1eb42ff8acf1916119466047ad81ca141c285850915ae12fc31980fd11a21794097808321a22b6a35cc5090a0e1ae455a872f0f5a2aa407e88c5098611f465647ad993e142431984990bca2aea397c19d0322047235cc19d03220474283850b0d5e1ae2383c50b0a12141c43b88810d5e222236cc5050a12142c36c888b10ee100444046d98a12142c36c840f08362a8236cc5050a12142c56c8405156d1ae664f85090a0e14145768ab50c66179457c8ae101fa11f446a84d519591abe1d783c318c11a662fc8f4921951a3e0d5864d0be6130419190db2132183a331c025016a08dc32fd10900b519761cd838b186d17fe28485070ad7035c22c455f856a072229ecb4d07222d0229dc5ff028a0c2a29cc1b305d20d8a294c049071d147e27e84cf0b521eb427dd0690bb9066e0ff819a896b0914399444f8db20bda222c44505460a9466d444599c20ad467b442b9fde40421f6d10d088d0dee22084bb06f50eee158824103950ed62e8849e86f712d425483d315550a5e2d881bb8ac2151a0a5cb2d011b427c0e34089806600d40118019002e00541b7837100fe0234233846b1aa6005400b80190046023423584411b72005400b801900460234233846b1d62005400b801900460234044846b08ce3eca044c015002e0064011808d08ce11ac7d881fb048a071c35086a91fce19ac339846b08ce052c1e383e50fc602d40dd80eb00a2002c04441bb816a30b42ca90e682973e3405a80f380c20f54045408d811a2ff4713408d811a33c42328ce8811b03cc04681bb0296376c70c81fb048a0f1c0e383e50d421aa47f387230fc638441f6842b1c45052e0a5829708ca384a14bc3c9078e07ec12281c70d423f9c1f287e3094e1c9c232859b052e113c23f838f1c150a5e0fd8245038e1a847f383e50fc611940078e0b03f609140e386a90ce640641f68e1a837738d46ec8e170b3607ec0dd83c9078e1a8435484a707ca3f9c393866b0fc6383c1c783ed08fe388422783a1016e003402a408d811a38d42328e28837707ec1dd8a851be902360468ddb0297) (ReplayFast.packedGroup 6 0x2541ab85871a0e39646c080b5004a301c029866b0d6d0d5e75a8d091b0628d4496426986ae09a4140880e822b0e341c5801b014e0454490830104a9347e67f82e71a3e33fa165c2cb03bd347e68f85871a0e0b846a0857903b6391c0f583569a8310ec37dcd410b161bea6a0ceb50b1a3a9269dc1ab199534de1f98049071902560af80949a3f3ad468481ff11da0e8c7574d15836a3fa267fccd3188e345468f858705d632ec1b58cff1d6d347e6238eb505d632ec75785d11d7134566568c47040e075c2bc838d19f233a42c5858708763a8a67fc5ad19a133a675a8ce91a1133e65ef88188df7161c7514487a15226921d2c377074a121c39a86fa99d70c0410e4ce987363a522fbc62d0bed339e31c863705260a4417e80d9033d338e02e83c68fb3431c41447d78c920d142c387d70fb215bc13581a712c20d642bc81d50dd21b8c4e7898d0dfa140c2df87710ec9337e0bf814e99b323ec413827d19b117de2d685ab13ae330c4f945518c7a27cc19d8092877b154404e80bf07d20fac1ea80610a5e15a43bc86ff0d3a17dc1de47718aa202742c380bd07d614bc1cd819b0eda1dc434e90090bde159a66ec8fb135209f44134cdb8f6a26a266ccfb9135132961b181af01251e8631685ab194a27ca102c2050f41334e408828312d5334640f82831345333e83990010dd9332e326909d0dd9332605c80bd19ad330e27886169983407c7c24cbd8af210f265dc9ab196f0a0c4144cb59f72311a4fac169012518464fa86111051276e4b989db0b562762656ccad04de09b440b4cad92a20a0c4074ca58c2e327e0b9809298a7314c14188110b5e207a629c96b0b5e268a51ac2810a8220a22ebc8e511fa1fcc2d58dc9016a356a1aec6310bc90d5e51a88e2860f07fc82541fd83fa0c1c1ab823d1d0d0d5e0fe830718a60d742eb89a91d0e0d5c73d46af893a1abc28b45d79d0e314c1ae862d1cf60d5c2eb86191359175e73d835706ba175a64dc67301e5326614087ec9917322c40d4c538c5a1864743823d18a627cc3058eb698a718b430c8e8718a60b9c31686191d0e08f475b860b133517862df85e098a708f46309079047a314c2f34c91a0f6024a495c27704e624aa645c283133d318e20789ce98a715846294c47988e205c13f87f298a7267c13f88ee988f0a0414188ea97ef41a428b499b935a22de141882a8f0b158447745e791fe0a0441545d78ac2267a2c7c94b06462592183c1fd1d6908163c2858e83fb175c18388b7044e08f42c386310bce08ec7458e711ca201ac2e981fd0436251c129820493230c8c4f9491b904e23761358960916f161c1ae89a90c5a18c430c85e713e627c445b83570c1639fa45bc58712f216ac16c8f388baf23742eb45eb93ee0cb450645d7860e0d743188e891cfa0d5c2f58eaf0bae26aa18ec31d06460c444cd431d93220c644d64307916e0c74183823d044e08ec5fb8e50860f161c183862d0c621864623891a97ef01ac10d8a7784a6081a18ec31d11bb22dc744823b0446396c58688dd040d0c1e10382c58c5a0c1c1628293003a04fc0f08253061525260b78bf691c325e453b8996863b22dc1038eb90c5a18647448d09063a0c1c46e82c51f92360c6ec80b50566204218ece89063a0a7c1598e6d15f2376246ec62d0066318c18588dd0286025218ec97d12d20c4c18e896b20f6229245bc8b70b0e23840f681ff129208f41138e3b189639424a4c94919f529de18b831118a622aa4a4c62d0c3227cc3058d0a92373a2c2f28e850ba227c2470c62d0c32246a45bc8e10c5a252430c88b71d112526316861914ee3a22496c0b50fe5246e47d893f0aca25221f7c3ef203d22de45b8279191641ec496832d123529de47f88e506460cbc475907b113128d613787f2943716bc4bc48e183fe342245bc8e1065a0c9c19888b720f6286a470ca3506560c7c470907b14ed31866238c6113e508ee648823d0476360a648cd79047e3a22645c27b101a0cc43f54941818e2502631c25316fd31864bc8323065e26a47e588aa988f27cc4cb8c470626314e83d89a89897094c0ee801b04350c1e31683070612094c039821a988f22ac7e289f2885700b4215465b805a196a585c3671615061e28081868cc707cc3314ba585662e9228fc63d0a3d292620790c485530aa45244acd95fe2b323ddc2a50f752e7e0168b9e896b06e425a4c3f8142428a256c1350959301e1198c06987700a47fd4c33863a4222618c1b1215930b60d2909a8f0f06f43c3473383721cca376c64d0dd90e2621883889857141c7e74c15880a02740d38797210e02fa606c03320ad30262c388fa8d7311ac35c4c0780be155410945c7895e0f2208bc5c7022d147e24c851e97fb16fc1604bfb80d6019c12c4bf38a2a43341f54beb844e02440358e5697cf04f425b4be3836214725f0c1ad2055045631c86310a12045424684218086067a20bc417084221e42058aa488431084203887497bf09ec141899c97bb2f7415082b51e412f7671182a31bd52f3e5e782a3054238425e7cde7056a3c2a5d9cbb31e6a0ad46f94bb385460a847194ba79f7a077a06fc49501bd2e363a5872a85730a2415c4b19836e146a586c06b04392c16316861695fb04b418b8647034a130c28987590eaa1d5c3ce86d7012e178c7a682a502a5037e32380de95c3)))) (q (q (ReplayFast.packedGroup 6 0xfac081855113c1061e83c81a1013a15bc318840f0a720b844f8898d0c8e0d242df87a113e60cdc4cb812d051243540c386d313c21bf4088855107d5179e1348579139e140c0f289430ade3f2c81c899713e621341a385f50a720b844f8898d0c7a18420d7c21d04d215e44a181af1f720a0413a81f503ca20744088a0903e214e417081b30fb2204c1b086450b7e0c3c2f388250ec21e142ed47618f461e6434a86cb057e0b0c150817d02fe054c25d8b188bcf16fc322862d034a10343d085e7066e185c40a84bb21aa1d8428a47a18b5630b483485da8f0b16ac2d685e71986207a0d7c21d04ea09a42bc8281103a140c0f289430ade3f2c81c81af102a179c1b188110bea18fc1a3853905c21f6440986118b7e430486a45d789a623ba10ec943043a3ee2112c08311dd08763d0891f043a089447d421d84723f1c11b821d05f637241518d9c844b184450487a1123e250c18782690af218b43f98a7503420b8447385d70bce0cdc30b88e9052212ec096822502a61a3404b86d70eae432c81a88f709ce23e2112c0e501d62f7411288f28baf250c29c87850bad18463d08943066a247c10e88fb04d215e44a187a1066a247c10e88f10a060cec1ad830f059e0d542b785e70a720b845f58610843b08e47e38237043a372400f82a3052a367248fca6d123d1e8683c89428aa30dd424640a39286329404a80a303e607940fa8a3512860c3c1678079192221340e08cbd11560ba44f885510f420b844c685bf1932176a65ec35b061e0d5419d82e90c221e846ac4c91814607cc0fa8a3504ea0a04648809299331e8c3cc86950d960afc16182a102fa337a648c81112860cec2f382e90fb216ac6ac4c4785123b5a358c7ab0c19028e1348a3512860d6c0518c47123e1ac447d40a38c7218dc0b686550232028c034819e8d6308e41108c91056a0a8477a86b11e6d324671a8de505462c3417d8df4988f024c5368a3512860cd40b68b0d188e08e41108de5056a3bd2623ca3512860cd419d8a6d059e09a42bc856f11e2179c281835d0fb20b845f5c5ab0c7e23a414888e70b7e0a2486c8f370f322a662c385da909b25e4139884c94eb1fcc20888f094db239413d87f6946b32444a14a09941209d464c4a098fd609ec44c42698df609a447d882704ce25824a1c6b7188e3372430c47921c109561c8902704a9080e13c827b10b1045613c827b10c5025608a809510c23ee4101493f901609ec4a34225998610f2101c6b704c6080c129822490c304546528115041224fa131c86104f209ec1318832927f1adc04a46ad92861ab44a2423f808a077a112c23f0449221674b8dcf054a397a421c4e51631202681e843c8f4f282413c827b10a51bee421827b04c609d43fa46b78d6e1e9c13c827b0ff91ab6200893e83bb01240ee42cb99e607b468341fd808a0b2a08ac1fd012a29b408a87b503fa02545368115040e1bec31888610af2075c12988050d5a202468a82eb112e0dac1d48887092642a4446480990e20e3467446ad812a07f45368115040e1bec4308579087a21842bc8a5f1a99045637d86b71012045458c8c9f1ac1045637d86b706b628d44218579110a092435b8125112604541c98d1f0d590456421857910e22a6408a4a6d83fa025465e87b503fa025465e820704ee1bec318886104a633d405e8cff1a120d7453a836f06d60ea45328beb092642a45364beb943a2fac7574d099abe294a65ec2730df618c435b88430af2250c65e843d1632327c5668a1d0bca3f0c2e88946997b09cc1308125128a103c7508d010d5a0e8c75148059d5e089c72b46fb8df6201410387b504c609ec13c883304a6342465e8c9f207a024a402c27504c609ec13c87fd0fea15e44018d651632200464f85631a12360c35980871d3a1fac1d784e91009359613d827504c61fd42bc843d0df5358656681ff1fd5357e69b8ce999ea33a41138e590736394a684cacd0b0e089672d82251b051ab66808ea31a9a39040ff853103a21ab42a54cf59a12089c67a423f847e089c6b94d5d888a342a6a6cea519fe08fc1298b7f1af904566808ea319fe0e6c62581151d1d297e52f8d41910a224c68fc40110f5297e13b8a5f081e29ca67fcea5044e395266cccd9110a0ffc43d4cd984ee102c52f4cc38c5a330a65ac5ab09f6145a51accbd1085244e2df851e827b051409e83409087244c404825d1085244e130827312250bf617e8294941321c413b8a5292571b1c34848619412218412f88428d6f24ac3d38808822b15e408a4095812a1adc1048cd8925b18f42d585dc92373ab40f68e428d6f025435b87b505d225e44f888fb104e24b44dd891b06d607fc4eb85ad1d6d24b62a2804f1a0d246e685836b0b5a275a35bc1fd012a26a435b82eb13e2246c490c2e3131a081c0e689a9059e18b40eb82531242069c41349218b7e26a43248979061e0d6437386e90d9e1a5415f90d5050e265c186813b0286051409f88ab13ce008412d837113ad1ade66e8095812a082465a409583fa33fc04a8d1e8d630bec586438b817a2074201881a86af23cc183c281103d0256173835b04d2092429c82e107261f6404a83070b0e341c72381eb11ca0dac75b85ad11e50c1e1c98eb51a1239241ab830703a200e4358866b00ae009c76d8dd8812b18e431b8c4b174e077c00a80370036) (q (ReplayFast.packedGroup 6 0x2402385c91704c22032375ceef04963b2235fc82504ce257a35ec81111ca099c4a5469991fa20a413389628d231fb413388a28cbf20ac13389648c9b191c2d5863e890b0424242463f89ae30b41978d348c5310f429645e786921a622adc4250ab515e6449827313d5156e206881c8aa31f6413a893e84232ecc10884f51d6d14b65ee8ea71ba60a9473141f183e2357228ec94704e6225a27ac2a5056a39aa25cc9770b5627ba211c5f315b10f861a485c1218240821c5c641099e144a0c4c189096d0d1639c83ea863b3d2417a4313802a0e32185c31f1a750b1626a82c485e71934162d06b0dd9094e325851684232ecc6eb420f979e22120d8c263195a209c46e89a882d342d4028415f8a5e4282051c7bf0dc90256014865e80ab0324225400b805230ec1cd803b1a65001e05180950016001c7e382070412094c131821b05be43e2003c0950146002c02a8827000e15e41074007812a028c0058055104e273c003831d0361001e04a80a303c6002c02a815f0726209c10381cd04120b3c2bd89cf04a607544c681690492001c5cf80b50d421a8c35a876f180e346c58883a91a2d001e04a80a3001601540af8209040e07342bd824903aa1ed44d481e30726209c16789cf04a626340b48007199a365461d8abb0d4a1a8c29090090ede159c2a7860306261f5a0d8c0950146002c02a815f0412081c0e6857b049207543da81e30726209c16789cf04a626340b481b1000e36420b4c09d049215bc18581c70d421a9435186b50d7e1dbc1428cc9042202d46ab81690a96017c290821284230d242818d971b8a1e1c2a5854f07d2148429686490e261c5410886cf0c520bcc15f415f812a028c005815f0af20b143da8262858b15e402a8827041f25841358cda82bf0254051800b0af6057c53b8fc682bf10ec04a80a30016015441389bb0af6028c0af820883632e7c05a86a11a321ad4603415f8f6a0b1202ac7b500aa3f1c53b826280ab078c65682490af206c40af8393040e094c6458403041e161c2ad838b0d421aa435a866b068a3bac6ca8d1b075200b405a805500763b8a1c5c1c7173e00a466a4345980e1e1c1098ce31b65083e65681e302be081c12981d50aa2073410482cf0726083c18581c70d5219ac02d8d571ab60d746a885d119750c2e014802d19ad083e1b58cd1195a15e40d882491916100c2b7809d06ba32ec32285bf06161a8435a820f1de63bd42e88ef0861707140e385ad005a3722107c3490a061e1c1f487130e221c54367870b0c520afc1f082f3041d0bc6141881a82bf32b42bc815f19f209240f1820704a60bc42c3843b1b6a3bac5cf902f180d0bc62bc820703ae0e3421d8d471f3e0e6c7b941b193420a0c40e400b81461ed400541699a3a094c689415f884626c420888188017057c00582630af202541108239046a028c10382531dc2024c64f816910123bb428e8a5e82bf002c04a80a304f6098c2bc827910ae088411c82350c5a081c1298ee10126407c42a8c9f02be3b9c1d784b910b9002e05185e700f2078c04a8209040e073418589a9104e09ac4b0857904a607544e782f1000e002c049843d138e407c0d8836b13ae146c84284e913e6279c50d83af1dd10c4e1878c608017273c1b589d7138e407c2028eeb1a323b947778c3b0aa6286c87686a4800f25842bc89cf13520824167839303c615541c585690ace0d1435086a90d6a19ac003821104260c4c005805718290d160e28345038d0e2e3bc87810d6a1aac00381c6868b00a41918c1485e3209c4d4826b12c215e44e782f11a3a02f47768093087a271c80f8ee7075e40f427489e685e3209c4d4826b12c215e44e7809d131a069c16783930ade0e2c1fe8093087a407c17881c7005200bc677816f20bd0bc628183450d421a8c35a876f0f0e3e441f4854b0a9e1c4c38c87150a4214b432486cf0dd618a410882bf05e20d621c5c9cf0c7e0c7620289c686170c742c381e3195a09242bc820704a60e2c0ea862d012610f482f8cd3193e05bc0b0830b05222eca18ec1e3195a09242bc820704a60e2c3168093087a417c6698c9f02c213d4279830b13360c746298f6a87171a441c5863f1dd90e2e2c6838b1aad1a462c585871a8a3bac01481c70d421ad43c3901f1f0518fe6a38f9f0052405c35086b50f0e33022f3c0950146179c34882210472098c2bc843b04c615e43d38cd90c7d1a462f382630f4e02541108239014609e413d857910ae102421d863f94ee3bb2308c1a9093a145c7e980be8bcf028c2f389a9104e09ac4b08209104e26ec2bc843b058b15e44e7840b12f20bac4f882e3131a248410382c5132e0a4447082891df1179e65685790876028c2f382068bef05cc58245e799f20d7465d853f195a15e42f384238846102440e45e78af2075c6a28f99071a0e647b8455193020a0c40942fd81ba0bf2222c6bd0d46071a10ec1a306521e5a0f8c44519e20a8469741af827a12e20abc15702f605620c3c5ab0c7e1a4434a879d0f6640c430986231531028e04a80a3043a07940c382391f8e08dc6258d88830f250c7dc81af104e09a42bc89cf043a07940fa81f11286179c455884d20f20c3c0c389eb0a720b844f8898d0bee16fc2a885db0c7a27cc19b89970522271c14480831b3d154604e856f0c621e8c3cc8c990dfa1b2c05c82c32042) (ReplayFast.packedGroup 6 0xf8a0acc57706f206cc1b0830f06c60b843da85750ade243448189170a0616fc31e85ab02b2226c7e58905121617d486c85650d6105663da82e1120616fc484890d059e1fd43da89170b5618f404e81a10102102c0ac890a86f306cc3da84350e25093e0e78539000e1ed42bb824f04cf099c139825d1089099e48a82611015093e00381cf0f6a15dc127871104ba09cc323850d09fa06cc1b182e10aea15dc2b78847106e1e04417856501d216fc32687ab0fde43647e58830849f001c0e781b306c60b843da85770e2215dc385864709fa15d42b7824f04c2200440187f90aca03a420085bf0f56193486c87eb1f961fea127c64709fa15d42bb856f121a242c4818917080203a42df85650f56193486c889b1f9624120e7c0070aee1ed429c8699000e15dc2ba83bd039e06cc1b08337049e0de43da82670d790de63168cc312be101c30b877909d62382133c00703660d8c16782e106c20c3c1de81cf20720cdc2bb824f074e1ed41bc8267103224842d685d686f325544ac894d12a6228c1bc894e874f06cc3da88f911ca239c476889911d21ea447988ef06f316b424d80eb09b60ae423a87170d91093e0d987b50871073e00385770f6a14e434c87b5039e134447241cf8ade001c2bb85750f6a06cc1b182cf05c20ef40ed8439074e108c133824f1632139440c881b1026207441183c30a8a073c1d78ec4849f0d2c4f789b9139a1f4c4c584b9080e18f42a28503014216fc0e785db0f461e6437e86bb21b21d942b99093049e17bc1bc8b0a89a315bc00385770aea1ed40d98363059e0b841de8439074e108c1b0830f11fe1f1c3e488f111f223bc47388ed101216fc7a58691009a1fca211c8e312be255c4a6894b12ca254c28183490b7e18f42d585451632176c2728422874f001c2bb87b503660d8c17083bd08720b3c2ba83a709a225b44be88e510ae175a268c0070aee15d43da853903660d8c16782e1077a10e41d38361061e134426c82671032175e13380070aee1ed40d9836305c2076c2a285d7102513662b788ff11e223bc47988ed0c7a140c26c849b0cf225847e587a311321c5c07584748baf073c76743a783b6238c4aa895712b225344b289530a8a126c31e83ff0bc21e8c37087f7074d13462d689da8847108c4ae4439886a1afc47c43bd800e15dc3da81b306c60b840ed8361061e0b3c29c85750c5a15bc26883bd20720cdc1488617097613ac1e1836b0872258c47e884f1392263c4e8899913d2073c14483af1d7510e628684070c8e10e44b688e512ce22942a2884c8873191c286840709fa10e42eb849d0a221d643aa879d0e1e1d1432f85450bc226144bf8987095a262232fc8f111de30fc47b45d79306264c2f889b68873238c4a988a3129e257424e854515f90ef600385750a1a19ec20385770f6a06cc1b182e103b60b3c29c86990d7a197c21c85ab0eb6175c1de86911f960864375475b8c8e238c4a68953101e16fc2a281a90d5d19ee1b584d08cf3239c47485bf0bea43643d59030877b001c2bb81b306c61ed435e85390d3216ac32384d106c20c3c16785750afa15bc3188c2d034a433c32687550eae1d6c49f870f0f1619ec24a90310c461e841de8267104640a441043bd8f8e1f2447887f30ee20ef22ebc50d09a6175c133881a89a306cc1b0830f06c60b841678539000e1ed42bb8679128e40e419b84d092c3178c2ee85bf1306151447349478d321af432f89210c8e12642d684cf127e16541fe851089a31a6435e89210d2203ac268812d102a099c47446918d22226249fc7590eae1e743c585dd0c4640c2490c81f04ce23ca32fc65f11fd19e627e856f12b2258c4a6894b093216b432383490b7e17743d187990eba1d9483388a31f9640e44a785f512c9026e04d8678923f01bc10d4907953a2a3c2d68a24900b20145bf8a1c91c327344e2899513ca224e25690a7187d20164498804868b04241a248dd8b5e213a1a2c3770b820d12449c22104723bc2132c8fd135609944b148859a0607d46a7485d83ea079468845d78bae23e2203c85d080e27341ff89c4880f104c203485f9a6e081a42ec9b9136210044d744fb89f61442404c8f111de0ffc4764807900e202242bc5ab0b5225ca426c1a50b7e1aba203c407137d20360f98eac90133a8c0f28ec6900f07d40f68e408fef07fc0f581f31c8d1f5e42b840110a91efe42f825f10811ec64cf826b12a91e1e4b2826b13591e164d3826b12bd1e0641c8401108119e640e881b0802209233bc20d188d17c62df85e687d710e42ca415989be15940ac86130cf202fa10fcd9d044e36320acc63d0b56137c2b286130f621e742ee83a30bb504ae0d4809d010a0cac26a8bf30a2a1d5c3ad80970cf604ac0ac80be81d3191c19685650b56134c30940e7859e082204dc40f083626fa026c0830342026c31e85ab009a17742ed839707460fac33b80be809b137c04181a10a06026c1a587a30f321a5433e86fd0eca039c0958157017e0fac2f785f101d201341bc8fdc815b0a4c673801f003a02b20acc03b02b2039c074864f043d1de625d8b048ec31c6439c82718ec209c412e88328ec3205c132880e8e731c643f987f504be1ff238cc71904e609f413389508e332a1c13b8261120d1c5641a825d0ffd1c4e403826112211c46388827304ba20b2388c7f704c2))) (q (ReplayFast.packedGroup 6 0x34540734015809a005412f8277000e15dc056809b0f7e06d47f486310ec2439442284350256217c40290a9092e20f200ac0070aee013431880ad0ec2026c07390e5027a06d421a85950aea217c8548014827b20a41358962802b06d428d813d002a3d2c2728093078606bc40e881b1042208c24b8377075e3db20d7c26b0f62255c4ad88a3092e0ddc0418dae802b1d841b98209040e00540acc2e303c104f64a9826b1031039e3c28824809b001c2bb80ad009a039c318813d21ca43aa09ec0070aee02b404d804d01d206d421a813d035e214c43287a902b221620d7c0070aee02b404d80e9036a10d413089fd141a1ea45018159893618b430c8617193e287209ec0070aee02b404d804d01d206d421a813d10aa214c2b2860310920cb42d58f6b1f660d0c24d8f4b10b104f602680ad000e15dc13089ff010a15dc4ff85650aea2804301862d13ee17ac2d585951b923dac1f78c9f1f2a06bc1d78a0481d31efc1308a0681cf1c6413887fc809b02b400385770c62205c38c804d21ca26aa026c007013602b44d38577102e1c640da804d135a1ea44d180e70b5a25aa073c0ad000e026c4d381b5086a26742bb88170e3201344d687a91346126c31686190c2e327c6a980b51b81013640b896b133e06d421a857712a215d44ce89a1041216ac848863d01421f443e7856f059e0b8c4c085bf01ce268c7a588a7065e0132073c5bf036a126c1a285dd134a1e8c840871701ca11d204dc0ad000e15dc07480e701d204f412f8277013602b400385770c621ce48728844827b03a404d80ad000e15dc3188739027a09848728862827b18c48728a0a81d3026c05680070aee18c407481e30bca0992074c0e9013602b400385770c621ce409e826b21ca20a209ec63121ca258a074c09b015a001c2bb89ab01d21c6440b40e98c624392073c27304e1026e07480e704be09dc04d80070aee20b2074c0e7013602b4003857713ee098442440e7813602b4003896b01ce09ac40840e78aee252a04dc0ad000e15dc04d81e30e3209c204dc0e90a1a02b400385750aee1ce404d83eb015a0984003857504be21543eb836b10b2039c24c81590b7e04f442841598c8e16b426684fa8137026c003850d0aea0faa04dc0070aee02b439c80e7000e15d404d820d0aee02b439c80e90c8e087c135881b02b21fb4104864709fa15bc17181cf102620542df83110bce34ec4118499092a30ac40f84511041087e0038577015a1ce42ba809b041a0e4c074857d0ade267c4d088170f9e1f4405081a9049e087c09e8980849f191c316856f0c6212544d28111091a185c1ba84bb17e5087e2df81a90c8e292428b83b10eb21d543ce870f0bc217748498b110a5e1694859409b8a1a026a106c0070aee02b439c80e7000e03a432380ad0aea083413581ab103620ac269832320d61e5a106c6470ade18c44cf89a1102e26b426980a1035216ac5f9851506ea1d643ce80df090d04f617184b281d31434003857501d20faa095c9fd04ee20d2074c0070aee02b439c8209000e15dc0568739027a03a42ca83fd0726191c27e85750ade0b3c171812b039e083410f8277063e20c441785f1107d087e4fc89fb140a16fc18a85e6841b13bc58241cf8c5a073a074c2090aee0b3c2ca80e907fa0832074c847106620dc19686ed213203a2106c647035209dc4ff8a0d09a642fc074412b825620cc41b81590fdd04ae13b87dd14021f6c4ff812b116104f60038577015a254416c81ab0aea255c3238631101e103c09e895502b2228c106894f0622332c24c849512b2256c10cc11117c108362ba857712ae203c20782d90c8e15dc316895502b2228c0e7c3390c3105660d58321058904f64a882d903561e1c2c785ab0d1e332c4ae8499092a2564814895a815b001c2bb87b50a72073c09e80ad04cd04f63da8710815b04f40d9836305c20d8405683370522001c2bb8219039e0834139825d20720562106c1b306c60b841b083370522086481c87b5061e0b3c10681b30f6a2444482890311361ea4487890b0b5a03ac04384db057224ac0ab413d800e15dc0e785390f6a099c0e780070f6a15dc38881cf027a06cc1b182e106c202b419b8291000e15dc10c87b5041b097413087f90ff6083414486770472393209ec1cf000e1ed42bb8711039e15bc00385770aea06cc1b182cf05c202b481c813d04e606cc1b182e106c202b419b8291000e15dc10c9039039e0566417883105121fbc41b8093010e087a09ec7b5121a2404481889b0b7e1fd40d28647013a103c040813d1212127481f86af0c221d541cd902c827b103c3e587cd072604ac48540ad839e001c2bb87b50a72099c0e780070f6a15dc38880070aee093c0e7815904e6097418e81b306c60b842ba81c106c20c3c1b182cf0c5a15bc0568841106a211c41788390a8a18f42d583490b7e140c2ed87990f3643643b286c5106217cc15d8fcb107e1fbc09e80eb061a20ec10d807509ca06ba18ec1b3086a21020acc1cf000e15dc3da8711000e15dc0e7824f03660d8c17083610f6a15d42b7815906f23f2c3858261061e18f41a588030ff21fec28185bf041a17d4144831c86f3001c0e785770f6a1c2c0e78007049e0564130857706f21ed40d98361061e15d42d587150c7a09843da88030fd620042b283ff09be021c30987b30e1a) (q (ReplayFast.packedGroup 6 0x1c7439186ab0ef61dd480885690ada14842d58546829b085465c842d16c60f6c33c84291956180c644836f08f60dac5c8814d117d0dbe2148cab179a19e465c83db09c200d41b78b9108e629ea270c3db0c06322430484ff09fa1a24354874f09c211b464e4689896a420c5c84429979a19e465c8429202212d41518b91181e00d423e853c885332e41ed850309fa1aa43918429016e2cba33cccb907b61a22216cbcd1972085421686790d1332e427f84fd07fa16542c58ac1158e19ee2748be28cf305241eb83cf1956317c879816f02e632245c88c250c161ae2216c03319720ff42ca858b011e140c28083fd00da019c62f83cf15062ae41fa8aa68173140c27e858d156202e42164677856a1542332c6d50585197e23c905c871313fc27e83888c9b13fc280859b088d180e27f85010b3611a43018b8d088d180e27f84fd0c1211a427043898c12138210ac2150711118e250803b0e763f9c1c0438987122e542318c93194e140427e84670942180c325c7270e75118e2318cc507b60f5c1e78b69196643cc63446318c221294310c73f0de9118e31084628773140c27f85530771118e2318cbe8c4332fc59b87250d562f5c61d823919891846281850121e9180e27f8501019211221e0c6ff0e910e2610a8603071231a41e0871b0a0613f421480bd166d085610a8b3688c7140c27e8ca7073a163421343c18a0613fc37f83b90aa633121c4c035071211f4662817d0c422f5c65f86a31562438c5b443898c0600d427f83fd19663314308817d197e16146538389155641742318c92871332cc28184fd194e14645568aa5158e118c1c483c11926035c010461188f61844858860309fe13f41fe8519157d18466538cc50c06140c1fe8611197e16141ce8a830f8629e2308c47b198a188439486108c430e4c301850309fa1c742138585197d184e01d83808c23118464984ff0a0211245f680c1052a305a301c6110c0631a2308c3cf1989180e30186110bf22da2308c3db1989180e65983d7198917e601890e2885b10b438f86a4842b0e7c65340638d6a018c10a81310c9d17ae35085ea8be31be47f386ab0bd71db461d85631621179e305856685e706ac17943b1876221a4540840f14f1178e03a83c88bbf3ef40f04445920e111451085ab151911162d488dc850b1114142430d8bfa0c32288c641099e16bc2fa90c30a2117162e282e50bd1164e2e185e487f310cc3e1438787fa164a02dc64b00b509be1c383f880b706a4212851680b3016c000805882ef411c0bb426d84de09b209cc0fb01ee0d4c83a819f0272425a21ac2e31f8109de6698978840710d4101828304ee275a21ac43510b117763d3881917be26ea27dc89704ee27c221ac88704f2207a101c9a304062992200c81112f20a04472417d806a0dca0bdc17d02f61002160c6e70dc61b3c36b8435058103d631585e480a302d411b84fb00a103be07a800501dd070e0dc81e7007221bc0e145d783e62e7a2d2c03b0b0e07fc297839b1629163e2a9823921d115de0da87a88aa300a45d8451d8672225228ac5030cc913360648688895b12b4118c2310a29091e75a84cd1b8908c61238231048635ca28ac5151af208b46c74515848a154225cc6ad0a3a106437b422b897208aa289c5150a2607ec0f38ecc8aeb15d4116908e8aeb35f41198e548aa308cc1238e50897312e472b82331afd147649e840d127108ae7788dbf04563aba28acd0f1a0a07a46aa45139d6607bc72242cb8fee217416544fb8efa070a26fc02900a61df40e544b383ce12ca26dc59d0b6913662cd85b489a3134469c8cfb03d23432268c4d11d0e07bc71d44d183ce07ec76044cd84563bca259c039096512e61168d92896700a469981c8895b36ac770822b1d11036e06d845881470c8c0518272891b1b1c15c44878c8e32d206fc647092a2fdc06f40778326066403b8fd0880310045fe4475836a0b8c7df444f868e16fc16982890f121b5436e843997fa10d60bf82f6880f06a420341558b5212642678154884713a481e44078106135482140a389be028a0e9c7a5125900f601e81d28803113c36643ff8d161dda1f7c40515bd0fae1578e2287c71a4c05f40e181c211721dec4e70c2d0ec6434841710cd0e9e2178d1484df09bc1d3426d90a621c4136883484df0a0c13789fc874f28441358a5286f319241ac43619bb20a947364357854637d21a5c0291cf10d1616c8a3e863b0c741a28497092629321a4c06900ce067a1a2ca550922299a18eca6f149e126c5304311825a16b407582b91256053a113c2271ca10b1626a87b88577154428e40e781ce07fc442427383460c841ac425d8a0612b42fc825c84e3134c4e3426789aa271a12fc63d04bd099623b9048840b19142d58561040a176a12fc1a504bd0986834809a84bf0cbc26b85ab127e144a12ec7470ed5093e455832913e5087e31e85a90bb9083619788a6827b04f44da89bd092626ca025c1d70095073e1598eb0835f0a94733413d827a125c24889d8827b274c24d89e2825714fc2a288fa81cf203444240ad923607d40f28eca8137178c31085de809b1f644f8401586ae275a003c007002a0ff42bb80ad0136013407385751a2a105a073c0e704ee097c3df812b01d306d421a40e781d206d421a89fd04c2214a026c01507fa026c05680070aee) (ReplayFast.packedGroup 6 0x1f4010803706d6118407283db07aa110403f8e611cc60f241e38bf9094e0f94082407f81920da401581b9056a12d42158a930d4101f600c836b08c200ac1ea83dd00fa01fc7888f0f1cc23c54071cf170b3609142e882b517b501fe00e80c101ca0f241e384a701c60f94089838f020a01fc7948f2f1e6a3c2c1cb852f090219ba082ce6b1cce397c7328133072e14bc240837f0e5101fe15a84b50d421a9c35187270f061dbc0828f271e463c0c2e883970a5e06ea03ec47708a60f24789401987b60f541ee82f500fe0064060801f06e601f4220843907fe101c29584710aff0ad432d452b9e2e171c79944079cd2171c730407d80fe00641b98393003e0bd41ea82ed00fa0ffe2038f2c80fb01fc00c837305ea0e4c17683a9018201f423884671e5101f6072807d0afe39aa176c3db1cc63c6c78c8f1f08ce0ffa03fc3db05da01fc7318f19048a1e44790407f8a560bb403f839305ea03941d4807d1e4e39ac064857f8422196a03ec02b0ade399c791807d1e0915be01583ff1cbe399401d848121be032437c85698d1619b4076849d8106014a03fc2f501ca01e41b9807f1e4639942b48f2685db0bb429582f507aa0f7424e8ffd1cc23c542b4c3a307fd0bb617a83dd1cd23cac79982b5096a1a9c3c182ed1e6115161d48f068a570f541ee852b093a3c8c2358f2e80fb06e41228c3b06d2032401d800b0d4201f4327449d9e223ff4795444f889e0e6c7838ffd1e01113e22d847f089e3ff424e8e68889f113c730452b87aa0f7423884671e523ccc7fe8f16889f113c780449d9e0e113e0fd85f121bd10e678e8f0d0b8e3c62203c39307523c147338f1103f60f1c2f883e50fc50ffe0158245187607ec3548095208219ac0418057001a03b217ac0e507b60f541ee82f707260bd469283a91a5a3484694852f07fd0dfe378837e87ff33dc0f88d2f2022174435386a30f061dbc0ddc1bb0b6d0bde1b98d2b1a46005c04485c71a4d0bd669784711a510bb60fd802f0ba243bc1d1852321410b0616082a1055e3bfa160ce07053637da005c1fb00150afe10582f48573106c203403f863200fa15bcd830452365a0c2cb35173d05fe64d86a88007000c5e4417b816a1692001c003029631d2001c4f702fe000c59483951686141428583a1030a1edc21284110cf1000e27b8b4300060e4c0c2814b0b1a31d20a5c1411115000e5a184f7028205ec5748c5b02fe14142858cb1000610dc63a40038006052a0c2c17f07b2152c3bb86ab18762ca20bdcb2902f61f9c62d417b96ba07cc0308367030a00b40bf81b9038e1a84327817b06f50616284850b007200ec57d41838902437a0c0cbe909b105fe11c8cb082f703240638c0b0fca32120a0c6370b2104ce6e58e6f1cca04c6064846b020b166c22640e38282038a081c1fb1876427c329403f85a60a242df85f50c7a16ac160843902f61b0c3cc87ab0f2e0ae415b892d0bb6183c306802f037211bc25d81030db630cc17b82f5030205fc0c18131026615541168bfd089e1b4436a857f0a5604142a281fb03d203b434086850d06402439e856909a612840c2869d0c9e1684240803e830b1f5458c87c50fbe42bc3f04105805e071c354904101d9040e2d585f50c7a0a2416984390f56183430784bb0b7e1e642ed86c3057224b415b802f01ca0b040bd8797057a172c36782bf17fa07a42988103030a0414227856f0afe0ffc176849d0d220b9c80546918b2229ca24ec1b502390bb63488b1905da418a1ffc46f09ae127407683ff0a951a462c8894482f70b4c144817a88731b2c36b8438891b123436d468f898a1e7a344c7470e6d19e620e8aa48c97044483e456d8d2e183a2a3c60f21320de2271c08713bd138620e887e873f32742388b90873b0e741cf44738c222c5a054c0a9004110b6325864c884f1aac3a143c18ba22b521dacb2308e22c0a1cfcb8b08e2325a1cec46d08e62e121b7d1010c99085628184ff00ca155c1df414d89c21aa205cc0b9029a32741cf8b2e838b0ee41e08388829b0e741d08b22817308540a680b9076a161401983fd0b2a10b40fa823906de109c392871d0e461aac3bd8775038a153c38085ab0a42159a213c50309fa109c1eb83cf192e3154036901521e6023c2768c7f09d205bc575846b17090dbe0fa836e89c31d04252442d8b0a00cc28184fd17861744216842707ae0f3c5e38bb500da4054879808f09da2ef4274846515d510b628084fd0e421cfc25243b597a216340fa8ca106df17441b7854f0e7e1dca1b7c5d10a0213f425240b98b1a0ed428184fd0172109c391877506de2f445998ca103f617442a7436f8a0613f421387210e9a1cfc0a4836f09c6151a1b7c50109fa13841b7842c89c32cf42b684e0817302e41ed83d7167a13845ad856d85620ad45a38171167502e65e880b916c9138e27f84fd06de138c5ad454789fe13f45e88bc709c7182427143b58a0613f41da8bd1167a16141ed84270e421cfc28084fd085b2f0c214c5d109490ed605c8b650b0a0ed4214803516762c0415a842c876b2d9427f850108c20dac1da87270c9a2d4c23b8b5b07ae29f42288a7e876b118428084fd0e760ed45ab442996ca161421484e1960210b601481fb03921a8c3b7854f0ba22d5a214c2b516760a8c08080d516890dbe28184fd0b0a0f6c12284270e4a))))) (q (q (q (ReplayFast.packedGroup 6 0xf361e683d707a2313a1e6cc67079a31ea2bac8c5097d0d8624c906686270c4c1b9435786c20ad41ab456f89a60bca06fc42501bd15a6228848888433f4408e421b808e108203ac0750435123624690ca82ab06a40aa417f846e02d4014817f0bad01b6036803301210006000800d01e1122e33f8382882f139428d818b09150ffe013805680b302ec02c43b187fe0bda0e9c2d903a6436a1b5cfc3046e08e46e44197805e16741b54195832a065a083c30f020d029e20b83b08097029c02543bb805a0eea2aec3a917f102e605c8b808ab302e458f4545817231da295c0b918e5149e05c8c0489f702e45f844df81722ee2266c0b916a1127605c8c78890b02e46264453817231b2227c0b918f9110e05c8c6e86230b4c18840a38c86028a21cc6410c7d0f8628083e084ab04a412a41c38052070a215c0b9183d101e24c838a861b0c3419e43ff8d121e7a182c5c10609089e1138e8886a3078c1a843f18c8e178219dc33b0c350fb6212841910350f8e5458a47151e2a2402f8a3c86ff28545278a3714a2295c02f8a4086e305f408e436b85462f6a1a8c1df100d0bde2e082f6860b0bdc344868e84bb0d1c322857104b90bde221848485eb0b3c1b142ed89e6023a172c1a3025e054a160c5f30c86183a0cbc1970c750aee09d8304853b055c0d083e2852f06e42a98da5039506ee15882af1c55060e0148b35038d00f629b803c82f718ac30c400981560022099c2b11ccd0456172811e822706b446f4107820e0ac41604107820e376c14f8dca820f0a741598e6e8167041c0f280b2820f361c0fa8d70820b38ac6ea82a31bdd013615d804c8207209c63189ea81c721f427d8115196d033e3dd8f1e8187018404540b383da3602057c47f089501fe0618b9c80fb119c266407b81120dca038c0070b21017e18c828921963d9445640538726198a015c3ed21bd004e012817a802301c41f883c480170f7402f800b002600440be401387ba0f54009805f0016014c0158dcb1bde0e640f9807c80a70bdc670801188fa3cc2005c05f0056004c1ea83dd00160bdc008807b08fa0e5c79540119be211dc6fb8def1bda0e5c008400b87ba0f54009805f00a600ac1cd800b00f705f423e847b1e663cac0088f2480bf00ac00983db07aa0f741c9805f1e3a37ac786847d1e423c7c5f78f1900223c6a02fc02b07aa017c78a8d231e223c5c73085d1048a040a02fc3930056004c03d8df319c2002e6f7800b1bda00446fb400b805600ec012801307ba37c45ba8b7306ca110425785e31b9637840dc824503f6017c2aa800b0bd617c432780b3015e018c86f8107019e1a6a03dc39300560dd41ea83dd00f63ccc6958f311e560044792847b01ae113a03dc39300560dd423e8bef00f63c9c7358d2d1e5a3cd4016803b090211942cd807d03c6079c0fb8ebd1dee07f4244807f0cce1a841dd8efd02e21274469407f9fce1c9c1c0844707ca129c1e1407d805a0d445cf407b872600ac1b283d50a5e01f403d8f2f1cce34a41ff859b03f601d42f58af11da501ee0088e6f1a5e07ec2f881828023120429783650ba211942cd807b002200341c286f51fce1bc43c1876d0d3e15642d8407d9cca349c12281031e521744791402b80260f6c1ea83dd00fa0e4c015807f075234846f38f071e023c1423e8f0b1cbe174412281fb18761a9c35187830ede153c2b08fdb08ca2fbc781407f87b60f741ea801300fa00ac1c98f1d1bd63c3423e8f211a4a3c6c73181fb0ba22e7c35386a30f061dbc2a785611fb611945f78f1880fb014c03e8bf91e3a00646f5407d9bce006478340539e2637a400cc47d02f9004e1ed83d5002600640158f091e3e2fe478a402b9e3e0ea4784401987ba0f541ed80190026014c220846100560e4c03e83a91a4215bc782407d80560e4c1ee83d507b60064009805308820bb4692402b87ba0f541ed801900fa004c02984610056039403c80e300ea04145fc8f211e36398c296857500fd04162308f0b1e0a397c10785d10b3609145ed40e380563c440718e6080ff17442cd8bda80a7014c03f84771e063c645fc8f0e80ff04cc78e405380a611dc2a28f1c80a73c0c1d48f188027014c009407b8b3614bc24085d108961ca4393876f0f1a0a5a029c1050032014c23b84610372091415a84b500f61a84353878300fe1e44793407f86ca14bc1cb81131e45004e00c805308ee11847328e67002633da03dc1050032014c23b836508c206e415a84b50d421a9c35187270f061dbc03d8f270192166c03f811306fa112a03dc3650a5e044c03d8f228227166c2ae84d8820b0064029847708c23cbc79480131a5d014e1ee8f3307ba014c695407b8ba206ea029c3dd00fa0f5478980751daa08cc00c8461007639a479583990209004e0648369005600ec1cc84810226149c29183850df21a2c336801301da01ec0294113819200ac01d8481089615a43984105856a12d426f86a901064104077407d803211841ed83d507ba0dc41b5807d004200dc0828f171e423cd429583c9078e2fe479484a707ca3c2c79780c9072e1204382410580320dc403e8021006e0dac1ed83d507ba041421c8113096a1a847f382f508ee3c4c7988f2b02660f1c1cb863485eb0dac7878f27078e2fe41f28f031e460e5c3a941339e262fe47834113880e3992082c01906e2) (q (ReplayFast.packedGroup 6 0x3ce07990a5201d0f1631e85ab0bb50d8687e8206865b0f8c510432992fa0ca44b5420d865a08344d642ff85fe0a5216ec6470b5a09841b042d785ae0b74427432986522292196c323064222ba193c327065a27b424989de865b0cb424789e2864f276419389d4861b0c341a1432d89320c9e24a89d2852f0d9c14b4301847622cc19388b885a70d3c0534169805205a215bc3cf1b65098e11682451b290906775822d1d4508be25682b7045e090472d425786ba1642119cd810466396211dc31f06560cb445e407380e633aa0d7c0d9052505ae038816b0df608240b586fb05ce06ba11cc003071d06be131816b835e3d3c11c816b000e095c12c804103bd05ae0d78539000e164411c816b047601320b5c16b035e024c19a8b0c835f41fc11c86b6833b067416541438b7e0b4c2434105820a050c0d78eb082ab06a40aa86230a3d08e683f8239041108861a982170602088211cc2e704710dae811841b1a8108e610482eb01c608e411dcacd143a17441b54239847205ac0038bfb012605b40198420847327d40b542379e8e300a11ac251042e0f12113ca3705a62952111c6390b2108867e880a682d708d40a5822082c305ac0b080a6844308841118226846b08ec110c239046a08847708237029636aa1b4c3691eb50f167e88112847b0fec21e4223844608f472d4091838202421cac12f0be615b21c6c553161d0e1e017855e818700b4061437b8c42127a1b4c2b51bfd0d2615a8f608287041415a82a11e5d04fe0a1813f00410cee0f981f51ab10a9617d87c08457011402080a6845311e42b5421b854a25020e1c073014d000e001821a8227000c08940db8006036a09cc003027107060018348833f000c2ef419d80062e9a068c00301a106460018fe28283000c7ec40b7800618ea053c003033d022e001821b0719019619482f2800706440538c71033a2c945e280290382141c28581c300062d6405b806518ae0f2c1e2822b1946017404586712021019605b81c30382142c43a83e709662cb2001c0a718e22c945e28141000600cc574884b0db22b8462b847d195232045c3859b01920d9c01481b9038205040328002838700a40dc81c10282000c36c8ae1195232041b4859b06762d640198ae91096315c23e8b870192019664f8b8918462fd42ab8065201a08a435081c30d3a193c1be8b2c86770f6c65140a7814e06745928bc503821414285858d09ee10f40fd85510afa0a1e351876f1621029e5a085050a16029c638419d964a142428583930cba13da0c8c50f03820504001819d0322213c08e833b08fa0a1a19dc1c10a0a142424c849314650a1e0e085050a1228bc24a8a2c84eb00a40f38b4c83830504001819d0322047423e81c10282000c0ce8191153604720e0c27517b2309c15781c118322e5c06a814100060dec1438b6a84eb09d40e08c0117560ad45bc80d50282000c1bd8b49050f11f4870427585620acc5b78141000611f4425837b167d0706397828703820a8c65484f707b2331c11c8275074630ec185d09f033507060a080030bfe06fc5df859f178a2f6427b8b0903fe050400185ff177e0da41ec85d1074615343b6869d03822f4a0c0c02903ee060213cc23903e6060a13acb3905462c4a129c4811e85074e15184da8383154c2aa8bb707962e8a0a7c1ab092a16f40e94141828214140a78a2b0a0e14240e0845f0a0a05040a78abf138a12ec317850b0c2e2b2c129902515ce182463584a91929070625d862f0c2e12e40e0833a84a709d412983cb11022f4c1198ba284a72b9c122825284eb2d9c59f8b55045a12a457a4253976e12a45df41c181fa10320a7c1410a0e053c26084bb0c5e185a0a7c14f033a2f820a7c2530282143c466814f038222ec16c8436838305043da843705b622820a7c253097e05040a7850f119a1254454827511761ed421b81c1114109d613a831f086d09d625f81410a1e233424a8637070e34ea129c14f028218cc28384c3118a094c52d82750bca2b0a13ac507092a28a428389c30c6e0b641c3830a84a7141c0a084c313860524462863309a61ed421b8ac3127612540e0c1c11789053e0a085070e5e039413a8149072a12e421b84bd079a15d42618ac113860cac13c8a5b06f60694319850709a62b0c24a82530eae025c0a7812d14960cdc61144bd8a0a18cc56384cf09a62b2427b85410f6a24f219dc1410a0a141c2608abf15961314556427584ea1cbc07e81410676133c25e89c1155e09e452c44bd8282141c25e8ac1138609e452d44cf8a0a2b1c52e850504f2271219dc72f028212ec31785050a0e133c55f80fd155a131419d8aca899f1cbc0a084bb0c5e141c07e833b0983130426784bd1589130655984c1155509d60a088a9119609e445d82750f6a2282269c2e90bd112e60a085050a0e12e45658abf0996232225cc4b9119e130446344b98986135c56244378282141428388b4881b10345cb8b6f05462dda206c8d518320a845ec43cd881a232c2618ac0872b050428285070a162a8c55284c31185052e0198b8882831f9c0a583d1028212ec31785050a160f3421b83a91946311430b84d311a2323a0a5c1410a0a142c0a584370799052e0a58141163a313c27b85050a12142c1d5837507220e540f78207097116361d48c3689a7141428485070952120457984d315d9) (ReplayFast.packedGroup 6 0x44e08b906081eb06b482c40dd8226048406e811305d606b408a813b069e067206ec113031a06b41a7835d01ba05ac28e82e905d6044c09d80f506120c3c47588e503e2084408283a311da41b417587f305d20b3c07488f9081a0caa089c0f701f617b417582e90232044c83a87608317115c82e9080830734fc0fb8f3c81870664018818c812b05ac0f9834a811b00a415581f7039101d61aa82550492062a02ace6f00aa3afc03a8f211e6a07a42988d2f00520e840b5808d0e0101d603a80551d7e3cd404a86a11fae07446974095812a3cd203ace6f1e6e015475f81e502d601d46cf800b173e1aa435286732012060c78b838d0185060e7378f3700aa3afc0f280751b3e2e7c3508fe704963b6487b86b31e160f94383841b1a5d01d602a8ebf04963b64124818300ea3c5a0c1cf371e6a161c02a8ebf0a62093473781e502d606e460b8c1306ce154c04a86a10d4a1a8c34e90090ede163c2b3854b0a920f442f7863d072616ec79987670eca25ec00c87630f5611846fb80c9048e183a04ace6f02d630ec69740559e6a01542c38f3680ab3cdc7378f3502d6015478582871a5d015604a8e6f1e6a07d40b58049083a3c5c2a984191e420ea41c7847f1a5e30ec05a81830d421a8c6cf8f2f07a21c9c3b7897b07463ccc230854b003211dc2918df700aa3ca220cc4190129107604a855d1e42106605e8d2e812b34bc79a84191cde3cd40fa816b0129106e1cc8f2e850f07ec61d839b050d10661d18f2e882f3fb4077441582da046c08c84b8882705ac604441188720d221fac0a507e90c6e18d8590807300e40f3828a832b140427f8ab481bb065406e440f9e9e3f3200ec01d1821100e104847887df04bc255438b85d617b21a4c34900e222aa1a4c57d06921ed4504418989ca114420b851b0c560622130c5a904c20e2a164c0b705920a4209ec16b02790f8e01681c6851700a414541518342020c0a8432b865623ba194c3ef0652341a1abc35707c626ba200ce1f1f420ad475143e3937610644dc435787c60d5a1fbcd6b08e2371a1f1c413082a27aa1abc9c5083e271a194c3991d25093e12789a8863718b430c4315a1520c9a16aca4d147a0b54546430186ae3cdc75c82a11c690abe5ea8ff082f30c6c18a81791131091e15790dc841b083418083288257091c1f1812b0951098e7498f8105463c22123c8fd025623b2119c24704c608ca1f7c43707460e5c67e426384c6091a192c5d10b6102261cb83a3011234f211bc33720f1045e08b823686030c94180409192e225bc4a58975112625a2018c09300620242195c8eb11fe15bc47c4307860e275a18ac32b062a227a1f6c8ef11c623a4478889311ed0fae110822687b3339470181fb1b9907e620083d91a8a07e468043d9840207dc75140578cd6003402b43958d6612b21b5c36509150d86265839485bb126416e4317935a22dc4f941038206156c4128411139905e618b88e8826f04dc0bc42f1933e0bc44e34349914e22ac14187ec85bf0b7c1ec4331904a27ac14189a686372274472831b123109de0b5827685bf0b7c1f6841b104d0b7e412841d13d50b1e12c81b085672be47e4810f0225073e0ba907c81b3036414741bb856606ec0e78dd4823b047426842b39c020d24742423d847a10fa14fc3a9022d08f61d4823c85370fdc443840515a50a56207805684ff020c188425585be0d820eec48f052a21c413f8852801304a42f1800882b3077412a8158852b0a0413e8a5281530cc41b580a8844f41d412c4195858e0b2414a8195014d0476159829b053e089c71c81ef1cd502a61f7888308063502052c0a5015101de03b811c8567134414d82b2860704740b3c16702ba029a14ac0a706060a5214dc29b056234bc0fd8f34803b007459843699ff22f9a159cd0b1d6e07bc72542279a160a7c67b4133844e0acc14f813285673cbc14d8eb0844f3d8477d82a31d09037606e829282c70da41f58ea70566374a048c1630121022e3238bf70c8e1762010c5650b69000e00180a70116029401041c3844e12f2037c06f038512f64278a1305aa285225cc1c10ca90ec6492892312620ec44994087810e228404088008967229c0418816895b14ec1e142d785ae249c48e82d9126d108600e842088f301c423c44a98a8627c2247c7ff124e0a0c49a4487822e077a23ccfb91285117e29c894285af0b5c52a82db1429021e04380850fd510de681839b1d21108600d81470455103e33480ee881b106c47744019e8a34c40fd8e7687f714a411fcff31f9a08fc244429581b20a521f5c2b107d50da61b48e8287df10741f743f788061382118cea31b6a09147cf422f846208ba1e5ce6b17ca3aa20c9c5e307ed05d60c9817481b303641e543e391da26f42a089ba85a705ac20040dd81ba0364169829086630f8c811887b081e2a9a192c331064a287a142c16b05090f9e094904f00110f8e43c8aa508222b1a1ecc9c707da2712142c81b11de0a044e341dd84aa077211dca270d01062e0fa828482eb062c0ba41818556060209cc1ad027101460f98050841b08ec106425184a2247a025c10d00950f2625784770792007c22e41bd8c8a189a031c1bd00c50a160b5828480a300a40284311862e0c420c2c24503090f3618c851082ef06b40bb43458c7a151a113c22705a20d121e5c0dd014d))) (q (ReplayFast.packedGroup 6 0xcec1454037803225ec01284771f52119c064833b048e327c7b4401b807201a4033800d00a2154c00d8037008e1ccc352900900fe02c42b3407f88e2030403f8197015d01fe302860708e20ad439986a9208201fc35086c1005e17542e685a301760a5a060c0c107260e644bd84771eed030615a84710e661aa48208001044902ee69f8b2f165602bc29985370f12199410d40b180ce003401c8069003600dc0238471056a1ccc35490410d4e1e0c33585610b1216042da81d30b32165c03f802f000203c406280af03e60ffc0b48399016202ec6208c3d1e7d02be6a58d2d08ee044a023c067001a08b41218c9f02963b7a01bc06700fa05ac399401b807201a42388067056a00bc019800d037201441b383a912f611dc057838f006e006c021804701820084064807d076e1964399878301cf159426c40c1990e039a057c00d075225ec23b80690072019c23f80af08e20ad4077802f0cae327c7ae40af88e20ad4064859b00fa112c39987270aca1e34029406980ce00346d080af075225ec23084771c4a33b4034847f1fe6030481981308183166c350872717ca112c6f980c1052501a61d48b8f00d1039e0b0808e815f00346d08ced00ce003401c8da11c1a00cc028802900760e6407380af08c211dc712859b090203b435086570263327c70140e78052154c00f816b03e602540e3808f0d4e1a940a481730dbe402470185e70562182c1418332815f003403380391b42024c0b98e0320660ac430586a70f06014c712864b08b500e6006803300721fa4713403980ce00340b58fb10e661aa433580391f4611dc4bd83930752353c7bc802f01ce1ef201cc06700a2008423583b70b36032415a802f03720d9c39982970d421c9c327844b006e11fc1be8f7907520e3a006c05107a23eac02883d11aaa01441e881311f6a019c1e78f9d07aa370c0b580af00723b340068f7d007642ec1458f510303078c0fe8030801b3ed41d4897b08c211ec7d381810b360032057c0291f6a0e4c1cc897b1efa118423d81811f4e071c2cd86a70f06401c76d8f62801b00a40e3828b0d42003401b8727015e0e3a0c0c1e307f6144a098c05107a238b47da847100a20f4403383d51b8635540f982b5005e0724077c6a9208203bc0a4809280cf01441e880671d6503b67f3872707020ebc223406780a20f3c7518d0700a20f546c080330fd201446eb83d51b023adc5e58ead08e2019c74983a912f611dc75480c901da13d43d7868102621c9c23f83ca81db3adc1d4897b08ee3aa42cd80c91d5a11c45e58027026211fc7f9844b0e621a2c076814917760a4a098c3a900d30e3c02381f680cf3adc1ba80671d5211dc034859d022639aa034cead1d6e11c409082cf073200ec1ba80270aa60d9c03485cf022613d473581bf018e1eec3d7868120823f9c34e864f0f2614dc29983b30b6a0e0430283e080d33ab4089847109ea39ac2d980c7221d019e75683991d6e11c401380c90b36019c10882ad1cf60dd475683290902289c22586670e521ef437881e304a6007472340678192009c240823b01e1014e23284d880a3019c6d983dd1f1e350c0288053003101460338db31a86385474d8f8b1f2611c415a857f001a0142029c0531d35019e0988f8318ba088c23082491c2a11f423d8f931f1e3e1c3048e9b01fa19546a1806900ce06040c88f4084933a6c0988f830446024c0a4816b1f26118415a84170e6508960f9828a844700cc4bd8e9b07260ea47c58d431ede3e4c01d82231f1e11b41128093056a00a40a481f3052908967c98f8f0c123e2c2368e15175a05b430e8f57056228c2111c22504463852112cf8b08e2024c15a814902e603bc7ab86870d4e40ca098c3fd008a0f5c7c78da102623852111c16f175904c61fe804504463e2a010c2b50b3611ac09887310e4e1aac3c680210e65088e1e78e9b00660f3c1eb8f8f044608b41218c9f17123b72111c02f079e0f5c7c78f93056a11c401981cb0d52410403e8f8708ee25ec111814901dd088e1fe8bbb08b60fd42ca829a80fb1aa401782b500f9011602283db056d01160228db483eb045420a41e9898e0fba018c115006107362fd83bc833b139482f41518be60d12097c09d025e0ebc0a8868d0e1e1d141f486250ebd03ce01a847b2105034e0438349044a1fca03accd503e63602012c02519e101061d080d2804b38cc0b58e350b0e03cc05e8e23004a0ea470882871bb500960208d6f01e602f47118e331c6a161c01981ff02d600944bd843b087e376c014828703ea38440e6855d07e624d470c820900ea0f441368e2f17f60bb2079ce331c6a161c0b58025104d01067198e350026384402083db07aa07a471140418b0e02d443d80258afa33c471a816b008235bc01280b51c6616540098e110aba38641ea80f28083376c02082231c3101060198cf103e605ac01481c70d4a402471a857d201e0f3c1e88e231c5e38cc8698287033a384402083a9071e09941b9422382d633c42be8e330b2a0a1c2ae8e1083ef010c0b0865083eb05ac14382791c22154c0f4c55d1c3107960fb828a81a716141ed80d30309074616c8978833b377c0b58e35033a07361d18e2a833b07bc29880290616071a0c7cf751a920e6c7d1404587aa3e0a020c1cd031e1944020804502c104ee06b8860822b088c1a9834d0361) (q (ReplayFast.packedGroup 6 0x21b45118a91034e0c8c0a840ad909e2a5c4398a9d0646069c321835921320b02008c04306aa13a427984bb210a2a3c544886b1516069c2f980ad151a004416a844501862882008c355086a0042056c04309e621ac0d39085151e03742e28a47147a435c510407589e613a425d908500ea0324090907d059e043c05780dd05d60cb41d881fd015902be03a81ad09e613a402f9085088a01ec7d2407589e605f40d684f309d2017c82380c6808713a42799085035a010c03a80c90242192c83e9047059e017c08780af018f01ec03f818e815f29345278a5714a228dc17b83050b821cd4520879901ba087c52a4075815e13cc06382e709d2000c092807500e210ec004826880eb41f4086838e8087010c03a80c7824205c41af40af82e241e203ac2e909e613a4001813c80bf08a40c68074800706b400180cc808713a4021805f1806197c325405f81960b3c27484f3210a06b418e80dd0b8a0bac067819900ea02bc1bf80c700be1244538885b14d628ec4948a450b5e013c18c8289091a119c693405f94d229845318a4300be28e2067c4f3035a0dc2021c1ad00060e3c08680430161000e08881ad20fa03dc07d815d00050336088818b0911032e09080c989e605f2063ca190922285a062c1a106c1030e1918344818301f40ef40bd85f602ca05dc007058d01be08a806e816f045406140b3822a0b22058c115060502be08a80d8814f04540b340a1822a0582001c1150005027e08a842080ff045411c407d822a08aa03ac11501b501a608a81c080cf04540cf4065822a3f82031c1150281017608a80b680b30454053405383420c42028c07100a2014a02bc1b50245014e0b582f080a31ed403882848093135c03240419c060f646728dcd1c0a01446ff80491ac6010484f8b9e809301446ff804900da37f2028ce050b0e0f646e68e0500a237f42a980531ac60f540c2405387b233946e68e051c0200941d185d10a9e1ddc3558c3b045a052c6f1405199ca3734702855d1bf60a1c122806d1ac50126702858519ca37342a983cf04f1011646086a0807b174c1008652805f07bc7ea401d817a209a00dc0c9055d0046526892f04fa21aa006c55306d5002e29783970a99001600283db07ba00040178011001a00d400d855d1f3a11f41e48ea304623e5c7cc859b08ca002c35086a70e4e1e0c803803d1eb1002e1ed83e32022078c0fc880705460074005401b80020f741ed802f0022003400d80351efa11f47bc83c91d263ddc1228465008a0f8c80881e303ce060c131801d1d8501162cd83dd1efa1a8435387270f06401c7aa803d82e214f40058bed1e76074a01cc07d0969006e6a2855d1a7d00461ed8001003600441ee800108e200f42ae8f7d1eee12bc23b80391d2500f61ed83dd00023e747cb84af08ee3a8c01cc0e10afe031c005402f9f4215747c0401b9f3215747bc401188d603242bf83db000200442ae8e92802311ac064857f1d45003670f855d1c1900166c08001000a36d41eb8dc3001a0f246db400d9b8e00446b580010042129c2f18233001a1cca008c0051b6a0f5c6e180011b8e00d423e8039079236dc008801b02e2366c066859b19aa36f40148465005e11342538d1509f100be39887270d561e3407381ca803736a43058dbd19aa014c5cc9032802336d41eb8dc30002035429e8af902e20e5405282b2800b2d84000801b1ad6371c57f800505460aac1588d9b1b4636a4017847d08f6035417f82fd096e00440c8402f8aba371c1518d9b022e035401a80390a7a41841b48011056500162ae8db11b7a00bc6e38005007a00ec66a400588c211f423d8dc31b6e18242cd80530f1a1e5439386ab089600140e5403d8aba36c46de802f06ca0ff40dc8b5f075a05f466a8393005207940e58da30d421aa435a8fe71fae19ac1c08385007a0f9429085331b361acc1e38d9500ba018c3278213019602840f980590a2900be23f84811b6e11ec82d401b9b7a00042ae8db119aa00ec1cc801b0df219b403a83fe803700042ae8db1005e335401d839905520ff41d6801b0a4614dc29a8045070211fc24084831b6e41846cd82a1018e0124360828d05861b4c38683df08de01d486e404981ca1a041fb8b9c808b15746d88cd500760e64022401b873200ec00d804587ca1acc1198224805f00042ae8db107fa2d7c5b1846115fe371c15a87330d421a9c35286b51fce1e0c804800d1b6e11dc6e18dbd0c12404c2db85250a4616642cb85cf0ace16043b486fd005e006c66a402f875a0f9484585730d66027c1098d94803700ec1cc8382801b01f46de400180362b3402883d50036011400680670aa600046b5801907260ea466a8db1007600bc66a403d81aa3f2460882bd016600f46c3403985460ac46cd8da902e214f2000cdbd0002371a017c0750515000615a873308e201f435086a91b6e1bfc820866b08ee33543d78001001e031c6cd80e1094e0efc1f2802f03e60ffa017c39307320c4c6d8401b80a20f3c00d8f9900a20f3c006801b1f4200cc033803908fa11dc70f8f97005e01f4399865704823d64023c06b0ddd00e602883cf001a006c7d0806712f60e4c4a48e1f080200bc2388d45075609d47638049006e078c0fc835116620af40674037805e0e1c86e80570d51006e00680670072006c6ac816b006e0e4c1d48f810076) (ReplayFast.packedGroup 6 0x193439587270e061e34010847d01722e94215804702e613ec10a80388043193439886ab006613fc02084df0042151405c816f0a7a15645428526805b004c00884cd0066140c27f850109fa0f2423b8373005a2b445728ae308aa0fd2016c013002213342a28477001e140c280802d159e164c1e08442805b11dc01983a706e5004e2958013093a003c304854509be00b42214039981a1212016c5590ba2140427e83a303f6127c39f873d0ee61e3c7ed4013801e11b422140118026003c24e802d0a56137c221803908a611b402587510e9a1d3c355877f0f260eec4448011085613ec1528526805b004c007849d0072114c1e4848509be140c15387090d5619d41ea803908a600b412284b521e2019c05c4039808614ac221804508fa02e401c84de808b110c232864d0e521cf428084fd00f60e4c250404387ba180a020c50309fa01ec54f83a71559004e03a8089008a0164009800f00ee029c0218b6d1716182402587510e9a1d3c355877f0f260eec44481d300822dc41528b748087003c02c80450112004c03a8077014e010c220807f00aa12d43508fe7192e157461c85030a022c9c01d8399070101fe0228059001e140427e860907ba012c3a8874d0d561dfc25a88891742178c04881cd00fd010e5da8c5916fa012c02184b4814f11ec0be40778882140427e84bb00320f2402a8b7d096a317c58d86a90e8201dc052c5d10746127a03ac089008a0164009800f00ea314432687310e561aac3a5804b18b200645be84b5176901d6044804500b2004c007850109fa157405380ad00ea02bc6018ab707ba029461c800f0162325a052c50109fa13b405240af831202ba03ac50100f6322403a8b20815f07340228059001e140c28080af15422b742b289ca8163017c65540af8a0210cc21180af10ee223c2b0888c815f14040578abd15522ae430484e50502320c5e3836f173d02be04188db0ac22362056c50309fe140427e80ad032a2bb456b843315de158c4ee40ad8aba300a053c6f90dea1aac396874d0c9a012c02a8c83096a00645c140a589c6235a048cab308a22af203fc07f1559022602c83d500a101fe27f850109fa2adc2288abe80cf052407940458026003c230804502fa0e72022c0590026003c033801900ee11c428183c916da0e7c5be8245076a011461d40778a0600641e48bc3170a315402284b480cf118400c807b00ce11c463f4075a1be30ba033c07b1705016665080591665017e28084fd072e17441bd861080b3004c02f805918860186281850109fa0e64231405f801e11c42368b93003232ba02cc55d18ca2ccc02c83a319710166030800f0a0613fc28084fd19722f442e881fb093e1cec39f86ff0ee60efc290854c80970f741c440238a06140401186f500b2012c62040598a0213f42e88611093e10b461740238a0213f4396873f0c9a127c2e88c8880270e4c007801319420ea46218cb9166618442e88fe70eda002c0fd8bd080270e4c00785030a02004c1d48c41193a2cbc01d83810dea1bcc3968703054e317c011846508da32241e48caa8047193464483c900460f7465540138752003c00985d10726140c28084fd00b2017c24f873b0dfe1c9c153864d185230bc1e4802307ba30e202fc00f08c211c4232846d16f630bc61c80d7079230a45d783d508b609142c989c880b3004c2e883930a0213f43184055976a2f1c1e48bbc80270ea461a80131645008e28084fd00aa10c42178023156e114455640558a0613fc2808aa11546114454f404b870200ec5974037977a31fc0fd82b5074600da021c6ab0ea100c681c81b0801f003c662402389fe13f44f2889104f62bda007cbd7166e00a40118b69197e07ec00786a102d6071a007c44f197e140c27f85011fce1bfc39387e3189215741d48c6912f6154c1dc83bf08c20f440078cb3089211dc6494023966e140c2808023189200ec01886a11fce0e041cc8ca68063175c59b4023966e113c2ae817f18d10046304846d03a5000e00180e9035a004407d80230062010c02a8b190a3204dc4a183a9009606c202ac0430022008c07d80f7000603a4053907500aa42ac0d84055802203ec07b8023014e41d4052815d097600c40218c3101fa000c0749085035a247c7e482bb045e15ec300806708ba42341fe83a901220174601811d0b920e2c1f64025804a029a021c01102e22c6400180e901f603dc0d6802302b60164012d0750361008e008811908050046008800301d2008c58c89428047004400180e908be192c001801101d2250c2749085035a0d8c7e582e10c021724003805c8023000c83e8111021a11d4090820703c200441d4839102b219ec0c94011800641f4088810b0f6a11d40f180e9004a008c1b6803302ee13a422c81af0406004413b402580060eac217907d03321ed4012907d021a081c23a81e10f6a42140d6817702ea13a419f83c3046a01da012c00301d22e2405d401183e20414108820f220e009402a846705423aaa001c1ad0a3613cc274800309e605f40088075035a13cc274805f208e0dcc03d807f01123ddc1cc8d4a8023010c1aa801101960bac05683f903b902b6008825701e90046008807500860d5427484f3097642140d68445015e10d408782d720fa02c405680f701f641d42498a0f04d621b2057c355088a070c0568493152a)))) (q (q (ReplayFast.packedGroup 6 0x20ac19b84e7102a09744114015801e00441408013207640740db857d02d604ac165804d10320b844098fcd005220742048015104208fc243905f2102197c258807c802b16fc24b8109074a0ddc012401182d6005447f800f11fa1914009903b061e000c3f988e5069216ac016884311ee014400880c4805b05ac00a88ff11fa004c80e88e500060d2481d830f059e003c47980eb09ba061c0698156802b05ac47e80132076407400483370692014447488e505c215dc3f9801111ce014c00a400f82d6003c03888fa801f004c23c82e1002600c423c835b0a7205ac016807113e225e416d833506920cdc4f9898d0b7e209c0d08033025626ec16583c5009e00a43d189cf0cfa0274205800f017d00ce0b5802d00e211e40098539006200cc2bc83350692209c0d0835b13e20cdc4f9863d12f216ac1878d15074e417c1fe89cf0976024c028809d01060d844f3819d028a275c06080eb1b1607ac14e403382d600b40388479002614e4018882704d20d6c4f8897905b60cd41a4833713e60c3c003825f02aa12544eb89e1210203fc07c907507d500c683c8012805b01c4009816b005a0d24004853913e2265c4f9847912f200fc170898c805b01c4016402f89aa0142016c0130a7205ac134804d132e209c09681b3005e27ac3238031020600cc016849513c201440419071058900ce17a80128063004c330840f07cd00be0b588270342265c0a48013203a40ec17082d3068226342bb805104fe0052016c013036605ac41381a10a7201344f581030c8e145c3ac86cf0f3a0d8c0098539009a05ac17082d3131a0fc40f690d4805712641304029805204a40ed402980e60302013c16b060d0056038816b0f6a0052012c1f303fe3a4a011c1ab102d00864d289a71356205c06f89a88017002c166401b80161d92004c01b041240e48428021004a0ce40388027001242dc0118615015209dc00380b30a59008e011802102ed0026011802102ee009c038908509de413421e83a90011009e0388030804b008c01081ce8047009419c802300362f04171828e8047009c0118021207242140b581b104ee02ac0818628804f008c81c814b0175009630e802500d6009c05080331fa1009e0cc802120f900960119039016e02ea011c31b0bee1642010c0210c3a40e418d80f701f604640124021a072006c0b88b050b22056c0b2820700fa046409c81b0803740e4009c0711285004604380830691003e0418050801b02141a4400b801e0044006800b16762cf45b18b010cee1aa43a08b5708e2010a005c011001a2d94007800b16a6166c009846108fa19345ab8b5b0e4e18243c6832516c5004e006801100162d4c0be8011001a2d8c009800f07522d5c0118b00801700440068b3d160200440068b6303f60044006801316c6003c0538b5707260ea42e88b4b00163f94022400d8026003c28180330042006c230837307260ea41ce83b5073e009c01185d108e22e4c5c18b6d16f643cc0dc802903f6057c297803b16fa169c006401b8042004c019800f00360dcc1d48027005a00ac597805f162d00b65c8805f16f500ae0308c41175e00bc2138676804f140c5c28c9d16462f0c0168c348037003c00d8477004e00ac6508c970072315459180130aba30d42978ca10a061f8c1cd8fe70eda066a015c01b08ee009c0108013001e017c015803717162e4c5bd80390aba2df201bc00f00861d0c355873b0dfe004c33b80370aba2ed45e88041178d00de00780430e861aac33b805f175d00ae007801b08ee009c02f8b17003611dc009800f0aba2c9c58d80391665009e009800f19723274655803918be15746208061165d006e010800f09fe00ac01b8b911912009c00d82b5179900de010800f006e2e1463f864d0e621aac33b8bc2806f008400780430e761c9c3268037170500ae590800f0c9a1c9c3c6802a805f140427e85d1094500ae007859b00422cbc5918b0321de0ad458340218066003c017803d004232e464e8bcd08ca193439886ab011a40cc60e8c2502da023c08c811b00d10086017803d001e166c28184ff0a02011c0118ca1178630d40dc803b0a5e0e6c015836b08d2154c0108c968047110423283a30045011e009800f0752157400c817d08c21934394873d0086315464b80391941010e28084fd014900f6007859b00262cbc5918b3308ca174402f864d162e1c9c1d4878d00322b6c593402f802600bc7f3803d014e0e4c1d4804308e62cba021c013005e3f9c01e80a708f6416c14f83a90726003c0228c4300863102022c5030a02184a021c0d70a0213f43088c35175e17440a68044807b004c00785011642323464490df185e0ea42ae801902fa31446418461007100be007850109fa1cec0178c7f164232242e883a3094900be3b6873b0d42004c007847b01ae029c1c983a920b60a7c0218047005e011465c8c430ba207ec005402f8026029c1d48393001e2f345d785d1007a00bc0058ba903022e6a023c50109fa10a45974045a0662d3c6128fc9150a2ffa021c013014e0ea43b686a1001e2c8c6508c9d178630d4819803d184207d460d404187a20ee201cc3d1038900862fc8c548027003c0108039002602e201cc471088500b61e986768027004426680210026003c016813b08a500b623284428043004c00884cd093a003c019802d08a6) (q (ReplayFast.packedGroup 5 0x6bc10840138016004c17380108027002c00982e70405004e167800b05ce05ac00a80e3005606a4011400f801e081c005401182d60cc2007c013000e164413b816b00120d24167801b001e0c0410881070b0e004401789ea801f006c01280130016001c2c882eb04ee075c0b5800902360464007803502360074080813301a20c52007c0ff0fe203e4007401b804a002c17581d503ae004c0048f472092006c06a811b2192009c07f813f20ea018a013c0350a79006e003859104ee00240b5818d04b21eb430e81bb064e13ac00d85e3047a058a012c00b000e16440ea80130c5605ec01280bd1f92063405d4025a0ca12ec0bd830f0016004c003859104ee075c00482cf0022046c01a801d867a04fc0318251061900460b581f106020844008858713d60bcc4d4401b87fa165416f401582d60c5a009c2e700150036041800c802305ac2c5801c801f01bc113400b802614e4007857d0026001c0b5801104d2013401288f90016125424c88f511e606cc0888f4f21022f8407f80f9217a089c83a8fcd090e15a404f822120f1002e012801302d6002c4748015004a05ac3f9801111f206a4007857d009a0b4c212814311ce3d3c0094015846e23fa005c00f02d600943f9801111f215f40268645002a002c2fa88ff00120d2409682b900a1002e0058015068e003c0b580250fe6004447c805b0eaa1b5c2be82d3084a06a4026864504d2006c2c085830ae2022c0de88f105320afc094400b802a003c0b580250fe6004447c805b0eaa1b5c2be82d3084a013413480070c4616f42df88f511ce0264005812d026a0d2447b800911fe0f3481b88f2802b0bbc007857d05a600940b5817906320052005c02502d6003c2be804d0b7e239c31185b90fe6004447c805b0eae1e2c3ac879d0eaa0b4c0d486450026009c00488ff0b560c64306800b08260b3c04d402785de1d540d4817905c2002a012c16b001e0a042be804d04d2004c0038811036600944158027069200a440982e103b2043c09c811e805305ac01f8fcb1029009e0b5800f050200944158013102206cc2be804d05b60044412854104d2069412f84d705ba0cbc24a8187004e208484080e501fe03e40a99075024e0192012c01302d6003c1408811036615f402682db002220942a08269000e002411b834906c60b7417080270522009424a88210222420407f80f920ea42f411380651f9a01bc2b48146804b003c2be804d0a8205ac1408013046e20540d9836305c2204c1448f2c802b002447f4011802a003c008828100264074167903b0afa05ac026854105c234541d3905f1022204c1fe881d097601442df8571040a) (ReplayFast.packedGroup 4 0x279c07582e50d1a025c3a286e506b20de430f89f103d2170c4f0400d802227cc00489eb0016000c17582e7104e0d2412789f112f20d0c2d5800d012636b2008c98d001227ac80e89a9004200244f5901d0362209c00d8349002e275c09080e5003e008c27389e7138e00444e783a70031008e004905f13d5007e0728349001227ac80e89a913e6093c26e821d0dd21a540068156802f00244f5901d1352001c02b8577002e007c4f98227043a082c10b86e305f2265a00dc009000627aa004c01b0a72006c4d480090b8a2634010c2d112f100763da800a8037002c66d89f103a2002600d800904ce0d22004c00904e227ca00dc01b003a278424a802113e1007600e897880430e2c005401b92f2333c00d8990803b14341aa81b1003a0bcc0098323001227ca00dcccf0012004a006c00d0102271a009c321063e0d22008c405099204ba007c1b10016003c17580e2801f09dc008800f0029004600882cf02d6006c00983230dda06ac374875d080e080c10c8349009200761fe835704de040a009c01102d6205c0d489a9084a0b3c00d85ab00160b8c08889811226080c0098be10b0e104200dc5cb002205ac2d5801b029e208414189e08037205c0d480208027003c2e58277002a16ac009801b17c208341a18f688037002c17182770232))) (q (ReplayFast.packedGroup 3 0x6005840305ce003c00182eb01c605ac00380110a7e004c005840305d60b9c071816b000e004429f800f036a06c400690950aee04a42f1820300a2126c0004013841a0d0c002400180023eba002cd39002601e47b38f5f00a2001401d83991d0e02d404a40139b5201b47b3800100a10046038801d0bb9003621d8d14801300042c3816b000f001c00489eb08ea002a003c00b00220bac006800913d6001c81d89a913e219248428349034600441678979002609cc2bb80230dd2275c273869504b6279a003c00b19b60c3c00489eb001a42141a48011059e001c1aa81a312f20cf42fe805d004612ec27884e713ae) (q (ReplayFast.packedGroup 1 0x6d40008393000a42542bb8093074e0f0c10180510b5a00246e48d5b0cc63ae2002c16b069209dc1068343002a00142d5858700a2024c6d580a30965) (ReplayFast.packedGroup 0 0x1c4005840305d60b9c167816b000e09dc071800f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22424 : (runProg 6 (evenMask 217) (s22424,get4 s22424 0) p22424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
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
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h68 h72 h76 h86 h88 h90 h98 h102 h108 h114 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u98 Z2570 98) 113) 114)
  have u118 := (R u114 (R u113 (R u98 Z2573 98) 113) 114)
  have u122 := (R u114 (R u113 (R u98 Z2575 98) 113) 114)
  have u82 := (R u114 (R u113 (R u98 Z2577 98) 113) 114)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22424 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4775 u72 72) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z990,Z5456,Z990,Z990⟩,⟨Z2032,Z6408,Z2032,Z2032⟩,⟨(R (R Z3175 u117 117) u121 121),(R Z7123 u108 108),(R (R Z3175 u117 117) u121 121),(R (R Z3175 u117 117) u121 121)⟩⟩,⟨⟨Z261,(R Z4877 u72 72),Z261,Z261⟩,⟨(R u24 Z1201 24),(R Z5757 u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2191,(R Z6656 u108 108),Z2191,Z2191⟩,⟨Z3412,(R Z7239 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R Z510 u90 90),(R Z5208 u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1481,(R Z5955 u68 68),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6757 u68 68) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3663,Z7597,Z3663,Z3663⟩⟩,⟨⟨(R u15 Z732 15),(R Z5341 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1787,Z6143,Z1787,Z1787⟩,⟨(R u24 Z2863 24),(R (R Z6914 u82 82) u116 116),(R u24 Z2863 24),(R u24 Z2863 24)⟩,⟨Z3817,(R (R Z7795 u116 116) u122 122),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4793 u72 72) u86 86),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u24 Z1077 24),(R Z5544 u90 90),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2048,(R Z6515 u108 108),Z2048,Z2048⟩,⟨(R u63 Z3233 63),(R Z7156 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z5064 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1296,(R Z5790 u102 102),Z1296,Z1296⟩,⟨(R Z2264 u12 12),(R (R Z6683 u108 108) u118 118),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3488,(R (R Z7273 u82 82) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z5233 u90 90),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1512,(R Z6007 u68 68),Z1512,Z1512⟩,⟨(R u49 Z2514 49),(R Z6809 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3692,(R Z7617 u122 122),Z3692,Z3692⟩⟩,⟨⟨(R u15 Z760 15),(R Z5365 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1837,(R Z6175 u82 82),Z1837,Z1837⟩,⟨Z2935,(R Z6977 u108 108),Z2935,Z2935⟩,⟨Z3862,(R (R Z7831 u116 116) u122 122),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4809 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1093,Z5653,Z1093,Z1093⟩,⟨Z2083,(R Z6591 u116 116),Z2083,Z2083⟩,⟨(R u63 Z3267 63),(R Z7181 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z406,Z5155,Z406,Z406⟩,⟨Z1364,(R Z5808 u102 102),Z1364,Z1364⟩,⟨Z2351,(R (R Z6708 u116 116) u122 122),Z2351,Z2351⟩,⟨Z3553,(R Z7350 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z657 79),Z5288,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6040,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2665,(R (R Z6854 u68 68) u118 118),Z2665,Z2665⟩,⟨Z3730,(R Z7664 u116 116),Z3730,Z3730⟩⟩,⟨⟨Z875,(R (R Z5383 u86 86) u102 102),Z875,Z875⟩,⟨Z1912,(R (R Z6214 u82 82) u108 108),Z1912,Z1912⟩,⟨(R u63 Z3037 63),(R (R Z7030 u108 108) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4856 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1185 24),Z5732,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2136,(R Z6620 u116 116),Z2136,Z2136⟩,⟨Z3327,(R Z7219 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z452 65),Z5191,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1426 76),Z5838,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2369,(R Z6735 u68 68),Z2369,Z2369⟩,⟨Z3613,(R Z7442 u118 118),Z3613,Z3613⟩⟩,⟨⟨Z706,(R Z5324 u86 86),Z706,Z706⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6090 u116 116),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2767,Z6888,Z2767,Z2767⟩,⟨Z3764,(R (R Z7726 u108 108) u122 122),Z3764,Z3764⟩⟩,⟨⟨(R (R Z969 u81 81) u115 115),(R Z5405 u86 86),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨(R Z1947 u34 34),(R Z6276 u108 108),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z3096,Z7069,Z3096,Z3096⟩,Z4543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4781 u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),Z5461,(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2036,(R Z6430 u108 108),Z2036,Z2036⟩,⟨Z3194,Z7137,Z3194,Z3194⟩⟩,⟨⟨Z268,(R Z4889 u72 72),Z268,Z268⟩,⟨Z1236,Z5768,Z1236,Z1236⟩,⟨(R Z2237 u108 108),(R Z6663 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3418,(R (R Z7246 u82 82) u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z531 15),Z5212,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,(R (R Z5964 u68 68) u82 82),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6762 u68 68) u82 82) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3670,(R Z7602 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z742 79),(R Z5347 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1798,Z6154,Z1798,Z1798⟩,⟨(R u24 Z2874 24),(R Z6930 u118 118),(R u24 Z2874 24),(R u24 Z2874 24)⟩,⟨Z3837,(R Z7808 u108 108),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4797 u72 72) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1081,(R (R Z5554 u90 90) u102 102),Z1081,Z1081⟩,⟨Z2052,Z6571,Z2052,Z2052⟩,⟨(R u63 Z3247 63),(R (R Z7165 u108 108) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5079 u86 86) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1302,(R Z5796 u102 102),Z1302,Z1302⟩,⟨Z2300,(R (R Z6688 u108 108) u122 122),Z2300,Z2300⟩,⟨Z3495,(R (R Z7280 u82 82) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z619 15),Z5262,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1516,(R Z6016 u68 68),Z1516,Z1516⟩,⟨(R (R u49 Z2524 49) u50 50),(R (R Z6813 u68 68) u108 108),(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,⟨Z3699,(R Z7622 u122 122),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z767 15),(R Z5370 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u98 Z1845 98),(R Z6187 u82 82),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2977,(R Z6989 u116 116),Z2977,Z2977⟩,⟨Z3868,(R (R Z7841 u116 116) u122 122),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4815 u72 72) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z5670,Z1129,Z1129⟩,⟨Z2105,(R Z6599 u122 122),Z2105,Z2105⟩,⟨(R u63 Z3271 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z5161 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1371,(R Z5812 u102 102),Z1371,Z1371⟩,⟨Z2357,(R Z6713 u68 68),Z2357,Z2357⟩,⟨Z3569,(R Z7382 u122 122),Z3569,Z3569⟩⟩,⟨⟨Z671,Z5311,Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6060,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2669 u50 50),(R (R Z6869 u68 68) u108 108),(R Z2669 u50 50),(R Z2669 u50 50)⟩,⟨Z3742,(R Z7678 u108 108),Z3742,Z3742⟩⟩,⟨⟨(R Z888 u50 50),(R (R Z5388 u86 86) u102 102),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R Z6220 u82 82),(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,⟨(R (R Z3068 u115 115) u121 121),(R (R Z7036 u118 118) u122 122),(R (R Z3068 u115 115) u121 121),(R (R Z3068 u115 115) u121 121)⟩,(R Z4191 u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4860 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1189 24),Z5737,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2142,(R Z6627 u122 122),Z2142,Z2142⟩,⟨Z3352,(R Z7223 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z476,(R Z5196 u86 86),Z476,Z476⟩,⟨(R u76 Z1439 76),Z5846,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2378,(R (R Z6743 u68 68) u108 108),Z2378,Z2378⟩,⟨Z3618,(R Z7467 u122 122),Z3618,Z3618⟩⟩,⟨⟨Z711,(R (R Z5328 u86 86) u90 90),Z711,Z711⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6099 u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2776 u50 50),(R Z6896 u108 108),(R Z2776 u50 50),(R Z2776 u50 50)⟩,⟨Z3773,(R (R Z7731 u116 116) u122 122),Z3773,Z3773⟩⟩,⟨⟨Z974,(R Z5410 u86 86),Z974,Z974⟩,⟨Z2001,(R Z6290 u122 122),Z2001,Z2001⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7099,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,(R Z4619 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4785 u72 72) u86 86) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1045,Z5470,Z1045,Z1045⟩,⟨Z2040,(R Z6442 u118 118),Z2040,Z2040⟩,⟨Z3201,(R Z7144 u122 122),Z3201,Z3201⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4894 u72 72),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R (R (R Z1283 u81 81) u90 90) u121 121),Z5774,(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨Z2244,(R Z6670 u122 122),Z2244,Z2244⟩,⟨Z3454,(R (R Z7260 u82 82) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5218,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1501,(R Z5978 u68 68),Z1501,Z1501⟩,⟨Z2475,(R (R Z6776 u68 68) u116 116),Z2475,Z2475⟩,⟨Z3682,(R Z7607 u108 108),Z3682,Z3682⟩⟩,⟨⟨(R u79 Z746 79),(R Z5352 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z6159 u116 116),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R (R (R (R Z2907 u88 88) u116 116) u118 118) u128 128),Z6939,(R (R (R (R Z2907 u88 88) u116 116) u118 118) u128 128),(R (R (R (R Z2907 u88 88) u116 116) u118 118) u128 128)⟩,⟨Z3847,(R (R Z7815 u116 116) u118 118),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4801 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1085,(R Z5571 u90 90),Z1085,Z1085⟩,⟨Z2062,Z6580,Z2062,Z2062⟩,⟨(R u127 Z3257 127),(R (R Z7170 u116 116) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u24 Z359 24),Z5091,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1306,(R Z5800 u102 102),Z1306,Z1306⟩,⟨Z2328,(R Z6696 u118 118),Z2328,Z2328⟩,⟨Z3505,(R (R (R Z7286 u82 82) u108 108) u122 122),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z630 15),Z5271,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1520,(R (R Z6022 u68 68) u118 118),Z1520,Z1520⟩,⟨(R u49 Z2598 49),(R Z6822 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3706,(R Z7627 u116 116),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z788 79),(R Z5374 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1874,(R Z6200 u82 82),Z1874,Z1874⟩,⟨(R Z2986 u50 50),(R Z7006 u116 116),(R Z2986 u50 50),(R Z2986 u50 50)⟩,⟨Z3876,(R (R (R Z7847 u108 108) u116 116) u122 122),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4827 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1167,Z5712,Z1167,Z1167⟩,⟨Z2110,Z6607,Z2110,Z2110⟩,⟨Z3318,(R Z7191 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z434 65),Z5166,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z5819,Z1395,Z1395⟩,⟨Z2361,(R Z6723 u68 68),Z2361,Z2361⟩,⟨Z3577,(R (R Z7397 u118 118) u122 122),Z3577,Z3577⟩⟩,⟨⟨Z693,(R Z5316 u86 86),Z693,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6075,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2705 49),(R (R (R Z6876 u68 68) u108 108) u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3749,(R Z7682 u116 116),Z3749,Z3749⟩⟩,⟨⟨Z940,(R Z5395 u86 86),Z940,Z940⟩,⟨Z1932,(R (R Z6227 u82 82) u118 118),Z1932,Z1932⟩,⟨Z3085,(R Z7045 u82 82),Z3085,Z3085⟩,(R Z4271 u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4865 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1193 24),Z5742,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2152,(R Z6636 u108 108),Z2152,Z2152⟩,⟨Z3375,(R Z7227 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R Z483 u12 12),(R Z5200 u86 86),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1454,Z5855,Z1454,Z1454⟩,⟨Z2386,(R (R Z6747 u68 68) u122 122),Z2386,Z2386⟩,⟨Z3644,(R (R Z7481 u108 108) u118 118),Z3644,Z3644⟩⟩,⟨⟨Z716,(R (R Z5332 u86 86) u90 90),Z716,Z716⟩,⟨(R u114 (R u98 Z1758 98) 114),Z6111,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R u63 Z2814 63),(R Z6901 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3795,(R Z7779 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R u24 Z981 24),(R Z5415 u86 86),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2007,Z6323,Z2007,Z2007⟩,⟨(R u63 Z3126 63),Z7103,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4766 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4789 u72 72) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R Z5536 u90 90),(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,⟨Z2044,(R Z6448 u122 122),Z2044,Z2044⟩,⟨(R (R (R Z3225 u118 118) u122 122) u128 128),(R Z7151 u122 122),(R (R (R Z3225 u118 118) u122 122) u128 128),(R (R (R Z3225 u118 118) u122 122) u128 128)⟩⟩,⟨⟨Z300,(R Z5057 u86 86),Z300,Z300⟩,⟨Z1292,Z5783,Z1292,Z1292⟩,⟨Z2254,(R Z6676 u108 108),Z2254,Z2254⟩,⟨Z3460,(R (R Z7267 u82 82) u108 108),Z3460,Z3460⟩⟩,⟨⟨(R u76 Z594 76),(R Z5223 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1507,(R Z5996 u68 68),Z1507,Z1507⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6786 u68 68),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3688,Z7612,Z3688,Z3688⟩⟩,⟨⟨(R u79 Z751 79),(R Z5361 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1827,(R Z6170 u82 82),Z1827,Z1827⟩,⟨(R u49 Z2917 49),(R Z6945 u122 122),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3858,(R (R Z7824 u108 108) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4805 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1089 24),Z5601,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6587,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3261 127),(R Z7175 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u24 Z369 24),(R Z5114 u90 90),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1311,(R Z5804 u102 102),Z1311,Z1311⟩,⟨Z2345,(R (R Z6703 u116 116) u118 118),Z2345,Z2345⟩,⟨Z3525,(R (R (R Z7292 u82 82) u118 118) u122 122),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z646 79),(R Z5277 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1536,(R (R Z6028 u68 68) u122 122),Z1536,Z1536⟩,⟨Z2653,(R (R Z6836 u68 68) u116 116),Z2653,Z2653⟩,⟨Z3719,(R Z7642 u122 122),Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5378 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1892,(R Z6207 u82 82),Z1892,Z1892⟩,⟨Z3018,(R Z7026 u122 122),Z3018,Z3018⟩,Z3881⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4852 u72 72),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1179 u88 88),(R Z5718 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2131 u97 97),Z6615,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3323,(R (R Z7199 u82 82) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z446 65),Z5180,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,Z5824,Z1407,Z1407⟩,⟨Z2365,(R (R Z6730 u68 68) u122 122),Z2365,Z2365⟩,⟨Z3591,(R Z7422 u122 122),Z3591,Z3591⟩⟩,⟨⟨Z697,(R Z5320 u86 86),Z697,Z697⟩,⟨Z1629,(R Z6084 u108 108),Z1629,Z1629⟩,⟨Z2755,(R (R (R Z6882 u68 68) u116 116) u122 122),Z2755,Z2755⟩,⟨Z3760,(R Z7715 u116 116),Z3760,Z3760⟩⟩,⟨⟨Z960,(R Z5401 u86 86),Z960,Z960⟩,⟨Z1939,(R (R Z6232 u82 82) u122 122),Z1939,Z1939⟩,⟨Z3092,(R (R Z7051 u82 82) u118 118),Z3092,Z3092⟩,(R Z4303 u86 86)⟩⟩,⟨⟨⟨Z247,(R (R Z4872 u72 72) u102 102),Z247,Z247⟩,⟨(R u24 Z1197 24),(R Z5753 u102 102),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2169,(R Z6647 u118 118),Z2169,Z2169⟩,⟨Z3393,(R (R Z7233 u82 82) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u76 Z489 76),(R Z5204 u86 86),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1471,Z5864,Z1471,Z1471⟩,⟨(R Z2396 u102 102),(R (R Z6752 u68 68) u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3651,Z7581,Z3651,Z3651⟩⟩,⟨⟨Z721,(R (R Z5337 u86 86) u90 90),Z721,Z721⟩,⟨Z1771,Z6128,Z1771,Z1771⟩,⟨(R u127 Z2852 127),(R Z6906 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3810,(R (R Z7788 u108 108) u116 116),Z3810,Z3810⟩⟩,⟨⟨Z985,Z5432,Z985,Z985⟩,⟨Z2028,(R Z6342 u118 118),Z2028,Z2028⟩,⟨(R u63 Z3140 63),(R Z7116 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4771 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4776 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5457,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2033,Z6414,Z2033,Z2033⟩,⟨Z3177,(R Z7125 u116 116),Z3177,Z3177⟩⟩,⟨⟨Z262,(R Z4879 u72 72),Z262,Z262⟩,⟨(R u24 Z1202 24),(R Z5758 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2198,Z6659,Z2198,Z2198⟩,⟨Z3413,(R Z7241 u82 82),Z3413,Z3413⟩⟩,⟨⟨Z512,Z5209,Z512,Z512⟩,⟨Z1492,(R Z5959 u68 68),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3665,Z7599,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z734 15),(R Z5342 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1788,Z6147,Z1788,Z1788⟩,⟨(R u24 Z2866 24),(R (R Z6915 u82 82) u118 118),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3823,(R Z7800 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4794 u72 72) u86 86),Z35,Z35⟩,⟨(R u24 Z1078 24),(R Z5545 u90 90),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2049,(R Z6516 u108 108),Z2049,Z2049⟩,⟨(R u63 Z3237 63),(R Z7157 u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z5073 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1297,(R Z5791 u102 102),Z1297,Z1297⟩,⟨(R Z2265 u12 12),(R (R Z6684 u108 108) u118 118),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3489,(R (R Z7275 u82 82) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z5237,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1513,(R (R Z6011 u68 68) u108 108),Z1513,Z1513⟩,⟨(R u49 Z2515 49),(R Z6810 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3694,(R Z7618 u108 108),Z3694,Z3694⟩⟩,⟨⟨(R u15 Z761 15),(R Z5366 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1838,(R Z6176 u82 82),Z1838,Z1838⟩,⟨Z2966,(R Z6979 u116 116),Z2966,Z2966⟩,⟨Z3863,(R (R Z7834 u108 108) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4810 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1094,Z5656,Z1094,Z1094⟩,⟨Z2084,(R Z6595 u118 118),Z2084,Z2084⟩,⟨(R u63 Z3268 63),(R (R Z7183 u82 82) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z5157 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1366,(R Z5809 u102 102),Z1366,Z1366⟩,⟨Z2352,(R (R Z6710 u118 118) u122 122),Z2352,Z2352⟩,⟨Z3563,(R Z7367 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z658 79),Z5289,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6044,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2666,(R (R Z6860 u68 68) u116 116),Z2666,Z2666⟩,⟨Z3732,(R Z7668 u108 108),Z3732,Z3732⟩⟩,⟨⟨Z885,(R (R Z5385 u86 86) u102 102),Z885,Z885⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R Z6215 u82 82) u108 108),(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,⟨(R u127 Z3050 127),(R Z7031 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4857 u72 72),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u24 Z1186 24),Z5733,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2137,(R Z6622 u118 118),Z2137,Z2137⟩,⟨Z3328,(R Z7220 u82 82),Z3328,Z3328⟩⟩,⟨⟨Z455,(R Z5193 u86 86),Z455,Z455⟩,⟨(R u76 Z1428 76),Z5839,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2372,(R Z6736 u68 68),Z2372,Z2372⟩,⟨Z3614,(R Z7458 u116 116),Z3614,Z3614⟩⟩,⟨⟨Z708,(R Z5325 u86 86),Z708,Z708⟩,⟨(R (R Z1657 u88 88) u128 128),(R Z6091 u116 116),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2769,Z6890,Z2769,Z2769⟩,⟨Z3765,(R Z7727 u116 116),Z3765,Z3765⟩⟩,⟨⟨Z970,(R Z5406 u86 86),Z970,Z970⟩,⟨(R Z1950 u34 34),Z6280,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z3097,Z7071,Z3097,Z3097⟩,Z4561⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4782 u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,Z5462,Z1023,Z1023⟩,⟨Z2037,Z6436,Z2037,Z2037⟩,⟨Z3195,(R Z7140 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z270,(R Z4890 u72 72),Z270,Z270⟩,⟨Z1248,Z5769,Z1248,Z1248⟩,⟨(R Z2238 u108 108),(R Z6664 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3420,(R (R Z7247 u82 82) u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5213 u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1497,(R Z5966 u68 68),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6763 u68 68) u82 82) u122 122),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3672,(R Z7604 u122 122),Z3672,Z3672⟩⟩,⟨⟨(R u79 Z743 79),(R Z5348 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6155,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u24 Z2875 24),(R Z6931 u122 122),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3841,(R (R Z7809 u108 108) u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4798 u72 72) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5555 u90 90) u102 102),Z1082,Z1082⟩,⟨Z2053,Z6572,Z2053,Z2053⟩,⟨(R u127 Z3253 127),(R (R Z7166 u108 108) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z5085 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1303,(R Z5797 u102 102),Z1303,Z1303⟩,⟨Z2318,(R Z6691 u116 116),Z2318,Z2318⟩,⟨Z3496,(R (R Z7282 u82 82) u122 122),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z620 15),Z5265,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1517,(R (R Z6017 u68 68) u116 116),Z1517,Z1517⟩,⟨(R u49 Z2595 49),(R Z6814 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3701,(R Z7623 u108 108),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z768 15),(R Z5371 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),(R Z6192 u82 82),(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨Z2978,(R Z6990 u118 118),Z2978,Z2978⟩,⟨Z3873,(R (R Z7843 u108 108) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4819 u72 72) u90 90),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u24 Z1130 24),(R Z5675 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2107,(R Z6600 u122 122),Z2107,Z2107⟩,⟨(R u63 Z3272 63),(R (R Z7187 u82 82) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z5162 u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1375,(R Z5813 u102 102),Z1375,Z1375⟩,⟨Z2358,(R (R Z6714 u68 68) u82 82),Z2358,Z2358⟩,⟨Z3572,(R (R Z7389 u108 108) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z688,(R (R Z5313 u86 86) u90 90),Z688,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6067,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2670 u50 50),(R (R Z6871 u68 68) u116 116),(R Z2670 u50 50),(R Z2670 u50 50)⟩,⟨Z3745,(R (R Z7679 u108 108) u116 116),Z3745,Z3745⟩⟩,⟨⟨(R Z889 u50 50),(R Z5391 u86 86),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z6222 u82 82) u116 116),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z3071,(R Z7040 u82 82),Z3071,Z3071⟩,Z4193⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4861 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1190 24),Z5738,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2146,(R Z6628 u122 122),Z2146,Z2146⟩,⟨Z3357,(R (R Z7224 u82 82) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z478,(R Z5197 u86 86),Z478,Z478⟩,⟨(R u76 Z1440 76),Z5847,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2380,(R Z6744 u68 68),Z2380,Z2380⟩,⟨Z3619,(R Z7471 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z712,(R (R Z5329 u86 86) u90 90),Z712,Z712⟩,⟨(R u114 (R u98 Z1752 98) 114),(R Z6100 u122 122),(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R Z2778 u50 50),(R Z6898 u116 116),(R Z2778 u50 50),(R Z2778 u50 50)⟩,⟨Z3774,(R (R Z7732 u118 118) u122 122),Z3774,Z3774⟩⟩,⟨⟨(R u24 Z976 24),(R Z5412 u86 86),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2002,(R Z6292 u122 122),Z2002,Z2002⟩,⟨(R (R (R Z3122 u108 108) u116 116) u128 128),Z7100,(R (R (R Z3122 u108 108) u116 116) u128 128),(R (R (R Z3122 u108 108) u116 116) u128 128)⟩,(R Z4751 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4786 u72 72) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,(R Z5511 u90 90),Z1046,Z1046⟩,⟨Z2041,(R Z6445 u122 122),Z2041,Z2041⟩,⟨Z3203,(R Z7147 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z4898 u72 72),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R (R (R Z1285 u81 81) u90 90) u121 121),Z5777,(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,⟨Z2245,(R Z6671 u122 122),Z2245,Z2245⟩,⟨Z3455,(R (R Z7262 u82 82) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z551 79),Z5219,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1504,(R Z5980 u68 68),Z1504,Z1504⟩,⟨Z2477,(R (R Z6777 u68 68) u118 118),Z2477,Z2477⟩,⟨Z3683,Z7608,Z3683,Z3683⟩⟩,⟨⟨(R u79 Z747 79),(R Z5353 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1818,(R Z6163 u118 118),Z1818,Z1818⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),(R Z6941 u108 108),(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩,⟨Z3848,(R (R Z7816 u116 116) u122 122),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4802 u72 72),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1086,(R Z5573 u90 90),Z1086,Z1086⟩,⟨Z2064,(R Z6582 u108 108),Z2064,Z2064⟩,⟨(R u127 Z3258 127),(R (R Z7171 u116 116) u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z364,(R Z5104 u90 90),Z364,Z364⟩,⟨Z1307,(R Z5801 u102 102),Z1307,Z1307⟩,⟨Z2338,(R Z6699 u122 122),Z2338,Z2338⟩,⟨Z3506,(R (R Z7287 u82 82) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z632 15),Z5272,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1526,(R (R Z6023 u68 68) u118 118),Z1526,Z1526⟩,⟨(R u49 Z2606 49),(R (R Z6824 u68 68) u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3713,(R Z7629 u122 122),Z3713,Z3713⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5375 u86 86),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1875,(R Z6202 u82 82),Z1875,Z1875⟩,⟨(R Z2989 u50 50),(R Z7013 u116 116),(R Z2989 u50 50),(R Z2989 u50 50)⟩,⟨Z3878,(R (R (R Z7848 u108 108) u118 118) u122 122),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4849 u72 72),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1168,Z5714,Z1168,Z1168⟩,⟨Z2116,Z6608,Z2116,Z2116⟩,⟨Z3319,(R Z7193 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z437 65),Z5172,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1398,Z5820,Z1398,Z1398⟩,⟨Z2362,(R Z6727 u68 68),Z2362,Z2362⟩,⟨Z3578,(R Z7418 u108 108),Z3578,Z3578⟩⟩,⟨⟨Z694,(R Z5317 u86 86),Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6079,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2706 49),(R (R (R Z6877 u68 68) u108 108) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3756,(R (R Z7687 u118 118) u122 122),Z3756,Z3756⟩⟩,⟨⟨Z941,(R Z5397 u86 86),Z941,Z941⟩,⟨Z1933,(R (R Z6228 u82 82) u118 118),Z1933,Z1933⟩,⟨Z3086,(R Z7046 u82 82),Z3086,Z3086⟩,(R Z4297 u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4866 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1194 24),Z5747,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2155,Z6639,Z2155,Z2155⟩,⟨Z3378,(R Z7229 u82 82),Z3378,Z3378⟩⟩,⟨⟨Z484,(R Z5201 u86 86),Z484,Z484⟩,⟨Z1465,Z5856,Z1465,Z1465⟩,⟨Z2387,(R (R Z6748 u68 68) u82 82),Z2387,Z2387⟩,⟨Z3645,(R (R Z7486 u116 116) u118 118),Z3645,Z3645⟩⟩,⟨⟨Z717,(R (R Z5333 u86 86) u90 90),Z717,Z717⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6117,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u63 Z2826 63),(R Z6902 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3797,(R Z7780 u118 118),Z3797,Z3797⟩⟩,⟨⟨(R u24 Z982 24),(R Z5416 u86 86),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2009,(R Z6330 u108 108),Z2009,Z2009⟩,⟨(R u63 Z3127 63),(R Z7104 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4768 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4790 u72 72) u86 86) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R Z5539 u90 90),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,⟨Z2045,(R Z6475 u108 108),Z2045,Z2045⟩,⟨(R (R Z3227 u118 118) u128 128),(R Z7153 u108 108),(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩,⟨⟨(R u15 Z308 15),Z5058,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1293,Z5784,Z1293,Z1293⟩,⟨Z2256,(R (R Z6678 u108 108) u116 116),Z2256,Z2256⟩,⟨Z3462,(R (R Z7269 u82 82) u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u76 Z603 76),(R Z5224 u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1508,(R Z5999 u68 68),Z1508,Z1508⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z6790 u68 68) u116 116),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3689,(R Z7613 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u79 Z752 79),(R Z5362 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,(R Z6171 u82 82),Z1828,Z1828⟩,⟨(R u49 Z2920 49),(R Z6968 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3859,(R (R Z7826 u108 108) u122 122),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4806 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1090 24),Z5602,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R Z2079 u72 72) u102 102),Z6588,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z7177 u82 82),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u24 Z370 24),(R Z5139 u102 102),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1314,(R Z5805 u102 102),Z1314,Z1314⟩,⟨Z2348,(R (R Z6704 u116 116) u118 118),Z2348,Z2348⟩,⟨Z3536,Z7324,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z647 79),(R Z5280 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1542,Z6031,Z1542,Z1542⟩,⟨Z2655,(R (R Z6838 u68 68) u122 122),Z2655,Z2655⟩,⟨Z3725,(R Z7655 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5379 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1894,(R Z6210 u82 82),Z1894,Z1894⟩,⟨(R u63 Z3019 63),(R Z7027 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3882⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4853 u72 72),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1180 u88 88),(R Z5720 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2133 u97 97) u121 121),Z6616,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3324,(R (R Z7200 u82 82) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z447 65),Z5182,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z5826,Z1409,Z1409⟩,⟨Z2366,(R (R Z6731 u68 68) u82 82),Z2366,Z2366⟩,⟨Z3593,(R Z7429 u108 108),Z3593,Z3593⟩⟩,⟨⟨Z703,(R Z5321 u86 86),Z703,Z703⟩,⟨Z1644,Z6087,Z1644,Z1644⟩,⟨Z2756,(R (R (R Z6883 u68 68) u118 118) u122 122),Z2756,Z2756⟩,⟨Z3761,(R Z7717 u122 122),Z3761,Z3761⟩⟩,⟨⟨(R (R Z965 u81 81) u115 115),(R Z5402 u86 86),(R (R Z965 u81 81) u115 115),(R (R Z965 u81 81) u115 115)⟩,⟨Z1940,Z6242,Z1940,Z1940⟩,⟨Z3093,(R (R Z7052 u82 82) u122 122),Z3093,Z3093⟩,Z4325⟩⟩,⟨⟨⟨Z249,(R (R Z4873 u72 72) u102 102),Z249,Z249⟩,⟨(R u24 Z1198 24),(R Z5754 u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u98 Z2171 98),(R Z6648 u118 118),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3395,(R (R Z7235 u82 82) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u76 Z496 76),(R Z5205 u86 86),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1478,Z5865,Z1478,Z1478⟩,⟨(R Z2399 u102 102),(R (R Z6753 u68 68) u82 82),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3652,(R Z7583 u108 108),Z3652,Z3652⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5338 u86 86) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1774,Z6135,Z1774,Z1774⟩,⟨(R (R Z2855 u115 115) u117 117),(R Z6908 u82 82),(R (R Z2855 u115 115) u117 117),(R (R Z2855 u115 115) u117 117)⟩,⟨Z3811,(R (R Z7790 u108 108) u122 122),Z3811,Z3811⟩⟩,⟨⟨Z986,Z5443,Z986,Z986⟩,⟨Z2029,(R Z6344 u118 118),Z2029,Z2029⟩,⟨(R u127 Z3153 127),Z7119,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4772 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4779 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5459,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2034,Z6423,Z2034,Z2034⟩,⟨Z3182,(R Z7126 u118 118),Z3182,Z3182⟩⟩,⟨⟨Z263,(R Z4880 u72 72),Z263,Z263⟩,⟨(R u24 Z1204 24),(R Z5759 u102 102),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2212,Z6660,Z2212,Z2212⟩,⟨Z3415,(R (R Z7243 u82 82) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z524 15),Z5210,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1494,(R (R Z5962 u68 68) u82 82),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6760 u68 68) u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3666,(R Z7600 u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5343 u86 86) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1789,(R Z6151 u108 108),Z1789,Z1789⟩,⟨Z2871,(R (R Z6916 u82 82) u122 122),Z2871,Z2871⟩,⟨Z3829,(R Z7801 u118 118),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4795 u72 72) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1079 24),(R Z5550 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2050,(R Z6523 u116 116),Z2050,Z2050⟩,⟨(R u63 Z3238 63),(R Z7160 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5074 u86 86) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1298,(R Z5792 u102 102),Z1298,Z1298⟩,⟨(R Z2267 u12 12),(R (R Z6686 u108 108) u122 122),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3491,(R (R Z7276 u82 82) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z5248,(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1514,(R (R Z6012 u68 68) u108 108),Z1514,Z1514⟩,⟨(R u49 Z2518 49),(R Z6811 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3696,Z7619,Z3696,Z3696⟩⟩,⟨⟨(R u15 Z762 15),(R Z5367 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1843,(R Z6182 u82 82),Z1843,Z1843⟩,⟨Z2969,(R Z6980 u118 118),Z2969,Z2969⟩,⟨Z3864,(R (R Z7836 u108 108) u122 122),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4811 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z5657,Z1095,Z1095⟩,⟨Z2102,(R Z6596 u118 118),Z2102,Z2102⟩,⟨(R u63 Z3269 63),(R Z7184 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z5159 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1369,(R Z5810 u102 102),Z1369,Z1369⟩,⟨Z2354,(R (R Z6711 u118 118) u122 122),Z2354,Z2354⟩,⟨Z3564,(R Z7374 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u79 Z660 79),Z5307,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6051,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2667,(R (R Z6866 u68 68) u116 116),Z2667,Z2667⟩,⟨Z3733,(R Z7670 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R Z886 u50 50),(R (R Z5386 u86 86) u102 102),(R Z886 u50 50),(R Z886 u50 50)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z6216 u82 82) u108 108),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z3051 127),(R (R Z7034 u116 116) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4147⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4858 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1187 24),Z5735,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2139,(R Z6623 u118 118),Z2139,Z2139⟩,⟨Z3345,(R Z7221 u82 82),Z3345,Z3345⟩⟩,⟨⟨Z459,(R (R Z5194 u86 86) u90 90),Z459,Z459⟩,⟨(R u76 Z1430 76),Z5843,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2375,(R Z6737 u68 68),Z2375,Z2375⟩,⟨Z3615,Z7461,Z3615,Z3615⟩⟩,⟨⟨Z709,(R Z5326 u86 86),Z709,Z709⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6095 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2773,Z6892,Z2773,Z2773⟩,⟨Z3767,(R Z7728 u118 118),Z3767,Z3767⟩⟩,⟨⟨(R u24 Z971 24),(R Z5408 u86 86),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1977,(R Z6282 u116 116),Z1977,Z1977⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R Z7080 u118 118),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,Z4581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4783 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1025,Z5463,Z1025,Z1025⟩,⟨Z2038,(R Z6438 u116 116),Z2038,Z2038⟩,⟨Z3199,(R Z7142 u116 116),Z3199,Z3199⟩⟩,⟨⟨Z272,(R Z4891 u72 72),Z272,Z272⟩,⟨Z1259,Z5772,Z1259,Z1259⟩,⟨(R Z2240 u108 108),(R Z6667 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3451,(R Z7257 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5214,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1499,(R Z5968 u68 68),Z1499,Z1499⟩,⟨Z2454,(R Z6768 u68 68),Z2454,Z2454⟩,⟨Z3677,Z7605,Z3677,Z3677⟩⟩,⟨⟨(R u79 Z744 79),(R Z5349 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1814 u97 97) u115 115),Z6156,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u24 Z2878 24),Z6933,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3842,(R (R Z7811 u108 108) u122 122),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4799 u72 72) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1083,(R Z5566 u90 90),Z1083,Z1083⟩,⟨Z2055,Z6578,Z2055,Z2055⟩,⟨(R u127 Z3254 127),(R Z7167 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z349 u72 72),(R Z5086 u86 86),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1304,(R Z5798 u102 102),Z1304,Z1304⟩,⟨Z2319,(R Z6692 u116 116),Z2319,Z2319⟩,⟨Z3498,(R (R (R Z7284 u82 82) u108 108) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z621 15),Z5267,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1518,(R (R Z6018 u68 68) u116 116),Z1518,Z1518⟩,⟨(R u49 Z2596 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3703,(R (R Z7624 u108 108) u116 116),Z3703,Z3703⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5372 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1871,(R Z6198 u82 82),Z1871,Z1871⟩,⟨Z2981,(R Z6991 u122 122),Z2981,Z2981⟩,⟨Z3874,(R (R Z7844 u108 108) u118 118),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z148,(R (R Z4823 u72 72) u90 90),Z148,Z148⟩,⟨(R u24 Z1136 24),Z5710,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2108,Z6603,Z2108,Z2108⟩,⟨(R u63 Z3274 63),(R Z7189 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z5163 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,(R Z5814 u102 102),Z1390,Z1390⟩,⟨Z2359,(R Z6716 u68 68),Z2359,Z2359⟩,⟨Z3574,(R Z7392 u116 116),Z3574,Z3574⟩⟩,⟨⟨Z689,(R Z5314 u86 86),Z689,Z689⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6068,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2671 u50 50),(R (R Z6874 u68 68) u108 108),(R Z2671 u50 50),(R Z2671 u50 50)⟩,⟨Z3746,(R (R Z7680 u108 108) u118 118),Z3746,Z3746⟩⟩,⟨⟨Z917,(R Z5393 u86 86),Z917,Z917⟩,⟨Z1926,(R (R Z6223 u82 82) u116 116),Z1926,Z1926⟩,⟨Z3074,(R Z7042 u82 82),Z3074,Z3074⟩,Z4195⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4862 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1191 24),Z5740,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2148,Z6631,Z2148,Z2148⟩,⟨Z3359,(R (R Z7225 u82 82) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R Z481 u12 12),(R Z5198 u86 86),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R Z1442 u90 90),Z5853,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2381,(R (R Z6745 u68 68) u116 116),Z2381,Z2381⟩,⟨Z3620,(R Z7472 u118 118),Z3620,Z3620⟩⟩,⟨⟨Z714,(R (R Z5330 u86 86) u90 90),Z714,Z714⟩,⟨(R u98 Z1753 98),(R Z6103 u82 82),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2779 u50 50),(R Z6899 u118 118),(R Z2779 u50 50),(R Z2779 u50 50)⟩,⟨Z3793,(R Z7771 u108 108),Z3793,Z3793⟩⟩,⟨⟨(R u24 Z977 24),(R Z5413 u86 86),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2004,Z6298,Z2004,Z2004⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z7101,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,(R (R Z4752 u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4787 u72 72) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1048,(R Z5532 u90 90),Z1048,Z1048⟩,⟨Z2042,(R Z6446 u122 122),Z2042,Z2042⟩,⟨Z3213,(R Z7149 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4899 u72 72),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R (R Z1286 u81 81) u90 90) u121 121),Z5778,(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,⟨Z2248,(R Z6672 u122 122),Z2248,Z2248⟩,⟨Z3456,(R (R Z7263 u82 82) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z556 79),Z5220,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1505,(R Z5994 u68 68),Z1505,Z1505⟩,⟨Z2478,(R (R Z6778 u68 68) u122 122),Z2478,Z2478⟩,⟨Z3684,(R Z7609 u116 116),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z749 79),(R Z5359 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1824,(R Z6167 u122 122),Z1824,Z1824⟩,⟨(R (R (R (R Z2911 u88 88) u116 116) u118 118) u128 128),(R Z6943 u116 116),(R (R (R (R Z2911 u88 88) u116 116) u118 118) u128 128),(R (R (R (R Z2911 u88 88) u116 116) u118 118) u128 128)⟩,⟨Z3849,(R (R Z7817 u118 118) u122 122),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4803 u72 72),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 Z1087 24),(R Z5585 u90 90),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2073,(R Z6583 u108 108),Z2073,Z2073⟩,⟨(R u127 Z3259 127),(R (R Z7172 u118 118) u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z5106 u90 90) u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1308,(R Z5802 u102 102),Z1308,Z1308⟩,⟨Z2342,(R Z6700 u122 122),Z2342,Z2342⟩,⟨Z3517,(R (R (R Z7290 u82 82) u116 116) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z634 15),Z5274,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1529,(R (R Z6026 u68 68) u122 122),Z1529,Z1529⟩,⟨(R u49 Z2608 49),(R (R Z6826 u68 68) u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3716,(R (R Z7631 u116 116) u122 122),Z3716,Z3716⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5376 u86 86),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1879,(R Z6203 u82 82),Z1879,Z1879⟩,⟨(R Z2990 u50 50),(R Z7019 u116 116),(R Z2990 u50 50),(R Z2990 u50 50)⟩,⟨Z3879,(R (R Z7850 u116 116) u122 122),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4850 u72 72) u102 102),Z164,Z164⟩,⟨(R Z1176 u88 88),Z5715,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2122,(R Z6611 u108 108),Z2122,Z2122⟩,⟨Z3320,(R Z7195 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z440 65),Z5178,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,Z5821,Z1401,Z1401⟩,⟨Z2363,(R (R Z6728 u68 68) u116 116),Z2363,Z2363⟩,⟨Z3579,Z7419,Z3579,Z3579⟩⟩,⟨⟨Z695,(R (R Z5318 u86 86) u102 102),Z695,Z695⟩,⟨Z1606,Z6080,Z1606,Z1606⟩,⟨(R u49 Z2707 49),(R (R Z6878 u68 68) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3758,(R Z7702 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z948,(R Z5399 u86 86),Z948,Z948⟩,⟨Z1934,(R (R Z6230 u82 82) u122 122),Z1934,Z1934⟩,⟨Z3087,(R (R Z7048 u82 82) u108 108),Z3087,Z3087⟩,(R Z4299 u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4868 u72 72) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1195 24),Z5750,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2162 u34 34),Z6640,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3380,(R Z7230 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R Z485 u12 12),(R Z5202 u86 86),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1469,Z5858,Z1469,Z1469⟩,⟨Z2390,(R (R Z6749 u68 68) u82 82),Z2390,Z2390⟩,⟨Z3647,(R (R Z7488 u118 118) u122 122),Z3647,Z3647⟩⟩,⟨⟨Z718,(R (R Z5335 u86 86) u90 90),Z718,Z718⟩,⟨Z1765,Z6119,Z1765,Z1765⟩,⟨(R u127 Z2840 127),(R Z6904 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3799,(R Z7782 u108 108),Z3799,Z3799⟩⟩,⟨⟨(R u24 Z983 24),(R Z5417 u86 86),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2025,(R Z6332 u108 108),Z2025,Z2025⟩,⟨(R u63 Z3128 63),(R Z7105 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4769 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4791 u72 72) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R Z5540 u90 90),(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,⟨Z2046,(R Z6483 u116 116),Z2046,Z2046⟩,⟨(R (R (R Z3229 u118 118) u122 122) u128 128),Z7154,(R (R (R Z3229 u118 118) u122 122) u128 128),(R (R (R Z3229 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R u15 Z309 15),(R Z5059 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1294,Z5788,Z1294,Z1294⟩,⟨Z2259,(R (R Z6679 u108 108) u116 116),Z2259,Z2259⟩,⟨Z3465,(R (R Z7270 u82 82) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z5225 u90 90),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1510,(R Z6000 u68 68),Z1510,Z1510⟩,⟨(R Z2504 u128 128),(R (R Z6791 u68 68) u118 118),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3690,Z7614,Z3690,Z3690⟩⟩,⟨⟨(R u79 Z753 79),(R Z5363 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1835,(R Z6172 u82 82),Z1835,Z1835⟩,⟨(R u49 Z2921 49),(R Z6969 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3860,(R Z7827 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4807 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1091 24),Z5610,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z6589 u116 116),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u63 Z3265 63),(R Z7179 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u24 Z372 24),Z5147,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1341,(R Z5806 u102 102),Z1341,Z1341⟩,⟨Z2349,(R (R Z6706 u116 116) u122 122),Z2349,Z2349⟩,⟨Z3546,(R Z7329 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z648 79),(R Z5281 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6035 u82 82),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2656,(R Z6850 u68 68),Z2656,Z2656⟩,⟨Z3726,(R Z7657 u116 116),Z3726,Z3726⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5380 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1896,(R Z6211 u82 82),Z1896,Z1896⟩,⟨(R u63 Z3024 63),(R (R Z7028 u108 108) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3883⟩⟩,⟨⟨⟨Z194,(R Z4854 u72 72),Z194,Z194⟩,⟨(R u24 Z1183 24),(R Z5721 u102 102),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6618 u116 116),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3325,(R (R Z7201 u82 82) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z449 65),Z5188,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,Z5827,Z1412,Z1412⟩,⟨Z2367,(R Z6732 u68 68),Z2367,Z2367⟩,⟨Z3596,Z7436,Z3596,Z3596⟩⟩,⟨⟨Z704,(R Z5322 u86 86),Z704,Z704⟩,⟨(R (R Z1654 u88 88) u128 128),Z6088,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2761,(R Z6884 u82 82),Z2761,Z2761⟩,⟨Z3762,(R Z7720 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R (R Z966 u81 81) u115 115),(R Z5403 u86 86),(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨Z1944,Z6272,Z1944,Z1944⟩,⟨Z3094,(R Z7066 u118 118),Z3094,Z3094⟩,Z4327⟩⟩,⟨⟨⟨Z251,(R (R Z4874 u72 72) u102 102),Z251,Z251⟩,⟨(R u24 Z1199 24),(R Z5755 u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u98 Z2180 98),(R Z6651 u122 122),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3397,(R (R Z7236 u82 82) u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u76 Z498 76),(R Z5206 u86 86),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1479,Z5868,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6755 u68 68) u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3658,(R Z7585 u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5339 u86 86) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1785,Z6139,Z1785,Z1785⟩,⟨Z2859,(R Z6910 u82 82),Z2859,Z2859⟩,⟨Z3813,(R Z7791 u116 116),Z3813,Z3813⟩⟩,⟨⟨(R u24 Z988 24),Z5454,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2030,(R Z6346 u122 122),Z2030,Z2030⟩,⟨(R u127 Z3154 127),Z7120,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4773 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4780 u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),Z5460,(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2035,Z6426,Z2035,Z2035⟩,⟨Z3188,(R Z7127 u122 122),Z3188,Z3188⟩⟩,⟨⟨Z267,(R Z4886 u72 72),Z267,Z267⟩,⟨Z1235,Z5764,Z1235,Z1235⟩,⟨Z2214,(R Z6662 u116 116),Z2214,Z2214⟩,⟨Z3417,(R (R Z7245 u82 82) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z525 15),Z5211,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1495,(R (R Z5963 u68 68) u82 82),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3668,Z7601,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z741 15),(R Z5344 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1796,(R Z6152 u108 108),Z1796,Z1796⟩,⟨(R u24 Z2872 24),(R Z6929 u116 116),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3830,(R Z7805 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4796 u72 72) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1080 24),(R (R Z5552 u90 90) u102 102),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2051,(R Z6532 u122 122),Z2051,Z2051⟩,⟨(R u63 Z3241 63),(R (R Z7164 u108 108) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5077 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1300,(R Z5793 u102 102),Z1300,Z1300⟩,⟨Z2295,(R (R Z6687 u108 108) u122 122),Z2295,Z2295⟩,⟨Z3493,(R (R Z7277 u82 82) u122 122),Z3493,Z3493⟩⟩,⟨⟨Z618,Z5258,Z618,Z618⟩,⟨Z1515,(R Z6015 u68 68),Z1515,Z1515⟩,⟨(R u49 Z2522 49),(R Z6812 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3697,(R Z7620 u116 116),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z766 15),(R Z5369 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1844 u34 34),(R Z6184 u82 82),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨Z2975,(R Z6981 u122 122),Z2975,Z2975⟩,⟨Z3866,(R Z7837 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4812 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1096,Z5665,Z1096,Z1096⟩,⟨Z2104,(R Z6598 u122 122),Z2104,Z2104⟩,⟨(R u63 Z3270 63),(R (R Z7185 u82 82) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z5160 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1370,(R Z5811 u102 102),Z1370,Z1370⟩,⟨Z2355,(R (R Z6712 u118 118) u122 122),Z2355,Z2355⟩,⟨Z3566,(R Z7380 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z669,Z5310,Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6059,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2668 u50 50),(R (R Z6867 u68 68) u118 118),(R Z2668 u50 50),(R Z2668 u50 50)⟩,⟨Z3735,(R Z7673 u108 108),Z3735,Z3735⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z5387 u86 86) u102 102),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R Z6219 u82 82),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,⟨(R u127 Z3063 127),(R (R Z7035 u116 116) u122 122),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4189 u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4859 u72 72) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1188 24),Z5736,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2140,(R Z6624 u118 118),Z2140,Z2140⟩,⟨Z3351,(R (R Z7222 u82 82) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z465,(R Z5195 u86 86),Z465,Z465⟩,⟨(R u76 Z1437 76),Z5845,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2377,(R Z6740 u68 68),Z2377,Z2377⟩,⟨Z3616,(R Z7466 u118 118),Z3616,Z3616⟩⟩,⟨⟨Z710,(R (R Z5327 u86 86) u90 90),Z710,Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6096 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2775 u50 50),Z6893,(R Z2775 u50 50),(R Z2775 u50 50)⟩,⟨Z3771,(R (R Z7730 u116 116) u118 118),Z3771,Z3771⟩⟩,⟨⟨Z973,(R Z5409 u86 86),Z973,Z973⟩,⟨Z1978,(R Z6288 u118 118),Z1978,Z1978⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7098,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,(R Z4593 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4784 u72 72) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,Z5467,Z1044,Z1044⟩,⟨Z2039,(R Z6439 u116 116),Z2039,Z2039⟩,⟨Z3200,(R Z7143 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4893 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5773,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2243,(R Z6668 u118 118),Z2243,Z2243⟩,⟨Z3452,(R Z7258 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z5215,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1500,(R Z5970 u68 68),Z1500,Z1500⟩,⟨Z2465,(R Z6775 u68 68),Z2465,Z2465⟩,⟨Z3680,Z7606,Z3680,Z3680⟩⟩,⟨⟨(R u79 Z745 79),(R Z5350 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z6158 u116 116),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2880,Z6935,Z2880,Z2880⟩,⟨Z3843,(R Z7812 u116 116),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4800 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1084,(R Z5568 u90 90),Z1084,Z1084⟩,⟨Z2061,Z6579,Z2061,Z2061⟩,⟨(R u127 Z3255 127),(R Z7169 u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z354,(R Z5087 u86 86),Z354,Z354⟩,⟨Z1305,(R Z5799 u102 102),Z1305,Z1305⟩,⟨Z2326,(R Z6695 u118 118),Z2326,Z2326⟩,⟨Z3500,(R (R (R Z7285 u82 82) u108 108) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z622 15),Z5270,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R (R Z6019 u68 68) u116 116),Z1519,Z1519⟩,⟨(R u49 Z2597 49),(R (R Z6817 u68 68) u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3704,(R (R Z7626 u108 108) u122 122),Z3704,Z3704⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5373 u86 86) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1873,(R Z6199 u82 82),Z1873,Z1873⟩,⟨Z2984,(R Z7004 u108 108),Z2984,Z2984⟩,⟨Z3875,(R (R (R Z7846 u108 108) u116 116) u118 118),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4824 u72 72) u90 90),Z160,Z160⟩,⟨Z1155,Z5711,Z1155,Z1155⟩,⟨Z2109,Z6604,Z2109,Z2109⟩,⟨Z3317,(R Z7190 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z429,(R Z5164 u102 102),Z429,Z429⟩,⟨Z1394,Z5817,Z1394,Z1394⟩,⟨Z2360,(R Z6722 u68 68),Z2360,Z2360⟩,⟨Z3575,(R (R Z7396 u116 116) u122 122),Z3575,Z3575⟩⟩,⟨⟨Z692,(R Z5315 u86 86),Z692,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6072,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2673 u50 50),(R (R (R Z6875 u68 68) u108 108) u116 116),(R Z2673 u50 50),(R Z2673 u50 50)⟩,⟨Z3747,(R (R Z7681 u108 108) u122 122),Z3747,Z3747⟩⟩,⟨⟨Z922,(R Z5394 u86 86),Z922,Z922⟩,⟨Z1927,(R (R Z6226 u82 82) u118 118),Z1927,Z1927⟩,⟨Z3083,(R Z7044 u82 82),Z3083,Z3083⟩,(R Z4269 u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4864 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1192 24),Z5741,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2149,(R Z6635 u108 108),Z2149,Z2149⟩,⟨Z3372,(R (R Z7226 u82 82) u122 122),Z3372,Z3372⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z5199 u86 86) u102 102),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1447,Z5854,Z1447,Z1447⟩,⟨Z2384,(R (R Z6746 u68 68) u118 118),Z2384,Z2384⟩,⟨Z3642,(R Z7473 u122 122),Z3642,Z3642⟩⟩,⟨⟨Z715,(R (R (R Z5331 u86 86) u90 90) u102 102),Z715,Z715⟩,⟨(R u114 (R u98 Z1754 98) 114),(R Z6104 u82 82),(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨Z2806,(R Z6900 u122 122),Z2806,Z2806⟩,⟨Z3794,(R Z7773 u116 116),Z3794,Z3794⟩⟩,⟨⟨Z980,(R Z5414 u86 86),Z980,Z980⟩,⟨Z2006,Z6318,Z2006,Z2006⟩,⟨(R u63 Z3125 63),(R Z7102 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4753 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4788 u72 72) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1063,(R Z5535 u90 90),Z1063,Z1063⟩,⟨Z2043,(R Z6447 u122 122),Z2043,Z2043⟩,⟨(R (R (R Z3224 u118 118) u122 122) u128 128),(R Z7150 u118 118),(R (R (R Z3224 u118 118) u122 122) u128 128),(R (R (R Z3224 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4901 u72 72),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R (R Z1287 u81 81) u121 121),Z5781,(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨Z2250,(R Z6675 u108 108),Z2250,Z2250⟩,⟨Z3458,(R (R Z7264 u82 82) u122 122),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z557 79),Z5221,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1506,(R Z5995 u68 68),Z1506,Z1506⟩,⟨Z2479,(R Z6784 u68 68),Z2479,Z2479⟩,⟨Z3686,(R Z7611 u122 122),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z750 79),(R Z5360 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1826,(R Z6168 u122 122),Z1826,Z1826⟩,⟨(R u49 Z2914 49),(R Z6944 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3854,(R Z7820 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4804 u72 72) u102 102),Z88,Z88⟩,⟨(R u24 Z1088 24),Z5598,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2077 u102 102),(R Z6584 u108 108),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u127 Z3260 127),(R Z7173 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z366,(R Z5112 u90 90),Z366,Z366⟩,⟨Z1310,(R Z5803 u102 102),Z1310,Z1310⟩,⟨Z2344,(R (R Z6702 u116 116) u118 118),Z2344,Z2344⟩,⟨Z3524,(R (R (R Z7291 u82 82) u116 116) u122 122),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z645 79),Z5275,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1530,(R (R Z6027 u68 68) u122 122),Z1530,Z1530⟩,⟨(R u49 Z2610 49),(R (R Z6828 u68 68) u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3718,(R (R Z7632 u118 118) u122 122),Z3718,Z3718⟩⟩,⟨⟨(R u79 Z794 79),(R Z5377 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1880,(R Z6204 u82 82),Z1880,Z1880⟩,⟨(R Z2991 u50 50),(R Z7024 u116 116),(R Z2991 u50 50),(R Z2991 u50 50)⟩,⟨Z3880,(R (R (R Z7852 u116 116) u118 118) u122 122),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4851 u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1177 u88 88),Z5716,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6612 u108 108),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3322,(R (R Z7197 u82 82) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z441 65),Z5179,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1405,Z5823,Z1405,Z1405⟩,⟨Z2364,(R (R Z6729 u68 68) u118 118),Z2364,Z2364⟩,⟨Z3589,(R Z7421 u118 118),Z3589,Z3589⟩⟩,⟨⟨Z696,(R Z5319 u86 86),Z696,Z696⟩,⟨(R u24 Z1617 24),(R Z6083 u108 108),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2719 49),(R (R (R Z6881 u68 68) u116 116) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3759,(R Z7709 u116 116),Z3759,Z3759⟩⟩,⟨⟨Z949,(R Z5400 u86 86),Z949,Z949⟩,⟨Z1938,(R (R Z6231 u82 82) u122 122),Z1938,Z1938⟩,⟨Z3091,(R (R Z7050 u82 82) u116 116),Z3091,Z3091⟩,(R Z4301 u86 86)⟩⟩,⟨⟨⟨Z244,(R (R Z4870 u72 72) u102 102),Z244,Z244⟩,⟨(R u24 Z1196 24),Z5751,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u98 Z2167 98),(R Z6643 u116 116),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3392,(R Z7231 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u76 Z486 76),(R Z5203 u86 86),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1470,Z5863,Z1470,Z1470⟩,⟨(R Z2395 u102 102),(R (R Z6751 u68 68) u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3649,(R Z7575 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z719,(R (R Z5336 u86 86) u90 90),Z719,Z719⟩,⟨Z1770,Z6120,Z1770,Z1770⟩,⟨(R u127 Z2841 127),(R Z6905 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3800,(R Z7784 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z984,(R Z5420 u90 90),Z984,Z984⟩,⟨Z2027,(R Z6338 u116 116),Z2027,Z2027⟩,⟨(R u63 Z3136 63),(R Z7106 u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4770 u72 72) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4792 u72 72) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1075 u81 81) u117 117),(R Z5541 u90 90),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨Z2047,Z6507,Z2047,Z2047⟩,⟨(R u63 Z3232 63),(R Z7155 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z315 15),Z5061,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1295,(R Z5789 u102 102),Z1295,Z1295⟩,⟨Z2263,(R (R Z6680 u108 108) u116 116),Z2263,Z2263⟩,⟨Z3467,(R (R Z7271 u82 82) u122 122),Z3467,Z3467⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z5232 u90 90),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1511,(R Z6003 u68 68),Z1511,Z1511⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z6792 u68 68) u122 122),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3691,(R Z7615 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5364 u86 86) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1836,(R Z6174 u82 82),Z1836,Z1836⟩,⟨(R u49 Z2932 49),(R Z6970 u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3861,(R (R Z7830 u116 116) u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z113,(R Z4808 u72 72),Z113,Z113⟩,⟨(R u24 Z1092 24),Z5615,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z6590 u116 116),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u63 Z3266 63),(R Z7180 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z375,(R Z5148 u102 102),Z375,Z375⟩,⟨Z1363,(R Z5807 u102 102),Z1363,Z1363⟩,⟨Z2350,(R (R Z6707 u116 116) u122 122),Z2350,Z2350⟩,⟨Z3547,(R Z7331 u122 122),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z656 79),(R Z5282 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6036 u82 82),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2664,(R (R Z6853 u68 68) u116 116),Z2664,Z2664⟩,⟨Z3729,(R Z7662 u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5382 u86 86) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R Z6212 u82 82),Z1897,Z1897⟩,⟨(R u63 Z3025 63),(R (R Z7029 u108 108) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4855 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1184 24),Z5729,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z6619 u116 116),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3326,(R Z7218 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z450 65),Z5190,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1425,Z5832,Z1425,Z1425⟩,⟨Z2368,(R Z6733 u68 68),Z2368,Z2368⟩,⟨Z3602,(R Z7441 u116 116),Z3602,Z3602⟩⟩,⟨⟨Z705,(R Z5323 u86 86),Z705,Z705⟩,⟨(R Z1655 u128 128),(R Z6089 u116 116),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2762,Z6886,Z2762,Z2762⟩,⟨Z3763,(R (R Z7724 u108 108) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R (R Z967 u81 81) u115 115),(R Z5404 u86 86),(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨(R Z1946 u34 34),(R Z6274 u108 108),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z3095,(R Z7067 u122 122),Z3095,Z3095⟩,Z4515⟩⟩,⟨⟨⟨Z256,(R Z4876 u72 72),Z256,Z256⟩,⟨(R u24 Z1200 24),(R Z5756 u102 102),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2189,(R Z6655 u108 108),Z2189,Z2189⟩,⟨Z3403,(R (R Z7237 u82 82) u122 122),Z3403,Z3403⟩⟩,⟨⟨(R u76 Z500 76),(R Z5207 u86 86),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1480,Z5869,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6756 u68 68) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3661,(R Z7587 u122 122),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z731 15),(R Z5340 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1786,Z6140,Z1786,Z1786⟩,⟨Z2860,(R (R Z6912 u82 82) u108 108),Z2860,Z2860⟩,⟨Z3814,(R (R Z7794 u116 116) u118 118),Z3814,Z3814⟩⟩,⟨⟨(R u24 Z989 24),(R Z5455 u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2031,Z6407,Z2031,Z2031⟩,⟨(R u127 Z3166 127),Z7121,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4774 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22424 ok22424)
