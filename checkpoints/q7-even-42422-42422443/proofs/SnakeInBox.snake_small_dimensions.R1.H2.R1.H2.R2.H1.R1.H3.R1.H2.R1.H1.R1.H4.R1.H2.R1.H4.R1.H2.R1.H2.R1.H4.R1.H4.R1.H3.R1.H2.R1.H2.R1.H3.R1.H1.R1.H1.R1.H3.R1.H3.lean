import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s24817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 57349) (lf 57349)) (node (lf 15100813465) (lf 8855364991469339918380) (lf 15100813465) (lf 15100813465)) (node (lf 61028331806791) (lf 129751499767816) (lf 61028331806791) (lf 61028331806791)) (lf 140753663541480)) (node (node (lf 11342585993) (lf 3539325) (lf 11342585993) (lf 11342585993)) (node (lf 33538124898317) (lf 9298167925027583557696) (lf 33538124898317) (lf 33538124898317)) (node (lf 104576584825608357357961242) (lf 103365502009386) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905775456441)) (node (node (lf 10403094675) (lf 8264843990133075312664) (lf 10403094675) (lf 10403094675)) (node (lf 101717107875993) (lf 1004411578487455764) (lf 101717107875993) (lf 101717107875993)) (node (lf 7852630117) (lf 990889780731052082) (lf 7852630117) (lf 7852630117)) (lf 2105591)) (node (node (lf 85232590957988797898440714) (lf 113260167282716) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11806492703664705601568) (lf 1004403883919212594) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 15906726091) (lf 3277077))) (node (node (node (lf 1409359877) (lf 3539291) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192706764806) (lf 138550679928886) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 62127843434513) (lf 13288128524) (lf 62127843434513) (lf 62127843434513)) (lf 16846315699)) (node (node (lf 909820593553129611) (lf 6346382602065745772560) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 131403384971407) (lf 123159932829786) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725718605853) (lf 107764488110136) (lf 68725718605853) (lf 68725718605853)) (lf 8255266907)) (node (node (lf 1243008891927830532) (lf 1245208) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 94905178124558541550665754) (lf 1004418176765280294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 9003074085033454960744) (lf 7047274535) (lf 7047274535)) (lf 8658067577)) (node (node (lf 51129237020685) (lf 100066832859176) (lf 51129237020685) (lf 51129237020685)) (node (lf 1613957) (lf 122608700489796) (lf 1613957) (lf 1613957)) (lf 13429788193594314358828) (lf 3522847))) (node (node (node (lf 4764917767) (lf 3228009) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999399) (lf 1785946) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605361344659) (lf 91269397528596) (lf 133605361344659) (lf 133605361344659)) (lf 136355885498596)) (node (node (lf 9731956875) (lf 94567664025616) (lf 9731956875) (lf 9731956875)) (node (lf 133053390676114) (lf 14965932095) (lf 133053390676114) (lf 133053390676114)) (node (lf 778327) (lf 134153036005436) (lf 778327) (lf 778327)) (lf 70926889558125)) (node (node (lf 10268893331) (lf 123155503644696) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860077) (lf 12819251250) (lf 68723570860077) (lf 68723570860077)) (lf 13282196226605860044900) (lf 17249018049)) (node (node (lf 1319067) (lf 8265006128515753967656) (lf 1319067) (lf 1319067)) (node (lf 1908935) (lf 122609640030288) (lf 1908935) (lf 1908935)) (lf 1957999) (lf 3227955))) (node (node (node (lf 22541666230281) (lf 3539313) (lf 22541666230281) (lf 22541666230281)) (node (lf 32438747488267) (lf 9150593966940080570422) (lf 32438747488267) (lf 32438747488267)) (node (lf 9076798001593970114710) (lf 97867675353126) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781975)) (node (node (lf 10035389081661512728584) (lf 8855301925681393827856) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653868811560468630) (lf 1099000913752653832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942181) (lf 129755928952906) (lf 942181) (lf 942181)) (lf 141304224653533)) (node (node (lf 10268893333) (lf 1277980) (lf 10268893333) (lf 10268893333)) (node (lf 864795044787617948) (lf 778320) (lf 864795044787617948) (lf 864795044787617948)) (lf 15638241449) (lf 3211529)) (node (node (lf 2214830105) (lf 9298275998224501112872) (lf 2214830105) (lf 2214830105)) (node (lf 15772377291) (lf 91268592222216) (lf 15772377291) (lf 15772377291)) (lf 8855513644349823500462) (lf 3522881)))) (node (node (node (node (lf 155655) (lf 3244369) (lf 155655) (lf 155655)) (node (lf 8265006124671490523280) (lf 100067235512366) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 100949364644900102929465358) (lf 8707908112678497615880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852679251)) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 1351139265865949196) (lf 119860592590926) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 121510733439131) (lf 129753781469226) (lf 121510733439131) (lf 121510733439131)) (lf 141303956283577)) (node (node (lf 14161207443) (lf 92369177608216) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184553) (lf 1004423673115541524) (lf 136902151184553) (lf 136902151184553)) (node (lf 16443580645) (lf 882806687403638840) (lf 16443580645) (lf 16443580645)) (lf 2056439)) (node (node (lf 14698127515) (lf 119857237147676) (lf 14698127515) (lf 14698127515)) (node (lf 869299194305118368) (lf 1062972119552196658) (lf 869299194305118368) (lf 869299194305118368)) (lf 16846250187) (lf 3490073))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 127005338443943) (lf 131953878499386) (lf 127005338443943) (lf 127005338443943)) (node (lf 1513271052884099088) (lf 15570108428) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 68727597867123)) (node (node (lf 9887652990688889487364) (lf 85771570872336) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664260750) (lf 136354475212896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709890977949) (lf 115461069619256) (lf 123709890977949) (lf 123709890977949)) (lf 16980599003)) (node (node (lf 702645114753925252) (lf 138548666662936) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103916399583387) (lf 1099000915765919782) (lf 103916399583387) (lf 103916399583387)) (lf 16577798375) (lf 8658034801)) (node (node (lf 85837127663781805736280076) (lf 119858042454056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468220762757849094) (lf 1099000917779185732) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16980484331) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 12416524455) (lf 2064508) (lf 12416524455) (lf 12416524455)) (node (lf 133055538421906) (lf 103364025614356) (lf 133055538421906) (lf 133055538421906)) (lf 8121147479)) (node (node (lf 11745222795) (lf 105562780467216) (lf 11745222795) (lf 11745222795)) (node (lf 31339772698647) (lf 1004396184519131144) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827031) (lf 115461874925636) (lf 1827031) (lf 1827031)) (lf 68727329366077)) (node (node (lf 14429642899) (lf 6715371533333206204444) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311901) (lf 14966784056) (lf 68723839311901) (lf 68723839311901)) (lf 13282196226605860028456) (lf 9482761497348356702400)) (node (node (lf 1826977) (lf 7896134297435675148328) (lf 1826977) (lf 1826977)) (node (lf 1908873) (lf 1062964968028889170) (lf 1908873) (lf 1908873)) (lf 7449927727) (lf 3506487))) (node (node (node (lf 9740061028098481635332) (lf 3252619) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 102816082665643) (lf 9298023806540972556346) (lf 102816082665643) (lf 102816082665643)) (node (lf 2040033) (lf 108862791794726) (lf 2040033) (lf 2040033)) (lf 2039929)) (node (node (lf 10738606222) (lf 9150512881256066826256) (lf 10738606222) (lf 10738606222)) (node (lf 66524816023607) (lf 122607894986764) (lf 66524816023607) (lf 66524816023607)) (node (lf 1594336947366314084) (lf 15570108496) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 139104664527037)) (node (node (lf 10268876937) (lf 7084369465202851627036) (lf 10268876937) (lf 10268876937)) (node (lf 1135011022429847708) (lf 14764703807) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16712016041) (lf 3326217)) (node (node (lf 2214797329) (lf 1409068) (lf 2214797329) (lf 2214797329)) (node (lf 14832722117) (lf 93467615510536) (lf 14832722117) (lf 14832722117)) (lf 70926084186217) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 1138821) (lf 1138821)) (node (lf 125355869667460) (lf 138550143057966) (lf 125355869667460) (lf 125355869667460)) (node (lf 131405532684431) (lf 828753594659684364) (lf 131405532684431) (lf 131405532684431)) (lf 7718199347)) (node (node (lf 2885804043) (lf 5756068777307456864272) (lf 2885804043) (lf 2885804043)) (node (lf 15906349229) (lf 138552290541646) (lf 15906349229) (lf 15906349229)) (node (lf 9224371956933029675210) (lf 990885382684540970) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249018089)) (node (node (lf 7748434236364146507923) (lf 94568200896536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116998273120780456) (lf 12819152934) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1941733) (lf 9003056044246666379320) (lf 1941733) (lf 1941733)) (lf 2023663)) (node (node (lf 14698111115) (lf 8855419025868775440412) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231119008) (lf 1004413779926663224) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1941613) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360903) (lf 123158187999296) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618214931) (lf 882806686598234124) (lf 50033618214931) (lf 50033618214931)) (lf 1675405039932162148)) (node (node (lf 1171471) (lf 6715371526736136437776) (lf 1171471) (lf 1171471)) (node (lf 1378164162030886930) (lf 9298239996915272777818) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 16980386013) (lf 134152767569976) (lf 16980386013) (lf 16980386013)) (lf 16846250203)) (node (node (lf 85772108734596) (lf 7084387477402337886232) (lf 85772108734596) (lf 85772108734596)) (node (lf 9224227824150620029082) (lf 1004406082405629994) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16577781959) (lf 8657969217)) (node (node (lf 121508719730837) (lf 6863008542915004121128) (lf 121508719730837) (lf 121508719730837)) (node (lf 15503843527) (lf 1004423676470984774) (lf 15503843527) (lf 15503843527)) (lf 132507057823917) (lf 3244331))) (node (node (node (lf 13355901063) (lf 3342701) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160359) (lf 131956428636256) (lf 128105521160359) (lf 128105521160359)) (node (lf 47834326425623) (lf 120956211920916) (lf 47834326425623) (lf 47834326425623)) (lf 7986798647)) (node (node (lf 13892968591) (lf 138548129792016) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 1004406080123928584) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555735073) (lf 134153572876356) (lf 53332555735073) (lf 53332555735073)) (lf 114852675792889672121417788)) (node (node (lf 13745439023113) (lf 7084324429206577840156) (lf 13745439023113) (lf 13745439023113)) (node (lf 139101174472891) (lf 13154115652) (lf 139101174472891) (lf 139101174472891)) (lf 16712016103) (lf 3219847)) (node (node (lf 1826971) (lf 117659019165736) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 1099008066416705644) (lf 50033081278475) (lf 50033081278475)) (lf 16175194343) (lf 3440955))) (node (node (node (lf 92919001325703) (lf 3506553) (lf 92919001325703) (lf 92919001325703)) (node (lf 129205167038635) (lf 8855365002464456196160) (lf 129205167038635) (lf 129205167038635)) (node (lf 136354475983000) (lf 127554489745446) (lf 136354475983000) (lf 136354475983000)) (lf 66528306077753)) (node (node (lf 1543675923) (lf 131951059927056) (lf 1543675923) (lf 1543675923)) (node (lf 35737953443865) (lf 129749620613132) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 129756465823826) (lf 1925351) (lf 1925351)) (lf 9445872513900345131196)) (node (node (lf 6789122479188201341064) (lf 9150422815860589019164) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516151) (lf 15570108511) (lf 516151) (lf 516151)) (lf 8255283307) (lf 3260685)) (node (node (lf 6509830161) (lf 6863008545114027376684) (lf 6509830161) (lf 6509830161)) (node (lf 129757137682628) (lf 103363220307976) (lf 129757137682628) (lf 129757137682628)) (lf 13577380161132323242064) (lf 3162439)))) (node (node (node (node (lf 1204363) (lf 3473751) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 1490998) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998018190) (lf 11945787404) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16443662515)) (node (node (lf 13624270987) (lf 7084234350616960499728) (lf 13624270987) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 9150666037728258162766) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956382669815962) (lf 120958225186866) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056315)) (node (node (lf 10182728842672787832836) (lf 100065759117336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1116998273120665752) (lf 1004410480183771174) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1892455) (lf 9003056050843736145988) (lf 1892455) (lf 1892455)) (lf 1958079)) (node (node (lf 15944730714125) (lf 6715389554328785485864) (lf 15944730714125) (lf 15944730714125)) (node (lf 178127595151364) (lf 1004423675531460664) (lf 178127595151364) (lf 178127595151364)) (lf 13429788193594314408036) (lf 3359007))) (node (node (node (lf 1543577607) (lf 3309923) (lf 1543577607) (lf 1543577607)) (node (lf 1035927981128999046) (lf 1687630) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1522279352254488594) (lf 103359462211596) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 139104933028069)) (node (node (lf 3154239499) (lf 8264898028930557345808) (lf 3154239499) (lf 3154239499)) (node (lf 133603213598867) (lf 122605479125012) (lf 133603213598867) (lf 133603213598867)) (node (lf 1135030266232520860) (lf 12617121852) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2072701)) (node (node (lf 5838675991) (lf 9298023787849274884120) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026797) (lf 122606955659306) (lf 35738222026797) (lf 35738222026797)) (lf 1908841) (lf 17249050849)) (node (node (lf 990895282853224602) (lf 7084387486198430908456) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 127008023109831) (lf 1004418179181199434) (lf 127008023109831) (lf 127008023109831)) (lf 16980484325) (lf 3359023))) (node (node (node (lf 13745036271623) (lf 3441009) (lf 13745036271623) (lf 13745036271623)) (node (lf 128105521160329) (lf 105565330604086) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430134471) (lf 828743700665794580) (lf 14430134471) (lf 14430134471)) (lf 16712130775)) (node (node (lf 44531361898505) (lf 9150404794865009737744) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 122604673957896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821469) (lf 129755660517446) (lf 17248821469) (lf 17248821469)) (lf 139105067180221)) (node (node (lf 31337759285257) (lf 95667980976156) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115557073053) (lf 13557555274) (lf 106115557073053) (lf 106115557073053)) (lf 16175145189) (lf 3318163)) (node (node (lf 1564815) (lf 8855446054063609479208) (lf 1564815) (lf 1564815)) (node (lf 1486246157188947978) (lf 882780298318807048) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 16040943791) (lf 3408193))) (node (node (node (lf 92919001325701) (lf 3375485) (lf 92919001325701) (lf 92919001325701)) (node (lf 1053937981860438154) (lf 131954281152576) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 51133398278171) (lf 891803991053746214) (lf 51133398278171) (lf 51133398278171)) (lf 136905775554793)) (node (node (lf 3422773267) (lf 9150666003643397701648) (lf 3422773267) (lf 3422773267)) (node (lf 11511056563710617518104) (lf 12819005460) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1876069) (lf 129757942218856) (lf 1876069) (lf 1876069)) (lf 9445872510601273245884)) (node (node (lf 3959660571) (lf 8265006121918684200988) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 15839518828) (lf 1564855) (lf 1564855)) (lf 8255266891) (lf 3457297)) (node (node (lf 12953329821) (lf 9150422824656682041388) (lf 12953329821) (lf 12953329821)) (node (lf 129757137682628) (lf 9127460872) (lf 129757137682628) (lf 129757137682628)) (lf 1153054011731837160) (lf 3342663))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 90117) (lf 90117)) (node (lf 12953329809) (lf 123156845821996) (lf 12953329809) (lf 12953329809)) (node (lf 44535523106831) (lf 134149546344456) (lf 44535523106831) (lf 44535523106831)) (lf 140753663525096)) (node (node (lf 11342651529) (lf 3359103) (lf 11342651529) (lf 11342651529)) (node (lf 59927477723179) (lf 9298239982621621616704) (lf 59927477723179) (lf 59927477723179)) (node (lf 104576584825608357357895706) (lf 107763548586026) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16712130745)) (node (node (lf 12013707411) (lf 9150287705672744402968) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297257) (lf 1004413777510744084) (lf 136901614297257) (lf 136901614297257)) (node (lf 7315693637) (lf 7231970454783723536440) (lf 7315693637) (lf 7315693637)) (lf 2105583)) (node (node (lf 10537361555) (lf 7896134290838605381660) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 1004410480989077554) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 15906726059) (lf 3293461))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 105565599039546) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 62128917192721) (lf 13556596748) (lf 62128917192721) (lf 62128917192721)) (lf 16309182643)) (node (node (lf 24740957921293) (lf 85771570872336) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 136354072559706) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725987057693) (lf 108863999754296) (lf 68725987057693) (lf 68725987057693)) (lf 8255135803)) (node (node (lf 86321931657363) (lf 123155503644696) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550600218) (lf 1004423674323501094) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7449927751) (lf 8658067569)) (node (node (lf 51131384569877) (lf 102265856147496) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 1004418178778546244) (lf 1630279) (lf 1630279)) (lf 139104396091627) (lf 3162407))) (node (node (node (lf 4765048839) (lf 3260777) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 1835104) (lf 57727112241161) (lf 57727112241161)) (node (lf 133055538446547) (lf 93468420816916) (lf 133055538446547) (lf 133055538446547)) (lf 138554908754148)) (node (node (lf 9731956871) (lf 8855211853688846254096) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620322962) (lf 122604673400840) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 778319) (lf 108864805060676) (lf 778319) (lf 778319)) (lf 70926889558109)) (node (node (lf 10268893319) (lf 131951596797976) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 14966734898) (lf 68723570860061) (lf 68723570860061)) (lf 13282160193960349040680) (lf 17248952545)) (node (node (lf 1319063) (lf 8855301938875533361192) (lf 1319063) (lf 1319063)) (node (lf 1630345) (lf 122610311200848) (lf 1630345) (lf 1630345)) (lf 7584211023) (lf 3309875))) (node (node (node (lf 79790579942186610048679940) (lf 3178869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827026554891) (lf 7600923351756606799930) (lf 58827026554891) (lf 58827026554891)) (node (lf 1843415) (lf 101166210285606) (lf 1843415) (lf 1843415)) (lf 16577781943)) (node (node (lf 87970662170760) (lf 9150449830861283524624) (lf 87970662170760) (lf 87970662170760)) (node (lf 1515577) (lf 122606686879756) (lf 1515577) (lf 1515577)) (node (lf 876647) (lf 134153975529546) (lf 876647) (lf 876647)) (lf 141304224653501)) (node (node (lf 12416393367) (lf 123155772080156) (lf 12416393367) (lf 12416393367)) (node (lf 1135012671898730668) (lf 1826896) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 16712081641) (lf 3227913)) (node (node (lf 2214830097) (lf 95669054717996) (lf 2214830097) (lf 2214830097)) (node (lf 14698504331) (lf 6936723444023752441864) (lf 14698504331) (lf 14698504331)) (lf 1974385) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 11611218053) (lf 105564793733166) (lf 11611218053) (lf 11611218053)) (node (lf 131405532717255) (lf 9932275724) (lf 131405532717255) (lf 131405532717255)) (lf 7852679219)) (node (node (lf 1812045835) (lf 3473791) (lf 1812045835) (lf 1812045835)) (node (lf 12684992683) (lf 123159127523406) (lf 12684992683) (lf 12684992683)) (node (lf 138003542139083) (lf 134151828045866) (lf 138003542139083) (lf 138003542139083)) (lf 16712114409)) (node (node (lf 12013756563) (lf 7600815246673852039192) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184537) (lf 1099000914557960212) (lf 136902151184537) (lf 136902151184537)) (node (lf 1908965) (lf 9002902921859335503928) (lf 1908965) (lf 1908965)) (lf 2056431)) (node (node (lf 12550627475) (lf 123155772080156) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151800) (lf 1099000916571226162) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16846250155) (lf 3522841))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 100616656707719) (lf 138550948364346) (lf 100616656707719) (lf 100616656707719)) (node (lf 1513271053890756624) (lf 15838576652) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 13724936103172250681444)) (node (node (lf 9887652997286160605194) (lf 8264843985735028801552) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1071961176664227982) (lf 138553498501216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353243) (lf 120958627840056) (lf 16980353243) (lf 16980353243)) (lf 16980598971)) (node (node (lf 85772108734610) (lf 7600878297068635340824) (lf 85772108734610) (lf 85772108734610)) (node (lf 138001394393259) (lf 12819185706) (lf 138001394393259) (lf 138001394393259)) (lf 15638257831) (lf 8658034785)) (node (node (lf 103914386186389) (lf 123156577386536) (lf 103914386186389) (lf 103914386186389)) (node (lf 1468229558850871302) (lf 1004413780866187334) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 15906726061) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3195245) (lf 11208351879) (lf 11208351879)) (node (lf 11342766217) (lf 119861129461846) (lf 11342766217) (lf 11342766217)) (node (lf 1089990970954113170) (lf 107762072190996) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 8121147447)) (node (node (lf 13892706443) (lf 1179664) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855654) (lf 12818907144) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827023) (lf 120959433146436) (lf 1827023) (lf 1827023)) (lf 68727329235005)) (node (node (lf 12282159239) (lf 7084306414808068325404) (lf 12282159239) (lf 12282159239)) (node (lf 68723570745373) (lf 12819333180) (lf 68723570745373) (lf 68723570745373)) (lf 136905372803303) (lf 3162371)) (node (node (lf 1269911) (lf 8265069178910537269288) (lf 1269911) (lf 1269911)) (node (lf 127556637982856) (lf 1062972121699680338) (lf 127556637982856) (lf 127556637982856)) (lf 7449731119) (lf 3277113))) (node (node (node (lf 9740061028098951421958) (lf 3375481) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 96218878664843) (lf 9298167921729048674362) (lf 96218878664843) (lf 96218878664843)) (node (lf 1843353) (lf 111061815083046) (lf 1843353) (lf 1843353)) (lf 66528440393833)) (node (node (lf 87970662170760) (lf 117657408552976) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339772715033) (lf 122608700391436) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892581) (lf 15838576720) (lf 1892581) (lf 1892581)) (lf 139104664395965)) (node (node (lf 12416393365) (lf 9150404801462079504412) (lf 12416393365) (lf 12416393365)) (node (lf 1135012671898615964) (lf 14967079004) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 9150666052579048063144) (lf 3178765)) (node (node (lf 4362346521) (lf 123156845821996) (lf 4362346521) (lf 4362346521)) (node (lf 15906463941) (lf 8560054936911655288840) (lf 15906463941) (lf 15906463941)) (lf 62129722695761) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 15302197380) (lf 138550143057966) (lf 15302197380) (lf 15302197380)) (node (lf 1071978770998051014) (lf 1044926379994693644) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16577896691)) (node (node (lf 2885902347) (lf 6198790635077291409424) (lf 2885902347) (lf 2885902347)) (node (lf 129754989961386) (lf 8265105228598277226574) (lf 129754989961386) (lf 129754989961386)) (node (lf 8191345281055680184474) (lf 101167015591986) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249018041)) (node (node (lf 1220629) (lf 7084324427007554584600) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780440) (lf 14966636582) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16443547845) (lf 990895278289190972) (lf 16443547845) (lf 16443547845)) (lf 2023647)) (node (node (lf 14698373275) (lf 8855446047466539712540) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 101161445752888) (lf 1613893) (lf 1613893)) (lf 68727060930667) (lf 3473693))) (node (node (node (lf 1613957) (lf 3162467) (lf 1613957) (lf 1613957)) (node (lf 819750800968704134) (lf 131954281152576) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 63227757748243) (lf 1044936275599491084) (lf 63227757748243) (lf 63227757748243)) (lf 1675407238955417700)) (node (node (lf 1140973579) (lf 7084306408210998558736) (lf 1140973579) (lf 1140973579)) (node (lf 102816619585683) (lf 9150666047623862812768) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101304989) (lf 107764756545596) (lf 15101304989) (lf 15101304989)) (lf 16846250171)) (node (node (lf 1237015) (lf 9297996766251510611992) (lf 1237015) (lf 1237015)) (node (lf 9224227824150619963546) (lf 1004410480452206634) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16577781927) (lf 8657838145)) (node (node (lf 846764701413228692) (lf 8264961092519480180776) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13893165191) (lf 1062958370959122502) (lf 13893165191) (lf 13893165191)) (lf 16980517101) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3211631) (lf 13356032135) (lf 13356032135)) (node (lf 12416524425) (lf 138553498501216) (lf 12416524425) (lf 12416524425)) (node (lf 12618104422856248672326) (lf 127553281785876) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 7986667575)) (node (node (lf 7600842263877932630150) (lf 7084369458605781860368) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 1004410478170505224) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450695200) (lf 13288210502) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 139105067245805)) (node (node (lf 31337759301653) (lf 8264916049926136627228) (lf 31337759301653) (lf 31337759301653)) (node (lf 103916399599773) (lf 14966882372) (lf 103916399599773) (lf 103916399599773)) (lf 136904835915945) (lf 3227907)) (node (node (lf 1237135) (lf 123156577386536) (lf 1237135) (lf 1237135)) (node (lf 58829979607051) (lf 747672307484426248) (lf 58829979607051) (lf 58829979607051)) (lf 16175194319) (lf 3506491))) (node (node (node (lf 10268778631) (lf 3539321) (lf 10268778631) (lf 10268778631)) (node (lf 102816082649227) (lf 9150512907644345892928) (lf 102816082649227) (lf 102816082649227)) (node (lf 1794139) (lf 129753513033766) (lf 1794139) (lf 1794139)) (lf 70926621024313)) (node (node (lf 1812111379) (lf 136349106503696) (lf 1812111379) (lf 1812111379)) (node (lf 66524816023593) (lf 134155384815628) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 127558113624156) (lf 1990887) (lf 1990887)) (lf 9445872513900345000124)) (node (node (lf 1269787) (lf 9297996768450533867548) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 15571083368) (lf 516143) (lf 516143)) (lf 7315742795) (lf 3293453)) (node (node (lf 6510092321) (lf 7084369473998944649260) (lf 6510092321) (lf 6510092321)) (node (lf 14765605060) (lf 107761266884616) (lf 14765605060) (lf 14765605060)) (lf 13577380161132323209296) (lf 3211591)))) (node (node (node (node (lf 80273610948740) (lf 3490135) (lf 80273610948740) (lf 80273610948740)) (node (lf 56628003282983) (lf 123157516910646) (lf 56628003282983) (lf 56628003282983)) (node (lf 8781650092016033906830) (lf 12348489740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577880275)) (node (node (lf 11476885643) (lf 83572547584016) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 119861129461846) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810525) (lf 127555295051826) (lf 1810525) (lf 1810525)) (lf 8389615731)) (node (node (lf 1243008891927830546) (lf 102264782405656) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1531963) (lf 1004411579695415334) (lf 1531963) (lf 1531963)) (node (lf 7449944167) (lf 9003074065242245660740) (lf 7449944167) (lf 7449944167)) (lf 1827007)) (node (node (lf 18143888187405) (lf 7084324435803647606824) (lf 18143888187405) (lf 18143888187405)) (node (lf 178127595151364) (lf 1062972119954849848) (lf 178127595151364) (lf 178127595151364)) (lf 13429734148749317144620) (lf 3408159))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981531652230) (lf 123159127523406) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133605361377491) (lf 1062952873400696844) (lf 133605361377491) (lf 133605361377491)) (lf 1135043461982863588)) (node (node (lf 5301723147) (lf 8855193839290336739344) (lf 5301723147) (lf 5301723147)) (node (lf 102266796662930) (lf 122606687084582) (lf 102266796662930) (lf 102266796662930)) (node (lf 1826911) (lf 120958896275516) (lf 1826911) (lf 1826911)) (lf 68727732084845)) (node (node (lf 3691175955) (lf 113259898847256) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026781) (lf 1004418177033715754) (lf 35738222026781) (lf 35738222026781)) (lf 66528037642343) (lf 17249050817)) (node (node (lf 990895282651873428) (lf 9150422822457658785832) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1035945575865442438) (lf 1004423676739420234) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 15906676909) (lf 3457327))) (node (node (node (lf 22541129293831) (lf 3457393) (lf 22541129293831) (lf 22541129293831)) (node (lf 1044936279962468488) (lf 8265006136212335362102) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14430134423) (lf 846758099175309332) (lf 14430134423) (lf 14430134423)) (lf 16712130743)) (node (node (lf 18143082815497) (lf 7600923328666862616592) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925158) (lf 1004418174752014344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564941984) (lf 13556645962) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 139105067049149)) (node (node (lf 31338296188937) (lf 100066027552796) (lf 31338296188937) (lf 31338296188937)) (node (lf 139101174472877) (lf 14966931530) (lf 139101174472877) (lf 139101174472877)) (lf 132506789388457) (lf 3326211)) (node (node (lf 1826959) (lf 9150593959243499175976) (lf 1826959) (lf 1826959)) (node (lf 14698537163) (lf 1044909887320064008) (lf 14698537163) (lf 14698537163)) (lf 16040911055) (lf 3440961))) (node (node (node (lf 10268778629) (lf 3391869) (lf 10268778629) (lf 10268778629)) (node (lf 1053944578930204810) (lf 138551351017536) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 67626206978123) (lf 8707755006783841157158) (lf 67626206978123) (lf 67626206978123)) (lf 16712130805)) (node (node (lf 5570256915) (lf 6862891440528599253016) (lf 5570256915) (lf 5570256915)) (node (lf 106115288719529) (lf 14966489108) (lf 106115288719529) (lf 106115288719529)) (node (lf 7315726437) (lf 134155988795496) (lf 7315726437) (lf 7315726437)) (lf 974959)) (node (node (lf 6107144219) (lf 8855301932278463594524) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 16376127604) (lf 1564847) (lf 1564847)) (lf 7181262891) (lf 3490065)) (node (node (lf 15100813469) (lf 9297996777246626889772) (lf 15100813469) (lf 15100813469)) (node (lf 15839494340) (lf 115457848393736) (lf 15839494340) (lf 15839494340)) (lf 1153054011731837160) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3539279) (lf 155653) (lf 155653)) (node (lf 15100813457) (lf 131952938975276) (lf 15100813457) (lf 15100813457)) (node (lf 61028197556295) (lf 9002839845076273135624) (lf 61028197556295) (lf 61028197556295)) (lf 1990771)) (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403964941) (lf 9298276011418640646208) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510733439179) (lf 11409162282) (lf 121510733439179) (lf 121510733439179)) (lf 141303956283625)) (node (node (lf 14161191059) (lf 9297861658262689251352) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297241) (lf 122605479264276) (lf 136901614297241) (lf 136901614297241)) (node (lf 7852564549) (lf 8117414170323392626744) (lf 7852564549) (lf 7852564549)) (lf 2105567)) (node (node (lf 10537361547) (lf 8265069172313467502620) (lf 10537361547) (lf 10537361547)) (node (lf 106115557171361) (lf 1004411580500721714) (lf 106115557171361) (lf 106115557171361)) (lf 16040943819) (lf 3326229))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 1523770) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513271053890756686) (lf 655372) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 9224480056519836713138)) (node (node (lf 80999653353768227677749252) (lf 7084252365015470014480) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 855780147877691534) (lf 138553095848026) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101305051) (lf 111063023042616) (lf 15101305051) (lf 15101305051)) (lf 16980599027)) (node (node (lf 86321931657349) (lf 131951596797976) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916399648939) (lf 1044957720237375526) (lf 103916399648939) (lf 103916399648939)) (lf 6912794663) (lf 8658067553)) (node (node (lf 51131384569869) (lf 105564391079976) (lf 51131384569869) (lf 51131384569869)) (node (lf 47834057990151) (lf 1004423676336767044) (lf 47834057990151) (lf 47834057990151)) (lf 16175177963) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 1966192) (lf 57728185999369) (lf 57728185999369)) (node (lf 119861130453138) (lf 97866467393556) (lf 119861130453138) (lf 119861130453138)) (lf 138555110105316)) (node (node (lf 11745239183) (lf 100065222246416) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 1004384089891045384) (lf 1499191) (lf 1499191)) (node (lf 1843423) (lf 111063828348996) (lf 1843423) (lf 1843423)) (lf 70926889492573)) (node (node (lf 12282175639) (lf 9150593950447406153752) (lf 12282175639) (lf 12282175639)) (node (lf 35738221912093) (lf 12348547128) (lf 35738221912093) (lf 35738221912093)) (lf 13282196222757368004648) (lf 17248952513)) (node (node (lf 1319055) (lf 9298023796645367906344) (lf 1319055) (lf 1319055)) (node (lf 1908933) (lf 134155384815696) (lf 1908933) (lf 1908933)) (lf 7584210991) (lf 3424567))) (node (node (node (lf 9739988966106397196292) (lf 3277173) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994736874783114616842) (lf 8265006138411358617658) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 2040023) (lf 103365233573926) (lf 2040023) (lf 2040023)) (lf 16577650871)) (node (node (lf 87970662170760) (lf 113259361976336) (lf 87970662170760) (lf 87970662170760)) (node (lf 35737953558569) (lf 1564684) (lf 35737953558569) (lf 35737953558569)) (node (lf 942183) (lf 14093533264) (lf 942183) (lf 942183)) (lf 141304224522429)) (node (node (lf 10805780629) (lf 131951865233436) (lf 10805780629) (lf 10805780629)) (node (lf 1135012671898730652) (lf 14094426194) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 136905372803241) (lf 3260681)) (node (node (lf 4362346525) (lf 102266124582956) (lf 4362346525) (lf 4362346525)) (node (lf 129206509461643) (lf 7305658325498614562824) (lf 129206509461643) (lf 129206509461643)) (lf 62129856946281) (lf 3178821)))) (node (node (node (node (lf 1161938600137375748) (lf 3162451) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11544100996) (lf 1425454) (lf 11544100996) (lf 11544100996)) (node (lf 113813078204559) (lf 81369229328396) (lf 113813078204559) (lf 113813078204559)) (lf 7986896947)) (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 15906218155) (lf 131955220676686) (lf 15906218155) (lf 15906218155)) (node (lf 121510733373595) (lf 6936804527508742930474) (lf 121510733373595) (lf 121510733373595)) (lf 136905641238713)) (node (node (lf 14161240211) (lf 92369177608216) (lf 14161240211) (lf 14161240211)) (node (lf 136901614182553) (lf 1004396186532397094) (lf 136901614182553) (lf 136901614182553)) (node (lf 16443613413) (lf 945857082321141816) (lf 16443613413) (lf 16443613413)) (lf 2056415)) (node (node (lf 14698111123) (lf 131951865233436) (lf 14698111123) (lf 14698111123)) (node (lf 9445602264933595545760) (lf 1004410481391730744) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15772246187) (lf 3244315))) (node (node (node (lf 1122437) (lf 3490145) (lf 1122437) (lf 1122437)) (node (lf 127005875314855) (lf 113262583201856) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728595) (lf 16375513100) (lf 1728595) (lf 1728595)) (lf 13724936103172250681444)) (node (node (lf 9887652997285959254020) (lf 8855139796094808195088) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1466419) (lf 138554572243056) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 127555697705016) (lf 14832853149) (lf 14832853149)) (lf 16846315739)) (node (node (lf 83572884127876) (lf 100065759117336) (lf 83572884127876) (lf 83572884127876)) (node (lf 7010609527555859234970) (lf 14966669354) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040911047) (lf 8658034753)) (node (node (lf 121506572230805) (lf 131952670539816) (lf 121506572230805) (lf 121506572230805)) (node (lf 1468229559387742214) (lf 122608834707526) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 139104396091621) (lf 3375401))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 15637749927) (lf 123159664394326) (lf 15637749927) (lf 15637749927)) (node (lf 1761367) (lf 111060607123476) (lf 1761367) (lf 1761367)) (lf 7986896983)) (node (node (lf 11745222791) (lf 123154966773776) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 14966390792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 127556503011396) (lf 1843297) (lf 1843297)) (lf 68726792364093)) (node (node (lf 14429905047) (lf 9150341751067296202780) (lf 14429905047) (lf 14429905047)) (node (lf 106115557187757) (lf 14966816828) (lf 106115557187757) (lf 106115557187757)) (lf 16175145191) (lf 3187075)) (node (node (lf 1269903) (lf 8855364989270316662824) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 1099000918718709842) (lf 1663051) (lf 1663051)) (lf 110620845065368920025317422) (lf 3359035))) (node (node (node (lf 9740061028098951421956) (lf 3424633) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 129204361732267) (lf 113262583201856) (lf 129204361732267) (lf 129204361732267)) (node (lf 16711950489) (lf 11140726822) (lf 16711950489) (lf 16711950489)) (lf 66528440393785)) (node (node (lf 10738606216) (lf 119856431841296) (lf 10738606216) (lf 10738606216)) (node (lf 66524279136297) (lf 122608834625548) (lf 66524279136297) (lf 66524279136297)) (node (lf 1925349) (lf 16375513168) (lf 1925349) (lf 1925349)) (lf 139104127525053)) (node (node (lf 12416458905) (lf 7084387479601361141788) (lf 12416458905) (lf 12416458905)) (node (lf 532543) (lf 15570108479) (lf 532543) (lf 532543)) (lf 1925227) (lf 3195149)) (node (node (lf 6509830169) (lf 131952938975276) (lf 6509830169) (lf 6509830169)) (node (lf 15906611403) (lf 97865662087176) (lf 15906611403) (lf 15906611403)) (lf 111225898279995991999184976) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 15302230148) (lf 102266795671606) (lf 15302230148) (lf 15302230148)) (node (lf 999912930287337614) (lf 11408850956) (lf 999912930287337614) (lf 999912930287337614)) (lf 16846332147)) (node (node (lf 5033517067) (lf 83572547584016) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810471) (lf 8265123242996786741326) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956933029675162) (lf 107764085456946) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16712016057)) (node (node (lf 15944596496403) (lf 9150359763266782461976) (lf 15944596496403) (lf 15944596496403)) (node (lf 1116994424628641944) (lf 1004400584578973734) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 2007269) (lf 8707854098070271393852) (lf 2007269) (lf 2007269)) (lf 2023615)) (node (node (lf 8043618171440365453450) (lf 9298167905236374257692) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 21744091205) (lf 122607895183416) (lf 21744091205) (lf 21744091205)) (lf 62129722712109) (lf 3490077))) (node (node (node (lf 1105927) (lf 3195235) (lf 1105927) (lf 1105927)) (node (lf 1035927981531660455) (lf 136352327729216) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1522279352254513235) (lf 1062950674377408524) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 1675407239156768868)) (node (node (lf 3154255887) (lf 7600815242275805528080) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 9298240000213807661152) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103322218653) (lf 108864268189756) (lf 139103322218653) (lf 139103322218653)) (lf 16846119099)) (node (node (lf 1677910035) (lf 7600923333064909127704) (lf 1677910035) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 1004411579963850794) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15503777959) (lf 17249050873)) (node (node (lf 990879889489084564) (lf 8855256902879259574312) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15503909063) (lf 1099000917913403462) (lf 15503909063) (lf 15503909063)) (lf 139104396091565) (lf 3326251))) (node (node (node (lf 7305658333200028598407) (lf 3285391) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637881001) (lf 138554572243056) (lf 15637881001) (lf 15637881001)) (node (lf 12618104422856248672278) (lf 129752305074196) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712130803)) (node (node (lf 1187857) (lf 100065222246416) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 1004411577682149384) (lf 135802102669491) (lf 135802102669491)) (node (lf 106390194929471084095471648) (lf 120959567364166) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 139105067245757)) (node (node (lf 18143619751945) (lf 8855211860285916020764) (lf 18143619751945) (lf 18143619751945)) (node (lf 139100906021037) (lf 13289119814) (lf 139100906021037) (lf 139100906021037)) (lf 15638257833) (lf 3285391)) (node (node (lf 1564823) (lf 131952670539816) (lf 1564823) (lf 1564823)) (node (lf 1486237360290619402) (lf 9126903816) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16175194287) (lf 3350935))) (node (node (node (lf 11342520455) (lf 3187075) (lf 11342520455) (lf 11342520455)) (node (lf 837765199746654346) (lf 9298086860234290741312) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51133398278219) (lf 134151559610406) (lf 51133398278219) (lf 51133398278219)) (lf 13872528070710259515448)) (node (node (lf 3422724115) (lf 138548129792016) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 1004393986301149204) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 129757136912476) (lf 1990891) (lf 1990891)) (lf 9445872513899808129212)) (node (node (lf 1946378259) (lf 7600923335263932383260) (lf 1946378259) (lf 1946378259)) (node (lf 1581247) (lf 15838576703) (lf 1581247) (lf 1581247)) (lf 7315742763) (lf 3326221)) (node (node (lf 10805813401) (lf 9150404810258172526636) (lf 10805813401) (lf 10805813401)) (node (lf 15839346884) (lf 108860778528776) (lf 15839346884) (lf 15839346884)) (lf 132507192107241) (lf 3260743)))) (node (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (node (lf 56628540137479) (lf 131953610063926) (lf 56628540137479) (lf 56628540137479)) (node (lf 62128917192783) (lf 12616957964) (lf 62128917192783) (lf 62128917192783)) (lf 16577880243)) (node (node (lf 13624369291) (lf 8264825971336519286800) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 123159664394326) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057755) (lf 129754318340146) (lf 68725987057755) (lf 68725987057755)) (lf 8389615707)) (node (node (lf 1243006692703223812) (lf 105563317338136) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33539064487979) (lf 1004413778718703654) (lf 33539064487979) (lf 33539064487979)) (node (lf 7986815079) (lf 990902974870585418) (lf 7986815079) (lf 7986815079)) (lf 9445859000902036996286)) (node (node (lf 51129505521677) (lf 9150359772062875484200) (lf 51129505521677) (lf 51129505521677)) (node (lf 178127595151364) (lf 1004411581708681284) (lf 178127595151364) (lf 178127595151364)) (lf 13429788193594314407980) (lf 3440927))) (node (node (node (lf 4764803079) (lf 3178857) (lf 4764803079) (lf 4764803079)) (node (lf 1384489) (lf 138552290541646) (lf 1384489) (lf 1384489)) (node (lf 120410953375891) (lf 120952453726220) (lf 120410953375891) (lf 120410953375891)) (lf 1135043461982863588)) (node (node (lf 5301723143) (lf 9150341744470226436112) (lf 5301723143) (lf 5301723143)) (node (lf 133053390700723) (lf 122608834625599) (lf 133053390700723) (lf 133053390700723)) (node (lf 794719) (lf 127555966140476) (lf 794719) (lf 794719)) (lf 68727732019293)) (node (node (lf 5838659603) (lf 9150512885654113337368) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311931) (lf 1004423674591936554) (lf 68723839311931) (lf 68723839311931)) (lf 66527500754985) (lf 17249018097)) (node (node (lf 990895282853224596) (lf 7600923341861002149928) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1630405) (lf 1062960569982378058) (lf 1630405) (lf 1630405)) (lf 16980484269) (lf 3506479))) (node (node (node (lf 22541666164743) (lf 3482023) (lf 22541666164743) (lf 22541666164743)) (node (lf 1400875) (lf 113261912113206) (lf 1400875) (lf 1400875)) (node (lf 16577650887) (lf 93469628776486) (lf 16577650887) (lf 16577650887)) (lf 16577880279)) (node (node (lf 44531361882121) (lf 105562780467216) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 1004423672310235144) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 843877) (lf 115462277578826) (lf 843877) (lf 843877)) (lf 141304224719085)) (node (node (lf 10330428900450345598996) (lf 102265050841116) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 139101174472861) (lf 655423) (lf 139101174472861) (lf 139101174472861)) (lf 16712016101) (lf 3350935)) (node (node (lf 8191210140627507527822) (lf 9298167911833444024360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772278987) (lf 81372987424776) (lf 15772278987) (lf 15772278987)) (lf 16040911023) (lf 3473729))) (node (node (node (lf 11342520453) (lf 3416479) (lf 11342520453) (lf 11342520453)) (node (lf 1053944579064422538) (lf 8855446067257749012544) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51133398212635) (lf 8707908129171172032550) (lf 51133398212635) (lf 51133398212635)) (lf 136905775554745)) (node (node (lf 5570453523) (lf 7084252369413516525592) (lf 5570453523) (lf 5570453523)) (node (lf 106115288719513) (lf 1004400583371014164) (lf 106115288719513) (lf 106115288719513)) (node (lf 7852597349) (lf 134156257230956) (lf 7852597349) (lf 7852597349)) (lf 115457138689183988937637950)) (node (node (lf 6107127819) (lf 9150449837458353291292) (lf 6107127819) (lf 6107127819)) (node (lf 1581121) (lf 16375513183) (lf 1581121) (lf 1581121)) (lf 16040960235) (lf 3178773)) (node (node (lf 10805780625) (lf 9150449846254446313516) (lf 10805780625) (lf 10805780625)) (node (lf 1695823) (lf 120955406614536) (lf 1695823) (lf 1695823)) (lf 132507124990184) (lf 3195211))))) (node (node (node (node (node (lf 90119) (lf 3211601) (lf 90119) (lf 90119)) (node (lf 15101075617) (lf 8855446056262632734764) (lf 15101075617) (lf 15101075617)) (node (lf 43435743043599) (lf 8560136001704948105224) (lf 43435743043599) (lf 43435743043599)) (lf 7986913395)) (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 59927477723149) (lf 117661569302606) (lf 59927477723149) (lf 59927477723149)) (node (lf 138003542139091) (lf 127554758180906) (lf 138003542139091) (lf 138003542139091)) (lf 17249018101)) (node (node (lf 12013723795) (lf 6346436649659320827928) (lf 12013723795) (lf 12013723795)) (node (lf 106115288604825) (lf 1004418175557320724) (lf 106115288604825) (lf 106115288604825)) (node (lf 15906709733) (lf 8707709980683172020280) (lf 15906709733) (lf 15906709733)) (lf 2105535)) (node (node (lf 12550643867) (lf 8855364982673246896156) (lf 12550643867) (lf 12550643867)) (node (lf 141300197728441) (lf 1004418177570586674) (lf 141300197728441) (lf 141300197728441)) (lf 16040943787) (lf 3424537))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 96218610196615) (lf 123157785346106) (lf 96218610196615) (lf 96218610196615)) (node (lf 1513262256791076880) (lf 14764703756) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2007157)) (node (node (lf 9887580933094851559428) (lf 7600761199080276983824) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664260774) (lf 131956428636256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 139103322218715) (lf 12348686392) (lf 139103322218715) (lf 139103322218715)) (lf 16980599019)) (node (node (lf 702645114753925252) (lf 136349643374616) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 138001394393267) (lf 1062972118746890278) (lf 138001394393267) (lf 138001394393267)) (lf 16040927463) (lf 8658067521)) (node (node (lf 85837127663781805736280084) (lf 1376296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468229559387799623) (lf 1062972120760156228) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 132507057873069) (lf 3227943))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 1333122668064743462) (lf 2031736) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 133055269986450) (lf 101165002326036) (lf 133055269986450) (lf 133055269986450)) (lf 8121147507)) (node (node (lf 13892722831) (lf 102264245534736) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 1004393985495842824) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827035) (lf 13153992772) (lf 1827035) (lf 1827035)) (lf 68727329366109)) (node (node (lf 12282159251) (lf 92369446043676) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311917) (lf 12819300408) (lf 68723839311917) (lf 68723839311917)) (lf 13282196226605860044840) (lf 17248821441)) (node (node (lf 1564833) (lf 113260972589096) (lf 1564833) (lf 1564833)) (node (lf 1613961) (lf 1004423677276291154) (lf 1613961) (lf 1613961)) (lf 7449960495) (lf 3473719))) (node (node (node (lf 9740061023700435124228) (lf 3309941) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994736881380184383498) (lf 9150449853951027707962) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1761433) (lf 107763280150566) (lf 1761433) (lf 1761433)) (lf 9150697582724241866934)) (node (node (lf 9731948680) (lf 8043708236831480463376) (lf 9731948680) (lf 9731948680)) (node (lf 35737953558553) (lf 1826828) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 14764703824) (lf 942187) (lf 942187)) (lf 139104664527069)) (node (node (lf 101715094446217) (lf 138548935098396) (lf 101715094446217) (lf 101715094446217)) (node (lf 9298023808194401632412) (lf 14966997074) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16175145129) (lf 3293449)) (node (node (lf 6509830173) (lf 105564659515436) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212746) (lf 8707610875103090622472) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 62129856913489) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3277139) (lf 1106053) (lf 1106053)) (node (lf 15302230184) (lf 123156980039726) (lf 15302230184) (lf 15302230184)) (node (lf 131405532717199) (lf 11140382732) (lf 131405532717199) (lf 131405532717199)) (lf 8255332435)) (node (node (lf 5033271307) (lf 3539327) (lf 5033271307) (lf 5033271307)) (node (lf 130304812884139) (lf 136353267253326) (lf 130304812884139) (lf 130304812884139)) (node (lf 138003407855819) (lf 8707691958588081111082) (lf 138003407855819) (lf 138003407855819)) (lf 16712114361)) (node (node (lf 14161436819) (lf 8264898033328603856920) (lf 14161436819) (lf 14161436819)) (node (lf 864792845495894168) (lf 11140587558) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 15906676933) (lf 1098979471933440056) (lf 15906676933) (lf 15906676933)) (lf 2056383)) (node (node (lf 12550627467) (lf 138548935098396) (lf 12550627467) (lf 12550627467)) (node (lf 1153027620231151776) (lf 1004411580903374904) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 9224444023324234301610) (lf 3375389))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 127004935774343) (lf 1572928) (lf 127004935774343) (lf 127004935774343)) (node (lf 63228026216531) (lf 846777889042399244) (lf 63228026216531) (lf 63228026216531)) (lf 1675407239156768882)) (node (node (lf 9887652997286160605188) (lf 92368640737296) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1378164161762451474) (lf 138555109113976) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 139103053766813) (lf 129754720993336) (lf 139103053766813) (lf 139103053766813)) (lf 16846315707)) (node (node (lf 85771907383428) (lf 8264961083723387158552) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150620029098) (lf 1004403883382341674) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040911015) (lf 8657969249)) (node (node (lf 121506840682645) (lf 138549740404776) (lf 121506840682645) (lf 121506840682645)) (node (lf 14430101703) (lf 1004418178912763974) (lf 14430101703) (lf 14430101703)) (lf 16175177957) (lf 3162411))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (node (lf 101716168335497) (lf 123159932829786) (lf 101716168335497) (lf 101716168335497)) (node (lf 65426781003847) (lf 9932767252) (lf 65426781003847) (lf 65426781003847)) (lf 7986896951)) (node (node (lf 13892706439) (lf 131951059927056) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 1004403881100640264) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 70925010313297) (lf 129755526299716) (lf 70925010313297) (lf 70925010313297)) (lf 114852675792889672658288700)) (node (node (lf 1253401) (lf 94568469331996) (lf 1253401) (lf 1253401)) (node (lf 106115557187741) (lf 13154902084) (lf 106115557187741) (lf 106115557187741)) (lf 132506789404841) (lf 3195139)) (node (node (lf 1564827) (lf 9150512894450206359592) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 1099000919389798492) (lf 58829979639883) (lf 58829979639883)) (lf 16175194347) (lf 3391803))) (node (node (node (lf 9731907719) (lf 3449251) (lf 9731907719) (lf 9731907719)) (node (lf 102815948431499) (lf 8265069192104676802624) (lf 102815948431499) (lf 102815948431499)) (node (lf 2039961) (lf 115459861659686) (lf 2039961) (lf 2039961)) (lf 70926621122665)) (node (node (lf 1204243) (lf 123154966773776) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 122609640030220) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 127557442535506) (lf 1990885) (lf 1990885)) (lf 9445872513900345131228)) (node (node (lf 12416393353) (lf 8264979100320919928860) (lf 12416393353) (lf 12416393353)) (node (lf 516155) (lf 15570821224) (lf 516155) (lf 516155)) (lf 7449976939) (lf 3244301)) (node (node (lf 4362346513) (lf 138550008840236) (lf 4362346513) (lf 4362346513)) (node (lf 15906611397) (lf 101164197019656) (lf 15906611397) (lf 15906611397)) (lf 13577380161132323242088) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 105565330604086) (lf 1368103) (lf 1368103)) (node (lf 1071978770998050958) (lf 828755793682972684) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16443662547)) (node (node (lf 11476787339) (lf 6715299469142098378768) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 9150593980134220103758) (lf 61026049777679) (lf 61026049777679)) (node (lf 9224371956933029609626) (lf 11946033202) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445854497302812360888)) (node (node (lf 10182728842672787832836) (lf 95667712540696) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9150449853405433495704) (lf 1004403883113906214) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1876165) (lf 8707908145663846449220) (lf 1876165) (lf 1876165)) (lf 1958111)) (node (node (lf 1286173) (lf 9298239962830412316700) (lf 1286173) (lf 1286173)) (node (lf 21743837188) (lf 1004418177973239864) (lf 21743837188) (lf 21743837188)) (lf 68727060930605) (lf 3522845))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1006706695) (lf 1006706695)) (node (lf 1035923583082487942) (lf 138551351017536) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1522279351986053138) (lf 1098979471933243404) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 139104933028083)) (node (node (lf 5301739535) (lf 92368640737296) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 122604673818632) (lf 133602945163411) (lf 133602945163411)) (node (lf 16980353181) (lf 111063291478076) (lf 16980353181) (lf 16980353181)) (lf 9298289549712696230074)) (node (node (lf 3691192343) (lf 8265006119719660945432) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 1004413778987139114) (lf 1548349) (lf 1548349)) (lf 9076870068535266164902) (lf 17249050865)) (node (node (lf 8117414157133615939732) (lf 9297978760649094119464) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14430036103) (lf 122609103142986) (lf 14430036103) (lf 14430036103)) (lf 16175177901) (lf 3457325))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 15637749897) (lf 7600923349557583544374) (lf 15637749897) (lf 15637749897)) (node (lf 12618104422856248573974) (lf 134150351650836) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16712130791)) (node (node (lf 9346855575561) (lf 8264961079325340647440) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 1004413776705437704) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450596896) (lf 127556637229126) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 139105067180253)) (node (node (lf 31338296188949) (lf 9150359765465805717532) (lf 31338296188949) (lf 31338296188949)) (node (lf 139100906021021) (lf 14966898758) (lf 139100906021021) (lf 139100906021021)) (lf 136905372803301) (lf 3293443)) (node (node (lf 1826967) (lf 136350717116456) (lf 1826967) (lf 1826967)) (node (lf 1486246156383641610) (lf 828737101985054728) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 16040943823) (lf 3375425))) (node (node (node (lf 9731907717) (lf 3219847) (lf 9731907717) (lf 9731907717)) (node (lf 1053944579064430763) (lf 123158187999296) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 67626206978131) (lf 8560136018197622521894) (lf 67626206978131) (lf 67626206978131)) (lf 13872528070710259417144)) (node (node (lf 5570207763) (lf 9150593946049359642640) (lf 5570207763) (lf 5570207763)) (node (lf 66524279021593) (lf 1004396185324437524) (lf 66524279021593) (lf 66524279021593)) (node (lf 133056612319460) (lf 134155183489116) (lf 133056612319460) (lf 133056612319460)) (lf 9335178535360133824700)) (node (node (lf 1946378251) (lf 105563585773596) (lf 1946378251) (lf 1946378251)) (node (lf 1564859) (lf 15839256684) (lf 1564859) (lf 1564859)) (lf 7449960523) (lf 3408145)) (node (node (lf 10805813393) (lf 7084387488397454164012) (lf 10805813393) (lf 10805813393)) (node (lf 15839494346) (lf 111059801817096) (lf 15839494346) (lf 15839494346)) (lf 141303419347177) (lf 3293511)))) (node (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 10847144907794660253702) (lf 136351656640566) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 53331750412305) (lf 13153894412) (lf 53331750412305) (lf 53331750412305)) (lf 16846315731)) (node (node (lf 13624500363) (lf 9150269686876188377104) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 138552827412566) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555816989) (lf 103366441533496) (lf 53332555816989) (lf 53332555816989)) (lf 8389615675)) (node (node (lf 1243008891726479364) (lf 113259898847256) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 67623924883483) (lf 122606687223846) (lf 67623924883483) (lf 67623924883483)) (node (lf 7047274567) (lf 990907372917112912) (lf 7047274567) (lf 7047274567)) (lf 2105473)) (node (node (lf 33537050976269) (lf 95668786282536) (lf 33537050976269) (lf 33537050976269)) (node (lf 1876165) (lf 1004413780731969604) (lf 1876165) (lf 1876165)) (lf 13429788191944845590572) (lf 3490079))) (node (node (node (lf 4764852231) (lf 3211625) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174537) (lf 1753174) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605092909203) (lf 1062970465587003404) (lf 133605092909203) (lf 133605092909203)) (lf 138555110105330)) (node (node (lf 5301985295) (lf 94567664025616) (lf 5301985295) (lf 5301985295)) (node (lf 133053122240658) (lf 122609103093823) (lf 133053122240658) (lf 133053122240658)) (node (lf 778331) (lf 129754989428796) (lf 778331) (lf 778331)) (lf 68727732019261)) (node (node (lf 5838921751) (lf 119856968712216) (lf 5838921751) (lf 5838921751)) (node (lf 33539064438813) (lf 1099000916034355242) (lf 33539064438813) (lf 33539064438813)) (lf 66528037642281) (lf 17249018081)) (node (node (lf 86441664369572614215221262) (lf 105564391079976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13356277897) (lf 1099000918181838922) (lf 13356277897) (lf 13356277897)) (lf 9298240007368016167084) (lf 3162419))) (node (node (node (lf 13745036271621) (lf 3506545) (lf 13745036271621) (lf 13745036271621)) (node (lf 32438747504683) (lf 9150512902146787754038) (lf 32438747504683) (lf 32438747504683)) (node (lf 14430036119) (lf 8560054953404329705510) (lf 14430036119) (lf 14430036119)) (lf 16577880247)) (node (node (lf 10035389081661512728588) (lf 8265006115321614434320) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651826838) (lf 1062972116733624328) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876645) (lf 127556905664586) (lf 876645) (lf 876645)) (lf 141304224719037)) (node (node (lf 10330428900450345598984) (lf 105563585773596) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 139100905906333) (lf 1564752) (lf 139100905906333) (lf 139100905906333)) (lf 136904835899561) (lf 3178761)) (node (node (lf 1318945) (lf 9150666016837537234984) (lf 1318945) (lf 1318945)) (node (lf 13893197963) (lf 6272640657369000624136) (lf 13893197963) (lf 13893197963)) (lf 16040714415) (lf 3506497))) (node (node (node (lf 10268844169) (lf 3506557) (lf 10268844169) (lf 10268844169)) (node (lf 1417261) (lf 9150593972437638709312) (lf 1417261) (lf 1417261)) (node (lf 67626072694811) (lf 101166478721066) (lf 67626072694811) (lf 67626072694811)) (lf 16712130793)) (node (node (lf 10134659219) (lf 7895909108658213191704) (lf 10134659219) (lf 10134659219)) (node (lf 136902151184567) (lf 1004410478975811604) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047258181) (lf 7748515314347014651954) (lf 7047258181) (lf 7047258181)) (lf 2105595)) (node (node (lf 6107389979) (lf 9298023790048298139676) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 16376389748) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16846266603) (lf 3195157)) (node (node (lf 12953329817) (lf 9298023798844391161900) (lf 12953329817) (lf 12953329817)) (node (lf 44535523139655) (lf 127552476479496) (lf 44535523139655) (lf 44535523139655)) (lf 140753663541484) (lf 3244363))))))
set_option maxRecDepth 524288 in
private def p24817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd41c44d3f8ba634fa24cc4c70931125626384948927131c2494497898e125a26dc4c509b539c628a8dc69bab07e46ea4d8586f23612737c5090c7939b62ea86009cd720a43c3c86f0f0d1e6e3cd81be9cd306ac0ee4e6793f2047a732c5090ad6398e279863c9cc31f2440dc82f10351f1643787c49cbf01845f741fd83fa03aa72ec233046a003c27582129cb7061c0d94e598c620e6c72bc7ed10cd395607a8e309ca707fc1c74e518f06219a727c04b1c9208da726c5330a561a5a2d6c5a30b5a13da151c71d05460772725c0530a6a0eea724c0cd0192006a723c4bd0e66134a722cc511976067c6134e438a56370400782389c8305e40d347978fc61e5a717c1f31c5d38fe355832e89af12f426b4e3d8ba2173c27b42d986f2051416c4e3b905221b6437886c9c7314ac2b54d418a2e350271bc7010e121bba718c029023a27e66ee839a92e3188c718495793f225f44b8833912ad38d60c281b29c671cdc2da86f09c63043c2234e2f897a1ccc2698dab1a75299e2c684f693f3299c4fe833b13f10cc61bb83309c5b07040e581709c5700b402480848f6b15d404684e904ca20ec3ea87b49c5307240eb81709c4f04142244e25802e0212711c4c9098a11c2710c0490471387e26384c908853876299852f0e39386e0fa817094cf0cfc1a28a669c3304142234e178d560cc26d3c7371b4d385639d838c9c27147c01e85451c2301a4707c8450ecf208c3b34dad8a5608d26b1c0b506e2171439784231b5a17cc3dccd630f71383605a829a86670ddc1994e0b86ee1aac1994e09830e06e2703c58d013e09ea702c1f701d10aae1bd82aa9c070dd40fc83889c03145410a4dff982a30741418c2a9bfb13fc2a24dfb854e37e62ee85d909ed37de0468266873b0a141ce43918e8e0e426fac4ff073528d612482dd0475287e5f780dd1835249e4938a35142e0bd450f4a3585ce0bbc51a4927924e2464174891c9be700bc0934df18e461b3a6f7cc67048633326f6c0271b9d37ae1bb86150c320cba3d7c09504cd0e762818575011a009c13387af07391fb641187ec9bd3145c01982129bcf145431e478390461e0a6f2c2f70c61378e375863e9bc306846efcd811b4637763f787858faa1e126a0c03304211ece27884f30d6d1ec629a8d408ef30dd43a3820707191a663a384da8c9f1cec37a4173884607c439784bd0b8a0dcc05a831b104a20ac442885d0f321ee4441877910b6376414d80df01c217c42f9825d0a4200ec046801f0aea13ec13387b30f62208c4348757106e1e9c00684e9044204ec32781bf0dfa05cc34c83329bb71d1c103838e9bb317141b980b50531375e06280e89bab0d7439d838e87031c941b681f3068e0e026e9c4bd0e5e108c26a4dd184060e3a6e7c503073137360468d989abb14046ae4dcb81da1df26e4cdb30e6a1c723dfc4cb09920eea076c8750f7d039e07681c501cd371e01782128897043c22542cd86e20b326e2c023073201946e1c7610fcd370628582109b530db46d44dbf80460e626dec04d01a20eea6ddc2d11a8136e600d8d47056e0b726dbc8850f7136d60e381d901c91e4643e87909b671a9c35284f69b630dd41c84daf8b8a17ca6d6c5c504320a6a20bc4cb01a2105a6d5c7df105b20bc4164da983e60e0a6d3c5cf0e393696311810f057d06f630984f70cae19020ddc1bb038206f26c9c4e91b26167a6d1c0f5023d3686292804307591d8643b87609b3f17542ff4d9d8e6e1bba6cdc6c70b3d366600f80dd0151365e3a687e49b2b13a46c9c84910ea20ca6c8c5eb1b1f15cc2cd4d8d8aea0a142cd4d8b865207726c4c3990b3e361e3f4884d90d221326c1c6c90c651ebe6c187ae8eab1d5443286329b0b19940a682dc8ff71fec6c1c8750fc936062828d7f80520e726bec0f7023d35ee0f381bf09a61e6444288249af3182407b84388eef038443d887d0eed1e0642a87809aef19e4342871c9aeb06840574871827219240af86770f1220bc4384d738ba617fa348c1c503860aac38882de8cff175415546038d521252098c50b041d04ae09880130255168633f86910e391676027823889bf168426f859c8bfb17f438186029ae315cc2cf4d6f89ee178430a871c9adb040407f81dc9ad709241064d618f7e21d443147a39ac21e8a20bc5df082d0aa61bd82a88df3132c2ef841a8def1bdc37f86f89ad3000c6a947ab8996105a3aec75d0f55359e3d487f790461fda6b2c6fd0be6220c6b1c88510ad1fc643a87fa8e9b1d343f84d6190ea20f26afc8750f5d1ff63f987fc9abb1b242cf4d5b907a218c6aa480f8eaa203a6acc0011aaf147c1d5483f8a8a1d463a8883e9aab1514272862a8fe71d443f94d538ae60f5a6a8c7fb10ea21223d2c8770f49200660e829118550a961bd82a48eb31d644004d4f90ea1e8a3e0c7c110d21ec26a6c5210a89352e082812e9a9321743bc4d478296051c00d41418286050400d438f86ea0e3a6a2c6a9031212526a1c5ff0a0e18026a0c053047134fe26383db082d34f61a781f9071d21e63e6888510f134ee1b683808c8b040c15f463f8c8a13bc31f4d39820634de30c82be9a6b070c0e581b89a6707140e681b89a6313cc15a823a9a5f040c00d4d2d997e17ac65e4d2b993a17ac64d4d298e0e1c14693c04b009e0772692c28705063052691c1f306fd) (q (ReplayFast.packedGroup 6 0x22060bc869f110206a27a9c16b02553d4601d85211cf13d3e1a68cb89e9b09ac1544f4b839a125a7a4c75110653d1611282a7054a1c447a24f47844a0aac7a2c1d305bd3be61a68ef89d1b03447464f4381523d063ba87ee9e7f1fbc1cc4f3d8a8a3cee3a887e69e7316dc411470f8e1e1bd23e6c7cd07053c261bb8f089e6f0ebc2094e7b9cf6021279ac5090c813af63548ebc9e6716d42ff4f3187661052254c189095206e2797c4ed09ea1902796c515041d3cae0b783189e5300b4793c51104293c962db8f219e423a642fe4f23876610623cacd3b03521e543ef4f2184ae17f278fc7370b6a367a78ec5110b7d3c6e28582551b8d3be676b8269071e07040e28ef89e3308c4159801a9def05e477b4f178306061400d4ef786863bda78ac8570be13c0e0c38e0a81bf171405a8825105636dc6a4885b1bb23c0c06f4f138b3e3c463ba88509e1f09347384f0d8cba1c72785c5cb08113c2635783310c3b187438e4f078b960a62782c02f1c013c0e14285f09e0300bc10a4eff804e02b277ec6a9094e1bd277dc6130c81069e1a181a69daf09a437f87030666073476b4daf9056216c6a488251b6e02d42e280e19b5e21a412180e09df33b5c38583329def1a7c1914ef58b0609da779c7450c013bc63a18e829ddf34ec36888650fb13bb6092812300353bae11282df03a619fa774cee11d553b9e3ea88389dcb205c22b44b58e7212d2771c4b303f61a62770c7df105a135a74ace950be139ae26b8e6b02bd3b7e3a8884a9d930a9415585d904f53ade25887391d6d22360e98170904f1ce476447cd8f12057a3c8cd4705bd1b3e35a84988ca307fc1838db08b9316c427b43218b6e17f20d3c69f02f20dbc251872503ce12f441288270f9a1e4443283230642069c0d486d10d9e223404685750c1603d42cd88491abe03b43d08265055e19442e488349d4b108c7524edd828a0b72751c5c31d453b6e27782be8ef734ec3bd80de9db31abc0c582b906693b5e13482a89dab16dc769c5670bf93b461f383f491031b443cbc79711013b3e04080e69b4f159c6d34ecd828a0b7a765c049046d3b261028e969d8f14ac11b44b583f612d426d4ec58a22083a761c189092d3b062c883fa890705ec250869d09053afe21184d69d7b0f6c24b4ebb818e3ae610180e89d6f081c26d47b783ee1eda75ac3df01413ace0c986b5092d134e43f882d09a53ac61d7841490431e2c41044d583ce1352757c1e51d5b1cc469d47b7818e03a23bdc77b0fbd0a2669d82890f6e1f72755c7331a753aa601682129d4f01fc0734ea58e6634ec6d584d49d4702dc2044ea190b617ca74fce570c693a76354849690c31f844304e9b8e961f9274cc02d1cf93a5e25884da9d2b3a4426b47898f121f7a749c4d51d2320b442f4e8f8baa0aa2746c5df05513a2e2e5829a9d13203c3f54e8790ca209a1c8c37507213a163ef882d1c8d3a0e0fd84b309b53a063f6879c9cff00bc73ec50b042539ee022804703b939e63ab879c9cef141c2b54e7583fe36c2739c1bf107138362e984189bf700540424de18a0a39626e6c5071c7136e62e985f89b4f174c3004da3805a08326cdc7251af7128c2694d7597aa30041428be89ab730a467c8285190d35562ea82a69a47043c31182c0946b1754411488f801e005c097488d8d9e1404368417386ee05ca151c37b0545222e51a823691130de46dc4887897a35ea442c4fd1aa9220e1bd8dfa90fb13f46ad487b804a35d243bc5011b3521d60118df490df1a9c6d3486986e6383234cc4c50d3121760148de0905f0a146e648238e8a17fa348c1c70d21200e0148da287070db41c1429986e60a6226ac4bd09a90b3e1b882ce85370dcc14d42cb86e20b2a3f1c36d1a450dfe1b6837e890712fc2414409898610223ccc7e30f311f863f187e08f171f8c3c541bf905e06fa3cac82f0f291f5641788028ef720bc3bd4789905e1e22006c7d500191dd63ea87748ed31f543b4475790461d5a3b9c8230ee5216e42e885a8f7721743dd47b790ba1eda40bc86f102d219643e887a903f21f440f47cf90fa1f3a41ac88510691d6e442875a9027221440947cd910a1f3242ac85510c91f2e42a87ca830321a40c0480990d220223ffc8690ffd1dbe434876e8b9b21dc2e6480790ee201a3d0c8750f411d2e43a874a901b21d440646fd91161bf2429c88f0df920ee44386fc9073223437e483791121bf241ac8830df9173642985cc89d320dc2744833906a13a23d0c83309d11e7e41d84e88f3b20e427441bf8f3e06fa3ccc7a1037d1e363ce81be8eb71e640df41818f1a0602006c75b00191d5e3ab800c8ea71d4c006474f8e9e00323a5c74b00190c861b7832086470dbc1914481897e1202229c4c108a51156260845488af130422b44d3897a134a723c1f31c8d390e1268e429c7f0ddc71f4603898e180a715c24b1c5538561ba8e148723081c1c84e1786ee385a6ddc5351b75374e0f88dd29b531ccc6d447af8af61eba6a2c2031bad112e311844a8cff0dec33f44af895e35126b5c02f1ad50a9e1bd82a68837132c20d4491898e124220ac4cb0829104e26584128833132c20c42db86f20b6a16fc37905bd0b861bc82e0866b0ddc19a432f86ee0cba196c37706591186264846085bb0de416e4d3d86ee34f21c5c37507150e361ba838c8713) (ReplayFast.packedGroup 6 0x1324263844aa0e300c4096506f820604b2728ce510c6541b62828e309e0f02fc783506b88de18fa6eecddd023141a638b87050bf5419e3b787629d431cc42e181ef08423a841c14dd38e5e108c6e98e919d2217ca832c7170e0a1802750cea10fb9210e42a8842a0c714446e34fa79f4e2112830c4c9098e41726f9c1031be5417e30b8e1ea0bb041422250258c1603d41cd87e50fde1fac07687852049416e2888ea8a0b30a447624aed95da392c5715057852241562888f00a0a716fc2c083f29313263c24e8988a0a31ad40c9833292630d241a189309ddf1c9c34e8eee9fff140c7ff4dcb81ea182c08e8dcb0561413e79d8542a09b010c10f504b89ce10e23b8c7810ee141266ca8fb8a08f067c6be5045829e11c2821c0dd015d410604780a8a07f03ec81ec08b0e9540ee0b6816303b9354e0478d52a073147c01e83aa96ab147c5aa4d839b06067c43387831af91fd621c87f51aad40de2ba82851bed40d61688238a0671aac37850318a423d82817c51f0a8940b63d2874ea0570b4415f5029813a027c1994f698cca3da2813c26f031e0cb2812c85520470ac44019021868618ca80fc68f1bc51e560f287949f833f0441c501d8a1a190a80dc00b056140662ba859ea02f0cf44f350158d1e1902809c68f0c7d40463f08872a01f37f442287ed07294036396838293f70d244fd500b86ee0de41ba8a15142e0cec4ad500996220b1c1bc8a188ebb1d743f7500789ca0aba802c74b0ef93ff67fe884f0b3d400e0ac8e30a00315d42cd4fff8736361c2cd4ffd8fda36027fdc37706f23ec26c1c6091b053d661bb83791eb13fc63388630904320840af48778aea21da7c4c08f08ea0f6272ec51f007a150c033842107552d5601e8b549b5b147c6b4c5eb0a8535660338e0f0a852d561ff83aa96232c447c48dad16a91ff61ff8d690ffa35626d6cacb003e2b925aace5d1b5a3fc45aa8b6e9ff302a43b6c76d0ec2019a5aacb7716223e2411e8ff9108a1d9c5aa8acb15ca00f47e1806696ab2c447df8b549ff32c4411e8fbf16aa147c27d85430bd62d7a7fbc51f0a853f367e6884a9feb13ec28f85eb0a863b7c2cd4ff19cba3fc46d68b6f169e0fac5888f89047a3fd45728b111f7e2b2c7e180670ebe1d345aa8b5f16b20ffc6ab4ff596223e247df8acb007a2d527f9c7fd07ad3976588837b06f239727f8cb111f122c441c98dad1f7e0f2a7f7c617088d36b6588837906f609346d64fed9b860e6a7f5c0230736370c0334fe9829e38c27f3c7f70f393f9612280230fde1f9c3b4875100d20bbc6fe4fe38ce23e7a7ddc37706f20dec13b8fbb04e93f8614688629f13092c7c448699f0e1ee44344fdf8a1a1b9c31d4fdd90aa18c27edc48508853e3e7c789a09fb300f40344fd78ce2291a7eac4f50c793e8e0a78fa29fa7185c70c4fd1807a05640344fcf811a02a27e6c7510a853f2e2c6809f04f93d267a485449f9315d43d04fc78af60f5a7e2c2491b8d3f0e06e8b5e901f10dc3fac80f0fe93f0626180bf037d225e44b82e911313efe1bc837b1f7b14d4029823a9f7713c400a823a874f147c1d34fb98bd6166a7dbc0950af60f627dac08f015937961bb8379021e188c161486386ee0dec77a47c38c1603d47da82af0f8603b43c188631bca04727dac2eb05da3ece08e8e510c613ec630c82bc9f5f0cec5154fad811a02b27d5c6b90c853ea63d583ba9f4f1fb41cc4f6f8dce18fa730ce611edd257e0cf895d92be257419e89669f4b068408f4fa38cd20c4a7d0c51f075b00f41d64f9f8a3e37f27cec4591c313e6e30880fd086d3e66082812c9f2f037444a4f958d72065c1b24f938c1618c27c8c9a705ca28ba713c6171c4d3e3e7c782e505d624727c7c90905ce26927c6c02d1f1714541094f8986f20dec02482329f0f17142f84f85838a07340d9477b8e6207bc3bd443f887e1182328c7450ca11876310861c9f071a7c3684f4d803639247a64f8185520aac136822909ed3dfe05f8f0a813302641fa4f7d83fe0e227bdc03b004601a47bccdc3072d3dde0c986b50929030e06080c300353a5e39c8e969eeb0d547054f7389623dca34cc2070d313dce39c85bd06aa1bd27b8c359071d34a63818d2905553dbe329813f059d20ae184882a910304e4324845490571d046d846fb868622022f6c829105621b442d86770df617b27b6c4a115553dae17781370c960b3a7b4c14d08c13d9e0f6815e9ecb192433a4f23830606ca084c10d02120772704c1b91c12061413d4e6b83da39aa772c377030e07726a1c0cf0ba63c8a559c18706652a660c483e1092d2a5e37f86af0d66350c27b48f9951e107c47948f7827e194c77287da91d323a455988f9083e2a62474c8e90846108454b48e991ee10744744eb58bbe034420c4eab8a0a0e6472b862a8fb3032c75a46a387be0fca0bfc25f06721a8c0bf8eab06461f3c3ec4f3d9e7a0e6278ac58304f13c0e1ab8f029a931864320479383de37643988db70fae0e0a3c7c8351e2903862e280b50f1e1e4c6db8d4910b603823e4c13f0ca606fc3e482cc9ec7033411882aa9ec300ec1104f558bbe3d527afc58b04f53d7634e86d09eb70d4c7044f5982060aea7abce4905553d5606882aa9e8f0f6c7a348058f3220127a3c6ff0e06125c0e687aa8f2f0bec6d887010e063d1a0d4c7970351))) (q (ReplayFast.packedGroup 6 0x179454a8ee71e15239e4738bce93070a140139061127e2f1c304889a927f21dc6c38dec91cf15d433484fb1b12226c35c86051bcd226e2ba84fb07321f943f487a1109a14ec2cd484b91361c5c386870507d21bbc2fc8517005e0fa48308b7309f6421c1e6871703b637a410a823d04fe24fc7c0884b167e2f1447385750bd63ee42908fcc909713ec26284bb098e132c4c1857510962b045e08bc30c121b1c5098a9115562a946c98aad0b8a3dfc39784770a3a3b9a425c4fb0bd63ee442587510a862ec43638a5493072cf459c86c70bd62ab249fc27f047a2dcc27d90870e1a076c0eb84c503921c4c26384cb09e613d431283e702060054096812f0f7e053c0418f5b01ca0aec237816b05be085c473898311d224fc3388575165d260e5d68b9515b219c400f8e12927f13142658ff511d219c45c748e7967e2f1485385751fe9226e28b802f098e132c1f4830d0c8618fc27a83e7003211bc096430d9e0a1c3438286f506be0c34095487d88024222429c23d1bd120e60b3812c8ffb1fbc3ba8fce877f2ac424f8ab4833b06c40b3812a808301040ce8027077e0fbc5a943bf803e009c1df8ba7078e2b7a1dfcb730af2007c1e38ad7077e2b622bcc02716a50efe00f87fd159a0efc5ab419d8af206745bc4829878e0fd20cecafb033a1e2e13f905489a32d341408b2c833b010457d83ef033a2d4c8308b7309fa1342361c3ff214113465ad8b67011e182482b839b169a1f943f787eb1abe1dd442a80ad20aa0a3459690210f5d06762bc8afb00822dcc5bc83ef16fe2d4c782827f09fe13440ce457996e61c5c38285910bf629142f58b6288f7131426387ef0fd21dd423d457787fe21243f88d5288f72134056859f032e41da229c5210076090c10f4401836213142639078874b160c13d419d898a131c37384b9032e02b47d6808f21662cda09dc1f30e663a141c1404196e613240e481d10976132c20083a516122c0c55c81b51616023c27e86c315fe009c1cd87e50fde1f9c6a787f10ed21dd43a8880500820f642bb857908a62c0472583c315ea2b1401d819d04861d2c6fe8069044204ec33586710cde1e2c0ae445396162c2457f84fd004e0e6c3f287f1011e07240e881b500820f541ff8b048083201427e802707361fac42a87e50e9a2ae426484bb098e11d423d8b0708962bf43058f930cd619bc3d08577079e20e440d882908a6115402083aa9053131426484cb1526127c4c148058992132c290851f15ea392c58046c396e61b0c5838475160a076c0e484c709960ef41e38b01158a039447346c3811e13242638e1f088a13cc0778017078e1efc5628b01160a007c1ff803d0e9e1fcc81c43a58802076c0e484cb17760fcc8308805077a0f1c07290b908022eec1f9880508ea214c5b981db0e0a131426481c909761c4c26384cb15462a8454d8a890d2e0b8c0b5893f078e0ef40f6813901ca05744768787083e02dc4148bc5175a2b0456c878d09ae0e9400f8061207e1b0c43e4853977610041f988050cd241845b981db098a13240e484c7099611c40b58169077a03944298bcd15c22f145da847511cd214e26384cb0ce22e5c5ca8b8f08ea0ffc544480596e62efc402889b10a619c45c88abf82d6388a44dd06117722afc0ed8705098a13240e484bb0e26131c265869702d62edc1de83c717562b5c07280dd11ca226c47788ed11d6100c09c86a108f2113c851485383b6131426481c9099611c45548bb702d2039447c4805a0c22ee45df860916e613f4402879d0fee1d9c5db8abf03b6131426481c90976131c1e383bd15ae03945d5801f01ba23ac01e903908a2113c201806511de23b423c84772145201626484cb0a42147c58e8e4b175510264028408833b009c0ce80db014d1e2e3c58852886310c41d2874aa17b018405350bb8992132c290851f1632392c5ce50b78eda029a23ec47d08f639ca853c4c909962ca47258bb49e7f08f46fe4bbb9776076c0e484cb1e7e2e945e183c7077a03948534f3f87260fca5d8c4c90996148428f8b231c962ec2200c40107e513463ba8f3e899f160c2df4401a0be076c26284c9039212ec26583c7077a039485d8abf17722eec5db8ad7175642dc06e847908ee23bc47288eb099e13442008403089e114473950bb83b607241e380e5077a132c85d8bc3214f2b748538bb0a177076c0e483c701ca0ef482f84cb216e11d485ccbc115b6429c5d750b7878e076c0e480e5098a131c2658a89154223b420f8b62a16b040c16050b3851a3c12858c2531d5142be28a90ad805a0852855c2851f5a3d046e750a990da20da851c1ed0f32428a853c0dd07fe2392852c19f12c1428e20084cf10a5428602185250755427e26484c7088a387c00b909d89e61efa84dc2851f594266081802f0259425e0d8812aa12b065c0955093902e1e32848c2f710e1423e28183948eab1d543f548e781ba0ffc473508da0fe047243bc28510ed422e2818d88861b076c8438717055239c428a802f0e36075c38984c7099604bc00c801702060f9c27884f511161904186816904b542261498f04a10f131c2659085813e16341f350838206420630c82c0a0ff1e043f58396a0fb0374454507b804a03dc6ee8deca0f31bac25c50778d7212e24a1c4c50996250449d841d128502f605d80bd0e9541d682b81b4a0e7) (q (ReplayFast.packedGroup 6 0x1f9c3b48751151912ee1e984bb13a214745674a91833e047a4e8c0bb09fe14e4020802507361f9c3a885450cd2044c02b8e291c4512ee29e80bb09fe14e4020802507361f9c3a885450a861fbc3b487e5151203dc31383d30a3a09245468ab715221ca426484bb0996271c4e885c3089e42a47b24a91901a183c21c86a10f412a3605d85450cd23f640a78e2290273d94409886a9513417c5b348f18a2a09241094631951a2a9c20f88f0885f147456643d38a720f4c0208ae287a718c4594853d07a62c6429c8a9109fe0e6c3f387510fde1e1454981d70e0a13140e48713098e38c408f814f032e10bc7118b230cd21a3c25c86eb1f3e2c5c16f838d047a29767c88a18885f18c42178b288c630f4c58c8539152213fc1cd87eb10aa29745908a930c1238c431887f3829e2012217ca5d16420f4c29c8b19152213fc1cd87e50fe220343f7877509362a4c26384cb15c60684217850d08ea2c748438581161a0f9c7d6801104fe085223ac47520963e22217cae3164e0fe4843909b16190f4e52e8b21152614f426384cb078e2b1c58f8021085e2c741ff83d3151213ec23a8b2707de2c8a217cb1f158e044c0ed81c903a20fa459181b515c603940d0907c87a700f405d84c9098e132c1ff8a87151240e421787f90fe600341e9883294bb044c29e81d709921c4c26384cb0a7210b422582e115462c641e38b1f20be387c222881d09ea006417183e7163a0ffc5438a5d0ca604fc73084549547132454984c50a7213fc548905f1c3e2ca43028e591c6219a48224a938992131c07b80f51642112c58a4a9180520c32509c4c509921a3c0b7847091cf13bc109489b8a2a405243ecb9915ba20de0108fd0903b1c1426284c90e2638a447348058cd2388a3dfc3570de514f65ab84cb0992392c589451d84963e32165c017057d02ee28f80bb21760ef45ab4153849237a205dc8050052147c290815310fa147426e84e50a32132425d84cb0596429c347839b0fca1fbc40687850a7a392c3df83c3006a284c41b8b1520e6207407b8439086e38c408f874b02f604e422b8155152a02ec849453d900a00a426e81530a3e148416590a70d1e0e6c3f280ed09ca146458d853d106e2e1430c82bf002e092411c4837898a132407a90451c6114f616282d1170a03d415742cb900a00a428f852102a6147428d84dd09ca3964337853d162600a41cd87eb10aa18cc72c82e310fa132425d84cb1c96092444d88370f8a265c5c282cb05a226824cbc02907361f9407680f5055e3dac718489b8492131c34e89a890fb13242658abd1c962aea402c539061916663f4884d0b31054e290851f1136054c5098805022605647148920903b13242658b211c962eba402c5210a3e14e4020887c82a72a4428f8997100a148444d83c7217641cc28f83c3175e2a4c07b8abd0a3a137427284bb073638c43f287ef02ae054c4068785087210dc08f845702f620743cc80bd152b132c51c4a9380520f1c85d4a918a42147c44d8997100a2a4c58d81d70e260b7428c8a9104963882548c5210a3e226c4cb88051426056454889209527148426e84c90996392c1e18b15158e0ef407a81591c6242ea548c1d70e260b7428f85210a3238a41e18b1b01063882509c4c909962b547258ac6932f14e44c1c1130619239e34b8470913713242658b8f1c962c5a43ec4c909962bb243bcd4f0ebd1b163478abe8af31da43fc44d189f63f2223dc1031db63c021dfc3bf132d0c36573804180820c341f58afb0af2131c265858107ce021c1f583ed210e2dcc5a98df50fde1dd482b84d1015a2d340d28b6a861b01045b98b79061a1b148438af709f60fa457f802708f51b161868041210e2bdc5bc8b090d8a2c2c49f887715fe213c1e38773160a20bc56246c596e62de41868041210e2bdc38b81db0e0a07243628aff078e17e45828ac501ca212e2f580dd11e11b1628a8575050a201427d80270d8a36243028faa86df128c550430d96e601045bc884b061a4184843836f11ce21f444d8b3a90fb421c304887d11362cfa473d0610e1a07445d186090c222ea45c184010666420a1b7c4fb210e0dbc59990bb050a15d48248ba086df13ec843802711360dbc3348e23029e05a40b5839915922cbc3f78671048a1da459f8fd900d214543208b35006a427244dc02709f611ee1cc8575050a0234013847a86df13ec1b7887d167d1c6e79d8dfc86df13142638ded0fd6215431586b90d9212e40d88b30861b212c5b984fb210e0dbc1868b3d1666418459d8ded0fd61f9c42a87510e36182444d471ba10e2dcc59f871b1e7e39c244dc6c70c551af618d839c861b212c5a98b731096418435e871b09f61b14302830d179a18441ce8b8b063642d2186c515061a190a38dd08716e61c6c38b81db03ae1c4c26384cb0a32148428f90a70a2a0c3432184f50c320f9c00a87bf16360aa444546c58aea1b1235ec57509f61af449f8bb1178e1824362ce811bd91af62ba828509f62e8c85d86c517490dbe4258b7309f6421c33490610d7a0dbc5998ba321762e945d482850aea1b1636386091b250dbe84383cd06de2cb235ec30d0c7d0dbe01382851306239c2ba8285011a009c27d84c50976131c2658d8911360e6436286bd0c8e1f943f787e91abe1dd4426903704ca3eb47e78fb90b360dbc25084a3016a) (ReplayFast.packedGroup 6 0xe0a860cc290ce230b274ac7310be12eb63978e948bdf2eb42f74ee983e61ccc7744fab8e6217ba71fc3db082929ae4308eac932b38fc7d58e169203413c0f581e5120125be4ca833d069225ba4caca6b06762652481c1eb03ca240a6ebc1050c4929864c48a60975f14b46eb48318e562ebc41850bf8106096a85dc1cb03a602840a04a658e321c5c2c3827d14ca025c0ee50b989620fea854c043044142761af870b0e0612dc84e4d7b8e4235ea43cc8791ded2a063968a80a14f10ec1dd48a583d6078445250a383e6135a84ec5bd0de9426e0878448a127291c46482f5112942264648a4705d223121bfc64b05d20dfa44bd089112e0bd417788d2a113238c44f82e711b1193e1ad864ea10723441a488a2a0fb0ecc02a50799b62070c16f4f3f8e161c4479f4a818e422a02269c4a309a541de13780a0a0cb0b7412782e094cb026c826497992f229941a18a80a0c314b41dd437f8e5a0dfa827c1f303ce07b447e504d8b0e09f2825c019058140462759010a0930054007822b1a8e0152823c88b04b5222655a8888a08b24dc0f08978a0870a4c198827ca02313b42f04ff18a063faa6f3c7190e161c5c3819010865318646f3429f8e321c5c14f82a10651362e38c87171fe23d1c6c55031801e004406950218796119c1dd50119c3a08ea801c00f04293fd616082e0825300640944fa583863e9243cc8791f053fc62c382769037206c3ef4fed887618927e8c1f1083e135a7e6c4f309ea17827dcc4b71f713f26108802d01cd3ee62d98a8882970b7416d814b046d3eae0c782789f4b074c0744f9f83820e3a7c8c5b30bf93e262be85be8a4f149c2b54a918bb62a427c0c14d1ed2188c1704f73844e01527b8c2b505c13db631184f68f2f0bec3cb8691844a1a427b5c6170c813d960c484489ebb06240da4f5b86ae1bc27a3c09704f13cfe24c81cb08c1134e2698f829e1715647854f3b8032005c0694f0b8b5e17f2773c14d05c13b8609f84549db700f47d08ec98af2019a752c0111d9136b63978ea48fef1fdc6d64ebd89460d243f14ea5826e39aa74cc13705991d3e03387610e9d3a1624b8491031a111a730c4631c95396632484569c770f2c2328e4a86530ca40ee4e298c960bbc33b4dd7875e17826e9c14d05bd37066ea863e9b5b149482641a982f606a47ae4bb79c9636f415249c39bae2eda4dac9c305d226d26c8ca47112a0bbc4624d89948e28741778924917722ec45a88b9883a22e25dbcbb701d1360e1298da29ae312ac3774d6980a608da694c68f063131e66e1806c979f00ec7f547a38a42114c3d1854294fb11a4235831294e329c420f8a7c86ff0dfc5e6d0110ced1d4e53c8bb5154d0ca60e68329054906060c08752978f1d7c0334bc58c9604dc7394bc38e5607b426b4bbf8eba2c923fbc7a90fee36825dac1f317690ca6194809b1d912eee194827a977335b40934bb7818e17823f1ce471b561f8a5dac7331dc21f8a057c2031b6102ae2908b3a800702bc00180aa9403107c5004bb19b8636fa5d7ce3b09ad2eb6436885897570a7c2f0487790ee019a5d2c0290c1637825ccc60b172303d41584b8f804e2e2e8278398970b14842a14b3f805e0832435c00b01590b4607a86c485970b4416590348ceb21ac33a4b3d8bbe2aea59dc4ff1e792ce627f9002966f37e47c047c989821f2254bc70b152d1ed614287b4966b13f47f84b3189f635a2594c5011b052c9e00f904290d317144344ab98a4e2ae2592c4ff1afd2c8e01290469643009c1cd4b1f89f636b258ec5031ae12c6e27d8d909633127c7b64b17819a34a258ac1f11d490996142826496271d146d84ab582962ad232ec243206110fe32e843e961b1aac7b94a99895a2a62254c1fb09512c2e2558ebc8fc71ccc3f14ac7805a2b1a257c4c7095d0f4e1e98b24961307040e680e8960f147c2908c78960b0d8c581c36b030e0cd2132c08d0aea0992580c50507352bfe01781b1025d2bf66b6812e95ef0f7c065841495eb00ac0b4812c95db149c294871c95c707e47b842cd8c960b3256ec50b04b52b1e12b8dc0958b062424a4ac18e221c2c3128e3c957b1ab455e4abf8396070c0da4abd831210ec2568494957716141f34ab98afa141c27b4ab7809a077255ac22b05bd2ac612b8e98955718741604aa38996031c0ee415d83d60572549c1e503de07ac4484a918bae13da546c4a507b63d1c26d81c1038a125c38587aa95131c0c38586ee840b081407449d18b86374a4c4c2e905ce2512418c72b1ec91f8641887e11b51250e5df9087167d21f612490588d8b182c157463d8c3218f2217c3d30a720c34089842f078e054c71490650d8a2b3429c830d02b22d22362c94316c510be2178b52897726244c5442f951212ec21786c5048a13fc1e98539061a00a407b887c8d8b10bc25d8a8909fe0f4c29c830d005203dc362887d87361fbc3c2851d15a22a4456146c5804614f427f8fed1fa110be21784bb05c62a2429e84ff07a602ec29c830d0a3a00a407b839b0fde1f9c3c287690ea23f442a28ac30cd2378c7d2887c885f12ec1e98245085d12ee5a4868f0976378c3628afb005213fc1cd87ef0f0a2a2407b8ae71f4a2daa25dca8916921b1457d80f70d1e12ec0e48705071e13fc11e8fe9063112ee29e84ff07a614e425d830d0a3a00a4561839b0fde)))) (q (q (ReplayFast.packedGroup 6 0x2254040890890070ddc0e381cf06ea0a441b0880306c5441630b8642a0170b1c805421d81da182c07a87a10e960874362510399fe1e22786c4c91e1944062108eac9f6705343328d8505c2089418c4e698c1203dc7d94d6d9ada04b409781611cd140b663f8c93063a327a3ccc371026e1e623cac72702f612843ca477b816e1dea742c3e11d093f7e3a2838a9e970d6c87f4f4389fe3faa75fc4eb09e6190a748c5c50e5e3afc2118e9081bf1cbc75f842301bd3cfe24384429e6f41147b44e3f81fa4402024c71100920b7a690c5530abe13da5e4cf41014d2ef61f990e107f52ece28184ff0a0a34825bec4f109da15aa5a8c65b05b92c2e78b81b295e340b410f4aa1804a067c0564a9b8e7a17fa44ec1eb03de2272531ca631816068c60e42af8a420b1c1208545107a353c076822100120aba543c28d1811293e046874a94973d0c6df481f9642395c4ef48158c1210e2367c18d02211ad675f8dab218518ee40f88148bbb0dec2ee871c897b38f43004395897a0e5426184c108c62a1a253c4a70c0512f625e84c3072a28ea0c8c1910d9d12fe23286408823080c1c44395872a104425f84c1151a292a0c9c1930d6a0cc2212c30b03fe0e32208caf1072b293c1ca83db1e6d103e4249000872b11943888a9b03a6104423083950c2e103c21281cd1fbe2c2c31d851307e92a6e52783af1c7d0f5628683d48d9f063400d443b87ba13da212c413082a1c2c7a543b983261b3a1caca9b084a0e545a884c3097e12f45458aa1075e0ee479f843b15212d4654d8af1898212f454e4a9b88c612fc2608a4b08c62a3426184c1150d0ee620987ab08b20ee40e684990d631ab435884f6884b10941ed84c11536130c5434a9b884a0f6c26184bd08c628ea212ca4f0849031e0638418949f12fc25e8463149d04a60088128886b09fc87b4425897e130454d43d58b0213da1d3c00b01490e561cf8b5116fa13bc27c910907aa14441ca87e5074e203421a43a78fca1f9c3a68807074e10945e48bb308b2110c26184c107e20f6c5434425898612f488143d5a2122df427784f9098612f45788027220e0e643f287e70e9a1fc440383a707aa10942f5851117922ecc5de848508b2110a578d10909f2130c25e851115e217ac882842487ab130c25f83d4a213142c5b8510787363a2421ac4bf0982182421a51058fea0e521d3c4c309820e9a1eac08f07a9440e2f58424a203184415750d3896e434a87fc73b071543f61468f14a1f715cc1ec50f9803e019a7f2c52100761f947f28d4f1ec143de0198517042943d675484eb1d9543ce2118421147543c631b8639152143be1bc865b0e3917262d385c8a12307a403090908a97155c2a584f69a4f349c11d4f5f86563d7a876c61f0c361c72745c7451cd9202612a8130885710ac3fac8090fd11e2630a86130e39183e28a86428bcf1aac19a4477817e3a2a0aec73303e60e0c3ed886d0c9219dc3ef882d09ae04e43c482f50c921ccc0f984bd06da10742f3813b07061f6c3eb8787102e20d40ae8e591102183c23b80f7007a1fd23c4c2f50f1116d62da85fc8cab195c32a84f68b5b1cf42d686550c6e1a5a875c5c3084217c2874c28d1e890c161828ecc9ecf1d0c30047899ece1e246d44e598272396275fc72f1d7d439e39a86eea1cb0ebc75a4ebf83e23afa871c2f51b51200e37681b480db110424c406b80da000403542058a0a200c3058e50818b031410250e18b020f9a86fc5310e3943766558caf0d8e32c286dc12502460dec72481dd030a3bb27b9c0711ee534ee0f78d3aa1b317142f887b90535435e0a281709fab14347ea85bea1ab28bc4f483391449405e27584f10b7d1dee210877a93cb279480b89ee979b2f341c150d386be16f437b41a983c60d2c05181a8a1a315fc2df50cf8e161bfc2fd454f8e161bfc2a785fa9f5715342ac8db29f0334b465c4f7f8e161bfc2ff4f078aae152c6d94ea1828a0c622adcf071efe1f543de454f8a9e156c6d94cff885e2dca090c73d0c01046e090800502352eae5228a2f11963a8451c4a7581ee03d467f4a6383420694624497592ea298c1a18a7492f3252c4e28343137125be4b7897895071cbc3928a8296530094594417f83e605fa540c58717551cae3958a80914b07a44524e9985de3a626e9c6651f0135a63328dd2887f14d46b44149829210fa54cc6b1153111f625f847c8813130c20447fd8ffa0e6274fcce90ce233b274ac02d18113a4e70383f2809301248644c7d8a0a00a474f4c098a2208424a2c2f312892fae297823490c321848614bdf8e5e3a4c2f84bdb9d2a430a5d5c52f17552f4e5f78cad0486318a4cecbeb04822f7a4cdcbdb04822f4a4ccc99b133a0ba44cc49079336241c17a899c97cf31f4604824117cd31f6122823f18f921864308faa9d5b3a5475650cd938226cc17489da9d2b218474a4fc7812a3f1a43bc03b10ed3a7e74f83989cf3010c73c50cb85e60bb44f94e3181ee38c2864c52f046d431e2828dc4a18b17ac60049df8c1218ca4dac9b513bd24ae174892a98f336fc0118c7898f700f401d8c7aa13700a46f0504f807a00ec63450458c46426a789c575050a023478980a89a4b32041428cbe94c30a046928c88920324045304a5785de295a530d04f2089262638c871702121112497c98914c20bd449750c38e62) (q (ReplayFast.packedGroup 6 0xb04199828d169a2bec5a98b7915ce2d9c0cf907aa36b3ccc5b5870d098a131c27986190ad638cc25c51b383b6142c109800f02621c5c3828ec705520a3434a85ff1c7146c612a8de8886313ec05d87a10fca2c945a943d18e9a42841e88430a35f06c47a9417d82fa1f225dfcbbf21513cf63348f3ca35b096c6f443058a1600bc7878304a357003c11b46579e662dac28a871303ae0b7c38b870d03a2186430782bf057a1bac0098333042a084c138912f04b60f0c32b4b81a0e62e028d4c0f50239469e3f8880d08e94696285824d1b8d468e03080029fbb36043f280ed01ea182c16885051b0241b43f582ef1fb945761638e3e824f14ac8ae402b8056049a8d0cf1b1305467e2788eca93f300a44fc507f805241fc08f519d81ba292a8cdc4c5099618c28cccb9f210e2cca5e5c4c9098e2e242258bcaa32f18cc2738d5ca32b155427b4f339e6613142638a431482127c4b04f33893607240e88f330369464e20f8a6ca31f12745204e1f83ae07243458e23079205c2039c07300352e1e30286090c16387c5c34f33a31e09fc799518f898e29048c98a49231e0d7c4f45193898a127452151918d1a18fa8c7c49b039207440dc4f339e02142c4c1453d807600f429e4ee18c12182c5d19073170524c639b8f3291f724c447d833d11f9194e3298ee0a31b16942d784f6a31716a42dc8654a3130dd43a290ec860b35240818d39060a04b28c3c5171e0139a60ac8e68886f03dc21b51859b4a0ee2750cea105c135c63548d70a3073b9c18951818e7e3a0a7dbc72f0be5354680c8d511f6d45fe0e08e9688831ab42208ac48c8714243214ab78a0e16fa028c051156d12862ae855109ed06a625081a889ab1cbc26a517d813e163413c517b83ea38b40d95179819e006a45cc421117145be2f58cb880030004004811c9fcf3f9c1d5516180aa006a881c7110e061a5a2a4c0311f31151e2a484dd0a8d437e14590f68a5b14b486f4bc9804e2f241cd4db98e7a36e274dcb21004e3a6a87acee708e13f968bc83f49f5f12545de4e478e1618026a9c1cf1aa51c9e3938e4689a7079c2694f738b8a45823fdc5030ff53cfe1be8fae9b172c4488146b5847e3f920f9c1f30d6903360668f72853f0a7c6c54b61831645ba17fc74105fd187e30f8f3e95071414590489d83e622720c6c24b21e901b60c6806c8baf1ccc54143e58bae0f921cac39516c12e4e1ca8b92978b0dc45e244d38e4a134a6c5c5871b15222632f88888f930dc43e450b98b6642e283ec0cf20f92ede7468bb6a2f30fec25683e69dfb1ce477e47b989b6070c17045f18b8a1cbc6ec87b90be145de42d8f86a2eb129434c4e1583fe38528b9cc97063a32122f3c5e706c145c62598d32a20307bc8804db98ac636e2185c30b0c7d35ee0f38d7aa2df0acc19a47c3805214143e1467b8cf61a1c38e459989c616626cbc4ff00863e9c2a1841d1aae365c1cc4ddd805237728b6ca430846232a32bc6570a6d39e601480f71bbb37741cd454b8d5e1acc2a54e458a4a39e2531ca631c8945ae2e9812098b70d0c51b4c399872344c0d08c5aa2d329241a489608fc31ccc3f051438ad2096a861c70b0de53f0632d82de9763008c5d84e878e121bca723d1431d0e391a261c4c31f81428e17a81eb218517c621185f08fc31f848514e8189fe2c9428f8e80a2cf1cec05740df83e2037a8b2c2f7148d458e1798ebc9c830d0c7204fc18b963f02880c5c322011e561a487948f5f18443d751618e6217ca6a9c1d10e391f0632d82da8f5f03f418e82b10f821eba3fdc3ff16421fec6a942f986e20db417c51478e8237427d7d1471f5d05ce0b984231b5d457e3a0838aa2bb093411c515b8a060a146c3c59b1b0e36fa5d8cbb100d142a629290a8a2b31cdc2d98d9e97bf07c42118bde954f0b04553482b83f220aa553c1ff05fa051455382dca2af0d6c6ed515583e22eb21aec1f906ba38528a9c7290a7e42428a8c5c317593e7e39d83511f3e385a8a7c74b229b1d7c03446f981a21be28a5c505103d42068408d230216180a17fc2ff071545260fa8ee4a28f0d244ae4faf9f5e25727aec1f51eb9451637086d70e390a3e147836a8feb0d0c43c44298fea10a272dc3531cb541de0c79076a2870cf47c15141813a0f9a2bec57d0afe1c7289fc2b3062944f62869104a27716ec2d584f6a27312e45de4aa78e0236c2503cdf909ee160c1544a01931a29e45538ebd1559276624284b89187230c5008a06939b273420f89d8a26f1c0c15451358dd60fea899ca1d124a0b9c5195131803204b21f2c0cb07c944be31b863909ed44b61ac8e02a25712cc1b550338e7640ca894c28b1b05449e1298f8ca24b0eec27883e6907300ac41c44bd8e7a12f288dc583223539562828e54a247141427f8d10a243009c88fc4ff0a422e2a1eac61707a9447645982e9116126ce4e082e91365406e38087110c01099e18e901b04cd446e1d28277012e0aaa1f2c3e50f55399e0148e66a233174c8305117896e0fea88ac2ed142d16760a2859c855f182c15749f993f2046a530c33714c237fa773c6651dcd1c6e38d8874a22733f461682851915444613886b30669443e2468194a21b14541084d67a072359c22945578aae1952182c65b0609442e1838f7c884b1d04212510989da13d43215107a20e020c03f88aea20f) (ReplayFast.packedGroup 6 0x37840cc80ed10aa0b441588633026e1a7c39086d110f22194527803f0f351e2630484368eaf008c8ce471d848a20da38bc4fd1a991c4e016910c897f3f4c30b84be8e1b034470647058136072233dc1f9030e0d3c0d9461b83923c5c30d46739342291c17489a4808301048c440518082014232bc0411cf514b6020852c8c3b010433d461b80822ee22bec0410af917e602091488bbb01048a245a1808235b22b5c0410b411516020903a8a7b01042ee44cb80822aaa264c04121b5131e02090ec898b01043c444838082349a218c04121dd10be0208afc881f01045764401808218721ebc0411dc90426020810887a7010478442a380820a8a1acc04110dd0ca60208e1c861b01046e441fd808235da0eec0411add076e020871c839301040ee400580160014054415d81e6066408f40bb89e6186c17090651d9502e627183d6808301040fe830c808302e41e4815d008200a47998b6b16e637d43f4884d03920f3484383ed017609040ed804109fe2d8c05c832906b20c145e8912717350d6605c8ae9224e2bca194c0b91286449c59740bb83923ccc5b583ed079a2d8c020802916e637d43f4884d09fe33fc05d8bd115e6250c182c5eb1b1902ee0ed804100522dcc6fa87eb10aa19c459a86090175076e02080b903b602ec402814f02de39545c08b9681773ccc5b581c907da2d8c020802916e637d43f3875109fe02ec2a0909b0bd6182c5e541db83920f34020802916e637d43f588550fde1e143f2880d09fe02e402b80f70c1235f440a89df1c6210dc0f08483027220820e4c1c9236601020e4c04100522dcc6fa87ef0eea057411e80b916b63a54573827f0522023c5508b4c82bb0104014815d03fa37d45b9415d83fa0d6418287e70ea21f94076804116e602ec27f854316c62dcc2f5866901723ccc5b5815d04a6092c5bc8b7f16920f4c373905f06522d9c8ae8b4282bb132c2628b6303b607240ae89cb01d222e20aec4cb16c602e40ed84c9084610744e488b500fe3ae448589bd05ea05721acc7e70ea201040fe8b73017637f2182c1fd0fce1d441828b5700822d8c5b980bb1bfa2c7c33887e50fe22de405c802d16c63ccc5b583ed16b62d241ff82531f8e2a1c5964305878602e20ebc0271bc101060eb804085f3108c4e5404181720f245b98a95174201045d484fd017602e41e18b9d1dc23ccc5b583ff173e421c1f68b33174e2bac14285eb09a2103a164c5250f4101060eb8aeb03ae0be40fe8041004a0b2217cc08f011a4662164d05f03ae2e8c07b80b907862e740fe8cff0086284c5c68b730482085c3ab87a921520b1c28a8b830c32195c32041fd879202e20ebc3c701710746345863e82ef03746e240eb8c220ac2072c4ef0ad5038e30582c705a2358459a40b981c6075c38281c90e2602e44c1802f234a142c10982df1b62039407581db098a132c237856703fa05da072c0b91306142c0178213098a13242b484708173038c79981db03ae13140e484cb02e202e429c8e230ac603945218a391196274452240b98172038c40e40b9817203ae0718b48817302e45b980e31e662dac0ed81d70e0a13140e487130996387c3458401060a39c41c682dd0ace03ac0bbd08916c643cc8cd40b981c614e4186898303a23ccc5b5871703b61c140e4835901722e341f78ae9172a03942fc884b173502e60e481d701c614e44c18171061a0d6482f81db02b202e457780e51f2e2f0205cc42f048614e418681590a7a0084034875f1a9e197416387650f02085c7998b6b098a132426380f7022e02e40cb84fb09721b9c5c4865708e102e607b8159085e090c29e802101763ccc5b58705098a072426380690ebe1d943b48d4f0e961e043e588470cba114c05c811705f2151416482e9032e05dc33984b9110e1bac1c6893686b3038c29c830d130607447998b6b03b6072456983ef20d2039456c835915bd07460e481d702e210bc05d84c5099200a427f81d1159e090479e847083a307240eb817101761314264824308e219a438d40e383a208f412a830d01c62dcc27f802901762b3429e843116fe2c043f787e70ed21d4403487f30a8910c682f868f16ce388c07b8fe881c72d4c0e8825516e61c345bc87050e2e17ec0ed81c901c62d8c1acc5eb233507460e88de916a507461c981d106b20c345b9912515be2b0c40f8ad7210e46e45648ae10aea2b543048430903f13fc0148f3316d61314263857315aa03dc59287ef0f0a047c0cb819f09722b4435c86eb103e2b8256acadb20be41cc84f8ae1170e3a0456a512586b22dcc29e830d0052132426384cb236e421c89291bb07ce006443a84450fca2d9c8d08ae6a37713b410951258726132426384cb001e004489283caa373131c2658f8b1136004427a83e6a36f07448d951b580c2232a8d9c39307e9468607b8a4f165935ee30484d083a3468482c8f3316d607240e881b30a22131c26284b90b7a083a386cf3307de2daa225c4f30c810d662858213002604c48d091b30896416434a87170e0a0d642ff84f30ad50d667998b6b098a131c1ac870d06b612e257dc1a71af51c367998b6b03ae131438984c706223fd41aa84b886b3075c0e4871306b2396c7fa831088971c140e4838f0a16084c8d081d1036646cc00981311bd21c340eb84c90e26131c34a83190622053c170844b236a))) (q (q (ReplayFast.packedGroup 6 0x70c0d943bf899a0efa2a5c73d0a950c1627d830494ff05147fa44c983ea132212cc25914fd2dfe14e8b7e9b3700a46ef415d804a057205dc6230175335601390aa91cf00bc47349b993722d1a193c621064d2b560f38d9a90070a3456a46ad88423a8a0a1d057100503360a180cc80db1ab40364c51864a13bc14584ed209609ea5b4c07d00ea006a194c2170651292e0118a4a89870dcc26145ed8e5217b24eec57522b5270e2e889c28f47090c3d1403f984e332c64c8cf719aa2da401f8c50921b2774486491385ee238a483c0111bf50ae648989068317062c15c4d2f805242323fdcc1b194e32846518caf0ff6329262dc7451ce9123624683f4950b18646e44a7f8d2a3caa1a4ca5314620d244b149d78e561c9454249379a8e0b72487c937121d239e47390b4937f00bc697490d93ae26fc17a890c93830bcc178893c926f24dc17882f714fd243e4e089db05ea243a52dc249174124be4978a5a9377248c1738a1a85730ae4199410b821607224dccb11047e2b2a2e8c5d101cd26de8208f111b1d26c607e8820925b0bc4172892c8ba30f242e849798e7a1a5a4b4c97d05da25a2269c979136e252486684d3137226c417489ba857309c415c83309393316c511458f9c7a163a4bccf3f12f1174619089c88b5b17f42e885ac980f3ca412d4b5396a6076a4f3c9ef180e279a1a1c34309a5372630b81109b8b17545f54327864e0af26d5c2b1046d35f62ac84f68d6f062435b4d5386d6327a1c1c81b070527de1a189f698ef131479a49fb867627ea603c349129d2f8e38586f48893411405d84488f9b04e43e646b7839e354c0c386b693fb36dc23b49f593ea301c11f8c7693eb09141208be28bcf179c1b54915a19627f417289f49227244c4fe82f11229244e17982f7122535de10b823506532c4419449c99d9e272265bc4fd137902566408cb918ca32d404a8cb69adf0cc41398f189adb3bc42384c8f839602846a3481f8666062c40f832e88830fb422090e08a8313fc7d38540982f1cf480d84bd0a1a1a5a573c3cb0a5a40824eec9dd148d284e3308ae693bb0bdc179891c939f30946638ced189e325c42e8ce6929b31fc6538c63194a02546514949929a2524174894a885710ac59049bd8486284a485c90b139e0bd44de497f841e083427591aa8507305c1418c2e92e713ac731448d87ce12341fd457b804239a2214c4291b9d02562bd809507fe3fcc361458b8b1609da4b6c50518f10cfe19f897312da0d044bf403f90ba00fa4a2c37909ee198c200814a926f251449b49c593ba3ba44e249e193c20a1c1408c8e93c3341c1428c8c8ce719cc52382f3222926de4db89c505d227826b0ccbd17e2090c6324d25983632bc1438c9e94c329846928dfe94d33614493497386720d1c4b9490591f6241219fc34506960cfc534405580aa3c5a6acc7370de13536595828316ed349e614828719f1343e6418c1f050a333a686c4ff09f6333a684cc7f195e0a1460d4cff878a0fca62cc5810f552f460e987aa9797198c16e4bc187921fca5ddc6ed22552ee62b381309753026c5dd49d993b20fea5d3c4a51da12e8e1fa83fb094a42125d0c66305c112b62568f5c962707e4589458f8b1e13da5cfc1c703aa05c24c8c507172d19de39486768d670cd435786b2893b142c78043bf877e128c24e8990973b2a241864b9b98b234346878d091b023a243c44b978afa16fa5cace4d0d2e196c11d432b8b160caa35bc57d0d6d2e3e1fa83fb07c212e25c6c5b90b52198a195c32b04ed2e2e1ef87aa97131bfc7234b8784ea09dc00884ed0429034e00c80d297073ef41e54b818e120c9c1704b7f9f7607147a384f109052de633181da96c70dec15382a900962d8a5b9c04b04712dae1e5846520c12b4e106820f001e2b4a5b3c5d506f61cf432a81da96c70ca411c4b5b838a073483a4b578afe1abc27b4b539e1a198427b4b4d92460bbc50d4b499192225417388c4968713d413d43b987720fb47bb4b35915223744778ebd11e92b9e1da853694b7296c5738a7e966723b424e88f4965f07b444c46b38d6613da596c8e5083a23ba592c6b11fd92c0e1fa84ad21092bf624290848213042422349d993b20fd2331c6630cbe13da344c58903b519f633e868903b52bce88d82a695df160c27b4aed82223922575c6d90dc6076a574c6830d26076a573c2ef126d2b8604b80d2823f394408f4adf8caa1a5a56dc16102ca0722157c67109fa0aba56cc3cb08b211c256bc24d02612b5628884ce95a713ac11c4ad188ca2eda567c7090dfe1a5a4bbc977068e0d144c7497794f60d2c4bb4acda2da2912564c7451ca50ae615c84f695871b742624aab8a3e2a5627f8b8a94bf13fc5c74a13807614846ac49d18e6e18fa4e5cf17039127267858fc893071b1c3668cc09287144c88248b5830e06d2446cdb30ddd221e358881c90f30ba452340e9838e076407444918d621242437c7010e2217fa432ca7305ce297a425ccab0342306a21cc4e70ada10e423983e690433f3c527876a903f100415f481d8b120f9a24bc6b1092d152e1bb854b03b5205607b81a1004a469c3be811e832306441f180a0900b03a4584811101851fce0e2888c8f972c0c197479b978636ac87146d1864a348a158c04f0096072201fc505004e182c07a8d811caa377c3f287eb03c2) (ReplayFast.packedGroup 6 0x2422103c631194d0676380838a831b3cdc238410b85823f342654107820e042a06ac73f0e7218fa063c7150e0e1a5a060c9a31d0226aa057c2f714050216286857d0da616fa037cc1b17923282024c921148628646d68a44808b335463f40438a1a2de2015c3c7008a00ac4148c25198e009c02480d51a8a010c2088427190a416c6758503050a1ff2021d05b0092011475c80c11a8a2c2406a802b198e3094013802d1b463aa41e1818d1c4609fc2768cd318da03bc6e880432252208464240498056331c61280270092329c82d8ceb0a060e640168e7d0fce33a41e187511cf6334a024cdfb120e00ac6638c25004e20a482d8ceb0a060e643f2874d101a0f0c6698ea91c56449c2768c6d19da42841fe83e715ea0fec2398485189e35e467240478e6a1a5a022c04705c600b473e890d1d521454567910309da13ac0158ce920b634346d1827f0cd2011458480d5184a331c013882907860e6466980c70fde1f9c28f87750ea237f405480031f9e09040438197190a31b41f3812b051606347108d6f07f612ac627895f1971011e02280d50056331c6128ca7063219a40168e7d1b46416c674827f19d634348938ced004e0e6c3f787eb0fd21dd442a884d1f9e32148948cb91aba1b24273862a808b011448682e3005a38ac04280471f820baa022c02b194e0c64187802b008a096467440458cb60b146fd890700563094663802710520f3427f83990fca357c3a68d4f101a00b46d18ea91c5602146a3827f09de0f0c2328c6d05c200d42238cd3160e20e485082c119ca088c62783fd063603dc21c8df70ab500ae1e383c900de081c1c88ddf015e3aec6fd83c31d6a10a40168da31d5238ac042912d09de14540238045005610640249103057e36246c884cd033910ae37490fe88533aec1fe842a815f01bc1038391105210a47d28d45082202bc8b38eb90e02030482d83fb212e00b46d18ea9031a388c896834d09da13bc70f83e713b20af4367442980de39a2103c20701aa01bc6ef843d20b63aa42148515121a440c1e180c6887b081c06a806f1bbe416c214890d1bbe11a47284429878610a2103c06f0786081c1fe843d005a3aa40428515008a440c20c443d921a10ae6508c1b195a328c01384ff07321f943a690a11c56318a103cddf040e11a4318420780de243482d8e4c80ef039479a406f905201bc1038d4500ee1d041018eb901820dd47d28b091546377c34183c70786162482d8ea92022122a213d17d069a3f2a1f1cfcd09890ace2c28688840f01dc2348ea2817726344548423131501de03780771d7601bc41480bb0d32376c3a3820707c502ee6fd807707860c5441483db08e2053433280ba833b108c4d54077878e0c54037837510520acc34c8ddb0e8e081c231819d084e3e9403b8eb901820fb42528ba7103a2aec27a81db08860b5440244279bbe398a1f1cdfb120e0dd40168da30cae2b8c1a6910e856720a4596806f062a11c475c80c11a8a01dc7d283c30cca1184711843d021e0f9c8cf8ee683ef274c4ea8423116d01be12c806e8187207455d843081773ad4224846080df0c6423483c7061e0de418c88291bbe0f0c2328ea300de01dc2c48da320b63aa427584f909de02ec7a98af50f6e00647f240bb84fe0de42c48fa51612035434786930cb60b8c71283fb093602ec30f80c300320acc245870b138607dc1f183fd07b63ad425c8fcb0de20cdc213880b100e1dd43f38397183e3f3c6414427884e1f8c51743e387ce12ac50083651a5a45a4215413b948604ec51740c38036030c16083e3013e38147ba84b88c3f0fec7128fa516120354402811103ee006c04383e3013e3a2425c83970d72307c6678f13190502ee1bc84850c3e3f6c74a8ae90176006459e45898b0a16245744ea39bbe2b3274ac485088938967128029004e302a744c7ef0fd21dd442680a9185230ac60a85eb200137461498dd104fa1bfc1989147227d3a064d78343128d39ee7548e2b0a2a31b467682411fc539a61c88b2d9bbe18c631890f31659398e4658a3908422912414d05b1051394651c8a43083a2912722c74115c5299620a84131d6a07140e98a6494070bb448c48c1940623025bcd1090b7d230e46190f3117d25d63738fd492df0de432d857c8ff71cd456f47c386f22de2266ce45199a33ec62987c31935122e07483fb07ea031c0ed848b07cd10ae696897512dd10a66578c1b1942329c65687fb004e373c28185eb0fd210ac214884d099a0ff41828c7f0b1a421404f83fb1fca12ac5004e4d920e0f0c1e383c9195e306c6508ca7195a1fec65180271b9e147c0168e2b0fca1fa40428c630e9a213401a8da107560c1422683fd18fe16341fd8ba708e139161208c6118ce31043e18c74940b32bc65385eb1959280e50184231409388e0618eb895fb02342ba8e4494b30fd457e83fa939b2e9c1fd40e589e60392496c1cd05510bae7c7892d14b20bac4904975883a25d24c9c8dd027623ba4c3c1c7036522ee27785be9173388c65c48ad930e22b420f899285f322ec4e688bb11720be2723ca910831389660f80251895388e6128c4f033e3872247c7090e1614da243c48f090e0fca70fcfa505bd38766638c9719da366c62748159952306c6528cab102a311a6ffc6630f2137ee0098e249beb10fc29a8bb69bbf3c847928e949b93)) (q (ReplayFast.packedGroup 6 0x24168c78a4891f7290c4b084a30b7a2922459c91b12520cf448e448b891628c2455c5c517b5124e0c4849290d343d418b45ed8a7e17b2243ca43148a1cbc24347c18f82411210cca19148628344d38acd148a232c10c872f10d1227e528896514aa2bec51444879242290c50689a7159a291424388ca907328645218a0d134e29146b188ca90530fcc2058bbc8f8341446914487978607c46d7418d890e063238ac53f1d211c160fb89ad135622bc4cf85c522a901260248921236a269a378ca2f12c2292452081e522d23bba361c5bd0c7d1ade45688ab0842261234bc7090e221c545a9467388462ab22e4c4150c61155e7768e1a85ef291c48f82f5145901064e08a7305ee241a01fc04108de00fa190cff70a8614845f24041808216dc34b40418d2e41542e480410aae00fc19081f521ae096c33940418aae0102344c123024a06b47248ada8cff1adc4a44015802a0e92269c03b0a42227a190c3210aae3e42190c557064200fc2358557007e17f42d785a5031e16442ab825b007e316c02088291072302471687f3002219fc78a836b0d12134a35bc96905e60b944b544d398b62e2480d83331d9a134a34bc5570bf9172662d803e80ab01540dc45ad95322af427b458d948e28c41748a1a8b0b291c51782e91431080610090d68af736cc37845578ace155a2b2cc1d197203745f84557807e04c42b28c5b0aae19ca2b2c1310b6e00fc09885570bc639f473f8011002638b43f98b9f0cfe15944e1917a8acb3dfc43787af007e316c2f18ca1195e24542e88c9f11920d647198d372085155e766865f0a521724437418f8cc63b320a3c0970e0900fe01f8469028e096c0c744cb8ce213f42bd41a788ba195a0c7c1a70082051e2b3803f0996063c2b283910bea16942ab81468acb069c0c7c54d007e132c1c885f50e863bc42d985b7231a0dac0c744cb8ac616120a3c56505d60de43e08fc1028e132a178c2f10d6d16162b38585034f069c4864585807e1d0c2f18d73174632843618cae80ab34cc02a454b9c7a17fa0d3c391007f00fc2a581a70f821cf432d86970c320d3660b85fc834f16342db854b04b6178c0d382eb195a32845f78c6317a624220d3c03f0a961cf42fd85ad0b1a09fc12d85e31fbe0d3457189c3034e24145f3828b12ee266c2c241a78bc6069a2c6c54b04b63b142a585fc8abb3ba44dd454b8ac600fa265c73d0a96132a0d3c9af134626ac0d3894686ff330465f86c7197500fe1bf803f0aba096c486455d86fe1d1412d803f203623ea263cc0b01ba313a1e9cc5518860a14605437f8ace00fc0578d6908e101be60d8c7f0502327a01fc03f00832f4c2f1899d127100fe5c9858d0b5e16942db85910ba214e42fa85f70ace15348c683c1031e0cdc1e98d55128a1ebc020837f194226e460d894d18fe157459f8401098a0fb40468505188e00fc0d0806e808346342fa85f706ea10040208ca117de306c63f904f0aba324c654808d0a0a03f474d43d38b1a17d42fb854d0b6e16bc2d2911b10c62a5c5a98470831f16dc0c78c1b193e31fc14084c6831f446c1e981cd031e19fc78a458d8b1a17f21bfc8b3113a22cc45e837f116116362c689b10bc6270e6508caf122b0a2c361cbef1836277463f458d8f5e26c428582930d8615341e08c9f0ba20fec1fa809f14ce24542c68d6d119116360a4858c922b1cdc49884ab1ae62aea2c6c3f50b1a027c1fd85d1122a350c8728e0d07b6006c13e81c5097200bc72d4915922a2cd2464d083119126c63d78ca117de318c657803b1fe2268611e8130933b3284631912119591b0e2fe8fdf0ace1b0c1a6835b0e8a21bc83c85590bfe36c40fc863f1cfa004c4ec82bb15811b0e3a28db1038a19fc6508bef18c6008c65785030ab20f042ff8ca7194638f46e785250c0a1f943a687a10d8615d4652917d18fd1a2634489f5050225da49cc9391865266e01389998aea3ffa4c6c1d3191d25de4ce8245047e317a4afc1591ef524e65eb8c31004630442908c33152a30c2499c4ef0429245658183fa9227291c51882f512452426011911e8b330e642cc8a94912307c40f38890898f32845a38bef18c6329c60d8c7f098e1004011803b143e32a44d88c92913f38442a14443898e110a178c89f05e2244a44fc89905e6227a483c9c1126924165f9823f18cd23ee83c80ae9177107c521489391f6241449c833b126520e60178c08832b005c0ca4829922a2662410ca6707a6381a405c3291b55201e018842e900b447445e47fd848a349a0d3c1a715a91ede20c80cf1d8d1ebe50f8ca68a8f17ac2a3473f881e13da367c66305bd1ade44988bd05ea22ca2c2c5850d13266c122823f1825195e0ed852d0ccd065600a81950561190e33182da8c6b333c6598287183d18be6688c4b1b96325230fc0091a5d162601180648b0b30cc5eb824318210a0e4f082831869138631a84e10c5d06a62cb8723035115762fa918d0bee2d1c2628cb08ab7148438d430d8aba1a1433c830d098a190a083c107058113e65488412899b276c21188bc8917289c19e8a52890b45a4517444989ea22ea223c8dd232629da21ec41d22a110ee68f8c911a3a1ebc68044298d6e06ca213c97713cd10461d8843a879b072c6e4430f882e392a12cc7292121088e2f58c5480932b3402440af948e02bc52389a105de) (ReplayFast.packedGroup 6 0x1c2c814431786f237fc331831700322bdc08582da92a323ec65d42dd931a0b72450c95112a625540f988a09297160c4ca8ef491232fe46698c4f19da331c01088371b862c020f6c5c503da2eb2441c319110507b60f6889085430a847a34915a16a19140a285f8920f19c438b48e189e6197c0a542319ec608c43888790919345cc65c407b9192291a039c1f522f638d4791807b00e5234e48690e9124d1a5e3808696915716144554883921a220a176c2f305da234a217c02f085d232650582f5122d227e51982f51249220e0958c9f18364294623481380c239aa17fc413082a1c0c17f45db83b21c643d543b18762176c20947b1830a028216ac37905aa15f238fc291069211a438f87b1037616f453180bb0bad1ece47d86311a251ec61f780488baf227c65c43bf848631021a4c88302de0a442de804907de0fac47088830e3e164417181bb14c6204c4ae88c91d660efc2358348877f175c0f8894b077e1eca119c7b10df208ca470c2910092220c38f82e307de06ec2de808308d6237e24288c78aca2cd2441c8830631227e44f898e887f105c21f8a02913f33b43658ce6911f104c20a804b1bcd220e2de804907de1c7c14882530376298c24288138aca22a222bc6490272204c22b486997d2305406e8c8483af075c61c483999ce1ece5fe80dd184d125e82e8189092d1c7e148804907de143c2c8828d138205ac01882e3025604b408081b903f6270a361c2271e9919de59988ee8cc31b0c18845ef802640ac2799034891f123c27b45ed8cc244ea294c16f0055149e29084868093012426bc16f095b094c015448789fe403a20dc9770831102e00d8977171508666668c5319f6395464d40818432238203fc08100fe00aa1c3c3870e91065620583f281cb065411b404980921a54072825505220d0e6ed846b06310bfe0e284da81cb039c07242fd8c9217ba0c6c8cd11a2228c1a188c681cb063402485070a720bfc34a83c11b9a039414682911106106c17e8838883719dc18a43b7a30a0af21b2c1c308c10c5e15a8914831b16f402486950e92141c1e082ff16fa373473b8527031a05ac0b1831706221f0c5c087b3095a0d9218bc0490a0e1a542de874907820bfc5be8dcd0a4e06340b5816d029e39dc4b9852901ca10a4242830b97e232cc2b28cc1209e431a0c6c471062e21a47b4818d0f850bfe12a804883ff07fc23842198836237a0ffcdd30625075e0d181a5181901b60078e7c8093075c02482911bb5012614880e703ae0124729870300da05ac0ff8f85090e06ea0ffc1d7009201b410c85bd061607fc17e819702d63c8c15d8e1c843305ac33d406d959a290c0eb804905fa0b8c729871f221610942de859100da07c426b80c104fe261477c821880db0edc523404983ae0b8c03682ff06120122243c3ed0f5618c2036c06d079611c41d7863080db075c03682ff03ae0c2417180488183030438243b7915e233c2f683b681833be406043b79146223c466406d93c201b40dd88fb19cd01b60eb85bd13c20fb423883cb076e0ed489d806d148e0a342438ef9113e2b8c7c29136913f09fc4f085bd079611c40eb83ed076e0ed489d806d148e164444f80c10a7e33a2036c3cb05f60a34105890709724144036490783f22c2a036c63f120e01b425c4a2798da33a41218bf893c316f40eb83cb02562b8c38086ff0e8218fc2388459076a44ec4f08624911f079c26b41d783ae11ac51340d3911e10bc069812e94a336f41554a278522289c0eb84690631289e10581d714a207ec2598a27037529462de88030b2212144bd4a2d9e8221d2514c4b303750c3e18783ca944f04b408081b89437001c52541d7851a075a361c663128d075e07381d70d1e1b0a501c4150826033c8644a0195a20f2a24bce1920ba13cc24b41d78522075a4eecdf513b927d622c8e4a938300bc7e289c093cf09246dd49e182d642624eec88309e62eda4edc301060625f20ebc59105c6075c2de897b090a06ec2adc49b02750cb66608c4918fa32ca0ebc51105c605ac6e3802f1f8a08f4096810102060414196897d0cd21a0c2de85ab13b60f2c4ec81d7076218c20ebc48b09ee181431286b102762ccc0eb80dd181e30a42ad8c1e93b3331c6748bf90ab631b24bed18308e125ee2b289d892971f8426b894b12f617b44be4915a04e24524edccbd17e232cc2ad8c648ebb1d7432e49d984fe200465e8bf1190232cc04684ff149527565ee8bf317da366c60141d797aa2fcc0eb8c0291b7236c5a549c9854a07340e98aec93872b3445549c1854e220c15287110e1639240818dd6937731945f88f7b196524e63e0812d1a8e040c17048db86ea0ddc4ae441da0fa24e220dc41d0846236a119c43f04662fac025841a92bb3cfc4e4895c9363108453743bf88460efa484c5051211267620583ca930b291c2f6889e8bc317840ed4977819645e24b5c04b083125a638190c292931c0474348a7883a229a4a3cea1062101b603682ba928b06bc0d681c88707291c4908a45147e28bc4528729070639623e0c011226119de2388ee70f823da22f0c3290bc117be39485ef0ced24e63ec801a8f8f45dc3e3490788e2241c25c491f881e39da455c8cb145e283452281ef115524764908a2f0f36290a48acd4705c124260468756920f16ec22e83b5164a44ea40dc81b1cb1))))) (q (q (q (ReplayFast.packedGroup 6 0x105425482bb087501ce10b8b110b7644ec27c8229045e07b40694055851a082c0a4807b22161c7c04185ab08ce11ac03980cb094a09341e0805522f6121202ac14f02ca058402a812f1db2257418541498b7a16dc0a480490e3e0fac72284251bb61d0409583ef071e07141de814b882a064a0a4c5bd029605248af84690376121624289508297418c0a485a70ad22b3c881846f08d204ac0a583eb0a9241c41c48ec3051a040c21d414b88de1f04095856922062b3c0a485ab0b76195469a8d3304160a340968f9909520aa4080810303ae3ebc31283c31c8d0526310856904fe457c2d383ed07de16ac2dd865508d212843318ea9051a154424d859108de24241758149056a175a0a4c149082e052a331c6210ad239fa310c5a70b7611a41f783ed22be09fc2c8910308ca11bc310802b07960a346fa89dd121200ac38282eb144e3f045e886308c432b3c23483ef07da126c8af8591051a188425c905112ba25ec1e1824b012918862c88ab30baf175c52145b1853a2b822d3c5b10b4e158c32a897888771554318843a8bdb1ee44ed424f842e2c441e2850d0c7e442480e83eb0d0e0e8430c8d8b07c6033c1278de682232da478b81108baf29245128727145d0ede1db88648b0f0904483455b8df2223a067c0cf1e610d461a890328a4b07345bf444180fe039a150c587054105ce3978172862f14946cb41ad80321102039c07b08d616f403984b907de0fb4885871f0106119c146820b019641441e0824d12ba0252039c3ef00f611ac2de910b0e921c7c04185bb0b56119c2c880730ab6058409281ad02460a3406583c1094a093418b841d0c6222aa21dcd13187a3244140843a8ab70dec34480728aab241452144a98b561b3c444822d22751296283919487170e2c20544a392762a2c3cd8a8e892f125c2778e18893329b453c915114ed106e5ab8ab2876f0bd452b438b8766106a16ec2dd19710e261f983bd08250cce05188d685bb30941408c84849f198c16e41f992d23e220c9ca630bae042e45686b7084622b445386b681bf0aac57981cd1c2d01ee03d8ec501be376c085819283db3c5c0dc419381be01ec0c984b1096a04ac4aa4193a0aa28a42c885110b7e16041f9849b094a1bc206fc07b20aa037c085c07b21ed037e08581ed01be064c2dc89690e761bcc6d9855508e2284c1da824f0795064e06f807b037627a45248961159a126206fc10b03da0bec1f6847101be1ae4370838f038a3ac431888b919da30946638da5020f452c67240df88e20fb408581ed05f601ec224810709720edc0c988b90c6202ec46090e5075e299406f834b111e0252083c3751f0a07e433d8eb1020e05220f6c10b06ea01ec0f690ff07160e2438086ff0382070c0e28449202e144410a8f291006281c2df800f00260ccc2c082c119fe411a24cc34b1a26128c52141ed821616441f68471095218c487f838b0712380c25c86ff038207b424c87971b4a22e2254ceb1075e07142098703071907b66278c251972067c0f640df9422295446880df14a50f7e21189ea83db258c4b281ed12b10bde171855a85bf09541e541498c6222e2085ca47159a247203dc10b1bd2042c1f583c5077a0f1c1f781491bb60bfc38f825b042e1c7c2c8819111a601ea0c8c7af1195052608583bd08e20644838854901fe05242f684608323042c1f781bb11f6339c53180ba80f7291c849807b113e0bdc05a872908424362085c10b0b760644231812b0f8245c425984a91d062ef41f9905d0e021bfc381841908220ecc4df86248323042c024819104fe3284658828d0a0a306c63f8027011a0e643f78775212a02b20c8c10b0092064416f88d28323042c024859103220b7e701812a8323291c489909300f6227c0f885c508462eb2085c049021606443bc8a2911050646085802b009216f42c882df07160e2470186ff0e0607040e2828d05520ccc52380c1031a06448b28e5e85bf042c015804904fe243414689088323249444a89230e2a245a085c04904fe06443bc810b07920a344a9810b032201241e0824d0416155489d85bb0b56198c16f88910c41042e02481910ef2118c2de828d0416032c03a810b124e0f7c2428c9e821701240c884630ef20a3410580cb1c560f0c2dd85ab0cc643a416f810b11230f3426c8954819716f42c8825b0796014c29a83bb176e44ec065888904750f7e0fd8b0a832308f4024827f051a0f7c1c583890e0607140c883c90782106448486311121064602483df07161c0c1468389038a0aa40c881d70786106452386311d3e329a0ebcb8304b50646024838b051a0e240e281c303821c04701820b0b7a0b7c55a822d227622243ec80a103220fb43188ce703ae12ea4aaca6312c10f7e105828d009216f413f874907be15541e483c1049a44ec3108953924e24266508c1b18fe2fbc6588909194d18862dd85ab21d20c5a1efc5bd0e92082c146804907be0f0c7158621124e0124653863100922bdc5b480ef1942306c64f8c47033e41fa310d0e902150f7e2de874904160a34024825b079614d41ef89271f7a3a345db89f5089a18c45cd43df8092096c1e5853522763efc2dd85ab0b7a164433190e91112032c2f08e4b0c423612065c3df0fb2032c83b818512ba25ea085c5bb0b560de46ff8663062e0b7c16d801915ee44ec4c6810b0a6e) (q (ReplayFast.packedGroup 6 0x77643c8a1c834f008c7bc8588832b14143aa419386624444247418d9f56433a0c5c24319f504860c9825300a304840c980510ad20f2c3418303061229f400b851120aa0854007818b0dda050c575819516d5062e35c868f0d2619a417b86f30d560862090c051032615a4349868308ca0f2c0908017202e144410a85bf1f122e5c007858103b23ea2028c051002e04847ea86dd12ea14340c982e3031611ac25a869908c619046a48a7d0c2617b412883cb07460e0a0c5c051002e04847ea86d30dba14340c584670c82352427a86130c2e0634189822f1f662ebc3e1418d802e0484028850d0316190430b861309ea35247ea86dd0dd2064c1ba8ac3071e08a47cf81c5175e092475282148317064c0d3847102d6062c1e08017024201447ea850d0c8213cc6a481930dd225d41718249042a06ec531800f114240847aa894b01760b720c5c2df032501460c581210326005c231846b00f6063453e8051096a1ce4376836109b6070c0ee83cb07460b8c1c141dd84a216a45c68f71094901460c58121002e064c231846b00f606341b58e830dfe07ec2599017089229f417180510a720f042b08ab70b0213e45d5405186c60dac0c38379079601441dd86a303ba3c543e582d316b60f5a0eec2251ea9063634c87470dda0afa0c5c1210b220b8c0ee818b0a720f045d58eb51385062e0c681ed03ba062c00b819302421b64371859105c6144412482150286003c5738f55138506360f681dd0316064c189837908e21994575818d078209440ff8ab8831b04840f681dd08e20cdc2c882e307960ebc0c641ed83ba04840c9807b02d6095409081ed05aa176c3188b5e83db0fb40f642d58316048403d85b9002e1644171821503da003c36b83ed0dc22b9c20b89c283bb062c0908193060e0b5416f807b06ea164422e83af15d6248431885c103b90b560c981a7860e11c20c5c2d5002e0b5c1b1837702421d240c981a70602062a0d3c2d502421d2428881a685af048416a8749002e405c224819300f60c04233816d02d6199c224851103163e2421488da85ab048400b819306ea0bec183807b070e062e224851104aa16fc7c4818b07950afe80b844906ea0bec3338511172d069e00b81211faa133c2df90d1034d0a362d48b52845f07fc238831305ae1182114c307071e0d942384219a1aa0cb20f6c1bb12a9077652288cb148607a45d641a78242005c03d831305aa2c120c6c631034e22740c68a768103020453884231361069e3a98499176a128c88088ee831b07c459741218326005c0c6873d1b4e159c785812120062daa0c6c5b30c7e064c2b383cb03da005c7858215001e01cc00e8013002216cc2f1823d031a08a40d383af03ae07720d3d0550746178c11e82e3223225c4238814f0602058c15f82bb09e60eec52883fd1e2a07740d38869035a08641cb84dd0fca1fc47e3822f032e17e42068c4d1cf23372117c36b11bd069e0d388dc845316cc17d87451b4a0aec6d38d3d077244e210cc1ad152a2ffc06e8c28831b064c2b383cb03da005c7858215001e01cc00e801120aa2e2480d85b30bc608f40c682291de611c40a782191eaa08ba127c95d118d0866238814f002e408428c822f15e60c6c10c8a950c5d08be78a8b05065e43544dd4229876a1164312918c83db09240c941dd98da331c88f8ce883af28e445d88ca83973a3c5b982a6835b2fcc06e8c1e82cf059c01541a791de235447588f71b51064e00b8ec4831b2b0422c9118831715fc0d3857c8297090c637414997aa090c6074111952623f2069c92b1269005e1488016809316dc02440178b7a005a057d12f0caa14f203ac329047501561de8414802f01548358055015e250c2db83eb00ea005c286828d1d1a0fbc80e8ebf0c321244234843a815f02bc03a80d3002e43a42db8055051a082c746901d0c320444095812d035a11940a4856904960c3a088c075051a01540578017041640742b4913d0c3227241258ebf1401005e05780d30b6e0154088801680eb18fc02a401780aa01d405780d30b6e0a34017901d1d7e41bc3e0812d1112005c11d81498c7e450c234901d1bd615a48af8669047a0f0c0a48cbd1966149c63241498916052c0a491328297328c6568ca11836318c6538027062d05260a48423169105266368c9711920b1c50a407580aa16dc06980af00ea04461e3863f051a093c8a1407580aa18fc34380af01a6442428681bd08d2407430c856922be3afc89e85b7051a082c6f5807506f22f2c44481dd03961f6203ac149079a3e140dd83ed03ae1ec403a81108293257464f8a2f159a1572060c019031609f2057c28d00aa3e34286906b015e407430a8de90c7e084c0078e8d06f618743458b6a815f01542868213001e3e3414680d30b6e164475f8237227618644708deb015e0bac8168a24815f457c89687791cca02bc5e980c081a7404c02a40cb93fa209202ac5bd0b6e0152039cf6708c6446202ac073074201542dd821280e7200c02a80730b763aa2039c0730092052403d917b08d63df42c88485097241444ae8565031901ce8318055829201ec02a83ef08d6082c14683eb22161c7c0418467078a0ef412d80730fe645ec0a54073a176442c38f85bb02ca01cc27980cb025e006476c84a912ba156c3d940cba1761c7c2dd8d3308361ec409184970926) (ReplayFast.packedGroup 6 0x43dc149843b06a63d4a21dcc550a2e42c46008c89004243dc0a98de9047a09fc6158c73011a00ec67580dd1ff10e9e017816b0d1e10a4251857a86e31b2c4b342199562086460043698eda000a10cc219064730ac06e8cea8433095421d88ca814b0c8c03280070012086405243238eca1d8c3c0876f074e0462167c86b023108763058d8121361f9433480ed06d20c520cac505204905e61218716806f182c01080f51b3639546c0909b032a05543f2872101da00dc1688b9902f218ea048c5010c1600840ca8d8121361b0435d87e501221f9a0ccc0290c1603d43098ded20da399c36086bb0fca1fac0f0819901da21541688b991f2604dc77b864b0fa21f4c3e787c5037e20ec16780890ade087214bc029032902f622687888123366c72a81e101da2e640bc82d10c1603d401480bd064615d43d080370c76146c5e24037806e02443a540bd8c960dc409b80f500521f443e987cf0f8a21b40df883b132e38a405e851b0bca15bc14b85cc8d1305e47c186fb0fea21fc5278037037d017e010805e8d0f17ac06e89b68d070a1c2b9808f1aba3c44550467b8486447a333c6670346067c61f46679876068468a4665850e18ba331c025004200a45ec463b8f3221cc714462f8d9214048cb41ed8c26139c0f646258a0a03d43059022832b06545804621833e2d2a30fccfb0c16326a1c1c03d0705187621d8121002e3502309c5010c66395c6f645f381ba007c3b4877500ca001c6cc42678d9214042ba90191092357c076860b04cd171600889cc85ef0bdc1fc425f9236245c12f89108537171414d45b1847e310205cc03d017100e604685030eae15d40cd8199003e422c7ff8dbf14961c8c3f280d71abe09942e285f310be06fc0788039149d0da616282d083e3106487b41d983b20da2025c04b0b6105ce0f881728b3313ec2cc45f586ee207a1c4c5d30ba21cf41c484c515bd1206240863b1101163e27b83e10b1d09e60a382788a5b0a1462e444b8486052462e899b18cd077e0ef85fd078a174462d855903be1d142ff85cf1ae6367c328837504260044818848d0a890f560188d4a83bf194482c8ac8813f15848ca408583c2078c0f2889880a31ce4431844108d211ac0288709010a1b6403d40519d2e070c25886990e7211ac234844b0b7212d443184410b0617d41f58051079614b457783d50b72218c39c844b0bea0fac1e5852d0882027c74b81c103be12c434c8469096a1644253882910420cdc5228a47145e258446589e90e520a2605182888beb12c487b83f2889712c422083c5024233fc2dc88630e7212c41e28e930d56103c5778e970386070434c846b078211a425a858322fa027c75a8faf07ab0f543118bcb0256112a2f8cbff01ba33a21c4c5d31b7204841f583ef071113ce27984eb20290576079900502b917b67aa85351d69176e28680170b7d175e0128aa1033e002c08c45ab89fe16aa2ddc0071fd502e6047801f01ba02e45e345ab94363faa2d3c0dd179d0dfe06e8cb681731fc43a6803d07fe02e41d5432f8e162b1455d432d9d8e00fa16dce4b05b506761bf832f065904a688582fb1c0604a46f982fb033a24da2d1c503176115fe51389d88af70c4c18c82491271128e38087090e22128a2aec441002d156e5238a2105d228da217c377038207340c3842e8aa313dc0c7c22d031d150e017851520de11bc6a443478e321c0c38885f513210d066398c5d181e33546334339868228dc4f7833914550d0635c89e506820d1c5114369812e0da2150c41305421052101c73b04050e3628286328407080c1c6453d8aea365480045278e5a0bcc5e644dd8cb6011a036c24d00da3b1a260c0dd105e419c87c433181ba0cc225fc5031b0d069e30f81a6895f095473e44a989f6150c76f8d8c894b17441e281208947076c30e8efa894316f420c91168933023c58e8f111dfd124e4908a4705ea28ba20cc5bd0926434c25b83f706be34cc289909d097e0ef425782930832421224bc7350aa6157c2bd449386be0ee2248c1cf130d123e1af90d31ce20ee2245cf7f1ab1121673f83cd84aa0f3223fcf07219d115e394845686e71bbc1b986a70d4a348222dcba90369112e4938092821304240e44045995e306c0228ca086e72b3c37743699ebe0a840ed431f8d1e3522165cfad1e2240620c0c25f0be1057e1b48b1306c504e627784eb0595047e39b85090da6168c2fa8ac30e7d03ee37b8f5f21cd024e6558c4718363284649885d1961017e30580f5023d016617a87290c92171405a81e906e604e426090a30f261f6c3ef87d70f0e205c0df883502be2204049847f01f60c7c02c805f030110ee753802b01cd10a66e0812a85770aec15e80191685109616d861909ed106e5358f72881b1c0c5f143cd849a095c01f43bfa1ee04821dcc4b703750ed61f781f8870f3ef44b5823a8707019c707902e86cb382c4ab428d8dc61b6414643318bd626f2084c45b02110cbe365898319f90cb667a86c919ed0c5e4fb89fe861700f43a743098a0213ec67d42218a42088217bcd71103a1bba16fc68b00ed0b766538ce9048231b216bcc53077e2f7216ac57503d90b4e3748fd4857f3cdc6c2425185760af40098932845f13ac22542298d2e118210cc771023107fe5d981ff1a32140468b41ff89f613f468d41fb8e0e1c3a0f6c5011ff9))) (q (q (ReplayFast.packedGroup 6 0x39542c48c61000e31442968a4a843b008c11e814f00ba08745278c61060b314462e40a78046002c00480a7022a1622161c8750fde1dd427f8023033e41fc4fc800b217909d6024823d1bd237bc43a87ef0eea1f9427f82431e5a09fc0a4827518de03dc13c8d61033e468c6ee427984fe008c1458c5d149e016c7e742758092099c1208bd284cf091411f8c708297052c67742418c2e226a024cbff047a2f841208bd304ce300c7968de904ea0124600427597fe08f41338c031f160524796827f003a39c416b8de917e613fc6f687e50fde1fa46af8775109a09d46b0828b17d233541ce899904ca3f3c80c830503c6068434f8df1016a1dda13ac23d1bd22fcc6f687ef0eea3cb413f84ff033e2a840058e6684cf08f45ff8de917e609d4009814904f230046f682670fd2139c302860b0c1221345f68bfb05820c6c1ce8be90da23584140c2871ab909e65ff823d17c2090430e8bd284ef0124762426797fe189c13382d7029208f45f08de917e613fc2908ded0fca1fac3f480ed09a21e8442a884d17d215cc5fb82771c0e083c18d8b9917da31443328d6084ef09fc13b427597aa08f45f08bff04261444600820d04fe37a45f985211bda1f943f587e910aa213413a84d117d209de145862f1ac109d611e820d042614446008de917e637b43f287eb10aa1fa4426827517f609fc273860b1aba2fb46b08d2305160c6c1ce8be884cf08f45f08bff04822f4c6f48bf303162cfc0179063180205246f687e50fd61fa442a884d04ce09d613f8bff09fa2f8429086091af62fa41458d610d9218ac29f84de84cf2fec12fc16b1f31062e601818b18e909766308bed0486326a09cc2490272084a0fdc0c70a0e1a1433c85530afa44bc5cb41d59d6a45f415041cf8ba63ad43db41c7849a38e20d9c0c704f1035606a84da82e32ae4881414399d2329c7eb8cec822333a428f8cd2806f33ec6298c87193600dc66640e98ce2315a069c3b701a624f2042c085114a0442063c0c702862d2c07490f706ee071c0e783750882005c0fd81b912b9031e07480c7168e43dc13f84f309ae2b2c5b783ef07d22b945bb8b59003e2d7c27d868682872c440638b4709ae2b2c01d80e91bd208f487b814305162ddc5728b2b09822d7a063c0c716de0f1407440c786ee0de40b88b411f6214e417180c682e32c44120853905c603a410b8379058e2b941e3825b159636d47e188b081d303a457241578cd22cea074c0e916f63fec5a0815720122d1a074cb4f004e055c5a380e909fe2c447d38586818f031c5bd415789ae2c440748521169e13fc1bc8375159600ec121871b1f462ec2063c0c71fad03a60748157169e2c441bb81c7039e0de41bd8b6f16962cac7e58b5902e23bd413b827516ee2b9427a8019050e0b0c5a081d5058e2d1c78d81b283ab0a1c1bb837906ea27c44f9833b067a12620b8c37b06ee3f2c5ac8b4b169e2c4413f817115ca009c04781d5032e02b43b5877501da1fc44288f5909e63f845a08b4716ee0b1c2b990fb1aba38fc2398b7b1c4e2d920eac1711e362d2c0b88b11168e3d648058b4082e31244279825d09e62d1c57c81d5038e2b2c4dc815902e22c44565803b16962d3c1bb8375112616f42d18b7684bb12445a5825d092e2b9212ecb4715f20dec1bb8fcb16b20de41ba8fe104ae2ddc572867f0d061a2c5bd40e984ba03a45b78b77079a2be42798b4703aa0ddc0e3837b158e2b2c0b8815904bd03a612e81571eb22c441bb837916de2d2c5728b4116ee13cc0748281063a2d1c163801713e1097612e81570b22106c1498a611e0a3d645a58b7b04ce2d020d9c1b3129e125e3108af88837106c2798b6e883716440ab81d506ee071c1bc837516de2be45a58b471562106c56581711682056417589271f62125c459441b84ba16445a58d4d16220ddc1bc831d058e0a4c4f843cd81d2005a0abc3cd15f22dbc19b8b11042e0de457280e902ae146c5a084f3168e2ac41638acb007e106c06e88c48a372d3c1bb83751bca3fec5b28b7b01ee14146c087eb10aa399c7ca89de82af2b940748af9169e0dd40a18b770336055c6f28b6520f607ac0f488dc82af2d0457c8ae503362c440ea837909e62d1c0ab82c712b624645588e1a89e7095428d43cd96de2b947ac8b4101d20cdc5a78b1106f20dd428590571e363c046e38b7715622d1c13f828b079a140c56582c7165602343ab8a1709e6231228dc37906ea1a54188411781ea045a279c1ef08370de41bd83751412285c20d8a1c8877185c7ce4371901e0eb2134ce3d0baa23846e2419388b23fba060c671048a40ba052c15920d9026e87b901308323d4c44d901321ee18dc0c986150c9e186427a81530a2e026c1898ba103863a5c4be409b9136404c87b81930182145c858827f02a600cc0a7809b066e300467a8c55100233ac01081a101ba029204dc1fb081a0a4c134809b012e1512134c4f5028209f47ab82ab039a2a12060c0c1032737a411e851721620fa41de8c01185633ac66c80b919c103060608f5321ee10ec14580c104d209bc13881530432061c6998d350bf2145c87b90710206410c1de86af0325030621d83710a2e43dc14586f70d560ddc206867d1ed63ddc1348271006613cc18f80c11c2e0e2c8a083f686e343dc21d828b2026315433381bb197e33f41b88cf48877) (ReplayFast.packedGroup 6 0x25c7048ba905ee06d2023c4b7006e00542508047151217644b482071e8a1a4482a845a840f00dc0238015040e15a48814207806e011c6ea89270bbe175422084b5040d011e25b8015008e09ec2a78d9c84f716cc02341ff8d561efa0ecc73506e5011e02380fb896e128402fd0f707f5011e02384b500be16e4146847080bf011c8c58316808f00dc25b801508821bdc4a4807b0ad2011a01bc0370e6e005412a805f1f7217ea02fc1f1030100de0f89117088200dc6ea8349077d00de22080370b7a0efa01bc015006e157c2a98681096e0dea01bc1f121a61cd413d8015060619a40ec823d0d72065c1298249096e094487380fb0b160e540ff89d500be0a8c01b405f9896334402f8c948547121c01184e50a423aac63a40fb95120a9c15580c901f509ee3558f5a83b3076425b90d3230e0fea10dc125029107660c08419230d06062208120812f025c1d2417f85460d0200ac48f167e123c09883b9002a1b8c2008dd5091e0d5c38087030e6a1b94106820f0022004c27684ef04f60b046ad91131fae342418c894703ea25fc49681b4802b12dc247820d00260ee41ab820f09de0b0400884ed04f613ac0078ec521ee005455f8e3705c20994746821a802b123c76282a508020ee41ab848f1baa12d400a86a9030200140ec82a7134a26ac4d189a902fe267a0ecc709065607641554181891e2b4a00ac4b50882123c1dc83570802180400a84b70ddd00562c886d9062e00540028af3135622bc4d689a30302267a00acd770a6608e400a8b628803123c4f443ff828a05221aec12b096a0d74534847087d7291c237854887c717544708beb007d0f3628f8c688743210c316439f8a120a5427b4389820a2bfa084c48902110dde2828b011bc21f9c272883e80ef01dc31f433d945e289419e8a48864f0ffc0de431d93123cec222407983de149a038c07900e20522173c3c1078a073c1e4803e84d709ac49042a5896e2a22135c2e7143106f681c803d1d91063647c8aa8815f22a44c0841f131501de03b873706b101561e28469006b12c487b85bd00aa1ce41cf8641052a103426d81c3038211ac25a812b150a071475b83c7031a0e841de8de9051608f4057831d15ee107400d8153006a41244938c7f195e306c5f784c1194d06362da90f68143381c1fb405588d60e7c41384b509623adc39c818d0b7a16a41f585b309b607040e181c5037a2e341d0846900aa0ef41e3807b00a21b641b080a116c209ac8b041bd8e7212c40c684db038216f42d983eb096a3adc4138469078e29f4095849300f601442f38da5102906361cf8827096a12c475b87390d721bdc377888d0d561a94152832708d23a5c0c684930626071423181bd12420e244d341bd86c209fc28c8b3707ee3f2c0de42a5878a12c439c839f111a2a2471b83bd0a6e08b46f4426b8f860ddc2978a811bf20ad435941bd996232bc63f8c930a02182c2ba8d92818b232c5228a2f0ef628e2057d157018a02bc6f4846b08d23a5c0e283c7054a08940a98191924e0642057c5130e7209b413583e30daa02bc7b583cd0a2609ac1f185bd04da1ce436a81bd03b6177c2588abb07ed0f8e25887390b7a3bf437b86f50a2636cc2f6881d07ed0f368bf84a68713291c51f8a4522a6232a063c0c707110e9e06383a6876f031c251411f818e047a146c0c705190e76063880686f7031c5ce4379818e247a072c0c701c90dde06385e086eb031c4a2436f818e110a1acc0c718ed0d06063880a867f031c32b430d818e0c32196c0c7172d0ace06382b2863b031c1f14317818e2baa182c0c716a50bde0638ada8563031c15842dd818e186a16bc0c70bb90b0e06385a0852b031c2624279818e120a13bc0c7081d09d6063840084cf031c1ac4265818e222a0fec0c703f9076e06381da8393031c0e44109818e042212ece7d1bd2003c196421d89762c641b78aa48437083400882f6828f031c0a3827c83db0cfc4a789fb062d062e2d88bdc8297031c2b54149818e07d44e540ef8d863d5a070c0c7081e0ca412d405b89263b742c2404988de00aa002c04905ba016c002823d00563a9c2358acc814f119c4b8405b847a377c0024049847a14a400240398622077c18a40078d9207b2002c00518520014024823d04ce2f4c6f4800704ee33e2003c0071ac2012411e8de91bde0a1c6f687ef0fd61fa43c2877510aa213401c82d71ce219940c540398bae067c8d14007800a2db45b88c71009208f46f48def20b233e46f687e501da001c59f82d700b6321c6ad803880b708f41068011041e13b459f82d71e5a0014628827b04ba187c18d8b90807300e466a40079bda1fa442687ef0eea1f946af850300762db45b8802304fe0a2c643882f073a15d413289992032293c18d869f052a086c39180ef1aca1e8430686050582326a002c049047a37a46f7824309fe21d43f287ef0fd61fa46af877510aa213400382d7167e418c738827f18e6062c0a4805b1ac20a2c13c8c5d0682112c002893f105e0e7413290190bd2036c0708e4080b71b246ae84df09ce14fc31540078092090c60782750316012411e826717a637a46f788750fde1dd43b487e509fe090c1618d6120b231cc003806100b6395463080a701ee052c3688d230d7a3172053c023047a09e45278305041d001e11e905918e6029c13c820f043a)) (q (ReplayFast.packedGroup 6 0x3b1203ac56909b901be37680df1c2a12dc1f783ed096212ac2d985b90b5216f4220806f0dc21b5c373849b0d7201d416b830523160dbc04a80cf07920f0420988e9010204c41748e2f0aca235a067c0cf11d202044618131021643041748e2f0665033e20b83b1070e42fc00281f6812b30946768107198d01d606f83ef09561bb437386b900ea30946768cc72296339482288b908ce417203ac0df08ce16f42e086ed01be38541f783ed096216cc2dc844100de126c2c88075012a3c045e083c10b91025604a80cf010642fc0a5c3cb061e3ef2067c669136626d45ef82bc812b08f417980050466020203ac6ed01be38541f684b10b6616e42d4844100de1b8436b86e7012a1fec03a88e9047a08cc002409581be12dc1f684b10b6616f422086ed0dc21b5c04a40758ff623a420b80cf00ea42fc26689b4812b385423788e9082e033c03a83c1082a0a8404a81cd06c9037e37690ff00de052c06f82ea829716cc2dc85a908821bb437387fb00f5037e37684410b661b9c2b4807a80df16f437686e70dc2037c2d485b915be16cc220807b1c2a12dc1f783ed0962052c0378c9f0262329a037c7ab082e104c7a383c300dd052e37686e70dc2037c2d485b915be16cc220807b1c2a12dc1f783ed096232846528c9f194e306c8918b210fca1fc409883fd082e033c5488fc718fe0a9c4a58ef5010634c412d41318216230c1a2808081bf16cc37086d704ee1bb40988e770782052c16b8441002e16a41f68b8d013e09d4721801701be252c4a6414b87920fbc37086d704ee04c473b823d0a721bb437385910b8212dc0a58203145e2914753886103d6240448181e508c60bf447f414b80f6053c5f787af194225b465841318ad214e436b814b08d211bc25b8239002e04c211cc5c10dda16441018901145e2184522406f80de2422110c4271aa5068e00f84fb066104f627d883d109240bc2cf80478c8e1a6c3148721008e19d205ec08f003e13ec121851f007a0b242748f5110663d246c9875f0ed61ffc3d287211fb243e47da90fb044207a40ba869d017904ce04782ab080a101c00f82430a3e00f427d87a308a61fdc57885e90f521e9c6a787a5027a1d9c3b98759109a20f44198fd921f23ed487d859f205e193421981e902ea1a7423e8480824f327c0d18caa809f013c093824d029a0c3456b8133047214e42208a451242232c4d38a3f04b2291a11cc04f0a5617442b38ec7047205342388743002e367a099c5630ad211a4186813308820c5a194c44115990c5e5218acd124229144d388cb0e5e204a186c52b049a1672181c1d3038618fc00a839c80ef14ac1868076837f06fc61242ed93c627ac45f8e9113d90b966278ca719d22fe467684cb19c904360868f64857b201417682bc85c3353c07690071ec10b3e3b9878303420b3a15ec8bd11c60b9446c42ab9fe640e20c7c4eb09e2063a152c601094a17fa116c2a51daa08b2151c2e30416092c3c88926845b0a8c1718b1304f60054155822d05790b6e67e867119f10b066c283bb0a620b6a15ec363067233047eb8cbc845b0af415282e304f617f45c48c07045a406c77581870b5e463415a83351e2a004410a42bd85460b8c589892681a7107c06942ab8546005431f42a385c609ec39e82a3055613d42778adf052a45ac15e90f71e4e42b40078b6a857b16dc15142ab85c609ec1a642a584f617f417182a50e7a2c4c13d82eb0cb625bc4bc850d0cb625e45c4834d16ce186447042a7a1fa004454342a585c62c4c48642a38bfa09ee2b182e31626159c48642738ba63ce2128c577163508ee674824517f108de017860f002a04ba113c55d1e09081e24a86031d7e1ac208fce6f0a121cdc08f854a840b34fc25c41ff844e1322061c6e9018506de22e833e818744d437586190a2606dc16082bd2102006432080c307ed07c61ee84f883b32a6c32041bf8342313a0dbc35521ed06d6194823681871b7c36a843121e2030a07dc6d30dba047c1bc40158942005407d86e70dd23c140dd4199872a18ea048c3950121060e1ca868881df0e540cc40e1872a39ca064c3950f1d02f61ca8bc481430e543c64097872a06fa049c3950eb5017e1ca86fc808f0e5441a40458dbe1b540ed4037994e313c0888bf919a60eb42bc8836802b434c25b805f006e00546ea86b9032e011402386f703b207c41ab8251012601c44934093994232c462382051925011e87b804700be025c0228037002a375405086e30db23c9c794825100e2003c07080930476450c49340a180be06ea022c05f21ee011404bc3570375011602f80450a22011c01b80151baa3c9c03881bb157e003c00986e301420b0427a86cf15ae2e54249809681432d442498092812f005401b8071096a32846588c1b188e024c5418d230fca32a440680bd08e1011602f8047006e00546ea86f703b207c41ab8b87032e01c4249804480bf415402f4047812e011c0fa84b7002a0d7c105896901de060c09181b6812f06d402384b7006e005404b8a890142032415340a1896e06d404b80a0836b011c0fa84b7030e3c0c1ab827303fe06dc58b8eec812f025c1038047096e25a40da81ab0246049472482f6836b12dc0238037002a01c60fa81b5157e07340388e2c840f011c01b801515e60326154822703a603240418556812f011c0fa84b70b06) (ReplayFast.packedGroup 6 0x325c311804917f20f04669803d0a0a02b43c08855004210b45ae8ca7014a08fc08d800b01e603c463681e30a5613dc2b680cf071a37843ce87210cda148c06883a9016e0384204869d07b103462268970819f00f42728607075a0eac22a80b70143205c05040b59602331a056c7eb00922fe401080779bd20e5c663403581aa0342019cce7189e06fc019401999ca01245fc8035189e00bc00c8cc7010233a42858077184a37b43f280ed015a325c8378213234a053c11e80b4815b3c6c653915d234a31b203bcceb006a313c0248019010233a428580e7002e3c0200cc035189e0064675855d20a90066612804917f20ef4669803d006a313c1e28111003233b467484fd0a2e00bc6728609003e01dc65c90df1e02084c642827f047a35ec2548575011a1ed43af876b0bd23d243cf8fe71b2602a47ec80ad0cd6003435d81e902ea04d42614077877a334c01a8c4f078a33a428b8ce5003233b4304804917f21b240678ca71f8a01da067c4fd0ce20e840604077806a313c01785170426006467686c9078a012412d8f53002a292201ac019006a0f140fd4035803233b4672804917f200840898ce905ca020427e8de902a643dc76783bd18da005c6698ceb184a03dc3048b2919720a2c57e8c8480330064018c0ff189e080c1174019803201245fc8ca7047608fc3458c6d0062186479a4031847a145471c826900ed00666728035189e01245fc80cf077a334c01e83c5022233a4289803101fe329c5ae85431e0a089c1db8c97025a33ac61280fd0c22006427d801f06e224dc228844f023a19a423784691c2640bc7a48383025609ac0ad883d0ae215bc06b8015225a29dc81f80e10e4a29ea08ec63f1e961612067c0ff194e041c34585091e1e3c140678f4b0c7d041e024808119d100d667280f700922fe40108035194e056408e877f0ec2041c6748b391fb204c4663410780920f0404ac14317f100d667280f7012a331c34785131a92325c30882e30c4e01245fc8de923620ef48098a471d9e00d46698111002a232c521837112c2078c418409580920e4c0408ce904aa269a024c4d7078e329c0ab8c4f198e0f246748049192e02546768671174902566538157189e012428a802d04261474083404982ae313c0248ced012a3e32024c157189e0f240248ce882af05a4015823d078e331c1e483c319d204440be8ced035e329c7828515184a04ac3e0912d076e009c0ab82a2835f04ac00a901282fb05a41e48ce9005601fc1298c6d194e0abc1218c9681a300ec6748f1b194e008c0be8ced1a72325c16380d10f521d9c034814f0d160d7431f417d807633a478d8ca700462c043f287ef1a9e1da4034817d058e0bbc64b8de10c0a19120bec0d119d103566368cc717f2008c1628b010fca353c068d0a90782334a05acf7b18d902066638bf9004614e45ae83cb074621d406887e50fde1fac076880d0f0a21540408c4f01aa189c0e1849b016a325c70e80f50c162e9472a8b990c4a0a5c048866f02a207840c140b590ea1fbc3b487e5101a353c17180230a720ab44f381af18da001467282330076114c07b8d790f123d0c3a58069016a07a40be41c38a720f2c1d180d1198e2fe443a87e5101a020462780d50fde1da46a782e30046339c0e182ad13ce06bc636800519ca08cc01d84531af21e247a18069016a11e40f487c88387189c4e741af9b4a279c162865d18d903566638ced0482339434782e309fe14e444d8605086e113406a8f6f0bfa29147188457148d03561208ce501aa053c1018e7881ab1a3c7978515063e11c434c80d51a520c4c0e18a5a810303440408ced01ff14541d3408181a2331c5fc88750fd221343f5885509fe00bc12f8ce50c1203fc67380810c6503fe8d78cb9184a039c332812119d503466638bf90046329c29c823b10ea1fbc3c2876901a2313c0ac800100d1034629c83cb194e2fe466388750d6a31b429a80530fca203411d8023005e08e4676843b0a2a33942a183b7192e3e6c2268e4b025a040407f826501a22edc17b82dd216604ac0d783fa825b04bc096801520d5090e0248c4f02062bd2024cca71fae02540244107820e31b211cc67106ed08ce3ae8874806708bc089823319ce33b4612802505c600cc663885d15061f946a783fb0b22416443e823d04a60954636857f17f233a488f8f7b0cba114c33781510f8e0b32019cde9006643dc12a808104fe0a2c1488ce919d613ec1658c84846706ec4b0422f8d1e18fc00a89608407309408981bf033e339c80f8cb883f733941e48ced03f603dc1e48bf9198e00a440483c119a630946c0803d0fca1fbc5278785190a2c8c1458cb883f7331c67280f717f2029465341439fb2334a098c3bd19a5042e0838c6d049a042c64b80f5077a33a45fc81590042334c38e87650f020472085cce917f2325c07a8b39198d041e64b80f5047a0b1c0838bf90042056401d82e12299041e12b8ce90a720b8c10b825b192e0b1c11e83c7198e2efc1e18cd281bf1eec14c40cf845e161479783b70849025612b8253012a050c28a8d48812b19a41258c6d04ae33a4290823d078e331c0148b3a81031b2c3638cb919d60a44793407f80fe38aa03ac6e703f63f52037c4410dda1b9c35c85a90b7216cc25883ef00de2e34040807500f6154476e82b51a462b3404a40818b7a)))) (q (q (ReplayFast.packedGroup 6 0x274a087c9c705e62a3a086c8f311ba0bcc45b410789da13d42c084f880db158c2b382e71ae61d1418c40118ace0d0c08384af0a1601b400880131012129414985630ace21bc08681df0622251c087806504e229fa087c4f5056a09f2086cf7f05260c6418a8745071e208c0e085cf209a38f415a9042820f041440485670ba2041c25283c91b3e3b5c2578de900220a4c13683c10e1a3f94171824e820b16cc24583c50209041e2528a34820b039c078d1910d72159c2f1868d10120864242827f01e21bac1ad831909be053c42787ed1c4a0e5c6658c4b059e307a078c809052612bc008800f10121cdc2b385090d1a21bc7bf89311e3e047c13381b5209a18647cf866081cf0604060c441018103862f58006819b23bc454849f11d901a6026812e80bf04e400785ee8093005c02485811e39012600b84130e221c0c02f841300d20304090804881972d345234049802a105437682ff039a3a7402440c1802e43da034c01700d2143c1da4069802e04840348171157201ec1e5808320b501a6277844900de07e202fc51106590136034805f009a048c09281f50426418c27680cb02c20302065c05f024a013410984ef09da418c6f480690246032c06681ab030a0434149827d1eae3d5419783f8819b07d40dc8123009a37a473f90631ce204940b5805f225a01a447380cb05b2297419b8005002a11ac0fa8ea702d20b0c01f897705f243744e240cb80be05ac8968015024a013410984ed09d6418c034812303ea167472781c9029206ac0c2829304fa038452e833d193d03060d88375052639240a3406980be3a9c00b805f06a60a4c02f8187009a07d41378eed0562269c73f800480bf2cfc026c16b024604940fa804d225a017c724910b1b6206c41a787030552381c86f8f2707f1017e026910b00be048c026912d069e3c042778aa680bf01340fa912d035605a40838f0109d6017a026c46f0099017e13c825a809b0054026811100be05840668a47018201a45178123024a11ac75380cb119607cc3f08a4503ae350c07340cb88d61cac10b8123024a3a9c17480f112ee232c50680cb147103c60b0812508d607d417b814907ae06241158a150aaa1c9a060c46b002a291c395804d02c203340888217024604947538a53146e03044bb8105029208ac2ad405f80be01a62358a4280bf03c402f804d0106005431f8107047a053c51780690d921b1c3f140699a1630146888c37007a007c03487e10ed2211c58f40f1802a28dc00a846b14a611ac00a80f10e56017c0888217009a3a9c0b080cd0182041602680150246049475389771c1a1f8433988ca81e30054557405f8222085c00a8123024a11ac7538585044a08ac1ff897700be294c07880c1947a23440658a1080bf04442c2801508d6017c0788123024a08ac1ff8977044a0302065c0cb1fa1030651c8ea71196085c7e888251b6e11dc506405f9d4e048c0928585022208ac1ff8977044a085c00a846b119a291c51d8a31141e1cac23385cb08ee0db45268db70f7619243eb805f0d7e34ea026c4670106058408e80c1021e041416c8ecd0776197c0268914821f048c0928053021e392a08ec161022207fc7de41118106041c12d410f92ee086a083c0830ace11ac753816107820334083810b8c62001a083c16100da0416091812512ee41f40a440cd819a132207fc71d1c1e3fda079c0f5058e0b82078c73313ad038e6668c4b19a2319c0718c9481cf174c20540e1801e08c206ac567039d034e011867a8187030c31e40d18a16071a067c05521710306180818e817b022c0ae40b7805e04a205ac01f06fd02b62dc828c814b17540e54073878201ca04ec89701a624ba04cc469159a001a04ace311951023e21f800481030d8c00a836080ef163421181dd146501962a68d7c80930fcc1fa806f0971011e04c809d039100de23283ba8067011c3d040318c16009c42e80f5052e36046cd8ba51caa1f940cd872102a203b40c18b988017094c0b3400780ca00640058007006233b401a8ca7071232e40248bf9078a0ef41f783e919d2334c6128ceb19b613ec06085731dbe0a02003c019189e001c0248033194e042c4b8845919a611345fc8159004208f404a875f006e1d341268da118d900ce6278007009209546748081000e09246368019048233b412a8ce905c6002c11e804917f22d741de83ef07d243dc6698ceb184a336c13f808f0ae604cc34182ab0b9602fc65c80bd0516182c09e8c85192e357c81b831b1a45002e005803300ca00641e283bd0016313c003823d0092329c01b80d1021501960058c4f000e08f40248bf9198e0204674824d04aa31b44af8ca68017002c6748019009202040188ced006a329c33883ea806b00bc12f4031820a00c2005c0070ace006408285690ac2071c0058ced0063185c11b400b98da0f1466380070a7208f4024803517f1001e03280071cfe313a003c04917f2002c0ac8ca700ca1a540a78021003200c46f4880900ee0c5418c8ced198e09fc3f28c2501ce0b14076801705a233ac64b80071e9e348a032c04919d237a4040400b8032002c30b85151bd219043458106801701245fc802119da37a405a87ef0ed21f943f8874d010233a428587ed198e00641e08e5519a6025464b803d021e188c032800b205631b40688da0801700646768cc71caa) (q (ReplayFast.packedGroup 6 0x3c522842302be39442ae8511099e3a34506806d03a602c42df83e507660ebc0c883c10786039c12d821705361ef46db882d0fae2b541c080bb013a155c4158470809301bc003800f1ca2012408381aa80df290c00a806f000e02942118138814b0054007896480df079c073806f0182029400a800f0b22291421e80ad01aa0332056c00f148a079c073859101d243fc04c8471015a17041948bac81d316440f3800f014a291421e80e700de030400a80cd824a05740b383451c5e0fcc1ed80cc81ab1cec73a40a58aba05c42ae800f13da0f7c003409d82ba108c53b406d801e16fc7c48c588087003c021404f836a314a025c0e9188d011e1e283c9007e159c2a68467008e012c0078235009e0f04008886f014a2964230404b878a0f2401f84630782003c2ac854d0022361415f8f691eda188c35885cf0bfe1d141f0858f0b5a0fc402581810211011e1e283c9007e118c1e0800f08ce15642a6856708ca00440238d851ed23db42e785ff0e8a2432023c007001e08d451a809c802301cc02380111011011e2b382e6802301cc0078ed305ce00441e080d48023046c171807d029a13d42ac804704e6003c769827f08d636e42e980070bc601b41c5801d00220a2c10c83fb093606140d6899910d105362ac8065078207c2036c311056e1982023c00f00da17f201cc5590a9a05fc2b3869506321d140dc82a50b9e3db46b9886f070a28d401c83c5035e3b9c0a68046835f11c48ba81ae83731a54008417f8d2a0f141e0856700723da4238856706321d1415285cf1ae61714257404787ea0acc0238887091a05fa0dac223000d06c680f8bfc826311040984077888201da04fc441013d032e22080ca80f7110403d40998882026204ec4410139033622080cc8093110402441af88820c72062c44101890636220818c815f11040574085888202120d5c4410bb5066e22081d683231104460404b8882012a0c7c44105e1062622084468177110405d4187888207da0c2c4411325060e2208b3483031104104417d8882232a0bac441115d05c622088be82cf1104472415f888223d20aec44111b9056e22088ce82731104451412f997a09145f840418082242a082ce011a1204e46ad40339bda1f9401384ff050a266416a853b006503960ad80730e6e03941c88db1038a17441e08e0d025d0396067800f01ca3eac6ce40e5820a0e142b381df002a003c1a887370db609dc8ac84ab01ca1a5423883150bfe15641e08dd31c79041608290fe82b7006c03941579e5a33f20a5cc55173232720a4ccf919f61b1c67940338bca00ca0a3c0e10b3105166208c53055e31120a1c597149100ce2c98032828317ac88f413d90ee1972081cddd00122ec2034c02f020601a484c41399fae444a09ac7371ae104ce235800f1da600aa08dc3c500e5031e558856704b901f61e48073801e17f2038c00f1da5017e124805e80a7003c288829120a500de00785be803316f406085a9006e00641e5807d042900de36986dd002e09dc89780fa8033416c1e5400f801e16dc5dc400f8b6e3b142db901b018e16942d985af0ba2039c007846b08de119c32890bf01060f2c725853509ee00640a58fbd07da0f6c5db8071043a20e4073828f2112109c68240198ca216dc2d980e71dba051482a82b502461fcc69f8205043a0062007c5b71e52031c2d285af01ce00fc1e5853500a600dc039800e818f16dc87b401986ce07b465d400f8ace003c1f783ed00320f2a007c5b701ce159c12d85a50b6616bc2e890f7042a0f2c007853509ee031c0998fdf1d16046c698815e82670dac213856521260882063c5a50b5e159c073825b0b6e43dc1e5853509ee085400783f320aa16cc0dd8b1306c6031c1ed90a71eed031e073822d19561ebc2d985d10ced00de1e084f7018e00da00cc3f3093616bc2db820f08e20ebc22f83c115b2039c01f85b70b4a16cc2d785d10266089474580e7003202743d789928267174434b803f0a6a13dc02982651a62057c7ef83390aca124c4c9413193a6271c20f88b6822317ac522410f808e0f9a086cc5517ba3fc4625410b847a3b12001ca2d000503ae07e80ea81e3444c3388d5a80e30134038409f821a0444087401b826203c42b383c102163ad41e280170d1614e400d81d507f618fc6f184b114c20bb200dc68b0c7e1a2c09880f1002e0f141e4810b07823ad457b8509013e093412a820b003613d430c86431e96064200dc6190c2a13d40a0907d003604cc08083fb1bc6410a099ce2d150901de03b9088819736446c484230195027e0f8809e82171a2c31f813301e204c42b384b1021504ce1e280f1002e0fea078c2df0d16153407880fb0aba0d1c2fb85a5073d03c62a683c507921a2c09984f50c3203c41f189d1073d03c61e280f08267142471e81d88223111c20f8110821f043c536413183a2209c1e08ea70d1614243208f2f08e2185c7d28228825f075c00341298a56159c2ce827b009d049e78381fc808b43c402241258846001a091c04d1c3504862a4804d07a901ee235846900f5046e02987450c02369c73682c11bcd01d63c2811a802f159c2b48441002e3f5400a82d300ea0484215822702461c4455c861900b6311c09389608247159c2b48441002e3f5436e835882430f140c0411f83d6206c806411da18a2ffa088caa905e6) (ReplayFast.packedGroup 6 0x30ac67c8ccf1a1a00445e74029800600a40348c9c805300c467e8029001a33e466788750fd621546868f928063003467c8029199e00c46578245000630ac782827f064616aa018c029199e000c615801f005e003467c803119fa39c4478823d015631ca018c029001a33e466788750fce1d443f588551a1a05e4639805f1f263272014c00d19f200c46578de9013608f40144031800601a4001812119e2003467c82450a2e30ac00f802f193a03f401883bd025a001c1918cd902020c9c18581bd19c202341fe83e91912081c8424031801a33e4122802999fa13f4615801f001a33e419183bd07063362006c3c50a72000c1e08cd9007208f473f4003807e000c08d8cf8800700a400183231801000e615803f00523004006804100be32741248d0d199e31546bf87ef0eea1f945ba8175008e0234644803102ae09fc1458003033e32fa018c0fb0061011e62a80f5001a333c0148c01004202a43a5827f00ba39540ab4041801a34340148539199e30046398005179d003601f8c55005230040108b75023637a40a98cf9047a31cc01d83bd19b201040a88155001a001c6158323037a3b6c09e84030ca6011c04580a0808f00841858115024900360148c01007e046c67c83bd19b2054c63985210076026c67e84fd1bd208f462a802116ea03dc3048371089e011c7a8874b001a2bc42e3875f107a1fe440887171fee39746bc866f0d420322023c03f013633f4304802918023154020815502a2046c67c83bd19b2054c639803b09fa37a411e802116ea021c023875f107a019c38b8ff70cde01940458c2a80cb02cc290803b0126025c42b87bd21d6359c7f382631bb1011e30484fd0e9a20341648d571af215b41e783fd08e60f9c67040418052300401f811b19f20ef466c815318e600ec04d8cfd09fa37a411e8c5500423f643af874d1a9e20346ab8fa10cba0ff41628041229e021c0238cf10c1235e416483d108723382023c02918020ef466c803f023633e46f4823d02a631cc01d8c5500423f643af8d4f0cba0b14020914f0e9a3e8409f84531aae02fc04d8cfd09fa134c2e180ed1c2619ac2168da508aa052c40c826101bd010607b80f519e2369464e403f801e31540148c01195e056401f8245047e33e463980d108de11a41e28ccf000e069c5228423128100fe657804121ee31540148c0102b200fa020cc5500523004657815904fe010401fc03f0fde1da4191806a808301041e28cf8808331540148c0102b200841de8cd91fb21d7c3b1874d0ede001c5aa8ce107d230ac191887b19e900a602083c7005101060b783c908de32bc52382db01063e32014c02b047a333c62a83c919f23434129824b195e31cc1e1800719b200a43d487ed007d00a6290802921520e6c3f287e70e9a1d448508b851bfa10841779106807f333c62a80291b0233f400d8cf91a1a0e6201cccf9007a333c00d8cfd0a0a0c8c7f540118a42035c06d80dd003e00ec5ba8d0d199e2cec6df911f17621ca43f28d4f0cba087c09b8f8710b2217c3e280971d3203e481e400f80e601c46f4801100ca041c133803908d600fc0078b8e8023006c0238135007e00e4235804103be0b8c2b18539000e0044038846700f1011e27a80410072004400783c502c605b408783f480830f141e48041001e0fec24d803908d6158c003801100e2027c50f81848083077c01cc0ad00e2158c0038011001e0f141fd849b0072010409d4039801e0f1401c80ad00fa158c00880cf1746031c00780af008e0a0a057c03f00e20ae421380ae818f033c03e803f06d602b600780390ac60e440a6407d801e00e403e80ef018d01f62b1807106320f1403e85630272003c13f801102662e8c00d890880fb158c023c071121900fe03983c5001e00fc03980ad007100fe039807d007e04c40238129024635b20aec0dd0f2904d60078134826300442b18e3a815f340c00785e3191a30bc4cd8d0680f3063409880af0312060c03c8649153e458c54e4041831e243c20f8040829b01cc09cc04708e10186494815f00c226ba093c5210799049600f90b681cb0c9415d8b8718a2083c3cb8080818b049443a8cf8816305440588092808b04e407286370c72005439a8961145e011419b8345067627a451281271522023c37a849b161a0312093c43103b617d41388654818b290c0be8a911bf238f47288a0d148a05cc26a404581ca28bc00a896103ca05f409c86370c721cd435c84690092290c0938a4506522c54757849b093e1f7c3eb87dd0dea29043ea8db710b605340ed80450b8237e451c80c51d5a3edc50686ad014613ec6a88dd8829b19647428654824f18dc31c8e3d024e12f209cc13908d2290a09cc0e5145e00544b086ab144a0cec3548a4102fa127c58a8139148903960728098812303ec048411f85ea047a07dc0290329005e00b80fa8273003c23f409b81ce026a092c0e7199d046e07382188213003c2244107801e21ba077c00f146903a62318048819b020c15140bd8a0203ba05dc1b703b502c601280bc815b11ac052c00703360044194409d88d60122047c007001e29140be807b884228e2037c00f00f60122028c00f00a101b6259812a8033143400c804280a3014440140498aba01bc007844900920f040038e510a221044047806d1485023e728808f030d01b60378049000e))) (q (q (ReplayFast.packedGroup 6 0xb413f8045004a0a1c6938bd50a3e0f1c7128635000e17ac5558541047a1c4c8604025808a09fc60e8cbd17e2009428f83c70c6a3e0452f8541047a19c43898cc0808b000c01c8045197a13ec8b780fe808b00e40018d2709f6038407f403d98920a1c605403980ae1ff4097402d80020104001827f158e0f041e28e250c6a140c021801d07321fbc3b4803d0782413c003806702b220dc0bb823f181d007661082871969000600083c50002006c016803904fe389402289a1003901166ba801f00890076020803d0006011c687801f0039011e01e83c1209e05642d1401d82b2307c64a8c6701e600ec3af877d00c6028c08b4001805a00e400e8000808b01cc5f9402d808e00e413f8ac7005a01140418210808f00e413f850b008e019402240478072142c28a8000807300e4014c27f00ae2b1c014403980060b8c0278c53003a012c01c804718ad013e5ee8041007a062c620803b17ba131c1e2810c8053000c01483c7009e312c0b4805c809f001c13f90af0006423c3f38751009e0f4c6ad80f1167e08f42a3404f800e0f0c13f83c703aa2e8c0cd4029800609fc5ee8bff1e0a00e46018671008d000601c80011aea007c03940018226013c01486630072000c184804100ee37b43f78785235200046ad8079803e326a000c24500022ec203bcc291fae30b2039cbed1fba300a01cc029008233347eb8cd0803b010413f85151c02378c79690f70186004c00e823d00722fcc6878c1f1896332c64a815901ea46a43be877f01da1fc440687611fb2330c0c98cc908ea03ac662831b1c0d00e6001850304fe3cb411e8073181600e45ee814f098e31e2039c0411bc6000c13f8e01003a373c3f787850a063cb411e8515018601cc027c14f02b2013a039d1a918322fb464c81a10205013e0208015086a01145f98d75003e2fb47ee863f1805011621a8e2505c60104001827f005a42bc015824b020a08f4003801f01c601147ee82391935011667d814118e900e613f83d3003e00e45ee8ac7215e011462b4039800610d46258e25008237b43f7876900ce013c263803880cf015c01e83c10316131c827806680e3425c760406d86c246bc23d849d167e10bc17b85e70a4a096a023c50100da219c3f68ded008e0e6a036c01709c101ae14e81b280d32fb47bd8c6080cb020c6d1405d8b22002c31a404597ba01fc2568145188d010e5ea828717e1005e2cb800c802b005400b8019886a0fea00bc4b10149005600a8045002e09fc01f83c30031005602480e7072228bc00a80850b2205f4006873100de0cdc1448960807f010c02d803e808701242ae80e70722136474184b100860dac037405b80460304288825b00a301242ae83cb01d2398429a83f300a216044ce8411176e00dc1c386a50e721f0a01fc0c10092009c2ae83cb01d201446fa4027800a009a018c049072201bc1488bba804f008c12d80271a8200fc0038031000617ac666850300c900c6011825b1d8a009e011825b007e001c01380310bd61574001403184fe00fc666855d00b9009e8d68023800e039c0018023004e17ac27d803117e643dc0a983bd04fe2f540028321024e2fd4254884104a22fa44268bf70516137c1f48bf10d9a2ff2018c0e70006001c01385eb004600c411e8de9035a00e2018c0e70006001c2f5803f0492016c87b800701ce000c2f5803f04920ef40938b31108221344228767209e13ec13f8d8f0b36137c27386b90a7a404c03483e900620674363828b191501a66718c23016a31aa02dcc670346307a013c02301ce000c0038bff199a43dc0a9827f1852001463883bd0be200ec66b90f9098202e43b18c8719be1dbc14583e9164e32f40d28cf28047039c00180070a06009c011806917fe36fc3f280ed00ca092402d803e80d3001c07380030bd600fc12480070bd601a40698c0f01ba00e2011c0e70006140c003827f00ba00fc1248065004601a65f0912117a9008e01184bf09c62a52032cbff1852169c638405d8006140c00385eb023a30a42f885bb0ead009e07380030a060b8c003823d000a085c0138dcf0fca1fbc0768775001a17ac08e8b6d048e1eb402d827f185217cc5938757029e01740cb81e1011202c4095804e80b7017c07380071a56000c2f58d6b15a63cb402782c505a233ea013c027008f008c5ea400f801e032a020c00f013100fe00789ac807b003c0684039801e056a01ac5eb000500c6613883921f100a6007800700520304088800280530ef466b885301820f1c5ff8007005205241f48c290172337a014c007078e2ffc1de8cd7007a03040018853185217c405c84c119be321c1f490df0dee057a00fc28b01c9004624d801108d601b2008c00f000e01dc3d78184801b003c522400ba12e0fea001c003001a3004005816900fd002e0068c01078e000c6158ccf004e002c6578c7302d20f240158cf9000a02ac33482db1e0a14541db84290f820332006c00f000600a43348031001a3c1428a8011013618fc1818f2f195e01547a58bcb00ee001a008c003001a14547828031005219a40088fc5195e18fc1db8f4b00b500360188c9d005219a40018c2b001a33f416d8caf02d600d467880fd003e031400887e5049203b418a82c50d89007e00f8de921ee054c7a9823d04fe0ef4191819718f60da2018c06900050046006800518e6) (ReplayFast.packedGroup 5 0x3ad4506400180aa12c41fd85bd13d209fc00080050012003c001816b02c205946928d091e022cfc27690bf175201ac17b40038006003c00480050016008c692400b800200140054003801e09fc0008435000a000c6c1816900e23492007c001000a044c0148005003200440008005001e0b8c0019097001a03540a14011800209fc0078f0105c62cfc56e84ed005e0204008816102ca01341b586ab00262bfc03682c300d62d82008c001000a003c005c4350015003e1718001008200bc13f8007002608340088391221602dc0074013886a00141fd4011800200bc13f820d0012009c0028a61086a01041fa8011044a45f2004c00104fe1272002c78b0003000413f8435000a32846c18024800b002400a8013086a005c001827f000a006c6c1880917fe314c67d8d5b1a4e024403c8cbc802f039c018805300dd0016009827f0a7200140738f291d8a00c402d4005800a005c001401b8006004c0008b45188e32c460d8d251a120a1400f80bd1925001600984351c4a13fc00080090a720e6c3f280ed04fe006c11e810b000a00ac0018021188e32c45f78d25003a3422010c27f15a60b14004802b0026017c0108bdd18060b445f64021802a018200dc539002610d4004801b00fe0084073851100620142010c4351c4a051c001401d8122007c649401b802610d471284ff07361f9c3a887eb10aa000413f801b18c631046078b0f18ea039c6c1888500062f84019828701223174632801f18c1006e29c84351c4a000413f911f0036360c7948a04803714e4013401380120054020863e801309fc87b801d04fe000404e8f2d047a42bc001814f0012092400980430c6a140c5d8803b18ca0a1c6074013803a09fc000809d1e5a053c28a90af047a00241808215002634dc18382490482058c0b6901f010222d41b586df0daa3894010901f00360104001827f005a2fcc6668d0f183e33246338c95199629d427d829f0c22134c0d08119052a02ec2ca877d0592330a016c0030a0601a407a8ddd005a06c40d08bd4805b31e47bd80a3181d00260208003188e32846928bef0a062ec46f180091096377200ec27f00ca10d413f801d004b2024011402197ba312c7bd8c40803b0274001814f0002311c6588ca10a02395464980a70129000600e80010a22012413f8025002a042401b8581011e00841e084f8804b0b8c1c8846d04021612010c001007e0076000851104fe42b2000c003000200b401e8025003a0f0c021803902b200840228c29183a13ec1de80070c6a17ac6df85990fde0d2c03a404580060f0c0218039050e32f427d800300860ef42b28c790c6900960018001007a)) (q (ReplayFast.packedGroup 2 0x5f42118a43000a000c0f7837d00f62a3423180010e5219a4524846b0926248451f8961148205743e6400580f62a3423180010e5228bc771846b1492248451f8961148207a48a9817b0352269c4f4855d006a0e4417182fb10e2286406c819880074604210846b032e118c4908a47147e047c51c83a300b2) (ReplayFast.packedGroup 0 0x68007000205f42118a42800300042348a468003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24817 : (runProg 6 (evenMask 217) (s24817,get4 s24817 0) p24817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6237 := (m.poolC false [18, 23] [30] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h70 h82 h88 h90 h100 h102 h104 h106 h108
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4393 u26 26) u42 42) u90 90) u106 106)
  have u81 := (R (R (R (R Z4394 u26 26) u42 42) u90 90) u106 106)
  have u33 := (R (R (R (R Z4395 u26 26) u42 42) u90 90) u106 106)
  have u97 := (R (R (R (R Z4396 u26 26) u42 42) u90 90) u106 106)
  have good : Claims4 f s24817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z791 79),Z5394,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1983,(R (R Z6804 u24 24) u88 88),Z1983,Z1983⟩,(R (R Z2910 u88 88) u104 104)⟩,⟨⟨(R u100 Z186 100),Z3879,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1084,Z5749,Z1084,Z1084⟩,⟨Z2318,(R (R Z7400 u24 24) u88 88),Z2318,Z2318⟩,Z3106⟩,⟨⟨(R u65 Z437 65),Z4917,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1428,Z6136,Z1428,Z1428⟩,⟨(R u49 Z2546 49),(R Z7614 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3249 127)⟩,⟨⟨Z643,(R (R Z5165 u42 42) u106 106),Z643,Z643⟩,⟨(R Z1630 u24 24),Z6404,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u113 Z2732 113),Z3417⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3741,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u17 17),(R (R Z5520 u26 26) u90 90),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2040,(R (R (R Z6950 u24 24) u70 70) u88 88),Z2040,Z2040⟩,(R u113 Z2956 113)⟩,⟨⟨(R Z244 u70 70),Z4752,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1171,(R (R Z5843 u42 42) u106 106),Z1171,Z1171⟩,⟨Z2358,(R (R Z7502 u24 24) u88 88),Z2358,Z2358⟩,(R u63 Z3138 63)⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R (R (R Z4972 u26 26) u42 42) u90 90) u106 106),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1470,Z6272,Z1470,Z1470⟩,⟨(R u49 Z2598 49),Z7852,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u63 Z3265 63)⟩,⟨⟨Z689,(R (R Z5222 u26 26) u90 90),Z689,Z689⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z6544 u104 104),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R Z2779 u38 38),Z3467⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3795,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z979,(R (R (R (R Z5567 u26 26) u42 42) u90 90) u106 106),Z979,Z979⟩,⟨Z2128,(R (R Z7054 u24 24) u88 88),Z2128,Z2128⟩,(R (R Z3015 u90 90) u106 106)⟩,⟨⟨(R u79 Z328 79),(R (R Z4792 u42 42) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5926 u104 104),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7521 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3188⟩,⟨⟨(R u79 Z539 79),(R (R Z5038 u42 42) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1509,(R (R Z6350 u24 24) u88 88),Z1509,Z1509⟩,(R Z2668 u36 36),(R u127 Z3297 127)⟩,⟨⟨(R u79 Z742 79),Z5264,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z6632 u104 104),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,Z2806,Z3557⟩⟩,⟨⟨⟨Z158,Z3832,Z158,Z158⟩,⟨Z1037,Z5648,Z1037,Z1037⟩,⟨Z2241,(R (R Z7307 u24 24) u88 88),Z2241,Z2241⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z378 u24 24),Z4856,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1393,Z6028,Z1393,Z1393⟩,⟨(R u49 Z2511 49),(R (R Z7544 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3217⟩,⟨⟨(R u108 Z595 108),(R (R (R (R Z5108 u26 26) u42 42) u90 90) u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1547 u90 90),(R (R (R Z6375 u24 24) u88 88) u104 104),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u100 Z2689 100),Z3352⟩,⟨⟨(R u15 Z759 15),Z5312,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1905 102),(R (R Z6765 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2855,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z810,(R (R Z5418 u26 26) u90 90),Z810,Z810⟩,⟨Z2001,Z6881,Z2001,Z2001⟩,(R u49 Z2920 49)⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5818 u42 42) u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2328,(R (R Z7409 u24 24) u88 88),Z2328,Z2328⟩,Z3110⟩,⟨⟨(R u65 Z447 65),(R (R Z4923 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1438,Z6156,Z1438,Z1438⟩,⟨(R u113 Z2569 113),(R Z7645 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z648 79),(R (R Z5173 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1653 u88 88),Z6444,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u113 Z2743 113),Z3437⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z950,(R (R Z5529 u26 26) u90 90),Z950,Z950⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z6956 u24 24) u70 70) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z2966⟩,⟨⟨(R Z270 u38 38),(R (R Z4761 u42 42) u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z5848 u42 42) u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2378,(R (R Z7506 u24 24) u88 88),Z2378,Z2378⟩,(R u127 Z3153 127)⟩,⟨⟨(R Z507 u106 106),(R (R Z4978 u26 26) u90 90),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1481,Z6292,Z1481,Z1481⟩,(R u113 Z2622 113),(R u63 Z3269 63)⟩,⟨⟨Z695,(R (R Z5230 u26 26) u90 90),Z695,Z695⟩,⟨(R (R Z1787 u33 33) u36 36),Z6568,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u102 Z2787 102),Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z998 82),(R (R (R (R Z5571 u26 26) u42 42) u90 90) u106 106),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R Z7084 u24 24) u88 88),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u79 Z340 79),(R (R Z4815 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1349,Z5972,Z1349,Z1349⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7525 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3195⟩,⟨⟨(R u79 Z551 79),Z5060,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1516,(R (R Z6356 u24 24) u88 88),Z1516,Z1516⟩,(R Z2673 u36 36),Z3316⟩,⟨⟨(R u79 Z746 79),Z5286,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z6667,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,(R u63 Z2824 63),Z3578⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3854,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1051,Z5662,Z1051,Z1051⟩,⟨(R u108 (R u100 Z2285 100) 108),(R (R Z7311 u24 24) u88 88),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3071⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z4881,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1401,(R Z6056 u70 70),Z1401,Z1401⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R (R Z7549 u24 24) u88 88) u104 104),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3221⟩,⟨⟨(R u108 Z606 108),Z5116,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1551 u90 90),(R (R Z6385 u24 24) u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u100 Z2693 100),Z3359⟩,⟨⟨(R u15 Z763 15),(R (R (R (R Z5333 u26 26) u42 42) u90 90) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1955 102),(R (R Z6779 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z2870,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 (R Z913 u81 81) 82),(R (R Z5430 u26 26) u90 90),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2022,(R Z6920 u70 70),Z2022,Z2022⟩,(R u49 Z2932 49)⟩,⟨⟨(R u1 Z206 1),Z4733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u82 Z1120 82),(R (R Z5822 u42 42) u106 106),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2342,(R Z7470 u104 104),Z2342,Z2342⟩,(R u108 Z3114 108)⟩,⟨⟨Z455,(R (R Z4938 u26 26) u90 90),Z455,Z455⟩,⟨(R Z1442 u90 90),(R (R Z6238 u24 24) u88 88),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z7686,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z659 79),Z5184,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1657 u88 88),Z6464,(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2753,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,(R (R Z5538 u26 26) u90 90),Z960,Z960⟩,⟨Z2096,(R Z6972 u70 70),Z2096,Z2096⟩,(R (R Z2989 u26 26) u42 42)⟩,⟨⟨Z300,Z4771,Z300,Z300⟩,⟨(R (R Z1260 u17 17) u26 26),Z5867,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u102 Z2388 102),(R (R Z7511 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4991,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1496,Z6308,Z1496,Z1496⟩,(R u113 Z2634 113),(R u63 Z3273 63)⟩,⟨⟨Z716,Z5235,Z716,Z716⟩,⟨(R u100 Z1797 100),Z6588,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2792,Z3521⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3817,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1005,(R (R Z5581 u26 26) u90 90),Z1005,Z1005⟩,⟨Z2204,(R (R Z7091 u24 24) u88 88),Z2204,Z2204⟩,(R u63 Z3036 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z4825 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,Z5988,Z1369,Z1369⟩,⟨Z2469,(R (R Z7530 u24 24) u88 88),Z2469,Z2469⟩,Z3201⟩,⟨⟨Z567,Z5077,Z567,Z567⟩,⟨Z1530,(R (R Z6363 u24 24) u88 88),Z1530,Z1530⟩,(R u100 Z2681 100),Z3320⟩,⟨⟨(R u79 Z750 79),(R (R Z5292 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,Z6712,Z1886,Z1886⟩,(R u127 Z2837 127),Z3593⟩⟩,⟨⟨⟨Z175,Z3863,Z175,Z175⟩,⟨Z1058,Z5729,Z1058,Z1058⟩,⟨(R u108 (R Z2291 u106 106) 108),(R (R Z7317 u24 24) u88 88),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,Z3086⟩,⟨⟨(R u1 Z408 1),(R (R Z4886 u42 42) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1411,(R Z6095 u70 70),Z1411,Z1411⟩,⟨(R u113 Z2530 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3225⟩,⟨⟨Z612,Z5136,Z612,Z612⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6391 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2705 49),Z3376⟩,⟨⟨(R u15 Z767 15),Z5340,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z6795 u24 24) u88 88),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R Z2883 u24 24),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3721,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R (R (R (R Z5514 u26 26) u42 42) u90 90) u106 106),Z922,Z922⟩,⟨(R Z2028 u104 104),(R (R (R Z6946 u24 24) u70 70) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u113 Z2947 113)⟩,⟨⟨(R u65 Z233 65),Z4740,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),Z5835,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2347,(R (R Z7497 u24 24) u88 88),Z2347,Z2347⟩,Z3124⟩,⟨⟨(R Z481 u42 42),(R (R Z4966 u26 26) u90 90),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R Z1446 u90 90),Z6256,(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨Z2594,Z7767,Z2594,Z2594⟩,(R u127 Z3261 127)⟩,⟨⟨Z676,Z5195,Z676,Z676⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6480,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R Z2774 u38 38),Z3460⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3773,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z967 u81 81),(R (R (R (R Z5559 u26 26) u42 42) u90 90) u106 106),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R (R Z2108 u33 33) u42 42),(R (R Z6985 u70 70) u104 104),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,Z3002⟩,⟨⟨(R u15 Z314 15),Z4780,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1280,Z5882,Z1280,Z1280⟩,⟨(R Z2397 u106 106),(R (R (R Z7515 u24 24) u88 88) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3177⟩,⟨⟨(R u15 Z519 15),Z5011,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1502,(R Z6324 u104 104),Z1502,Z1502⟩,Z2647,(R u127 Z3293 127)⟩,⟨⟨(R Z721 u70 70),Z5247,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1808,Z6608,Z1808,Z1808⟩,(R u102 Z2796 102),Z3536⟩⟩,⟨⟨⟨Z146,Z3828,Z146,Z146⟩,⟨Z1016,(R (R Z5601 u42 42) u106 106),Z1016,Z1016⟩,⟨(R u108 Z2217 108),(R Z7111 u104 104),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u127 Z3050 127)⟩,⟨⟨Z360,Z4836,Z360,Z360⟩,⟨Z1388,(R Z6004 u104 104),Z1388,Z1388⟩,⟨(R u108 Z2492 108),(R (R Z7537 u24 24) u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3212⟩,⟨⟨Z579,(R (R Z5088 u26 26) u90 90),Z579,Z579⟩,⟨Z1540,(R (R Z6370 u24 24) u88 88),Z1540,Z1540⟩,(R u100 Z2685 100),Z3326⟩,⟨⟨(R u79 Z754 79),Z5307,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6721 u70 70),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u127 Z2847 127),Z3615⟩⟩,⟨⟨⟨Z181,Z3873,Z181,Z181⟩,⟨(R Z1072 u81 81),(R (R Z5735 u42 42) u106 106),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2302,(R Z7363 u104 104),Z2302,Z2302⟩,Z3099⟩,⟨⟨(R u1 Z423 1),Z4901,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1415 u26 26),(R (R Z6114 u24 24) u88 88),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨Z2541,(R (R Z7564 u24 24) u88 88),Z2541,Z2541⟩,Z3229⟩,⟨⟨(R u15 Z621 15),Z5144,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6396 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2717 49),Z3395⟩,⟨⟨(R u79 Z787 79),Z5361,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 (R Z1975 u70 70) 102),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,(R Z2906 u104 104),Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),(R (R Z5399 u42 42) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1984,(R (R Z6805 u24 24) u88 88),Z1984,Z1984⟩,(R (R Z2911 u88 88) u104 104)⟩,⟨⟨(R u100 Z187 100),Z3880,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1085,Z5751,Z1085,Z1085⟩,⟨Z2319,(R (R Z7401 u24 24) u88 88),Z2319,Z2319⟩,(R u108 Z3107 108)⟩,⟨⟨(R u65 Z440 65),Z4919,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1429,Z6140,Z1429,Z1429⟩,⟨(R u49 Z2547 49),Z7633,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z645 79),Z5166,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1631 u24 24),Z6412,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u113 Z2733 113),Z3418⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z943 u17 17),(R (R Z5521 u26 26) u90 90),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2050,(R (R (R Z6951 u24 24) u70 70) u88 88),Z2050,Z2050⟩,(R u113 Z2958 113)⟩,⟨⟨Z261,(R (R Z4754 u26 26) u90 90),Z261,Z261⟩,⟨Z1174,(R (R Z5845 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2364,(R (R Z7503 u24 24) u88 88),Z2364,Z2364⟩,(R u63 Z3140 63)⟩,⟨⟨Z486,(R (R Z4975 u26 26) u90 90),Z486,Z486⟩,⟨Z1471,Z6280,Z1471,Z1471⟩,(R u49 Z2606 49),(R u63 Z3266 63)⟩,⟨⟨Z690,(R (R Z5223 u26 26) u90 90),Z690,Z690⟩,⟨Z1765,Z6548,Z1765,Z1765⟩,Z2781,Z3498⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z980,(R (R (R (R Z5568 u26 26) u42 42) u90 90) u106 106),Z980,Z980⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z7068 u24 24) u88 88),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,(R (R Z3016 u90 90) u106 106)⟩,⟨⟨(R u79 Z331 79),Z4796,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1287 u81 81),(R Z5956 u70 70),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7522 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3189⟩,⟨⟨(R u79 Z543 79),(R (R Z5039 u42 42) u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1510,(R (R Z6352 u24 24) u88 88),Z1510,Z1510⟩,(R Z2670 u36 36),(R u127 Z3298 127)⟩,⟨⟨(R u79 Z743 79),Z5265,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6640 u104 104),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u63 Z2814 63),Z3560⟩⟩,⟨⟨⟨Z162,Z3842,Z162,Z162⟩,⟨Z1039,Z5655,Z1039,Z1039⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z7308 u24 24) u88 88),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u127 Z3062 127)⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4857,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1394,(R Z6040 u70 70),Z1394,Z1394⟩,⟨(R u49 Z2514 49),(R (R Z7545 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3218⟩,⟨⟨(R u108 Z601 108),(R (R Z5111 u26 26) u90 90),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1548 u90 90),(R (R (R Z6376 u24 24) u88 88) u104 104),(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R u100 Z2690 100),Z3353⟩,⟨⟨(R u15 Z760 15),(R (R Z5313 u26 26) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1906 102),Z6768,(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z2859,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z902 82),(R (R Z5420 u26 26) u90 90),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z2015,(R (R (R Z6887 u24 24) u70 70) u88 88),Z2015,Z2015⟩,(R u49 Z2921 49)⟩,⟨⟨(R u1 Z199 1),Z3884,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u82 Z1107 82),(R (R Z5819 u42 42) u106 106),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2329,(R (R Z7410 u24 24) u88 88),Z2329,Z2329⟩,(R u108 Z3111 108)⟩,⟨⟨(R u65 Z449 65),Z4929,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1439,Z6168,Z1439,Z1439⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7659,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5174 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1654 u88 88),Z6448,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2744 113),Z3439⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z951,(R (R Z5531 u26 26) u90 90),Z951,Z951⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z6957 u24 24) u70 70) u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R Z2986 u42 42)⟩,⟨⟨(R Z271 u38 38),Z4764,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z5849 u42 42) u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2382 102),(R (R Z7508 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4983,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1482,(R (R Z6294 u24 24) u88 88),Z1482,Z1482⟩,(R u113 Z2624 113),(R u63 Z3270 63)⟩,⟨⟨Z703,(R (R Z5231 u26 26) u90 90),Z703,Z703⟩,⟨(R (R Z1788 u33 33) u36 36),Z6572,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R u102 Z2789 102),Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3811,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u82 Z999 82),(R (R Z5572 u26 26) u90 90),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2135 u97 97),(R (R Z7085 u24 24) u88 88),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z4819 u26 26) u42 42) u90 90) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1363,(R (R Z5974 u24 24) u88 88),Z1363,Z1363⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7527 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3196⟩,⟨⟨(R u79 Z555 79),Z5062,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1520,(R (R Z6358 u24 24) u88 88),Z1520,Z1520⟩,Z2678,Z3317⟩,⟨⟨(R u79 Z747 79),Z5288,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6668,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u63 Z2826 63),Z3585⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3858,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1052,Z5704,Z1052,Z1052⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z7312 u24 24) u88 88),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3073⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4883 u42 42) u106 106),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1402,(R Z6064 u70 70),Z1402,Z1402⟩,⟨(R u113 Z2525 113),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3222⟩,⟨⟨(R u108 Z607 108),Z5125,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1552 u90 90),(R (R Z6388 u24 24) u88 88),(R Z1552 u90 90),(R Z1552 u90 90)⟩,Z2695,Z3372⟩,⟨⟨(R u15 Z764 15),(R (R Z5336 u26 26) u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1956 102),Z6790,(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z2871,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5493 u42 42) u106 106),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z2024 u104 104),(R Z6929 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u113 Z2940 113)⟩,⟨⟨(R u1 Z211 1),Z4734,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1126 u70 70) u88 88),Z5824,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2343,(R (R Z7489 u24 24) u88 88),Z2343,Z2343⟩,(R u108 Z3116 108)⟩,⟨⟨Z459,Z4941,Z459,Z459⟩,⟨(R Z1443 u90 90),(R (R Z6240 u24 24) u88 88),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2575 113),(R Z7714 u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z660 79),Z5187,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R Z6467 u104 104),Z1712,Z1712⟩,Z2755,Z3455⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3765,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z964 u81 81),(R (R Z5539 u26 26) u90 90),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2099,(R Z6979 u70 70),Z2099,Z2099⟩,(R (R Z2990 u26 26) u42 42)⟩,⟨⟨(R u15 Z302 15),Z4773,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1273,Z5869,Z1273,Z1273⟩,⟨(R u102 Z2389 102),(R (R Z7512 u24 24) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u127 Z3165 127)⟩,⟨⟨Z512,Z5001,Z512,Z512⟩,⟨Z1497,Z6312,Z1497,Z1497⟩,(R u113 Z2635 113),(R u63 Z3274 63)⟩,⟨⟨(R Z718 u70 70),Z5243,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u100 Z1798 100),Z6595,(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u102 Z2793 102),Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3820,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z1010 82),(R (R Z5583 u26 26) u90 90),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z2210 u44 44),(R (R Z7092 u24 24) u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 Z3037 63)⟩,⟨⟨Z349,Z4827,Z349,Z349⟩,⟨Z1370,Z5992,Z1370,Z1370⟩,⟨(R Z2477 u44 44),(R (R (R Z7532 u24 24) u88 88) u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3208⟩,⟨⟨Z568,Z5084,Z568,Z568⟩,⟨Z1534,(R (R Z6364 u24 24) u88 88),Z1534,Z1534⟩,Z2682,Z3321⟩,⟨⟨(R u79 Z751 79),(R (R Z5294 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1891,(R Z6715 u70 70),Z1891,Z1891⟩,(R u127 Z2840 127),Z3595⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3864,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1063,Z5730,Z1063,Z1063⟩,⟨Z2295,(R (R Z7318 u24 24) u88 88),Z2295,Z2295⟩,Z3089⟩,⟨⟨(R u1 Z411 1),(R (R Z4887 u42 42) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1412,(R Z6100 u70 70),Z1412,Z1412⟩,⟨(R u113 Z2531 113),(R (R Z7561 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3226⟩,⟨⟨Z618,Z5137,Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6392 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2706 49),Z3378⟩,⟨⟨(R u15 Z768 15),Z5341,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R Z6796 u24 24) u88 88),(R (R u102 (R Z1972 u70 70) 102) u104 104),(R (R u102 (R Z1972 u70 70) 102) u104 104)⟩,(R Z2884 u24 24),Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3722,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z924,(R (R Z5517 u26 26) u90 90),Z924,Z924⟩,⟨Z2029,(R (R (R Z6947 u24 24) u70 70) u88 88),Z2029,Z2029⟩,(R u113 Z2952 113)⟩,⟨⟨(R u65 Z237 65),(R (R Z4744 u42 42) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R (R Z5838 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2348,(R (R Z7498 u24 24) u88 88),Z2348,Z2348⟩,(R u63 Z3125 63)⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4967 u26 26) u90 90),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1447,Z6260,Z1447,Z1447⟩,⟨(R u49 Z2595 49),Z7768,(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u127 Z3262 127)⟩,⟨⟨Z682,Z5197,Z682,Z682⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),Z6488,(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,(R Z2776 u38 38),Z3462⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z969 u81 81),(R (R Z5562 u26 26) u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2121,(R Z6990 u70 70),Z2121,Z2121⟩,(R Z3012 u106 106)⟩,⟨⟨(R u15 Z315 15),Z4781,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5890,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2401,(R (R Z7518 u24 24) u88 88),Z2401,Z2401⟩,Z3182⟩,⟨⟨(R u15 Z524 15),(R (R Z5029 u42 42) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1503,Z6328,Z1503,Z1503⟩,Z2652,(R u127 Z3294 127)⟩,⟨⟨(R Z722 u70 70),Z5256,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1817 u97 97),Z6616,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u102 Z2798 102),Z3540⟩⟩,⟨⟨⟨Z147,Z3829,Z147,Z147⟩,⟨(R Z1021 u88 88),Z5604,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u108 Z2219 108),(R Z7121 u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3051 127)⟩,⟨⟨Z364,Z4851,Z364,Z364⟩,⟨Z1389,Z6008,Z1389,Z1389⟩,⟨(R Z2504 u104 104),(R (R (R Z7539 u24 24) u88 88) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3213⟩,⟨⟨Z582,(R (R Z5102 u26 26) u90 90),Z582,Z582⟩,⟨Z1541,(R (R Z6372 u24 24) u88 88),Z1541,Z1541⟩,Z2686,Z3327⟩,⟨⟨(R u79 Z755 79),Z5308,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1899 102),(R Z6728 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z2849 127),Z3616⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3874,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R Z1074 u81 81),(R (R Z5737 u42 42) u106 106),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2303,Z7368,Z2303,Z2303⟩,(R u108 Z3100 108)⟩,⟨⟨(R u1 Z424 1),Z4909,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1425,(R (R Z6116 u24 24) u88 88),Z1425,Z1425⟩,⟨(R u49 Z2542 49),(R (R Z7565 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z622 15),Z5145,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6398 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2719 49),Z3397⟩,⟨⟨(R u79 Z788 79),Z5362,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R Z6800 u24 24) u88 88),(R (R u102 (R Z1976 u70 70) 102) u104 104),(R (R u102 (R Z1976 u70 70) 102) u104 104)⟩,(R Z2907 u88 88),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3688,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z793 79),(R (R Z5400 u42 42) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1989,Z6828,Z1989,Z1989⟩,Z2912⟩,⟨⟨Z188,Z3881,Z188,Z188⟩,⟨Z1086,Z5752,Z1086,Z1086⟩,⟨Z2326,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2326,Z2326⟩,Z3108⟩,⟨⟨(R u65 Z441 65),Z4920,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1430,(R Z6144 u104 104),Z1430,Z1430⟩,⟨(R u49 Z2549 49),Z7639,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z646 79),Z5168,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1644,Z6416,Z1644,Z1644⟩,(R u113 Z2738 113),Z3420⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z948,(R (R (R (R Z5525 u26 26) u42 42) u90 90) u106 106),Z948,Z948⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,Z2961⟩,⟨⟨Z268,Z4757,Z268,Z268⟩,⟨(R Z1176 u88 88),(R (R Z5846 u42 42) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2376 102),(R (R Z7504 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u127 Z3151 127)⟩,⟨⟨Z496,(R (R Z4976 u26 26) u90 90),Z496,Z496⟩,⟨Z1478,Z6284,Z1478,Z1478⟩,(R u49 Z2610 49),(R u63 Z3267 63)⟩,⟨⟨Z691,(R (R Z5224 u26 26) u90 90),Z691,Z691⟩,⟨Z1783,Z6556,Z1783,Z1783⟩,(R u102 Z2782 102),Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,(R (R (R (R Z5569 u26 26) u42 42) u90 90) u106 106),Z990,Z990⟩,⟨(R (R Z2131 u97 97) u106 106),(R (R Z7082 u24 24) u88 88),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,(R (R Z3017 u90 90) u106 106)⟩,⟨⟨(R u79 Z334 79),(R (R Z4813 u26 26) u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,Z5960,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7523 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3191⟩,⟨⟨(R u79 Z544 79),Z5052,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1514,(R (R Z6353 u24 24) u88 88),Z1514,Z1514⟩,(R Z2671 u36 36),(R u127 Z3299 127)⟩,⟨⟨(R u79 Z744 79),Z5267,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z6652 u104 104),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u63 Z2815 63),Z3575⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3847,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1046 u17 17),Z5659,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z7309 u24 24) u88 88),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u127 Z3063 127)⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4876 u42 42) u106 106),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1399,(R (R (R Z6046 u24 24) u70 70) u88 88),Z1399,Z1399⟩,⟨(R u49 Z2515 49),(R (R (R Z7546 u24 24) u88 88) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3219⟩,⟨⟨(R u108 Z604 108),(R (R Z5112 u26 26) u90 90),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1549 u90 90),(R (R Z6378 u24 24) u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,Z2691,Z3355⟩,⟨⟨(R u15 Z761 15),(R (R Z5328 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1913,Z6770,Z1913,Z1913⟩,Z2860,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3697,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R (R (R Z5424 u26 26) u42 42) u90 90) u106 106),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z2016,(R (R Z6894 u70 70) u104 104),Z2016,Z2016⟩,(R u49 Z2927 49)⟩,⟨⟨(R u1 Z200 1),Z3885,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u82 Z1109 82),(R (R Z5820 u42 42) u106 106),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2330,Z7423,Z2330,Z2330⟩,Z3112⟩,⟨⟨(R u65 Z450 65),(R (R Z4930 u42 42) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1440,Z6236,Z1440,Z1440⟩,⟨(R u113 Z2572 113),(R Z7667 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z657 79),(R (R Z5175 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1655,Z6456,Z1655,Z1655⟩,(R u113 Z2745 113),Z3445⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3762,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z952,(R (R Z5534 u26 26) u90 90),Z952,Z952⟩,⟨Z2083,(R (R (R Z6958 u24 24) u70 70) u88 88),Z2083,Z2083⟩,(R Z2987 u26 26)⟩,⟨⟨(R Z272 u38 38),Z4765,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1235,(R (R Z5851 u42 42) u106 106),Z1235,Z1235⟩,⟨(R u102 Z2383 102),(R (R Z7509 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4984 u42 42) u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1494,(R (R Z6296 u24 24) u88 88),Z1494,Z1494⟩,(R u113 Z2632 113),(R u63 Z3271 63)⟩,⟨⟨Z704,(R (R Z5232 u26 26) u90 90),Z704,Z704⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6576 u104 104),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2790,Z3508⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1000 82),(R (R Z5573 u26 26) u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2189,(R (R Z7087 u24 24) u88 88),Z2189,Z2189⟩,(R u63 Z3030 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z4822 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,(R (R Z5976 u24 24) u88 88),Z1364,Z1364⟩,⟨Z2454,(R (R Z7528 u24 24) u88 88),Z2454,Z2454⟩,Z3197⟩,⟨⟨(R u79 Z557 79),Z5071,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1528,(R (R Z6360 u24 24) u88 88),Z1528,Z1528⟩,(R u100 Z2679 100),Z3318⟩,⟨⟨(R u79 Z748 79),Z5289,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z6672,Z1871,Z1871⟩,Z2829,Z3589⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3860,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1053,(R (R Z5725 u42 42) u106 106),Z1053,Z1053⟩,⟨(R u108 Z2287 108),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3075⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),(R (R Z4884 u42 42) u106 106),(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1403,(R Z6068 u70 70),Z1403,Z1403⟩,⟨(R u113 Z2526 113),(R (R (R Z7551 u24 24) u88 88) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3223⟩,⟨⟨(R u108 Z610 108),Z5127,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6389 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,Z2700,Z3373⟩,⟨⟨(R u15 Z765 15),(R (R Z5337 u26 26) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1958 102),(R (R Z6793 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z2880,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R Z5509 u26 26) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R Z2025 u104 104),(R (R (R Z6932 u24 24) u70 70) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u113 Z2943 113)⟩,⟨⟨(R u1 Z213 1),(R (R Z4737 u26 26) u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1142,Z5828,Z1142,Z1142⟩,⟨Z2344,(R (R Z7491 u24 24) u88 88),Z2344,Z2344⟩,(R u108 Z3117 108)⟩,⟨⟨Z460,Z4950,Z460,Z460⟩,⟨(R Z1444 u90 90),Z6244,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z7728,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R u127 Z3259 127)⟩,⟨⟨Z669,Z5189,Z669,Z669⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R Z6468 u104 104),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42)⟩,Z2757,Z3456⟩⟩,⟨⟨⟨Z88,Z3767,Z88,Z88⟩,⟨(R Z965 u81 81),(R (R Z5540 u26 26) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z6980 u70 70),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,(R (R Z2991 u26 26) u42 42)⟩,⟨⟨(R u15 Z308 15),Z4776,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,Z5870,Z1274,Z1274⟩,⟨Z2390,(R (R Z7513 u24 24) u88 88),Z2390,Z2390⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z513 15),Z5004,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1499,Z6316,Z1499,Z1499⟩,(R u113 Z2636 113),(R u127 Z3291 127)⟩,⟨⟨(R Z719 u70 70),Z5244,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u100 Z1799 100),Z6600,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2794,Z3525⟩⟩,⟨⟨⟨Z139,Z3823,Z139,Z139⟩,⟨(R u82 Z1011 82),(R (R Z5585 u26 26) u90 90),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2212 u44 44),(R (R Z7093 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3045 127)⟩,⟨⟨Z353,(R (R Z4831 u42 42) u106 106),Z353,Z353⟩,⟨Z1371,Z5996,Z1371,Z1371⟩,⟨Z2478,(R (R Z7535 u24 24) u88 88),Z2478,Z2478⟩,Z3210⟩,⟨⟨Z576,Z5085,Z576,Z576⟩,⟨Z1535,(R (R Z6366 u24 24) u88 88),Z1535,Z1535⟩,(R u100 Z2683 100),Z3324⟩,⟨⟨(R u79 Z752 79),(R (R Z5295 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R (R Z6717 u24 24) u70 70) u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u127 Z2841 127),Z3613⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3866,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1070 u81 81),Z5731,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2300,(R (R Z7319 u24 24) u88 88),Z2300,Z2300⟩,(R Z3094 u44 44)⟩,⟨⟨(R u1 Z414 1),(R (R Z4888 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,Z6108,Z1413,Z1413⟩,⟨(R u113 Z2534 113),(R (R Z7562 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3227⟩,⟨⟨(R u15 Z619 15),Z5140,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6393 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2707 49),Z3380⟩,⟨⟨(R u79 Z785 79),Z5350,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R Z6797 u24 24) u88 88),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩,Z2886,Z3647⟩⟩⟩,⟨⟨⟨⟨Z35,Z3724,Z35,Z35⟩,⟨Z937,(R (R Z5518 u26 26) u90 90),Z937,Z937⟩,⟨Z2038,(R (R (R Z6948 u24 24) u70 70) u88 88),Z2038,Z2038⟩,(R u113 Z2953 113)⟩,⟨⟨(R u65 Z238 65),Z4747,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,(R (R Z5839 u42 42) u106 106),Z1167,Z1167⟩,⟨Z2351,(R (R Z7499 u24 24) u88 88),Z2351,Z2351⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4968 u26 26) u90 90),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1452,Z6264,Z1452,Z1452⟩,⟨(R u49 Z2596 49),(R Z7799 u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3263 127)⟩,⟨⟨Z686,Z5206,Z686,Z686⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),Z6536,(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,(R Z2777 u38 38),Z3463⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z970,(R (R Z5565 u26 26) u90 90),Z970,Z970⟩,⟨Z2122,(R (R Z7018 u70 70) u104 104),Z2122,Z2122⟩,(R Z3013 u90 90)⟩,⟨⟨(R u15 Z318 15),Z4782,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z5918,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7519 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3185⟩,⟨⟨(R u15 Z525 15),Z5034,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1504,Z6336,Z1504,Z1504⟩,Z2656,(R u127 Z3295 127)⟩,⟨⟨(R Z723 u70 70),Z5260,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6623,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u102 Z2799 102),Z3542⟩⟩,⟨⟨⟨Z149,Z3830,Z149,Z149⟩,⟨Z1023,(R (R Z5625 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u108 Z2223 108),(R (R Z7293 u24 24) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3056 127)⟩,⟨⟨Z366,(R (R Z4852 u42 42) u106 106),Z366,Z366⟩,⟨Z1390,Z6016,Z1390,Z1390⟩,⟨(R u49 Z2509 49),(R (R Z7540 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3214⟩,⟨⟨(R Z588 u44 44),(R (R Z5103 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1542,(R (R (R Z6373 u24 24) u88 88) u104 104),Z1542,Z1542⟩,(R u100 Z2687 100),Z3328⟩,⟨⟨(R u79 Z757 79),Z5309,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1900 102),(R (R Z6734 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z2850 127),Z3617⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3875,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1075 u81 81),Z5747,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2304,Z7395,Z2304,Z2304⟩,Z3101⟩,⟨⟨(R u1 Z426 1),Z4910,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1426,Z6120,Z1426,Z1426⟩,⟨(R u49 Z2543 49),(R (R Z7566 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z633 15),Z5146,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1606,(R (R Z6399 u24 24) u88 88),Z1606,Z1606⟩,(R u113 Z2727 113),Z3412⟩,⟨⟨(R u79 Z789 79),Z5371,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1977,(R (R Z6802 u24 24) u88 88),Z1977,Z1977⟩,(R (R Z2908 u88 88) u104 104),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3690,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z794 79),Z5412,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1990,Z6836,Z1990,Z1990⟩,(R u49 Z2914 49)⟩,⟨⟨Z194,Z3882,Z194,Z194⟩,⟨Z1096,(R (R Z5817 u42 42) u106 106),Z1096,Z1096⟩,⟨Z2327,(R (R Z7408 u24 24) u88 88),Z2327,Z2327⟩,(R u108 Z3109 108)⟩,⟨⟨(R u65 Z446 65),Z4921,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1437,Z6148,Z1437,Z1437⟩,⟨(R u113 Z2568 113),Z7641,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z647 79),Z5169,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1645,Z6428,Z1645,Z1645⟩,(R u113 Z2739 113),Z3434⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z949,(R (R Z5528 u26 26) u90 90),Z949,Z949⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z6955 u24 24) u70 70) u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z2965⟩,⟨⟨(R Z269 u38 38),Z4760,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1177 u88 88),(R (R Z5847 u42 42) u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2377,(R (R (R Z7505 u24 24) u88 88) u104 104),Z2377,Z2377⟩,(R u127 Z3152 127)⟩,⟨⟨(R Z506 u90 90),(R (R Z4977 u26 26) u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1480,Z6288,Z1480,Z1480⟩,(R u113 Z2621 113),(R u63 Z3268 63)⟩,⟨⟨Z694,(R (R (R (R Z5228 u26 26) u42 42) u90 90) u106 106),Z694,Z694⟩,⟨(R (R Z1786 u33 33) u36 36),Z6564,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,Z2783,Z3501⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R (R (R Z5570 u26 26) u42 42) u90 90) u106 106),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z7083 u24 24) u88 88),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R u63 Z3019 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z4814 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,Z5968,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3194⟩,⟨⟨(R u79 Z550 79),(R (R Z5059 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1515,(R (R Z6354 u24 24) u88 88),Z1515,Z1515⟩,(R Z2672 u36 36),(R u127 Z3300 127)⟩,⟨⟨(R u79 Z745 79),(R (R Z5285 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6660,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u63 Z2821 63),Z3577⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3848,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1048 u17 17),Z5661,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z7310 u24 24) u88 88),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,Z3068⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),Z4878,(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1400,(R (R (R Z6048 u24 24) u70 70) u88 88),Z1400,Z1400⟩,⟨(R u49 Z2518 49),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3220⟩,⟨⟨Z605,(R (R Z5114 u26 26) u90 90),Z605,Z605⟩,⟨Z1550,(R (R Z6380 u24 24) u88 88),Z1550,Z1550⟩,(R u100 Z2692 100),Z3357⟩,⟨⟨(R u15 Z762 15),(R (R Z5329 u26 26) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1923 u97 97),Z6777,(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2865,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3703,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z5427 u26 26) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z2019,(R (R (R Z6918 u24 24) u70 70) u88 88),Z2019,Z2019⟩,(R u49 Z2929 49)⟩,⟨⟨(R u1 Z201 1),Z3886,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1111,(R (R Z5821 u42 42) u106 106),Z1111,Z1111⟩,⟨Z2338,Z7432,Z2338,Z2338⟩,(R u108 Z3113 108)⟩,⟨⟨(R u65 Z452 65),Z4933,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1441 u90 90),(R (R Z6237 u24 24) u88 88),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u113 Z2573 113),(R Z7672 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z658 79),(R (R Z5177 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1656 u88 88),Z6460,(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2750,Z3451⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3763,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z953,(R (R (R (R Z5535 u26 26) u42 42) u90 90) u106 106),Z953,Z953⟩,⟨Z2095,(R Z6971 u70 70),Z2095,Z2095⟩,(R (R Z2988 u26 26) u42 42)⟩,⟨⟨(R Z273 u38 38),(R (R Z4770 u26 26) u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5852 u42 42) u106 106),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2384,(R (R Z7510 u24 24) u88 88),Z2384,Z2384⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4987,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1495,Z6304,Z1495,Z1495⟩,(R u113 Z2633 113),(R u63 Z3272 63)⟩,⟨⟨Z710,(R (R Z5234 u26 26) u90 90),Z710,Z710⟩,⟨(R u100 Z1796 100),Z6580,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u102 Z2791 102),Z3517⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1004,(R (R Z5577 u26 26) u90 90),Z1004,Z1004⟩,⟨Z2203,(R (R (R Z7088 u24 24) u88 88) u104 104),Z2203,Z2203⟩,(R u63 Z3031 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z4823 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,Z5984,Z1366,Z1366⟩,⟨Z2468,(R (R Z7529 u24 24) u88 88),Z2468,Z2468⟩,Z3200⟩,⟨⟨Z565,(R (R Z5074 u26 26) u90 90),Z565,Z565⟩,⟨Z1529,(R (R Z6362 u24 24) u88 88),Z1529,Z1529⟩,Z2680,Z3319⟩,⟨⟨(R u79 Z749 79),Z5290,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,Z6700,Z1885,Z1885⟩,(R u127 Z2834 127),Z3591⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3861,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1057,Z5728,Z1057,Z1057⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z7314 u24 24) u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,Z3082⟩,⟨⟨Z406,(R (R Z4885 u42 42) u106 106),Z406,Z406⟩,⟨Z1404,(R Z6080 u70 70),Z1404,Z1404⟩,⟨(R u113 Z2527 113),(R (R Z7554 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3224⟩,⟨⟨(R u108 Z611 108),Z5134,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6390 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2701 49),Z3375⟩,⟨⟨(R u15 Z766 15),(R (R Z5339 u26 26) u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1967 102),(R (R Z6794 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R Z2881 u24 24),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R Z5510 u26 26) u90 90),Z917,Z917⟩,⟨(R Z2027 u104 104),(R Z6934 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u113 Z2946 113)⟩,⟨⟨(R u65 Z232 65),Z4738,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z5833,Z1148,Z1148⟩,⟨Z2345,(R (R (R Z7494 u24 24) u88 88) u104 104),Z2345,Z2345⟩,Z3119⟩,⟨⟨(R Z480 u26 26),(R (R Z4952 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1445,Z6248,Z1445,Z1445⟩,⟨(R u113 (R u82 Z2577 82) 113),Z7766,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,(R u127 Z3260 127)⟩,⟨⟨Z671,Z5191,Z671,Z671⟩,⟨(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),Z6472,(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42)⟩,Z2768,Z3458⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z966 u81 81),(R (R Z5541 u26 26) u90 90),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R Z2107 u33 33) u42 42),(R Z6981 u70 70),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,Z2992⟩,⟨⟨(R u15 Z309 15),(R (R Z4777 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1277,Z5874,Z1277,Z1277⟩,⟨(R u102 Z2394 102),(R (R Z7514 u24 24) u88 88),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3175⟩,⟨⟨(R u15 Z518 15),Z5008,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,Z6320,Z1500,Z1500⟩,Z2645,(R u127 Z3292 127)⟩,⟨⟨Z720,Z5246,Z720,Z720⟩,⟨(R u100 Z1800 100),(R Z6604 u104 104),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u102 Z2795 102),Z3531⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,⟨(R u82 Z1012 82),Z5600,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z2214 u44 44),(R (R Z7094 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u127 Z3049 127)⟩,⟨⟨Z354,Z4834,Z354,Z354⟩,⟨Z1375,Z6000,Z1375,Z1375⟩,⟨(R Z2479 u44 44),(R (R Z7536 u24 24) u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3211⟩,⟨⟨Z577,Z5086,Z577,Z577⟩,⟨Z1536,(R (R Z6368 u24 24) u88 88),Z1536,Z1536⟩,Z2684,Z3325⟩,⟨⟨(R u79 Z753 79),(R (R Z5296 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6719 u70 70),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u127 Z2846 127),Z3614⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3868,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1071 u81 81),(R (R Z5734 u42 42) u106 106),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2301,Z7350,Z2301,Z2301⟩,(R Z3096 u44 44)⟩,⟨⟨(R u1 Z415 1),Z4899,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1414,Z6112,Z1414,Z1414⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z7563 u24 24) u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3228⟩,⟨⟨(R u15 Z620 15),(R (R Z5141 u42 42) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6394 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2712 49),Z3393⟩,⟨⟨(R u79 Z786 79),Z5352,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R Z6798 u24 24) u88 88),(R (R u102 (R Z1974 u70 70) 102) u104 104),(R (R u102 (R Z1974 u70 70) 102) u104 104)⟩,Z2896,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u17 17),(R (R Z5519 u26 26) u90 90),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2039,(R (R (R Z6949 u24 24) u70 70) u88 88),Z2039,Z2039⟩,(R u113 Z2955 113)⟩,⟨⟨(R u65 Z239 65),Z4749,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,(R (R Z5842 u42 42) u106 106),Z1168,Z1168⟩,⟨Z2352,(R (R Z7501 u24 24) u88 88),Z2352,Z2352⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4971 u26 26) u90 90),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1467,(R Z6268 u104 104),Z1467,Z1467⟩,⟨(R u49 Z2597 49),(R Z7819 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3264⟩,⟨⟨Z688,(R (R Z5208 u26 26) u90 90),Z688,Z688⟩,⟨(R u102 (R u100 Z1750 100) 102),Z6540,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,(R Z2778 u38 38),Z3465⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z978,(R (R (R (R Z5566 u26 26) u42 42) u90 90) u106 106),Z978,Z978⟩,⟨Z2125,(R Z7032 u70 70),Z2125,Z2125⟩,(R (R Z3014 u90 90) u106 106)⟩,⟨⟨(R u15 Z320 15),(R (R Z4785 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5922,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7520 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3186⟩,⟨⟨(R u15 Z531 15),(R (R Z5037 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1508,Z6348,Z1508,Z1508⟩,Z2665,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z741 15),(R (R Z5261 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1848 100),Z6628,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2801,Z3553⟩⟩,⟨⟨⟨Z152,Z3831,Z152,Z152⟩,⟨Z1025,Z5630,Z1025,Z1025⟩,⟨(R u108 Z2224 108),Z7304,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3057 127)⟩,⟨⟨(R Z377 u24 24),Z4855,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1392,Z6024,Z1392,Z1392⟩,⟨(R u49 Z2510 49),(R (R Z7543 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3216⟩,⟨⟨(R Z590 u44 44),(R (R Z5104 u26 26) u90 90),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1546,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1546,Z1546⟩,Z2688,Z3351⟩,⟨⟨Z758,Z5310,Z758,Z758⟩,⟨(R u102 Z1901 102),Z6764,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z2852 127),Z3618⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3878,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1076,Z5748,Z1076,Z1076⟩,⟨Z2314,(R (R Z7399 u24 24) u88 88),Z2314,Z2314⟩,(R u108 Z3105 108)⟩,⟨⟨(R u65 Z434 65),Z4915,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1427,Z6132,Z1427,Z1427⟩,⟨(R u49 Z2544 49),Z7591,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z634 15),Z5147,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,(R (R Z6400 u24 24) u88 88),Z1629,Z1629⟩,(R u113 Z2731 113),Z3413⟩,⟨⟨(R u79 Z790 79),Z5372,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1978,(R (R Z6803 u24 24) u88 88),Z1978,Z1978⟩,(R (R Z2909 u88 88) u104 104),Z3665⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24817 ok24817)
