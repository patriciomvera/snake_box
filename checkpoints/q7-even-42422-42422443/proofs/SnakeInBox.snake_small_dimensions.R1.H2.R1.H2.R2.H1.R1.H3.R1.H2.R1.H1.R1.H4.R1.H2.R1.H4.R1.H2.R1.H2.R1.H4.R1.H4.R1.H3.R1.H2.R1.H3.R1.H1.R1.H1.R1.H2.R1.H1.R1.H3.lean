import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s37141 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2105591) (lf 120953259155548) (lf 90117)) (node (lf 1269903) (lf 1080983768276009050) (lf 828755795293700138) (lf 1269903)) (node (lf 5973352519) (lf 16643981356) (lf 5973352519) (lf 5973352519)) (node (lf 106390194929471084095537184) (lf 963882476215369804) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 9664798852) (lf 3490077) (lf 909801898499457032) (lf 9664798852)) (node (lf 90068884532266470469812234) (lf 8855419019271705673744) (lf 9002983986652628320312) (lf 90068884532266470469812234)) (node (lf 120960038027404) (lf 123159932829786) (lf 120960038027404) (lf 120960038027404)) (node (lf 7315742763) (lf 9150666044325327929434) (lf 7315742763) (lf 7315742763))) (node (node (lf 82209907356971112272592904) (lf 3457359) (lf 1098955282677628940) (lf 82209907356971112272592904)) (node (lf 64325255864341) (lf 1135007169977434136) (lf 120953259130960) (lf 64325255864341)) (node (lf 51133264076869) (lf 1008926169741606956) (lf 51133264076869) (lf 51133264076869)) (node (lf 7986896947) (lf 81370236354580) (lf 7986896947) (lf 7986896947))) (node (node (lf 48932092846089) (lf 3473789) (lf 972858890352525332) (lf 48932092846089)) (node (lf 136351858475188) (lf 918820090991181852) (lf 136351858475188) (lf 136351858475188)) (node (lf 121510733439131) (lf 918834385179476022) (lf 121510733439131) (lf 121510733439131)) (node (lf 141303956283577) (lf 101162049855544) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1335435) (lf 8658067521) (lf 8707493781512778776584) (lf 1335435)) (node (lf 6509830161) (lf 85771570872336) (lf 972870984980430890) (lf 6509830161)) (node (lf 12101532535098593296392) (lf 102266795671606) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 942147) (lf 9150593979034708475980) (lf 942147) (lf 942147))) (node (node (lf 11476885643) (lf 3244331) (lf 666609715228344332) (lf 11476885643)) (node (lf 1433647) (lf 1134992876326060056) (lf 1062960569982206020) (lf 1433647)) (node (lf 1071978770998018190) (lf 837768490630152236) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68726792233005) (lf 12818645087) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 3422740499) (lf 3473751) (lf 7969732111551181389844) (lf 3422740499)) (node (lf 134702591025317) (lf 981896874993221656) (lf 1099008059235991656) (lf 134702591025317)) (node (lf 135804250415315) (lf 95663149285422) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528305913909) (lf 1098983322371915796) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14698111123) (lf 136350381572120) (lf 7305712384087305895972) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 9297978754052024352796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057755) (lf 1008908577555349562) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 120959097602116) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 8707601867903835865096) (lf 11074084997)) (node (lf 10773348927599370608674) (lf 79170474704912) (lf 1098976173398556722) (lf 10773348927599370608674)) (node (lf 8634058124478226456770) (lf 136351925076026) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1876069) (lf 8855419053356566134862) (lf 1876069) (lf 1876069))) (node (node (lf 86321394720907) (lf 3211577) (lf 7969759128750899150860) (lf 86321394720907)) (node (lf 16107552912) (lf 98959536521240) (lf 120953259130948) (lf 16107552912)) (node (lf 53331750395921) (lf 102258876825644) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135037413930598604) (lf 972852292678778888) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46730922074117) (lf 3514795) (lf 801722104512135188) (lf 46730922074117)) (node (lf 101717107957911) (lf 138546787287064) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882133) (lf 98961684168756) (lf 66526426882133) (lf 66526426882133)) (node (lf 1135043461982863540) (lf 105014501081126) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10537361557) (lf 16107462768) (lf 90166933356580) (lf 10537361557)) (node (lf 1564859) (lf 9298077833243826683932) (lf 1564859) (lf 1564859)) (node (lf 68725718556701) (lf 981896874993221696) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020102025498824900700) (lf 111063492853834) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 11208351879) (lf 3490065) (lf 7969822176946659196936) (lf 11208351879)) (node (lf 10847144907794593103878) (lf 8855355968876922372112) (lf 891813888269008952) (lf 10847144907794593103878)) (node (lf 51132727140421) (lf 136353133035596) (lf 51132727140421) (lf 51132727140421)) (node (lf 7047274567) (lf 1080987063388209236) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301723147) (lf 3260741) (lf 76972793823244) (lf 5301723147)) (node (lf 102816619585683) (lf 98960341893144) (lf 972888576092667978) (lf 102816619585683)) (node (lf 133605092909203) (lf 1080976068271767596) (lf 133605092909203) (lf 133605092909203)) (node (lf 1974385) (lf 909832137485139980) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 3178869) (lf 891794095449096212) (lf 5838675991)) (node (lf 31339772813337) (lf 95667980976156) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769369) (lf 1080962874132299828) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577650871) (lf 909832140035276850) (lf 16577650871) (lf 16577650871))) (node (node (lf 270363) (lf 113260637044800) (lf 972867686445547556) (lf 270363)) (node (lf 1630279) (lf 9298140883638609985564) (lf 1630279) (lf 1630279)) (node (lf 1135030266232520860) (lf 138546787287104) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980484317) (lf 129749620613200) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 155659) (lf 2056431) (lf 129749620686943) (lf 155659)) (node (lf 1564823) (lf 1080987066810892384) (lf 891806189405896746) (lf 1564823)) (node (lf 7047012361) (lf 102266258800686) (lf 7047012361) (lf 7047012361)) (node (lf 123709890961569) (lf 1117004865827668044) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 2885787659) (lf 3473695) (lf 74773770665992) (lf 2885787659)) (node (lf 837765199679471754) (lf 10469212184) (lf 1062950674377801784) (lf 837765199679471754)) (node (lf 129757137707148) (lf 131956428636256) (lf 129757137707148) (lf 129757137707148)) (node (lf 15906726091) (lf 9298240000213807661152) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389081661512712200) (lf 3293521) (lf 972854492306014220) (lf 10035389081661512712200)) (node (lf 101716973740181) (lf 112155286831128) (lf 134148204068944) (lf 101716973740181)) (node (lf 48933972254741) (lf 1117015860944044076) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 909808494965243924) (lf 16443662547) (lf 16443662547))) (node (node (lf 84628054252200188107210760) (lf 3383707) (lf 8707854076080038838292) (lf 84628054252200188107210760)) (node (lf 32439015923739) (lf 1008892084880769052) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003407855819) (lf 9298077847537477845046) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315284664) (lf 122608834625604) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 872488965) (lf 8657969249) (lf 666607517010395144) (lf 872488965)) (node (lf 15100813457) (lf 7895909104260166680592) (lf 828760193340211250) (lf 15100813457)) (node (lf 99740291233317385855918146) (lf 12214501430) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1990885) (lf 9298276018015710412876) (lf 1990885) (lf 1990885))) (node (node (lf 1155085) (lf 3506477) (lf 6789140486433576091660) (lf 1155085)) (node (lf 11142328850567594819598) (lf 12482723864) (lf 6979977284) (lf 11142328850567594819598)) (node (lf 62127843434573) (lf 981883680853491756) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824868412175078228012) (lf 860285394489851912) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013707411) (lf 3391835) (lf 9002749779680795328532) (lf 12013707411)) (node (lf 16443154581) (lf 1135019264605519896) (lf 16443154581) (lf 16443154581)) (node (lf 135804250415255) (lf 1008901980485746734) (lf 135804250415255) (lf 135804250415255)) (node (lf 112434528969722038816768052) (lf 105014366863396) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8043618171440365453450) (lf 1335340) (lf 8707664933691781955620) (lf 8043618171440365453450)) (node (lf 16980025501) (lf 981870486714056732) (lf 16980025501) (lf 16980025501)) (node (lf 51133398294557) (lf 9150503897146556252218) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846250203) (lf 14966128708) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 738671712145571973) (lf 3318163) (lf 765686708007419912) (lf 738671712145571973)) (node (lf 98967120789636) (lf 819734301314039824) (lf 1098976173398753330) (lf 98967120789636)) (node (lf 8634058124478159274122) (lf 14362001472) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7047258149) (lf 9150593980134220103758) (lf 7047258149) (lf 7047258149))) (node (node (lf 112709673787525) (lf 3440955) (lf 828739301813977100) (lf 112709673787525)) (node (lf 32439150206995) (lf 112155286667288) (lf 134148204068932) (lf 32439150206995)) (node (lf 62128917192721) (lf 113254932676652) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584210991) (lf 74773770788872) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980840614172431630340) (lf 3178857) (lf 7748461254658811691028) (lf 83418980840614172431630340)) (node (lf 135802102669463) (lf 1117010363385823256) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348761) (lf 1116991671687970868) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023543) (lf 105014769516586) (lf 2023543) (lf 2023543))) (node (node (lf 14832345243) (lf 98960543219756) (lf 7969885242734605287460) (lf 14832345243)) (node (lf 1441222253865320504) (lf 9150512887853136592924) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 123709890977997) (lf 1135019264605519936) (lf 123709890977997) (lf 123709890977997)) (node (lf 139105067180253) (lf 990902975072010314) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13356032135) (lf 3293461) (lf 74772159954952) (lf 13356032135)) (node (lf 127005338427527) (lf 8265069165716397735952) (lf 972878680488017976) (lf 127005338427527)) (node (lf 51132727140365) (lf 119860592590926) (lf 51132727140365) (lf 51132727140365)) (node (lf 6912794663) (lf 1135043453861691476) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731956875) (lf 3457353) (lf 7969885229540465754124) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 963869282075574296) (lf 8117540281008563880010) (lf 8929043885775664726162)) (node (lf 1089990970752647314) (lf 1008919572671741996) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 62129722695761) (lf 945860934504169484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159239) (lf 3252619) (lf 945837291111841812) (lf 12282159239)) (node (lf 66524279136281) (lf 112160655638556) (lf 66524279136281) (lf 66524279136281)) (node (lf 15034163414) (lf 8855446060660679245876) (lf 15034163414) (lf 15034163414)) (node (lf 66528306077785) (lf 990896933328093234) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 221207) (lf 1135019267223158860) (lf 1062939679261524004) (lf 221207)) (node (lf 127008023109831) (lf 9298275991627431346204) (lf 127008023109831) (lf 127008023109831)) (node (lf 1826911) (lf 1135026961187029056) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 972892974609006674) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1204357) (lf 1958111) (lf 6051162634893771505672) (lf 1204357)) (node (lf 2214830105) (lf 9663873040) (lf 1062942977796112426) (lf 2214830105)) (node (lf 7047159877) (lf 100067638165556) (lf 7047159877) (lf 7047159877)) (node (lf 9445746397716005191840) (lf 8855401037858544992332) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 2885902347) (lf 3227941) (lf 9002956938666584981512) (lf 2885902347)) (node (lf 8633913991695749628042) (lf 85766202163224) (lf 972886377069330500) (lf 8633913991695749628042)) (node (lf 100949364644900102929432590) (lf 138554572243056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250187) (lf 105013293342740) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731940489) (lf 3293523) (lf 8707854071681992327180) (lf 9731940489)) (node (lf 16443154611) (lf 119852807749656) (lf 9003002015344788996178) (lf 16443154611)) (node (lf 64327672045589) (lf 6863008546213539004462) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315731) (lf 945837291984273428) (lf 16846315731) (lf 16846315731))) (node (node (lf 3959660571) (lf 10939924496) (lf 6789167521225479897124) (lf 3959660571)) (node (lf 12550824107) (lf 783712101364776988) (lf 12550824107) (lf 12550824107)) (node (lf 9224371956933029675210) (lf 1135007169977679926) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410180837560) (lf 12818448452) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 1409392645) (lf 17249050865) (lf 9002677715489687502856) (lf 1409392645)) (node (lf 352291) (lf 100065222246416) (lf 1098976173398458418) (lf 352291)) (node (lf 99740291233317385788735498) (lf 136351656640566) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990887) (lf 1117005965339295822) (lf 1990887) (lf 1990887))) (node (node (lf 42334217707533) (lf 3195187) (lf 7969732107153134878732) (lf 42334217707533)) (node (lf 11745419407) (lf 688152) (lf 990907372917112900) (lf 11745419407)) (node (lf 5436465169) (lf 100059853537324) (lf 5436465169) (lf 5436465169)) (node (lf 139104396091621) (lf 891817738707189768) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013756563) (lf 3277149) (lf 6789167512429386874900) (lf 12013756563)) (node (lf 31339772796967) (lf 1080977167783411736) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 819754093865517108) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641320629) (lf 105014366961700) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 51129237020685) (lf 1335360) (lf 828752498369429540) (lf 51129237020685)) (node (lf 16912957596) (lf 1134992876326354972) (lf 16912957596) (lf 16912957596)) (node (lf 53332555767885) (lf 1008908577555513402) (lf 53332555767885) (lf 53332555767885)) (node (lf 2072701) (lf 134148203995204) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3293449) (lf 801715505026449416) (lf 2617319431)) (node (lf 1026919682161262724) (lf 79170474868752) (lf 945857082321043512) (lf 1026919682161262724)) (node (lf 59928820162635) (lf 16643981376) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852564549) (lf 981902372551442516) (lf 7852564549) (lf 7852564549))) (node (node (lf 7526974222789667537028) (lf 3408193) (lf 8707691942095406694412) (lf 7526974222789667537028)) (node (lf 92484965266054652776169490) (lf 119852807585816) (lf 108858631127110) (lf 92484965266054652776169490)) (node (lf 50033618214931) (lf 123151745286188) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194319) (lf 860277698176778252) (lf 16175194319) (lf 16175194319))) (node (node (lf 810733704834072708) (lf 3244397) (lf 9002839851673342902292) (lf 810733704834072708)) (node (lf 135801968320663) (lf 1135026961187029016) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288981) (lf 8265060178308352278580) (lf 6510288981) (lf 6510288981)) (node (lf 16712130803) (lf 93464864358442) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805813389) (lf 112161125400620) (lf 972867685371740196) (lf 10805813389)) (node (lf 581699) (lf 1116978477548601372) (lf 581699) (lf 581699)) (node (lf 121510733389981) (lf 1080977167783411776) (lf 121510733389981) (lf 121510733389981)) (node (lf 141304224719069) (lf 1098989372571549770) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1677795333) (lf 3424537) (lf 74773770567688) (lf 1677795333)) (node (lf 1035927981061849222) (lf 1080943082922999824) (lf 1098979471933440056) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 14362001492) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 9298140915524447191126) (lf 16577781927) (lf 16577781927))) (node (node (lf 11745222795) (lf 3244363) (lf 7969903243938975268876) (lf 11745222795)) (node (lf 31339638579237) (lf 100059853537304) (lf 990907372917112912) (lf 31339638579237)) (node (lf 64327403610195) (lf 123151745450028) (lf 64327403610195) (lf 64327403610195)) (node (lf 13577380161132323209296) (lf 76972794044428) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13745439023113) (lf 3449251) (lf 1062930883168305172) (lf 13745439023113)) (node (lf 66524816023577) (lf 119857237147676) (lf 66524816023577) (lf 66524816023577)) (node (lf 16644833497) (lf 918834384642506806) (lf 16644833497) (lf 16644833497)) (node (lf 113643749955258445950812216) (lf 105015709040696) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 778263) (lf 1117005968225271886) (lf 945847186716393510) (lf 778263)) (node (lf 963883583311200390) (lf 12482723884) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 778319) (lf 1117024657037197376) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 1062964968028889170) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1204359) (lf 2105473) (lf 7305541231908302716936) (lf 1204359)) (node (lf 2214797329) (lf 79170474541072) (lf 990885382684540970) (lf 2214797329)) (node (lf 5973352457) (lf 123157382692916) (lf 5973352457) (lf 5973352457)) (node (lf 876647) (lf 8855419052257054507084) (lf 876647) (lf 876647))) (node (node (lf 11476770955) (lf 3162407) (lf 1062924286098735112) (lf 11476770955)) (node (lf 59926403915789) (lf 981870486713761816) (lf 111056043720772) (lf 59926403915789)) (node (lf 131405532684431) (lf 837765192095219756) (lf 131405532684431) (lf 131405532684431)) (node (lf 1941613) (lf 105015709261880) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 3539285) (lf 738671707312914452) (lf 1204243)) (node (lf 12416622757) (lf 138546787123224) (lf 1062968266563846232) (lf 12416622757)) (node (lf 1761367) (lf 8043600166933097791534) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 105013293416468) (lf 2007157) (lf 2007157))) (node (node (lf 10537361547) (lf 1597464) (lf 7969759141945038684196) (lf 10537361547)) (node (lf 16845856939) (lf 7527091322972686172188) (lf 16845856939) (lf 16845856939)) (node (lf 9224371956382669815962) (lf 8855446061760190873654) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332443) (lf 115455096930372) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 4630683653) (lf 17248952545) (lf 738665110243147784) (lf 4630683653)) (node (lf 1400995) (lf 9664364560) (lf 945853783786258482) (lf 1400995)) (node (lf 129207314784459) (lf 113262180548666) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925283) (lf 8855401038958056620110) (lf 1925283) (lf 1925283))) (node (node (lf 81000834017446539126980612) (lf 3359031) (lf 6789167508031340363788) (lf 81000834017446539126980612)) (node (lf 1425552) (lf 16107044888) (lf 990910671452045380) (lf 1425552)) (node (lf 6510223437) (lf 981884780365135916) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007368016167116) (lf 74773166686216) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 3408225) (lf 801722102096216084) (lf 1220629)) (node (lf 65424633258023) (lf 119852807913496) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 9150404814656219037748) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205941) (lf 990896932388569124) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10478164982626875817996) (lf 1335380) (lf 90165322743844) (lf 10478164982626875817996)) (node (lf 532543) (lf 8043699236229295472668) (lf 532543) (lf 532543)) (node (lf 53332555702301) (lf 9298239979323086733370) (lf 53332555702301) (lf 53332555702301)) (node (lf 14020102025499227619436) (lf 972886383981690950) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 9597689991) (lf 3293453) (lf 9002812823478508863496) (lf 9597689991)) (node (lf 56628003266567) (lf 7600977371862391160848) (lf 1062950674377506872) (lf 56628003266567)) (node (lf 42336231399437) (lf 117661435084876) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676901) (lf 1008926169741606996) (lf 15906676901) (lf 15906676901))) (node (node (lf 918820095555379332) (lf 3522881) (lf 76971183210508) (lf 918820095555379332)) (node (lf 100617462112403) (lf 138546786959384) (lf 972886378143219782) (lf 100617462112403)) (node (lf 102158438020455122562727954) (lf 927853678659469356) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911055) (lf 105012756250636) (lf 16040911055) (lf 16040911055))) (node (node (lf 810733704834072708) (lf 3457393) (lf 990873288056537108) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 1117024657037197336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385241) (lf 8265069185507607035956) (lf 5973385241) (lf 5973385241)) (node (lf 16577880279) (lf 93465468461098) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572181645) (lf 918836589504331834) (lf 1098968476817162276) (lf 121506572181645)) (node (lf 1663171) (lf 9298122869240100470812) (lf 1663171) (lf 1663171)) (node (lf 139103322218653) (lf 119852807913536) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050845) (lf 118753631862864) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 79174032212100) (lf 3375389) (lf 7969885227341442498568) (lf 79174032212100)) (node (lf 32438747488267) (lf 8265105194513416765456) (lf 9002956965054864048184) (lf 32438747488267)) (node (lf 121509793849485) (lf 16643981396) (lf 121509793849485) (lf 121509793849485)) (node (lf 13282196226605860044900) (lf 9298239994716249522262) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13892968591) (lf 3490125) (lf 972854491232206860) (lf 13892968591)) (node (lf 64324987412517) (lf 963870381587218456) (lf 990910671452045392) (lf 64324987412517)) (node (lf 51132995624981) (lf 981902372551442476) (lf 51132995624981) (lf 51132995624981)) (node (lf 140753663541484) (lf 860280997248581652) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 31337759285257) (lf 3219847) (lf 945837292588253204) (lf 31337759285257)) (node (lf 136901614297269) (lf 138548935098396) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608357357961242) (lf 1008906378532094006) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554777) (lf 972882535221231672) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319063) (lf 1008923975214694486) (lf 9002956955159259398182) (lf 1319063)) (node (lf 5436399685) (lf 688172) (lf 5436399685) (lf 5436399685)) (node (lf 1827023) (lf 8265069198701746569292) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 122610042863704) (lf 909407) (lf 909407)))))) (node (node (node (node (node (lf 90119) (lf 2105583) (lf 1062970471157170268) (lf 90119)) (node (lf 1564827) (lf 1117012562409111587) (lf 7969822195638356869162) (lf 1564827)) (node (lf 7047094343) (lf 16912449580) (lf 7047094343) (lf 7047094343)) (node (lf 106390194929471084095471648) (lf 981896874993287244) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 1138699) (lf 3522845) (lf 945830694042075144) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 9150566924451595370512) (lf 990893080071340088) (lf 90068884532267569981440010)) (node (lf 129756131049612) (lf 131956025983066) (lf 129756131049612) (lf 129756131049612)) (node (lf 7181262891) (lf 9298239996915272777818) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389073414974177288) (lf 3490127) (lf 7969939272735994298380) (lf 10035389073414974177288)) (node (lf 64324987297813) (lf 102258876825624) (lf 1062970465587003472) (lf 64324987297813)) (node (lf 64327672078421) (lf 1117012562409111596) (lf 64327672078421) (lf 64327672078421)) (node (lf 7718199347) (lf 891817739512496148) (lf 7718199347) (lf 7718199347))) (node (node (lf 84628054144109948558278664) (lf 3506557) (lf 8707836061681529323540) (lf 84628054144109948558278664)) (node (lf 16644513974) (lf 927827290380140572) (lf 16644513974) (lf 16644513974)) (node (lf 138003542139083) (lf 8265060179407863906358) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905641107641) (lf 1062954527768805432) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1335443) (lf 8658034801) (lf 6051198663690790535176) (lf 1335443)) (node (lf 6510092321) (lf 702640711002193936) (lf 8707836073776157229098) (lf 6510092321)) (node (lf 1663051) (lf 12214337590) (lf 1663051) (lf 1663051)) (node (lf 106994141370981130044981282) (lf 9298167931624653324364) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624369291) (lf 3309867) (lf 666609716033650700) (lf 13624369291)) (node (lf 25841409253391) (lf 360472) (lf 115454224498756) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 98960341893164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824881924623630630988) (lf 129755190755423) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5570453523) (lf 3490135) (lf 8117306064141126238228) (lf 5570453523)) (node (lf 134702591025301) (lf 1008918473160097816) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1008901980485582894) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329169461) (lf 860280998322323492) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12550627467) (lf 10940022812) (lf 801730898994544676) (lf 12550627467)) (node (lf 12550840477) (lf 918820090991345692) (lf 12550840477) (lf 12550840477)) (node (lf 53332555816989) (lf 1080966172667019322) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 120952655151172) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000375941) (lf 3260675) (lf 9002749773083725561864) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 810727103401459728) (lf 972875383026942002) (lf 10773348923200854310916)) (node (lf 8043708269824413548682) (lf 13690830912) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315726437) (lf 9150566958536455831630) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787531) (lf 3277113) (lf 765688909446594572) (lf 112709673787531)) (node (lf 1966224) (lf 100059182366744) (lf 1062970465587003460) (lf 1966224)) (node (lf 7584096337) (lf 963872580610506796) (lf 7584096337) (lf 7584096337)) (node (lf 1135039063399366860) (lf 1004421473286946824) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 46732801155093) (lf 3539297) (lf 828743699860488212) (lf 46732801155093)) (node (lf 135802102669491) (lf 981902372551442456) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106603545) (lf 963869282075672628) (lf 48934106603545) (lf 48934106603545)) (node (lf 1117027414004498612) (lf 105014501179430) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 121506572230805) (lf 16644333688) (lf 1062939679261229092) (lf 121506572230805)) (node (lf 1564855) (lf 927827290783072284) (lf 1564855) (lf 1564855)) (node (lf 68725718491165) (lf 1008918473160097856) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067245805) (lf 111057050402890) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13355835527) (lf 3522833) (lf 828737105206640648) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 9150503874056812068880) (lf 909828285167910968) (lf 10847144912192639614982)) (node (lf 59928820162629) (lf 138552156323916) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274535) (lf 1117015860944044116) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154239495) (lf 3293509) (lf 1062926485121695756) (lf 3154239495)) (node (lf 133603213631667) (lf 918833285130780696) (lf 990902974870585418) (lf 133603213631667)) (node (lf 1089990970954113218) (lf 1117004865827602476) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 62129856946281) (lf 909804096918732812) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838921751) (lf 3277173) (lf 7969885233938512265236) (lf 5838921751)) (node (lf 66524279136309) (lf 98966515908636) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901657) (lf 8265105214304626065460) (lf 8120901657) (lf 8120901657)) (node (lf 9150697582724241866934) (lf 105015306485810) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270359) (lf 119857706909760) (lf 8707836070477622345764) (lf 270359)) (node (lf 5839118407) (lf 8855446047466539712540) (lf 5839118407) (lf 5839118407)) (node (lf 9298167940976811278492) (lf 981902372551442496) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445872513900345131228) (lf 134153237332048) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056383) (lf 134153237332072) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 1117015863829921888) (lf 93463857627178) (lf 1564815)) (node (lf 5973352517) (lf 11677466670) (lf 5973352517) (lf 5973352517)) (node (lf 141302345441441) (lf 1135019264605585484) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 5033271307) (lf 3490079) (lf 1062924286098538504) (lf 5033271307)) (node (lf 1053944579064422562) (lf 85764859985944) (lf 1098979471933636664) (lf 1053944579064422562)) (node (lf 1695823) (lf 136354475212896) (lf 1695823) (lf 1695823)) (node (lf 15906726059) (lf 9298276029010826690656) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956877) (lf 3162451) (lf 8707836057283482812428) (lf 9731956877)) (node (lf 134702591025331) (lf 113254932676632) (lf 1099008059235991632) (lf 134702591025331)) (node (lf 64327403610133) (lf 1135030259721961516) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662515) (lf 105013293219860) (lf 16443662515) (lf 16443662515))) (node (node (lf 84628054252200188107194376) (lf 3408255) (lf 9003001981259928535060) (lf 84628054252200188107194376)) (node (lf 67623924949035) (lf 1116978477548273692) (lf 67623924949035) (lf 67623924949035)) (node (lf 120410684874907) (lf 9298086854736732602422) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812229816) (lf 111063492804676) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1409359877) (lf 8657969217) (lf 7748299118475156291592) (lf 1409359877)) (node (lf 123156108116112) (lf 8264843985735028801552) (lf 7969822200036403380274) (lf 123156108116112)) (node (lf 99739700883462732043010058) (lf 119858981978166) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876163) (lf 963883575726997582) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888523) (lf 3359023) (lf 738667309266403340) (lf 24740957888523)) (node (lf 11745452199) (lf 524312) (lf 129749620490308) (lf 11745452199)) (node (lf 44535523155985) (lf 1008905279020367916) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091627) (lf 105012487815176) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161191059) (lf 3490139) (lf 747678906567671828) (lf 14161191059)) (node (lf 134702322458773) (lf 113255335444504) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 9150566940944269787182) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434676543674628493180980) (lf 90166329376804) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1286173) (lf 548908) (lf 828752495953510436) (lf 1286173)) (node (lf 12483723420) (lf 1008892084880932892) (lf 12483723420) (lf 12483723420)) (node (lf 68725718605901) (lf 9298077849736501100602) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250171) (lf 129755190755396) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1105927) (lf 3326211) (lf 765686708812726280) (lf 1105927)) (node (lf 125356406513826) (lf 819734302656217104) (lf 891813885987291192) (lf 125356406513826)) (node (lf 1679437) (lf 14630469696) (lf 1679437) (lf 1679437)) (node (lf 7852630117) (lf 9298167932724164952142) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479126669) (lf 3506491) (lf 828739302619283468) (lf 112710479126669)) (node (lf 63225878454323) (lf 113254932512792) (lf 1099008059235991620) (lf 63225878454323)) (node (lf 101553901350691461298487312) (lf 5637668908) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7449731119) (lf 122604674154504) (lf 7449731119) (lf 7449731119))) (node (node (lf 83418980840616371454885892) (lf 3211625) (lf 7969822183543728963604) (lf 83418980840616371454885892)) (node (lf 100617327796375) (lf 1008926169741606936) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901719) (lf 7600977391653600460852) (lf 8120901719) (lf 8120901719)) (node (lf 8121147479) (lf 93464864260138) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223348365) (lf 102259078152236) (lf 891802893152731172) (lf 88521223348365)) (node (lf 11806492703664705568800) (lf 9298086840443081441308) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139103322218715) (lf 113255335444544) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599021) (lf 111057654505546) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 7305658333200028598407) (lf 3326229) (lf 945830694041976840) (lf 7305658333200028598407)) (node (lf 819750800901554310) (lf 963849490866536464) (lf 990893079265935416) (lf 819750800901554310)) (node (lf 59928820162573) (lf 123159127523406) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911047) (lf 8265123247394833252438) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956871) (lf 3490121) (lf 891789699013197836) (lf 9731956871)) (node (lf 8929061900174174208146) (lf 1008905279020367896) (lf 990902975675990090) (lf 8929061900174174208146)) (node (lf 8929206034056095482002) (lf 1135020364117164076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242088) (lf 972882532268441612) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14429642887) (lf 3375481) (lf 972858889278717972) (lf 14429642887)) (node (lf 35737953542169) (lf 113260167282716) (lf 35737953542169) (lf 35737953542169)) (node (lf 136354476007638) (lf 9298167918430513791028) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528306077753) (lf 97863514972210) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221199) (lf 963883580894396494) (lf 1098968476817358884) (lf 221199)) (node (lf 118211393151111) (lf 11677319212) (lf 118211393151111) (lf 118211393151111)) (node (lf 794719) (lf 1080987063388209216) (lf 794719) (lf 794719)) (node (lf 1056863) (lf 990907373118521426) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1335429) (lf 1958079) (lf 6272523563778688778248) (lf 1335429)) (node (lf 2214830097) (lf 810727101253746704) (lf 891806190077001770) (lf 2214830097)) (node (lf 5973254153) (lf 12080119860) (lf 5973254153) (lf 5973254153)) (node (lf 1153045214564941984) (lf 9150548943038434689100) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 5033517067) (lf 3260709) (lf 972852293282758664) (lf 5033517067)) (node (lf 24741897609229) (lf 918820090991050776) (lf 108858631045188) (lf 24741897609229)) (node (lf 131405532717255) (lf 138555109113976) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250155) (lf 105014367084580) (lf 16846250155) (lf 16846250155))) (node (node (lf 10805715085) (lf 3342675) (lf 1062926485121990668) (lf 10805715085)) (node (lf 99517816152213) (lf 123151745286168) (lf 1098993765584797778) (lf 99517816152213)) (node (lf 64327135043605) (lf 819750793988456494) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 972882532805312532) (lf 16846315699) (lf 16846315699))) (node (node (lf 6107144219) (lf 927831143100301328) (lf 765702101170208804) (lf 6107144219)) (node (lf 12550824091) (lf 7527055294175667142684) (lf 12550824091) (lf 12550824091)) (node (lf 8191345281055680184474) (lf 8265123229802647207990) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 6375997508) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2483134469) (lf 17249050849) (lf 6272631650169745866760) (lf 2483134469)) (node (lf 417827) (lf 9664200720) (lf 891810588123512882) (lf 417827)) (node (lf 120410416455883) (lf 138550679928886) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892547) (lf 1135020364117213262) (lf 1892547) (lf 1892547))) (node (node (lf 42334217805837) (lf 3227955) (lf 738667311682322444) (lf 42334217805837)) (node (lf 16040452263) (lf 14362001432) (lf 115455700910148) (lf 16040452263)) (node (lf 62128917192783) (lf 918834384642424876) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823949) (lf 891787499385962504) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161240211) (lf 3293533) (lf 8117333085738890510356) (lf 14161240211)) (node (lf 31339772796951) (lf 1117005965339246616) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061571270) (lf 7896026217641687826484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576181) (lf 90166329475108) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10477894764999764770828) (lf 1597504) (lf 8707691955289546227748) (lf 10477894764999764770828)) (node (lf 138550948823196) (lf 7600977378459460927516) (lf 138550948823196) (lf 138550948823196)) (node (lf 68725987057749) (lf 9150566947541339553850) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732084845) (lf 108858027147334) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 801715505831755784) (lf 2617368583)) (node (lf 1368103) (lf 981863889644290064) (lf 972878680487919672) (lf 1368103)) (node (lf 44535388921869) (lf 16912449600) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852564517) (lf 1008923970718318676) (lf 7852564517) (lf 7852564517))) (node (node (lf 918813498284261508) (lf 3440961) (lf 9002839847275296391180) (lf 918813498284261508)) (node (lf 92487031301390908245950482) (lf 123151745122328) (lf 1062958370958999622) (lf 92487031301390908245950482)) (node (lf 102158438020456222141603906) (lf 131948912050220) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194287) (lf 860280996711710732) (lf 16175194287) (lf 16175194287))) (node (node (lf 85771907383428) (lf 3342701) (lf 81369229721620) (lf 85771907383428)) (node (lf 7010591510958326464662) (lf 1080987063388209176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 8855355988668131672116) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 972882534281707562) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506840682637) (lf 113260637044780) (lf 990882084149657636) (lf 121506840682637)) (node (lf 614467) (lf 1134992876326518812) (lf 614467) (lf 614467)) (node (lf 139103053766813) (lf 1117005965339246656) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050869) (lf 115461539381328) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1677860873) (lf 3473689) (lf 1062924286098440200) (lf 1677860873)) (node (lf 8486322024707295297670) (lf 1116971880478834704) (lf 7969939296925250109496) (lf 8486322024707295297670)) (node (lf 59929625468941) (lf 14630469716) (lf 59929625468941) (lf 59929625468941)) (node (lf 15503777959) (lf 8855446079352376918102) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892706443) (lf 3293515) (lf 8117477196528920117260) (lf 13892706443)) (node (lf 31339638579221) (lf 918834384642424856) (lf 115455700910160) (lf 31339638579221)) (node (lf 48933972369429) (lf 131948912214060) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577380161132188991568) (lf 1062926485121916940) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 31337759301653) (lf 3506553) (lf 1098959680724140052) (lf 31337759301653)) (node (lf 11511308769138242404404) (lf 123155772080156) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1794139) (lf 927841584031465526) (lf 1794139) (lf 1794139)) (node (lf 113643491687329514818043960) (lf 891813887665029176) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 778255) (lf 1135020366734786638) (lf 1098969576328691750) (lf 778255)) (node (lf 1035941177349128326) (lf 524332) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1843423) (lf 1135039055815114816) (lf 1843423) (lf 1843423)) (node (lf 1007711) (lf 990910678095855704) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1335431) (lf 8658067577) (lf 630578719991365640) (lf 1335431)) (node (lf 4362346521) (lf 963849490866044944) (lf 93465468338218) (lf 4362346521)) (node (lf 7047094281) (lf 131953475846196) (lf 7047094281) (lf 7047094281)) (node (lf 942183) (lf 9150566957436944203852) (lf 942183) (lf 942183))) (node (node (lf 13624254603) (lf 3211559) (lf 1098953083654569992) (lf 13624254603)) (node (lf 1351104630041640972) (lf 1008892084880637976) (lf 972888576092618820) (lf 1351104630041640972)) (node (lf 1071978770998051014) (lf 95661806960684) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727060930637) (lf 12818571332) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1812111379) (lf 3359063) (lf 7305649324896429572116) (lf 1812111379)) (node (lf 12416622741) (lf 927853678659469336) (lf 9003074076237361938520) (lf 12416622741)) (node (lf 103367511432038939215151126) (lf 8264961095818015064110) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867109) (lf 81370840555540) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12550643867) (lf 117658683621400) (lf 765702103586127908) (lf 12550643867)) (node (lf 16845856923) (lf 8264961085922410414108) (lf 16845856923) (lf 16845856923)) (node (lf 1810525) (lf 9298167919530025418806) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 118760074313796) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630814725) (lf 1157563659344281824) (lf 7305649318299359805448) (lf 4630814725)) (node (lf 1466531) (lf 123154966773776) (lf 972875381953134642) (lf 1466531)) (node (lf 129206375243915) (lf 119859250413626) (lf 129206375243915) (lf 129206375243915)) (node (lf 1990851) (lf 9150548944137946316878) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017453136398098442) (lf 3424567) (lf 765688907030675468) (lf 81000834017453136398098442)) (node (lf 1966254) (lf 16643981336) (lf 118754235842628) (lf 1966254)) (node (lf 7583965261) (lf 1008906378532012076) (lf 7583965261) (lf 7583965261)) (node (lf 1135039063399416036) (lf 122604673957896) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 15944596496403) (lf 3440993) (lf 7305712375291212873748) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 123151745450008) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 837768492375031860) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 105014367158308) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10478164980977407000588) (lf 14362632278) (lf 945846087204765732) (lf 10478164980977407000588)) (node (lf 516155) (lf 8265060165114212745244) (lf 516155) (lf 516155)) (node (lf 68725987057693) (lf 927853678659469376) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619420) (lf 108864469794886) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 10134560903) (lf 3326221) (lf 828737102790721544) (lf 10134560903)) (node (lf 56628540137479) (lf 918813494458548240) (lf 1098979471933341752) (lf 56628540137479)) (node (lf 59929625469003) (lf 119860458373196) (lf 59929625469003) (lf 59929625469003)) (node (lf 16443547813) (lf 1080983764853276756) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3547567) (lf 945832893065232396) (lf 1171471)) (node (lf 133602945179827) (lf 95661806960664) (lf 8707836089169320017990) (lf 133602945179827)) (node (lf 102158438020456222074355730) (lf 112155823800364) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911023) (lf 76972189843468) (lf 16040911023) (lf 16040911023))) (node (node (lf 98966516703364) (lf 3482023) (lf 81370840334356) (lf 98966516703364)) (node (lf 9076653868811560468630) (lf 1135039055815114776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 8855364995867386429492) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577880247) (lf 1098983323848310826) (lf 16577880247) (lf 16577880247))) (node (node (lf 14832345237) (lf 927843788759089210) (lf 7969939285930133831716) (lf 14832345237)) (node (lf 1728707) (lf 8265123215508996046876) (lf 1728707) (lf 1728707)) (node (lf 139103053652125) (lf 123151745450048) (lf 139103053652125) (lf 139103053652125)) (node (lf 139104664527069) (lf 120959097602128) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 79174032212100) (lf 3391773) (lf 891787499989942280) (lf 79174032212100)) (node (lf 58827831894059) (lf 9150548910053085855760) (lf 8117540271112959230008) (lf 58827831894059)) (node (lf 130305886871693) (lf 16912449620) (lf 130305886871693) (lf 130305886871693)) (node (lf 1925227) (lf 8855446081551400173658) (lf 1925227) (lf 1925227))) (node (node (lf 7600842263877932630150) (lf 3359055) (lf 990868890010124300) (lf 7600842263877932630150)) (node (lf 64324987412501) (lf 1008906378532012056) (lf 118754235842640) (lf 64324987412501)) (node (lf 64327135158341) (lf 1008923970718318636) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990771) (lf 860285395295158292) (lf 1990771) (lf 1990771))) (node (node (lf 48929945329673) (lf 3375485) (lf 8707809040083765051412) (lf 48929945329673)) (node (lf 12416630964) (lf 810733698323677212) (lf 12416630964) (lf 12416630964)) (node (lf 104576584825608357357895706) (lf 1080963973643763766) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554745) (lf 1004421476508172344) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1319055) (lf 1117010366271782998) (lf 801734197529428010) (lf 1319055)) (node (lf 5973270597) (lf 14362001452) (lf 5973270597) (lf 5973270597)) (node (lf 1843297) (lf 8855365009061525962828) (lf 1843297) (lf 1843297)) (node (lf 909375) (lf 1062968272133914712) (lf 909375) (lf 909375)))))) (node (node (node (node (node (lf 155655) (lf 2105535) (lf 1062970465587028060) (lf 155655)) (node (lf 1826971) (lf 1117012565295038554) (lf 828755796904312874) (lf 1826971)) (node (lf 5436399625) (lf 98967723868206) (lf 5436399625) (lf 5436399625)) (node (lf 106390194929471083827036192) (lf 1008918473160163404) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 1006739467) (lf 3359007) (lf 972852292208951304) (lf 1006739467)) (node (lf 102816082649227) (lf 8855446040869469945872) (lf 8707854095871248138296) (lf 102816082649227)) (node (lf 1062970472097464460) (lf 136354072559706) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040960235) (lf 9298276025712291807322) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389081661512728588) (lf 3178833) (lf 9002956940865608237068) (lf 10035389081661512728588)) (node (lf 12416622771) (lf 1008908577555300376) (lf 1098999263142838352) (lf 12416622771)) (node (lf 51133264076821) (lf 1135026961187029036) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577896691) (lf 891794096455729172) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252200188107210772) (lf 3539325) (lf 9002983966861419020308) (lf 84628054252200188107210772)) (node (lf 16644513972) (lf 85767544471580) (lf 16644513972) (lf 16644513972)) (node (lf 121510733373595) (lf 8855355989767643299894) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956054201) (lf 108864469516356) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 7158066364012550996100) (lf 8658034785) (lf 6567707497755597504520) (lf 7158066364012550996100)) (node (lf 10805813393) (lf 7526974222785304559632) (lf 1062942977796407338) (lf 10805813393)) (node (lf 50033081294923) (lf 112162400469046) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892581) (lf 9150666036628746534988) (lf 1892581) (lf 1892581))) (node (node (lf 13624500363) (lf 3391789) (lf 7969660049559096819724) (lf 13624500363)) (node (lf 61026049810471) (lf 12080021528) (lf 118753162035268) (lf 61026049810471)) (node (lf 5436465229) (lf 918833285130780716) (lf 5436465229) (lf 5436465229)) (node (lf 110016824881924623630630956) (lf 860268901815189512) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10134659219) (lf 3539287) (lf 738671709728833556) (lf 10134659219)) (node (lf 12148056213) (lf 1080976068271767576) (lf 12148056213) (lf 12148056213)) (node (lf 135804250415303) (lf 1135002771931004974) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434676557187077582389300) (lf 860285396368900132) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14698111115) (lf 85766403620892) (lf 7969795170742057713700) (lf 14698111115)) (node (lf 16980074677) (lf 927827290380304412) (lf 16980074677) (lf 16980074677)) (node (lf 51133398294605) (lf 7896125300132025040954) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846315739) (lf 12818645060) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 747672310303211528) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 7896017190651223769104) (lf 8707836078174203740210) (lf 10773348927598900822020)) (node (lf 8634004080183119200394) (lf 13825065024) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852597349) (lf 9298140911126400680014) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093899) (lf 3359035) (lf 801717704855011340) (lf 112710479093899)) (node (lf 1466419) (lf 102258474057752) (lf 1098999263142838340) (lf 1466419)) (node (lf 6510223377) (lf 1008908577555300396) (lf 6510223377) (lf 6510223377)) (node (lf 1957999) (lf 990896930509520904) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 3162467) (lf 7453313349478921994260) (lf 46732801187861)) (node (lf 101717107859607) (lf 1008923970718318616) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 1008905279020466228) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513980596) (lf 91265841102886) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537361549) (lf 16644595832) (lf 1098968476817063972) (lf 10537361549)) (node (lf 1564847) (lf 7896134290838605381660) (lf 1564847) (lf 1564847)) (node (lf 105181121531399715726983244) (lf 1080976068271767616) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139105067245789) (lf 945866978798223434) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11208417415) (lf 3178773) (lf 8707691939896383438856) (lf 11208417415)) (node (lf 100617059360903) (lf 7896134284241535614992) (lf 8707773031077955321912) (lf 100617059360903)) (node (lf 44535388872717) (lf 13825114190) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927719) (lf 1135030259721961556) (lf 7449927719) (lf 7449927719))) (node (node (lf 5301723143) (lf 3342661) (lf 1098955282677530636) (lf 5301723143)) (node (lf 6863008549520194945170) (lf 927840484519739416) (lf 111057654382666) (lf 6863008549520194945170)) (node (lf 981902380672499858) (lf 1135019264605519916) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129856946257) (lf 105012756348940) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159251) (lf 3309941) (lf 8707754996888236507156) (lf 12282159251)) (node (lf 35737953558553) (lf 100066027552796) (lf 35737953558553) (lf 35737953558553)) (node (lf 136904298930391) (lf 8265123228703135580212) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 97862910869554) (lf 2039929) (lf 2039929))) (node (node (lf 270351) (lf 1008918477656555596) (lf 9002983975657512042532) (lf 270351)) (node (lf 47834057990151) (lf 9150593952646429409308) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135028616763637916) (lf 1008923970718318656) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056891) (lf 134148203995216) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1106053) (lf 2023663) (lf 134148204068959) (lf 1106053)) (node (lf 8191210140627507527822) (lf 1135030262339436640) (lf 972870983906525226) (lf 8191210140627507527822)) (node (lf 7047094341) (lf 112161863598126) (lf 7047094341) (lf 7047094341)) (node (lf 1153045214564942040) (lf 8043744298613848326220) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 2885804043) (lf 3178789) (lf 1098953083654373384) (lf 2885804043)) (node (lf 1053937981793255562) (lf 810733698323546136) (lf 9003074058645175894072) (lf 1053937981793255562)) (node (lf 44535523139599) (lf 138553498501216) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943819) (lf 105012488036360) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956873) (lf 3227987) (lf 9002983962463372509196) (lf 9731956873)) (node (lf 12148170917) (lf 5637668888) (lf 8707836095766389784658) (lf 12148170917)) (node (lf 64327672045637) (lf 1135043453861691436) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 81370236452884) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 3506559) (lf 1062930883168501780) (lf 1269787)) (node (lf 11585104751532957909018) (lf 1134992876326191132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138003407855771) (lf 981884780365381686) (lf 138003407855771) (lf 138003407855771)) (node (lf 1121531563521802424) (lf 111057050353732) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 2483101701) (lf 8657838145) (lf 666607518621007880) (lf 2483101701)) (node (lf 303139) (lf 9664036880) (lf 97861904138290) (lf 303139)) (node (lf 99740291179273090748661770) (lf 123157516910646) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1876131) (lf 981897974504915022) (lf 1876131) (lf 1876131))) (node (node (lf 24740957921293) (lf 3408175) (lf 7305649320498383061004) (lf 24740957921293)) (node (lf 11745452175) (lf 13690830872) (lf 134148203872324) (lf 11745452175)) (node (lf 6510223439) (lf 1135006070465789996) (lf 6510223439) (lf 6510223439)) (node (lf 132507057873101) (lf 74773166587912) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013723795) (lf 3539291) (lf 7748380189865518874644) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 963883575726948376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 819754092523339828) (lf 118211661586583) (lf 118211661586583)) (node (lf 112434676557187076642734132) (lf 891817740586237988) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 15944730714125) (lf 11678277678) (lf 828752496758816804) (lf 15944730714125)) (node (lf 16912957620) (lf 1080949679992602652) (lf 16912957620) (lf 16912957620)) (node (lf 51133398229021) (lf 8265069188806141919290) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846119099) (lf 129749620613188) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1006706695) (lf 3178761) (lf 765686710423339016) (lf 1006706695)) (node (lf 125355399856260) (lf 9150404794865009737744) (lf 909828284765208632) (lf 125355399856260)) (node (lf 44535388921925) (lf 15033172032) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693637) (lf 9150666037728258162766) (lf 7315693637) (lf 7315693637))) (node (node (lf 112710479093893) (lf 3350935) (lf 7969822179145682452492) (lf 112710479093893)) (node (lf 32439284424723) (lf 5637505048) (lf 909835983359918150) (lf 32439284424723)) (node (lf 1728595) (lf 117653516058668) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 1062954524547579912) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626131) (lf 3342697) (lf 8117396136133673811988) (lf 99516339626131)) (node (lf 135801968418983) (lf 1080983764853276696) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401625) (lf 7896125296833490157620) (lf 5973401625) (lf 5973401625)) (node (lf 8121147447) (lf 891817740988891178) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805813397) (lf 10939269164) (lf 8707755005684329529380) (lf 10805813397)) (node (lf 1441222253865320480) (lf 981870486714220572) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 123709890977949) (lf 963883575726948416) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599005) (lf 1062960575552520266) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1122313) (lf 3375385) (lf 972852292208853000) (lf 1122313)) (node (lf 1035927981531652258) (lf 981863889644453904) (lf 101162049732664) (lf 1035927981531652258)) (node (lf 59929625468997) (lf 131955220676686) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911015) (lf 8855419057754612645974) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745239183) (lf 3162443) (lf 8707754992490189996044) (lf 11745239183)) (node (lf 8929061901273685835922) (lf 1080962874132037656) (lf 8707854105766852788298) (lf 8929061901273685835922)) (node (lf 51133264076883) (lf 117653516222508) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577312605488510992464) (lf 990896930777956364) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14429905047) (lf 3408249) (lf 990873288056635412) (lf 14429905047)) (node (lf 66524816023605) (lf 10469670940) (lf 66524816023605) (lf 66524816023605)) (node (lf 16644776150) (lf 837769591886659638) (lf 16644776150) (lf 16644776150)) (node (lf 66527500640313) (lf 1062954527366152242) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 778267) (lf 963883583041880142) (lf 9003074047650059616292) (lf 778267)) (node (lf 127008023044231) (lf 12080021548) (lf 127008023044231) (lf 127008023044231)) (node (lf 778331) (lf 1117015860944044096) (lf 778331) (lf 778331)) (node (lf 1056831) (lf 115461539561554) (lf 1056831) (lf 1056831))))) (node (node (node (node (lf 1597573) (lf 1827007) (lf 6789032397843495747592) (lf 1597573)) (node (lf 4362346525) (lf 819734300642705424) (lf 891806191687614506) (lf 4362346525)) (node (lf 7046995977) (lf 112162266251316) (lf 7046995977) (lf 7046995977)) (node (lf 1153045214564909216) (lf 9298122895628379537484) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 9597722763) (lf 3309861) (lf 8707836055084459556872) (lf 9597722763)) (node (lf 59926403964965) (lf 927827290380009496) (lf 1062958370958917700) (lf 59926403964965)) (node (lf 113813078204559) (lf 810743593928343596) (lf 113813078204559) (lf 113813078204559)) (node (lf 15772246187) (lf 105014769737770) (lf 15772246187) (lf 15772246187))) (node (node (lf 10805715081) (lf 3375445) (lf 9003074034455920082956) (lf 10805715081)) (node (lf 134702322573477) (lf 131948912050200) (lf 9003074072938827055186) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 7527091332868290822190) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16309182643) (lf 972858889748545556) (lf 16309182643) (lf 16309182643))) (node (node (lf 6107389979) (lf 1008895936393117712) (lf 7305676355290286866468) (lf 6107389979)) (node (lf 16845856947) (lf 810733699129049116) (lf 16845856947) (lf 16845856947)) (node (lf 9224371956933029675162) (lf 8855419040162426601526) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 14965932100) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630618117) (lf 17249018097) (lf 6567779555349635563528) (lf 4630618117)) (node (lf 1351843) (lf 112159850332176) (lf 891810589734125618) (lf 1351843)) (node (lf 129206509478091) (lf 12482773050) (lf 129206509478091) (lf 129206509478091)) (node (lf 1892515) (lf 8043744299713359953998) (lf 1892515) (lf 1892515))) (node (node (lf 80999653353768227677749252) (lf 3309875) (lf 8707601870102859120652) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 14630469656) (lf 1062964968028782660) (lf 8781505959233624260750)) (node (lf 53331750412305) (lf 100061195714604) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091597) (lf 74772159913992) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161436819) (lf 3318163) (lf 8707628896098669903892) (lf 14161436819)) (node (lf 65424767508531) (lf 1135020364117164056) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571222) (lf 8264961099116549947444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104933028069) (lf 945860936114782244) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85837127537679366701088780) (lf 13691543628) (lf 9002839860469435924516) (lf 85837127537679366701088780)) (node (lf 16912908444) (lf 918820091528314908) (lf 16912908444) (lf 16912908444)) (node (lf 53332555767837) (lf 8855446063959214129210) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558125) (lf 122608834707526) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 801715507442368520) (lf 2617434119)) (node (lf 30239724199943) (lf 1008885487811166224) (lf 990893079265837112) (lf 30239724199943)) (node (lf 51132458688581) (lf 113263388508236) (lf 51132458688581) (lf 51132458688581)) (node (lf 6778560549) (lf 1080981565829988436) (lf 6778560549) (lf 6778560549))) (node (node (lf 918820095555379338) (lf 3473729) (lf 891789696731480076) (lf 918820095555379338)) (node (lf 92487031319405306755432466) (lf 131948911886360) (lf 1098987168514834502) (lf 92487031319405306755432466)) (node (lf 102157552558725185994768402) (lf 136347495432236) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943823) (lf 860285394758287372) (lf 16040943823) (lf 16040943823))) (node (node (lf 98966516703378) (lf 3285391) (lf 945837291111743508) (lf 98966516703378)) (node (lf 9076653869361651925158) (lf 1117015860944044056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332377) (lf 9298077846437966217268) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130775) (lf 990896932791222314) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832378013) (lf 1008905283517022260) (lf 90166933454884) (lf 14832378013)) (node (lf 680003) (lf 8043744272225569259548) (lf 680003) (lf 680003)) (node (lf 139103322218701) (lf 1135020364117164096) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224653533) (lf 115455096930384) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 9739988966106397196292) (lf 3490073) (lf 1098953083654275080) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1134986279256752144) (lf 8117513249515194957880) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 15033172052) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1108016365720617126) (lf 9150593984532266614870) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11745222791) (lf 3342667) (lf 8707773006888699510796) (lf 11745222791)) (node (lf 64325255864371) (lf 927841584031383576) (lf 1062964968028782672) (lf 64325255864371)) (node (lf 51132995625029) (lf 136347495596076) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194349) (lf 1098983321835044876) (lf 16175194349) (lf 16175194349))) (node (node (lf 31337759301641) (lf 3539321) (lf 7969939277134040809492) (lf 31337759301641)) (node (lf 11511308765289750364184) (lf 131951865233436) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 51133398278219) (lf 100061195796534) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 105015709139000) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614215221262) (lf 123156241842260) (lf 91266445082662) (lf 86441664369572614215221262)) (node (lf 1035945575395639430) (lf 13690830892) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1827035) (lf 927853679062138956) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 118760074444888) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1597575) (lf 8658067569) (lf 7969624018563054534664) (lf 1597575)) (node (lf 6509830169) (lf 1008885487810838544) (lf 1062942977796210730) (lf 6509830169)) (node (lf 7047159817) (lf 136351522422836) (lf 7047159817) (lf 7047159817)) (node (lf 942187) (lf 9298140910026889052236) (lf 942187) (lf 942187))) (node (node (lf 11476787339) (lf 3162411) (lf 9003074032256896827400) (lf 11476787339)) (node (lf 1351139264859291684) (lf 1080949679992307736) (lf 990902974870536260) (lf 1351139264859291684)) (node (lf 999912930287337614) (lf 1135002771930857516) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727060930605) (lf 115461539487826) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3422724115) (lf 3408215) (lf 738671708118220820) (lf 3422724115)) (node (lf 16443187381) (lf 112155823800344) (lf 1062970465587101788) (lf 16443187381)) (node (lf 103367511432038939215052822) (lf 9297978763947629002798) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867093) (lf 1062954525352886292) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698127515) (lf 117660831105048) (lf 6789203550022498926628) (lf 14698127515)) (node (lf 138001260109995) (lf 8855256896282189807644) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555817045) (lf 9150666024534118629430) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599027) (lf 118753631862852) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9463472261) (lf 3162371) (lf 738665111048454152) (lf 9463472261)) (node (lf 1351717) (lf 136349106503696) (lf 990889780731052082) (lf 1351717)) (node (lf 129207314800843) (lf 123157785346106) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990819) (lf 9298122896727891165262) (lf 1990819) (lf 1990819))) (node (node (lf 81000834017453136196747268) (lf 3506487) (lf 7305676342096147333132) (lf 81000834017453136196747268)) (node (lf 16107552912) (lf 16912449560) (lf 1062968266563715140) (lf 16107552912)) (node (lf 5436448785) (lf 1116992771199516716) (lf 5436448785) (lf 5436448785)) (node (lf 1080994218402152652) (lf 945830694914506760) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 29139004497941) (lf 3473761) (lf 801722102901522452) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 131948912214040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287348821) (lf 918833285130879028) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135043461982863588) (lf 1062954526426628132) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10478164982626875768844) (lf 14631067738) (lf 972867685371641892) (lf 10478164982626875768844)) (node (lf 516151) (lf 8855355975473992138780) (lf 516151) (lf 516151)) (node (lf 68725718556749) (lf 112155823800384) (lf 68725718556749) (lf 68725718556749)) (node (lf 14020102025499227553884) (lf 108858631249990) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 11208302727) (lf 3375377) (lf 7305739390291907379208) (lf 11208302727)) (node (lf 10846928735012479320070) (lf 8043699229632225706000) (lf 891813886658396216) (lf 10846928735012479320070)) (node (lf 51132458688525) (lf 123158993305676) (lf 51132458688525) (lf 51132458688525)) (node (lf 134156258156708) (lf 1117012562409111636) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 3154255887) (lf 3178821) (lf 972854491232108556) (lf 3154255887)) (node (lf 102816485367955) (lf 1008901980485435416) (lf 1062958370959196230) (lf 102816485367955)) (node (lf 133605361377491) (lf 963882476215304236) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040714415) (lf 891817738975625228) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 3506545) (lf 1062930883168206868) (lf 1237015)) (node (lf 1515577) (lf 1135043453861691416) (lf 1515577) (lf 1515577)) (node (lf 8120967257) (lf 963869282075836468) (lf 8120967257) (lf 8120967257)) (node (lf 16577781975) (lf 105015306387506) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832345229) (lf 1008908582051905594) (lf 8117513238520078680100) (lf 14832345229)) (node (lf 5704884293) (lf 8855419025868775440412) (lf 5704884293) (lf 5704884293)) (node (lf 1135030266232520908) (lf 131948912214080) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16980549869) (lf 120952655151184) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 9195012228) (lf 3440925) (lf 8707754990291166740488) (lf 9195012228)) (node (lf 90068884532267570048622626) (lf 9298122862643030704144) (lf 972878681561825336) (lf 90068884532267570048622626)) (node (lf 130306960629901) (lf 123159664394326) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449976939) (lf 9150593986731289870426) (lf 7449976939) (lf 7449976939))) (node (node (lf 1187857) (lf 3408207) (lf 76972793921548) (lf 1187857)) (node (lf 31339638464533) (lf 1080963973643681816) (lf 1062968266563715152) (lf 31339638464533)) (node (lf 46734814781461) (lf 1117010363385823276) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679251) (lf 860288693830090772) (lf 7852679251) (lf 7852679251))) (node (node (lf 48932092846101) (lf 3391869) (lf 9002956945263654748180) (lf 48932092846101)) (node (lf 136351858475188) (lf 819740897712635932) (lf 136351858475188) (lf 136351858475188)) (node (lf 121510733439179) (lf 1116992771199598646) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775325369) (lf 990896933730746424) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1564833) (lf 1008926174237950042) (lf 8707664936990316838954) (lf 1564833)) (node (lf 7047012421) (lf 15033172012) (lf 7047012421) (lf 7047012421)) (node (lf 53332555800657) (lf 9150512914241415659596) (lf 53332555800657) (lf 53332555800657)) (node (lf 115457138689183988937637950) (lf 1098997069152944216) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 548871) (lf 2056439) (lf 1098999268176199772) (lf 548871)) (node (lf 1237135) (lf 1117012562409111619) (lf 8707691958588081111082) (lf 1237135)) (node (lf 7047159879) (lf 100067235512366) (lf 7047159879) (lf 7047159879)) (node (lf 141302345474265) (lf 1080976068271833164) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1812045835) (lf 3408159) (lf 990866690986868744) (lf 1812045835)) (node (lf 129205167055019) (lf 9298167898639304491024) (lf 9003002001051137835064) (lf 129205167055019)) (node (lf 1062970472097464460) (lf 138553095848026) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16846266603) (lf 9150666047623862812768) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389081661512728584) (lf 3211601) (lf 8117540246923703418892) (lf 10035389081661512728584)) (node (lf 101716973740197) (lf 1080966172666970136) (lf 129749620686928) (lf 101716973740197)) (node (lf 64327403610181) (lf 1080987063388209196) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846332147) (lf 909832138022010900) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252196339615170568) (lf 3359103) (lf 990873288862040084) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 981870486713892892) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 9150503894947532996662) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410315284696) (lf 108858027065412) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 1089541) (lf 8658034753) (lf 666607516205088776) (lf 1089541)) (node (lf 15100813469) (lf 702640712344371216) (lf 9003074050948594499626) (lf 15100813469)) (node (lf 58829979623499) (lf 113261912113206) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925349) (lf 9298239989218691383372) (lf 1925349) (lf 1925349))) (node (node (lf 7453250302387237781643) (lf 3457325) (lf 8707529812508821061644) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 12214255640) (lf 120952453726276) (lf 11142328850567594852366)) (node (lf 53331750412365) (lf 98961684070444) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016382146554406048989228) (lf 860277697908342792) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10403094675) (lf 3359067) (lf 8707601874500905631764) (lf 10403094675)) (node (lf 16443154597) (lf 1117004865827602456) (lf 16443154597) (lf 16443154597)) (node (lf 119311441649815) (lf 981880382318870574) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434676557187077582258228) (lf 860288694903832612) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14698373275) (lf 1008895937198424092) (lf 801730900605157412) (lf 14698373275)) (node (lf 16980074653) (lf 85767544635420) (lf 16980074653) (lf 16980074653)) (node (lf 68725718605909) (lf 8265060181606887161914) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315707) (lf 6980100164) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11074183301) (lf 3293443) (lf 6789167505832317108232) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 8264952072126085890064) (lf 9002983983354093436978) (lf 88255274414894044026257412)) (node (lf 8634058123378647646346) (lf 688192) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7047258181) (lf 8855446074954330406990) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321394720901) (lf 3391803) (lf 8707664920497642422284) (lf 86321394720901)) (node (lf 32439284441139) (lf 4295327768) (lf 129749620686916) (lf 32439284441139)) (node (lf 7583965201) (lf 112155286831148) (lf 7583965201) (lf 7583965201)) (node (lf 7584211023) (lf 105012488110088) (lf 7584211023) (lf 7584211023))) (node (node (lf 83417800140907063963435012) (lf 3342691) (lf 828743700665794580) (lf 83417800140907063963435012)) (node (lf 135802102669479) (lf 1080981565829988376) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769431) (lf 1080962874132135988) (lf 66526963769431) (lf 66526963769431)) (node (lf 1135043461982748852) (lf 105014501376038) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 121506572230797) (lf 16912769148) (lf 891802891542118436) (lf 121506572230797)) (node (lf 1441187619047669792) (lf 8265069172313467502620) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 105180088500219139439820828) (lf 1117004865827602496) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599029) (lf 972888583004946506) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13355901063) (lf 3277077) (lf 891787497708224520) (lf 13355901063)) (node (lf 127005875364007) (lf 8043708236831480463376) (lf 945857082321141816) (lf 127005875364007)) (node (lf 59929625501773) (lf 117661569302606) (lf 59929625501773) (lf 59929625501773)) (node (lf 7986798631) (lf 1117024657037197396) (lf 7986798631) (lf 7986798631))) (node (node (lf 5301985295) (lf 3162439) (lf 891789697402585100) (lf 5301985295)) (node (lf 8929061901273753084066) (lf 98961684070424) (lf 1062960569982255178) (lf 8929061901273753084066)) (node (lf 1089988771729391762) (lf 963883575726948396) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926084186217) (lf 76972189941772) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429642899) (lf 3342709) (lf 9002902902068126203924) (lf 14429642899)) (node (lf 66524816023607) (lf 10469507100) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354476007638) (lf 9298140896832749518900) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440295481) (lf 972882534818578482) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 778273) (lf 1080976071694614604) (lf 990882084955062308) (lf 778273)) (node (lf 98531217821735768159698950) (lf 9298167905236374257692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135030266232406172) (lf 1080983764853276736) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1056887) (lf 972892981051457618) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1138821) (lf 2023615) (lf 1099008064269221996) (lf 1138821)) (node (lf 1318945) (lf 702640708586242064) (lf 93465468239914) (lf 1318945)) (node (lf 5436383241) (lf 11677630510) (lf 5436383241) (lf 5436383241)) (node (lf 1013431976714764448) (lf 8265105227498765598796) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 5033287691) (lf 3195173) (lf 8117513223126915891208) (lf 5033287691)) (node (lf 1053944578863022218) (lf 819740897712504856) (lf 108857020432452) (lf 1053944578863022218)) (node (lf 100949364644900102929465358) (lf 136355548954736) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 105012756471820) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520417976457) (lf 3277139) (lf 990868890815528972) (lf 88520417976457)) (node (lf 12148170901) (lf 117653516058648) (lf 9002984000946279481426) (lf 12148170901)) (node (lf 51132995510293) (lf 810743596075876398) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880243) (lf 945860935041040404) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946378259) (lf 3539327) (lf 1098959680724336660) (lf 1946378259)) (node (lf 11585104751532957843482) (lf 6715398554930970476572) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138003407790235) (lf 1008906378532257846) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153058410315055288) (lf 5369266239) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 4630585349) (lf 17249050873) (lf 8707529810309797806088) (lf 4630585349)) (node (lf 319523) (lf 98965710602256) (lf 97863514751026) (lf 319523)) (node (lf 99740291233316286277107722) (lf 131953610063926) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925351) (lf 1008919572671791182) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3162419) (lf 738667310071709708) (lf 42333143965709)) (node (lf 16040452267) (lf 13825064984) (lf 972892974139195460) (lf 16040452267)) (node (lf 7583965263) (lf 837769590141796396) (lf 7583965263) (lf 7583965263)) (node (lf 139104127639757) (lf 122604673859592) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14161207443) (lf 3244381) (lf 9002758786880050085908) (lf 14161207443)) (node (lf 1499191) (lf 1008919572671741976) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 7527091336166825705524) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104933028083) (lf 909832139095752740) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 18143888187405) (lf 12215148598) (lf 7969822192339821985828) (lf 18143888187405)) (node (lf 138550948823196) (lf 1116978477548437532) (lf 138550948823196) (lf 138550948823196)) (node (lf 68725718605853) (lf 981886979388637242) (lf 68725718605853) (lf 68725718605853)) (node (lf 9298289549712696230074) (lf 134153237332036) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1543577607) (lf 3211529) (lf 8707628889501600137224) (lf 1543577607)) (node (lf 1026919682161262724) (lf 8264979093723850162192) (lf 101160439021624) (lf 1026919682161262724)) (node (lf 51132727140427) (lf 16107044928) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315693605) (lf 9298276019115222040654) (lf 7315693605) (lf 7315693605))) (node (node (lf 702640716170477700) (lf 3375425) (lf 828739304229896204) (lf 702640716170477700)) (node (lf 63225878470707) (lf 117653515894808) (lf 972886377069412422) (lf 63225878470707)) (node (lf 50033618231379) (lf 119852807749676) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194343) (lf 860268902083624972) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339626117) (lf 3178861) (lf 828743702276407316) (lf 99516339626117)) (node (lf 135801968418967) (lf 1117012562409111576) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882073) (lf 8043699249423435006004) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986667575) (lf 105014769614890) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682645) (lf 4496818220) (lf 9002902910864219226148) (lf 121506840682645)) (node (lf 565315) (lf 1008892084881096732) (lf 565315) (lf 565315)) (node (lf 139103053766861) (lf 1008919572671742016) (lf 139103053766861) (lf 139103053766861)) (node (lf 141304224719085) (lf 1062960569982378058) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1677795335) (lf 3408153) (lf 990866690986770440) (lf 1677795335)) (node (lf 1035923583015338118) (lf 1008885487811330064) (lf 1062950674377605176) (lf 1035923583015338118)) (node (lf 51132458639373) (lf 136353267253326) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577781959) (lf 9150566962934502342742) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892722831) (lf 3195211) (lf 909804095912099852) (lf 13892722831)) (node (lf 1482805) (lf 1116991671687872536) (lf 972892974139195472) (lf 1482805)) (node (lf 48933972369477) (lf 119852807913516) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161132323242064) (lf 105012756545548) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 963870385950048390) (lf 3424633) (lf 81370840432660) (lf 963870385950048390)) (node (lf 66524279119897) (lf 117658213859356) (lf 66524279119897) (lf 66524279119897)) (node (lf 136354476007638) (lf 8855274924974350483510) (lf 136354476007638) (lf 136354476007638)) (node (lf 113643749955258445950943320) (lf 1098983324385181746) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 188431) (lf 981897979403911246) (lf 91264834371622) (lf 188431)) (node (lf 1035945575865442498) (lf 12214255660) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 778327) (lf 1135030259721961536) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 115455701016658) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1138823) (lf 9445859000902036996286) (lf 630578719186059272) (lf 1138823)) (node (lf 6509830173) (lf 79169132363792) (lf 8707755008982864412714) (lf 6509830173)) (node (lf 7047159889) (lf 12080283700) (lf 7047159889) (lf 7047159889)) (node (lf 942181) (lf 8265123241897275113548) (lf 942181) (lf 942181))) (node (node (lf 10403029131) (lf 3326245) (lf 9003001974662858768392) (lf 10403029131)) (node (lf 59926403964941) (lf 963856087935844376) (lf 1098987168514752580) (lf 59926403964941)) (node (lf 131405532717199) (lf 819750793317302316) (lf 131405532717199) (lf 131405532717199)) (node (lf 9224444023324234301610) (lf 105015306608690) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 720655664502898824) (lf 3391829) (lf 6789140490831622602772) (lf 720655664502898824)) (node (lf 134702322573461) (lf 136347495432216) (lf 9003002018643323879512) (lf 134702322573461)) (node (lf 102762974726248130400518164) (lf 819750795330633774) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056519836713138) (lf 990896931314827284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537361555) (lf 1335320) (lf 765702101975515172) (lf 10537361555)) (node (lf 12550758555) (lf 819740898383806492) (lf 12550758555) (lf 12550758555)) (node (lf 9224371956933029609626) (lf 9150566945342316298294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 115461539381316) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483200005) (lf 17249018081) (lf 6789140484234552836104) (lf 2483200005)) (node (lf 1368227) (lf 113259361976336) (lf 9002902918560800620594) (lf 1368227)) (node (lf 113813212455051) (lf 112162668904506) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990891) (lf 8265105228598277226574) (lf 1990891) (lf 1990891))) (node (node (lf 81000833945388945089052676) (lf 3326259) (lf 747674509326467084) (lf 81000833945388945089052676)) (node (lf 16174669969) (lf 15033171992) (lf 1098993765584617540) (lf 16174669969)) (node (lf 62127843434513) (lf 963870381587218476) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127590605) (lf 105012487913480) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7748434236364146507923) (lf 3375457) (lf 6789203541226405904404) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 117653516222488) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 8855256909476329340980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104933028021) (lf 972882533879054372) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10478164982626875818004) (lf 13825761358) (lf 891802890871013412) (lf 10478164982626875818004)) (node (lf 1564735) (lf 7896125283639350624284) (lf 1564735) (lf 1564735)) (node (lf 68725987057741) (lf 9298167921729048674362) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727329366109) (lf 945864779774967878) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4765048839) (lf 3260685) (lf 8707664918298619166728) (lf 4765048839)) (node (lf 56628540203047) (lf 1116971880478670864) (lf 101162049634360) (lf 56628540203047)) (node (lf 59928551710789) (lf 13690896460) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443613413) (lf 1117010363385823316) (lf 16443613413) (lf 16443613413))) (node (node (lf 918820095354028164) (lf 3506497) (lf 909804095509397516) (lf 918820095354028164)) (node (lf 102816619602099) (lf 136347495268376) (lf 7969939304621831503942) (lf 102816619602099)) (node (lf 102158438002440724053245970) (lf 138546787123244) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943791) (lf 860288693293219852) (lf 16040943791) (lf 16040943791))) (node (node (lf 98966046916740) (lf 3441009) (lf 972858889278619668) (lf 98966046916740)) (node (lf 9076653869361651925142) (lf 1135030259721961496) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8120901717) (lf 7896134304032744914996) (lf 8120901717) (lf 8120901717)) (node (lf 16712130743) (lf 105014769811498) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312397) (lf 927841589735833654) (lf 1062939679261327396) (lf 10537312397)) (node (lf 1630403) (lf 8855401011470265925660) (lf 1630403) (lf 1630403)) (node (lf 123709890863261) (lf 117653516222528) (lf 123709890863261) (lf 123709890863261)) (node (lf 17249050861) (lf 118760074313808) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 79174032212100) (lf 3522841) (lf 891787498379329544) (lf 79174032212100)) (node (lf 32438747504683) (lf 8043744265628499492880) (lf 945857083797553208) (lf 32438747504683)) (node (lf 130306960629963) (lf 16107044948) (lf 130306960629963) (lf 130306960629963)) (node (lf 8121098345) (lf 9298167937122211463254) (lf 8121098345) (lf 8121098345))) (node (node (lf 13892706439) (lf 3391821) (lf 945832893065330700) (lf 13892706439)) (node (lf 29140480991253) (lf 100061195714584) (lf 1098993765584617552) (lf 29140480991253)) (node (lf 64327672045651) (lf 138546787287084) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248952557) (lf 860277698713649172) (lf 17248952557) (lf 17248952557))) (node (node (lf 31338296188949) (lf 3187075) (lf 8117513229723985657876) (lf 31338296188949)) (node (lf 11511308769138242387992) (lf 136349911810076) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 67626072694859) (lf 981884780365217846) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955257345633878072) (lf 101161445752888) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319067) (lf 123158389325908) (lf 1098969576328790054) (lf 1319067)) (node (lf 8486466157489704943750) (lf 13825065004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1827031) (lf 7896134317226884448332) (lf 1827031) (lf 1827031)) (node (lf 974943) (lf 118754235899992) (lf 974943) (lf 974943))))) (node (node (node (node (lf 1204363) (lf 8658067553) (lf 630578721601978376) (lf 1204363)) (node (lf 4362346513) (lf 1116971880478343184) (lf 1098971775352045610) (lf 4362346513)) (node (lf 12101532535097922191368) (lf 138550545711156) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 876611) (lf 8855446073854818779212) (lf 876611) (lf 876611))) (node (node (lf 13624270987) (lf 3195179) (lf 6789068428839538032652) (lf 13624270987)) (node (lf 1351139264859242508) (lf 1116978477548142616) (lf 111057654333508) (lf 1351139264859242508)) (node (lf 1071978770998050958) (lf 819754091852234796) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722466349) (lf 118760074371160) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 5570207763) (lf 3424599) (lf 7748371182666264117268) (lf 5570207763)) (node (lf 101716973625493) (lf 963882476215304216) (lf 1098999263142936668) (lf 101716973625493)) (node (lf 119311441748167) (lf 837765193840148526) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867061) (lf 1062930883168428052) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12550627475) (lf 123156241842200) (lf 801730898189238308) (lf 12550627475)) (node (lf 138001260044443) (lf 9150404801462079504412) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817037) (lf 918836583665762362) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599019) (lf 122610042732612) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 738665112659066888) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 810727101253910544) (lf 97863514849330) (lf 10773132750418740527108)) (node (lf 120410416439435) (lf 131953878499386) (lf 120410416439435) (lf 120410416439435)) (node (lf 8929278100447367282850) (lf 8265123242996786741326) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017453136398098436) (lf 3178809) (lf 765688907835981836) (lf 81000834017453136398098436)) (node (lf 16107552912) (lf 95660598984728) (lf 1098997064119550020) (lf 16107552912)) (node (lf 62128917192781) (lf 1135007169977434156) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135039063399416012) (lf 972882532000006152) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 46731190542357) (lf 3490145) (lf 7969795161945964691476) (lf 46731190542357)) (node (lf 101717107957927) (lf 136347495596056) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 927840484519837748) (lf 5973401685) (lf 5973401685)) (node (lf 9298276040563618513076) (lf 1098983323445657636) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 86322065875085) (lf 15033720928) (lf 990882084149559332) (lf 86322065875085)) (node (lf 516143) (lf 9150503880653881835548) (lf 516143) (lf 516143)) (node (lf 51132995575837) (lf 963882476215304256) (lf 51132995575837) (lf 51132995575837)) (node (lf 14020088513050675347548) (lf 122608834904134) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13355786375) (lf 3457297) (lf 828737103596027912) (lf 13355786375)) (node (lf 10847144912193109418018) (lf 8265060158517142978576) (lf 7969885253729721565240) (lf 10847144912193109418018)) (node (lf 59928551710733) (lf 131955086458956) (lf 59928551710733) (lf 59928551710733)) (node (lf 1892455) (lf 1135026961187029076) (lf 1892455) (lf 1892455))) (node (node (lf 5301739535) (lf 3227973) (lf 990868890010025996) (lf 5301739535)) (node (lf 133603213615283) (lf 819754091852234776) (lf 1098987168515031110) (lf 133603213615283)) (node (lf 120410953375891) (lf 1008918473160097836) (lf 120410953375891) (lf 120410953375891)) (node (lf 8855513644349823500462) (lf 891789698409218060) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3691192343) (lf 3539313) (lf 1098959680724041748) (lf 3691192343)) (node (lf 35737953558581) (lf 10469343260) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288921) (lf 1008905279020630068) (lf 6510288921) (lf 6510288921)) (node (lf 16577781943) (lf 97862910771250) (lf 16577781943) (lf 16577781943))) (node (node (lf 8117288054694580748428) (lf 112161125400640) (lf 9002956954059747770404) (lf 8117288054694580748428)) (node (lf 97926681115943859833552900) (lf 9150566931048665137180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1008927827197264028) (lf 136347495596096) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 16980549853) (lf 6980100176) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 9664798854) (lf 3473693) (lf 909801896888844296) (lf 9664798854)) (node (lf 90068884478223274941366282) (lf 8265123208911926280208) (lf 8707836081472738623544) (lf 90068884478223274941366282)) (node (lf 129757137707210) (lf 131955757547606) (lf 129757137707210) (lf 129757137707210)) (node (lf 7315742795) (lf 9298167939321234718810) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361882121) (lf 3440975) (lf 1062926485121794060) (lf 44531361882121)) (node (lf 64325255864357) (lf 1116992771199516696) (lf 1098997064119550032) (lf 64325255864357)) (node (lf 64327135158293) (lf 1135024762163740716) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679219) (lf 105013293121556) (lf 7852679219) (lf 7852679219))) (node (node (lf 31338296188937) (lf 3416479) (lf 8117540251321749930004) (lf 31338296188937)) (node (lf 136351858475188) (lf 85766202294300) (lf 136351858475188) (lf 136351858475188)) (node (lf 138003542139091) (lf 1135007169977516086) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283609) (lf 105015709335608) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1269911) (lf 1008926176385433690) (lf 828755794488393770) (lf 1269911)) (node (lf 4765294601) (lf 16107044908) (lf 4765294601) (lf 4765294601)) (node (lf 106389051217826615441096736) (lf 9298086866831360507980) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105595) (lf 120959097700444) (lf 2105595) (lf 2105595)))))))
set_option maxRecDepth 524288 in
private def p37141 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x50e6156809d051950de4348964a86b1aac358863ea86706940ad52af80d219cc1fb40f181ea03c401251f1802a18ac12646338c6600749da51758bd620b4300512da25a13c4285850722a944b689684ff09f6455a896d1750a264aba273c3db09cd44ae895912d0a2647c2895c4ff09f644aaa18c5b5283550be10a8191036d50b627f92b0a567144c27f92b2a8570694074820ca85320942a985b52846085c4a181b71107236c441541b8446506a8eec1950f36133c2bc51bfa3ba46ec88c84f9237d18162f58604a84f1b3c366863ea84b24ec4b7c97112dd508e2f582170b6a18024d9c9b315560d9c55349b386e20da4611499993320dc44d95421807e01daa0fc2ab05154c468af92bf09e64ada8fcd18b258a13f498851f39002201c3f144e78e2a139a618cc31157544be89791f909fa47ca273c13509cd5076418939b282218faa0dc5eb105a18049d08746986331441b28c30a83304ac2745417a822505602e8270a82717d42fb84e2a82319c4336881685a708cc169540f87b604ac27351dda3ba447c27a9122a3bb143c27e91dca73720c49cd540d87b6139aa05c6590499214649a8850a81300fc03e540786b205a403e540581ba0aa2a01c695014a0a3aa00caef27f94ffe36d86d70c7d4ff611880890501185641c8614a7f74fec95d840925214fee20a83ff25b135266a4818102f6427a6a4d0cd02f2429269ccd391a92437c22b91109a9334e46a4845521c5352622d8d39a1ea43cc23690d69a5b11a4232845325392bbe9a7885295bf2bc456f8aef1a5a0dc469c4aef86ca0da46a44adf95e22bbc56f836715c14fe640387ff0f1d4fde40e87baa7eb0f04383870b07414fce22e845925854fc601a93eca7df08c4049828084a308d412853ed8c9a0f7a471c93511c54fae32d873ea7d34d940a44869926a21a2124c045049109460228250a7cf1f7c3a0509791ca21ae466886aa11f20243ff86590df141be847909709f641ba9f2c62f0c621eba9f1c6270c521eba6bec6731af94f860a281b6a7bf202c404880704ce0d6c10382b4a7bb202c404826905694f6e2a98600893f17cc077849e879b207c1dc822307990cae41083ca849f08d4195824ea70f02249c353d98c9e1a041188089270609fc9ebd34f11194f564578864a7a74edc4178816a7a305ec2858148a79f024c13f48af92ee22ba127c047049d4f360778116a7974f2c329864f25954f2e8e1864b23890cee1de833aa6470ee4991426f846e01a4159826ea7930cfc6be53c7a54a11c487c53c58136110a9e1c19d0332110a9e0c5f70d8600940cb820ca77f233c455c98911554ef60fe820b022d4eee2f58603036a4ee649c887b92fe21ea9dbc79f0f3a18fa06cc68d0dbd035606a800f01b14ed611b826ea767026c2224d7d846e35f29d8d3b125564eac94c53b1a762116422b90fea7634b9c23890eea75f07ac08253ad832615ea9d5c45f08ae43629aac5f901f24d529d4c09b088d4e9e9d392ab08de43fa9d3c46d08e643629d2d0fb260611c495353a38bd6088c99186032743235c49fc941127d4e7e022824ca73b010c09280248f570f043d5939b8d9a205a9ccc5f507821eb440b53978e2a04d4174539585f6144c08e814aa7271924122484f911e25e44275391822201da9c6c12927194e3e0d585730f6217929c6c04303ae05423c8c7a3102d1e363c888010f194e2e4a88890a7131edc23986a8a70f00a423580ff01714e163db85110e554e0e11680330532091a9c0c681052e1a9a9bfc8df12a325a44a8537d83a2043c067525387fa494a424c8e310924dee44a8242a6ef4ddc9294845908a258c39553798ec205b41ab5377a4d24dd6206927c91db23b44bb88dca6e706c405e5371802e003c03d536f91da25dc446536d8ca200e428983dea6d713fc08f814aa6d3194c1818246a6cf1d840b68534926f085c0fa8601110a262449b53659126219e4aa8866a6c705843a5936183121dd44b5c875128225ca45cc3bd02be1d3419e8775117226244b5415b8f4216520aac15b00220552040c099019d01fe040800d00fd4d7e2f98614a6b70f649ad535d824a05429adc695014a11129acc09905560a32092c127024a08329abc8af12ee25829aac6dd093d4d4e2fc86dd09454d460338024a66308ec18b9330a68b17e424f489da68a2272473c97711d920fe41f88e6a69f25dc44e534d846a4d324a5c8bf06e9243e422890e908321044a5534d864a09229a5c029005e436218fc235063e0922459c8f112d22432451c8b311454d26354934791da4d164bb894ea6872074378489b92f2226a9a0c659258d4cfe11a824891e704a40ac48b3909223ca44fc89b12f2227a126c235049922664bb8898914322cc4b488a0a67b08d4128533b8256056299cc93d10bf256c42f46c382ce05ac01246bf8d86189c35f533782d2059401253358f4206742ca53338d4202c423a4d7d80d209c258bc5f50866127a57fc8c5131225ea3a3c3b907991d063a386290e812bc657f8b1706de0d8c5784b1795fe35f41b08b1695ff0db41af836b15fd49ce93984ed0a024942939d25309ea49ca998c1290e160ba2997c199033a111a83cc3fd082a104483c4243845a090a996c4c3095e37e2995c4b9097a1294534532980c20194106532780860562992c4ef0a0245da991c2230795) (ReplayFast.packedGroup 6 0x531e4818944a98b247c28e54c380e6041aa38c22328e1516ea2d86eea8831814a208188a95b20aca5654c190661754a3054bf848a52f644b88e4a9771e6c212857aa9730f2ca2b8188a96f4cdc1ac54b58f5a1662a59c54507c652c63a781630a3952be3a39479020952b6a4094ab92be1bbaa54c7bd130b220c4c250bf853242faa53c1950f360e3a860d0c10532488aa52c15d0419528e02e93b4a83f507c30153afa75e06e2a50d4790e8d527e4108746a93b1f8437c549b8cb2092aa4cc19d0b2d525e363848ea92b19cc1fa54938402045aa48c1930b5e1e542bd548f91d6260aa46c4330b2d522e14c938329134e2c354548788664d52a42c2270bae184aa41c1a70f5a165a496c13f036d1bce43b892c8ddb1bcc3f486eca7db4fb43de5481842a51fe4158746a8fb1734309547b8da61be2a3cc86111ad51662ec9458a8ef1d1c14f88a711a951d64168746a8e723443a35471905a1d1c9d08602a8df03bca24546da8b61bc2a35c9590de151a60c881b8a8cf026c06b54658d8e0f8c248495f91b2257aa31c83d11b951861148612a8bf02cc34f829ea8bb06dc43d886ea8b7513c3025459844e184aa2bc87511ad51569f8807aa8a7133c2bc54518c06513e49f895c85531b2c154544d921e2382a15c601283f1ef4a0ec9631271505e06581dea80f089c9af54058912120c21985e0a7e702740529344a7e3016402d820ca7db166c30953db83ea2512431c1050dde218c4af53d98da212829e8c01700ed4f3e36886f8a777010499f53ad903e16ec30053ab918a0e329d3c1350e2a0baa9d2c9630f814e8e11b941c926f17ac49b539b8786501a9cac237282d4e4e10b93baa6c7153c9b15311a25a4c429c4c02b27a14e1e41293da91730da445c53858c964e129bec64b27114da61dc93a2a6b34e9c9d251dd8bea50aa618c5ed23b9271622f93f2933311c49f8498f8f3e4e6a4c6c9991389262e11b941e93130efca024987936630c2195c3b9065525fe1e793ec92fb0a649ec49798d064f3a4bbc297270d25c62f693ac92d300dc9b4495b845a4e4a4a0c451275524d601e937c925700e49ca48db84724d62168c23305a108fe116823e854f0efc153427d846209f2140c23105010a0e118828284ff08c413f443187a610c2301c5eb0c050cf61de833c84c708bc131425f845e097a130c22f04c10976117825c85530efc154442d87a610b2122c22d048909061168240848f08b412342d584660b521e5c3b907950f261dc83c8878f0ee41e343df879e0f7a26bc3d509ad0f9e1e883e689a70f5426944db87aa136a26ac3d509a915ee2f6857a891f17c424748d991b6236243bc8db10ed218e46d886283eb25040fa48819282220247cc94111f1240e4a0890291d72504495486192822182466c94111d521d64a08874801723340054897919a225a42dc8cd10b522de46688b6908f24d44234933926a24ca484c9351211216649a8858922324d4488495992b62562480c95b120123a64ad88e8914f256c453491f92e2247a4b1c97f12f924a64bf8928922f25fc48b48f792fe23da463c97f118d22964bf88a491172624445484b9312212a493c989124d246e4c4891a91f7262447d48c5931223124aac95512c524c64aa893091872554461492f92d224ba478c96911e121564b48854920f25e448348c192f22302311c9770c4520f64bb883c921725dc48547fd931e1ff24a3c98b0ff925164c687fc9117261c3fe4623928a188a444c9470c4507d644581f4910b22240fa484b910a07d2005c84b0015211e423800a9087210c005483d907a002aa25c489088d0e361dd838c871f0eec1c745798bda15e228dc5ef0a3514762f7851c892317c4248532d89764cb2215c3d3085510be1e9842e88530f4c21444d987aa1362300c5eb0c0117fe2f585fea64b14249925439847250e2a19c5f5286545d6111917482b717d40ad46158be61852a0ac237282950661ed9418a79319cc9e44249846a09229f7c82d26454f7634193ee81eb03d49ee53c387b24f0a9e2c3d927894ea61ec93a8a6db0f3c9b653838c9e4e0a9d9c3d927654cd62e99334863f011c18f42b5878a0ad2125c2350495128e2fc84a2851308e4144428d84720a32145c239051516462fa859088930f64224444387b2110a220c3d9088112762fc849c893717e424d44a18bf212821aac3c306a90d661e1835886b70f0c1ad44e387b6138a1d0c3c1074109c611b827084db08dc1364273846e09ca147c239051d0b9611d82e485d308ec17444eb87b613aa272c3db09c909ae11b826a87eb0f5c1fa45398bee14e229bc5f70a6d14d62fb853486a70f0c1a9435787860d5a176c23b05d90b9e11d82e685d708ec175429184720a421fbc3d707ed0fce1eb83f287df0f5c1f743f187ae0fc2222c3d90889111e1ec844689d30f6c27445338bee14ca308c5f30c2151263688b168b3317d42cc45958bea16522c9c5f50b25165e2fa8596a65f0f64997460f8be6183a306c5f30c19184e2f98612a55f0f5c95754478cb24e7aa09c3db2825500e11c9402849f196c12753678bee4d9a9cbc23b272d4de61e19378a7ab0b4c9ea814aa88b076c0aa5443830a510649d887192e221c2a1fc67304dd221e44381f49247250449148bb92e222eaa1ed35705a550ee394912f91c62592895d12b225d)) (q (ReplayFast.packedGroup 6 0x15d4217538ba7161a9ab35ced905263d22b34c17d029159163b29644accf1c24a06566583ae035ab31c11d023e3c94aff8f34acc302240458f492c6a3e2ab2fc2ff048959761b483711961596e31786c0acb300341265657acae19243238f28acaf3e9432a8f3a9e83076c1d84eb19d623d02b2ac3a901ad594e091883caca3195c39e86370d71593e312862f0d7959361e083c302520bb2b25c96b0309592634493b2ac8f195c3ed873cac8b0f0c4c383831e4d590e4aa8728ab6b15f42714f2d9e5a0ff479d4c11ab6a3042b20c76b183958fe006801902ad58f63ee8744a9c3538433c563b87820f0c7d795dd1eb93eee385831105cd3ac6b148eb11f4a3eecad783ff1d8d58e604c8290ac6f022405c4eb1ac6e3ac4ad78eaa9d6358a41fe95af1d6158deb148409082a3e12b1ac3c1078a58ce34a80a50521248e4918944ac631144353562f8d02188ab16c683085950de41e888d04894e2608e82fb2c1a50dc9c4560d8c8a0becb064a15942a0d9c50b55d1823a0bdcae8560d8dfe5832b15c847112958a61e183c52c4f19cc0348272ac4b1a249d4562380f2588600b80d0ac3f0f1415c54bfa97e0f7ab0ec05f00f912de44688951122239c42c8951085a02e425b86a6ac37022c44a8859017958662be93a8ac2f147c7a3c05f07e93d0e0498683085d3d067a08f43081a3d1ab0ac7e12c2707741d85609912a224c434895502961cac3d89608ac2307741e0960f8fbe0ec2b06c7690a161ca2b05c89312aa1c92b04c1ab2c0f0f041d8560587522dfab01c7090e7958063b28382abff0f041e195fd826a1c5417655fb8d121ae2afcc9510d4957de11f885590aa02e2afac57d0bc957ce6f883691af557c632d824cabdf044415c55ed87820f14ae955eb900a203c3c44cbd99aa0d9465e55e9902620141e295e78576511c37c55e587820f14a6a55e386ce0d94af0c149286e1ca2aefc1d70755577638582e6abb7022405e485590aa2242aecc3c32baf1e0c1bf532783b24c9aaeac3c10759574e04c8288aba305249b2895aab9f1d941bf55cd806e0524ae5d3650489572628f940eab8f1c0c09184d6ab8b091c39495c392aa224aae0c0bd0f6206ac1d755bf87820f0cadec2e705ca18a4008933cab771bfc39455b98fba0eb2adbc709283156d65528365182556ce1e1837aab63010432d933cab5f0f0c1e295ad80ba09aaac8c54f2b21222e1dd8797111552be10f94ae89c318c41f984e10a711c3e389870eab571e5c3de55a9a28e49c418191acab4f00dc11f55a59072518230ac2290c29568e41e88650291213e4278244a6a30834aba9350ab43069c3d68594aa67207ca99559f906e1e2aacec0e901d60092a81c8332a0551e6a3c83caab3706443cb838cab33167c21284a725c5565e114935ea9f3088425a94f8ab2b08842628604ab2716ec0dc559182c21d2c28d558f89662b2aac6c5bb18f5562eaba8024ab134cdc01282d906ad4e7604c82392739561e2d785a91cc939362618e4cab0b0da40af874d0679560e33b8c88ab0356045aa854b168956062a685631ce92e362ae8551167d2e1e5c38d050b462e325c3c5a10b762e1aabfc677192555de2af9576aafb1a743e0557b82da14e2a20c21d288155e62d08aa0aaef15742a28b48996f057c0b08cb6a5db18bc147529d9a72271494e847125d955d6099812f041955ce2db85b90b3e2f82ab8cad90d362b52ab7c69f16b555b6092956b807e054aab4c5b70b7216c45e95567951202cc5515565843620841b583ca922b145448a8919124e21dc2bc81e90305558e41087950b565342ab0c3c103360832a79c07329e5557e2d98555283539362568e4caa2b0a3436a9514aabb1b7407c84a0aab709dca535559818a10dc2405557839a0492aaac16f0419554e1c795530e8d51d611182770f360654a3a838f2aa7231c46855519c4a130c710554f81325536345828ca77f4efc153554b844651d29d7c21310c222049d75549a9b64ce408254eda9da0412aa3c03d019d54f6a9e81a105c91cfe32b873eaa8b0144131554380e60622a9ed3972a7a0b9aaa0c693051d54fe3ca87bc917b062443a88bcaa5354a40db553d8e261652a9dc901127954d62d9821d2a6954e609482e4aa6f05b429b55358aaa54ce300941d0f75507e40f941eaa630f6c1ec8592a98b10cca9748ffa98a23faa97c7ff1006165ca96c201268954ae4c281b8aa53220446554a983221e5ca5481b8aa4f26143dd55258086033aa91c1930af154861008596aa1f20c4a87551f844e535aa8ec05f2811546e0928156aa3300fc9f88024aa2f21c446983caaa2b1a549a255138cde0fd2a46c7a12919544643d81b8aa1f1b44a86c6b50df1542e01f8156aa13189c31b8742aa0f196c1255505923e24eaa81c5d50c255406475857aa9ff089c2eb94d6a9fb1d1c0dc94fb9102235aa7cc0df020953de32d8742a8b320cca2c54f5818e4f020cbc19703320092a79c15f031153c6384940ea9df08341a582b4a9db217c44248fd925223f2a75c6a910b6254aa74c8212995539e47d848ea9cb1d6440b470f8e1e205aa71c04726795386420888ea9bf235c49f8604a9bb203415a54db8b76207c30154d983221e5c1c754d79072184aa6ac68b0515534e41094d18e8e533e3de94cd92c62342a65c21f016252baa64c8e91279) (q (ReplayFast.packedGroup 6 0x3db432a803b05ee59e4122811d079e223444a961310d2238c18e83a902920f7c7c1817908963b3401e80d6acf3047417b865500760f04b3ac3b10356572eae5814a9e7f1f7479f4fd38caa00ec14a8fd31df6598c44688951216238c1ef844b08da3c5c0ee87df0bca15cc2be8f0f2c47048cb1156638caa00ec1214fd3852a195401d83cf1fa65914b2682f7048e584c446564d8caa00ec7b4846d109321241ef564587820774b12c7df075d3f4e14a865500760bbc18e8247111a225448588e307be112c231846d1fa63ac41e18f691efa0cc465a4fd383ba1f7c2f285730afa3f4c08f8f632c471c0c26c56198cae1d12b09ceb1045e0f041e183c51a6234ec68782cf2c49576622b867f0d514f56758822f07820f1412b8255111220f433d808305213cfe32b847b1e7b1a243604f39912a238c1ef4f358f061d02792c8d912e93c8e23c96189def209c768c77112ea23641e54ea7904e0f2a525c57d061613a24b3c08f1e52292c7938f2512ce56ca749c46d12fd259e7688ea707820bbc18d831d1dee3cfc08e80390dfe3a4c4b28869029606ac4b383b09d27194401c83c10e561ec41d881ab03ba052c79c886711c23cd41ef49679e7e1bfc3288039023a0bbc1e78ed11d263ac41db87b10e5657b44b0896512ce3c8c457886911c60b4c16a814b02920f7c0af838904223cbc425887903723cd62308f309e5f08bc046805300153a9e7978f351d4e0c6c18e8ef70a263cfa797c4fd09de13ec77b8f371e7e33be18d95d894973b446778a4a9aeb0ca41d74cef9aea0f047978ef70a1e33ba797c3c103ae0ec26bacf2f1e6a3cf41d493d5065235d29eac35d065a4cee0218fa58256054a79ecf2f1e6a3a9e1e08ea71e7207741d54ea78a1e3bdc0218ea69e5f13ec27a8f3f0fbe3ce2796c6271dcb18dc39e4ea783ae4cea6d7c3290e8135d677b85130a1e3cfcb088f389a4f3e4439e4a4b9e4a3ac41988ed11496185c32686511e7a3cfc69382f31b5e3bda693c3c10fba0eb41d8832903563bdc08e803927a9292e7928eb106623b441e18a4b1dee36bc6938d311aea0dc41948f251b5e3ac419880431e7e1bfc39481d712c2054c457811905a536be1e082ef2bbd349e758833107862bda525cf251d620cc4768811d00720bcc6938daf0292219c47083df1e620f0c25e8a4a9b5f3b440bc8ea7007a36bc02f8f2c9a4f3b9479848158c360b4a047c08f2b7e3b4440a8d2706223cfa772c111081e3a9a6d7c17900f23a9a693c08f2bfe56fc7d28ed1102a0bbc7948d272c9a3bdc1e083c305da004408c801f1e6a13ec37e8daf2c8a1ca26d7c03909f6259443488e302964db40d5844b01ad349eaff8f3509f61bf417783cf0c6e3b947918d271e7a36bcb3196230e56258448584d90ae64ea479786832c25588eaff8f350dfa13ec31b8ee51e46588cb31c44b08fa11ec79c8f2f01261a0c2ba84d9116610bab11c7b11f21584e758822f0c46198c79d4d279a4e36beb318dae9a4f349c6d7c30f1ded349e31b95ff1e6a13ec37e82ef1b5e259439587b11a4d36be37e96229a4f0f043db8cefac263ce240ad5ff07820f0c1e282e52a720b9c00f86370e160a4479183ad1e6a3ca477b84fd10160f0440a8805078a0eac0ee93351e721f8cb398f2f0aea36bc693827719dd588e471962308964db2b11c4fd1222238c26c936d0ae6115c9d48f2eac3f258439255bf861a56fa9b1c3c107861c2c18a82e69fdb0c1cadf431387820f0c18995389f4b3fb432286511f493fb60478fed0c8e402c32383c107861c2c17383151e753fb61628f292c760c547d7408f847a595c047961e9ddf0044763c01f01a53ade34086a68af7005c0694427807a588a185c011003e0342047ceb7084e3c64047857b084e3bbc758803b01fa0bf4122889510a259dc763408f8af600ec75b84272bfe3fb47478ee91d9e3b5c047830b1de93fb69b18f7f007657fc1858ea11fda402c047c303011d4d8e0888ea5081e3c2a185c3c107861c2c18582e69d8f0444763457b9d6e109caff82c51d363b647cb8eff006e59d4b0f967b2cf2023e12286fd09fe047c1ea8eb1045e0edc44688951126242c434895509ae13649b581490e521cac2a7874b02c21e542d781930422206c3ba936312e6014447581f5107a023c2bd567981fa00dc76c96791d6159ee07e82c52cea00dc758963b1f5e0c2c7b89679848a2254428967702223aaab3bc05102f201d2b3ac2ef2c730c0cb1d562584ae09ec3114eb787860f0475b4f918c5218dc3604ee587820f14b1c442787820f0c2138eb7861e54e2213cf91084e1bce2068f0a884f3e4401d83cf1d62198caff822f2c4a256c4468895112621a447189551d6e144c9b68415081a10447e9890b023e1bf49b581490c46135c26c87290e5608440b084270f2a16b44b8876b0de6062275bceb7081a3b9275bceb72bda3f462068f4e9d6f00ec4ad95ff1d6e10347e94eb7912a238c4348eb10cc60f041e1811f09fa052c1ef84150356112c2068fd105da004400f80d102223ada7e8c6fb0e163f42b12cf9107820f0c177830305ce1c2c2068fe29fa30f3c758822f111a2254485862311c61364340868307be15cc8078fd108965892b39c47b2c4959c61878efe9f233b647c88eab2bdf0f14af74f9188363e42b37c29904854df6340937cacdb) (ReplayFast.packedGroup 6 0xe1c1474fd380ae09827e8c08b08ba59b27e6c29912d13e6e149904e91430b544508ed49f0b3e1417c82fb20453e168128303206912de045867f096d3da63458f689f0721649bd4f7d8722500a432c90b10c9244648888b49edf1e1c7b6c80d0df13da61c8828e9ec315d47014f5b8d161af278ec75d0c7d3c6632482429e2f1a242224f0f8606256a783c695088d3c0e23586e90d4d3bf62b88eed1df720d440b4ef98bba06742f34ef5833a1662776c5710eaa15a2774c67f0dd258c2770c66300a2098276ec2f9227910b6045867f08593b56340829727f93b4e3319544885b117c2164ecf90d60522766c7612af53b1e01d82469d8b022c33f845f269210b2755c033005a405a754c2cf048d34ee00f80d69a430b3c1224d1f9136223a687c3290782076cb1249cf8afa50624d2c655007609124b3c3c12c291b9e1e0831d2b710ce606586be84f7259c04783391eba3b6477f803705ee04743738f9b04f62694446965704892696758820b078a226445782d30c361bec38182631f2e012c02880571d563e1401e81110a3e0afc271940d07e2512476346f38ca61bfc12282d3059f22bc446427b92ce0b3c7cd8ed9011e3d7475883c306623dc413d86f31d8a3eba379d5ed1e9214447d081dd0a223e841e083c507621f847d5829517d509ee0478f5d1d620cc47b88ed92bda3d2408e896705ee00dc11783c104aa3c747d786530dfe14441228fa1111a22440ee88af12a20ec416a87b10fc20e2413c827704f63eac41e86a5134a3be44e742cf811e3d7408e82f71db23ac41e08ecd06623dc43798ecf0dfe0b3c7d7831d1a751bce0478f5d1d623b6476683311ee2047417b83c1078a343c68f831d059e1bca373ced9011e3d7477f811d05ee0f146908ea90dce3b3c687831d0de71bcc7d74ecfabda3d241e086f31f5e0c747b68d3a8de700dc32986f29d9b57b47e68f489d533bfc1e0850b0a0a3aa47d74d219dfe0f0437f8faf1a421414754cea91f41348637f8faf07820f0c373831d1a620b3c69d46e79dfe3ac41e18f7106623b8219cc967011e3ac41e1803b0caa1b9c76a8ecf05ee047419c8ed31a423b5c1988245111a226445782d30c361bec38182631dd2012c02b8edd1d9a3bac2848ee182fa2bda766c3c1078a147c1fa940d0c5e007c1484d219a42143c28485131dda3bac5be8ef49d4b0c743a04d21811e3b5419c8ed3023a0bdc32a803b079e0f041e183c51a423bd418e8d311a76343c1678245111a225c9ea4d21811e3b5408e82f70caa00ec37f86f3ac12091219cc11d05ee195401d83cf1d6208bc1e286f31d4a3b3476b831d1dea1bfc19c86632ba209144468895112622bc311886911c6255416a814b07be1cac13d82110b863e0c6904ecd9d620cc47e64ea59d620f041e183c51a6234ec7b08d0e8de7047417b8655007613f428785090a263ba47768eeb1dea1c243798ed716fb0c743c193e68de73ac41988245111a226445788e705a60b4430e861b04be098c13c804b00ae3b7428f83f109c6122c2b9857d08623b82373c3c10de61b9c77d850f0a263da47548f6e8dcf1bcc76686e716fa143c78c4b7d8de63b343738f191ffe144cb08900a8dcf3ac43318b7d1d4a3c5c0ee86e71dfa3c0c790831d2c893c0e32a803b079e3ac411786ff05f213ec1228f0f111a188c33d86831e463c1a373ceb10cc6195401d833105e209144468899115e098c00282d30dfe1b9a752ceb10cc6195401d820b07860f1428684f50a023c847878f130e123c7477e833105e209144468899115e097c1318415000a012c02b8ea505a23c0c08882770a3e0fc415f84e328920f746594f1d87863b125bec65500760f0c17b850f0a12144c122888d11321b9c0ee90071fe62df4762c31d2bad2df675886631efa10541988ec504c600f402593908dcf3ac432a803b048a22444a883c107860eac1d887b11e3a0c743ef87dd1efa400c19882950d021a946578cb116fa1b9c1c48f55842a53f278ec3c107621ec480387e1201e0a5434086a50dd23f8a77cc215105653f2766d5ed07823be428785131eaa3d6c754c1dd2c1d1bceaf686f31fa257b47ab46f38de657bc754840f1ec51bce766865500760f3c758822f1e3a1bcc08e8fd30cc65744122888d112a224c457886911c625540a583df042210347f186ff0e561ca431182d50b86206c34094a89fa73b343798f1d0672402a7c1c2d305aa0cc41c481b929f60caa19cc65500763ac412286ff023a223444a8893115e21a4471895505a60b54495814907be1cac394833106720e2410885630b86206c0dc877512de21f2379c6f31e313d8613c8fd29e3b0be417b8f209d9b195401d83c11d9a3d8477d8f8305de591478b845507be239444b9663052a0eb43ee8f1c9f073ac41e083c51f9a0cc477e831d1a76343c7b6c277194d3d86049865500763ac41e083c51ec23db417b811d1f9a0cc47e98d0f063a3e0c3ee83b1035607740a58f7d10ce115447083de9fa7195401d83cf045e0954a1b4fcd87820f0c1e28d6d1a2e09dc65a4f6d8caa00ec1e08f6d0fba0eb41d882ef03ba3da422a94be9ec3195401d829508ae0f7c4728897048e0bbc17b96452c993b36766865500763d8478382f7023a3f4c7e68295048e225447183df08c63f027e9c65500760f043ee96749d9b026c7e98f3f1e3a)))) (q (q (ReplayFast.packedGroup 6 0x5460218150ae63157ca20572f868a09c28e3c3fb238d5cb61119716ae57025c0e280d6ae530d9c56157278a460832a64d4c90c095c961cb828eae43086cb90572387c61472b90c5612e2d5c7e09482e8ae3b2fbc600836915455c6e0ee80d4ae33102420a9294ae2f20b4b8ad4df27dd05460eb81512e27007c0675711aaea13aaa12c55d284a18125c2c14317095c3e3c18570817f2ff4551854917f502ee3a68774800302fc00080baae1b11e49d9570b92de255ab84c46308d642aab83c09901a55c1609682e8ae0700f4069570197fe317c3508c90adff017c1f956fd8dfe047416a5501823a5b0aa09c8212a01403ea09900e896f114425b56a38d1a512a774c64f1dd1564e01c96a2a70f152c9c346f385f21bca81ac81b20693c0e3218f02aafb2074abe5535842e564aa79c81f2a694e5610c94f2a5ab56bc9ca5077a5aa41da763c6551d8d5b1e2d196c6adf70444aa3566f806659bab5cc0372d715ab632b96acac1f00d4b07543d85f650f23c8c3c10f213f361168fccab670c8cad95579806a55e2aecc64d2bb1561e2d19586a9770654a5d5465895e5192b78c2972de13c660168f189d5700ec755547d844e51f2a6dc215293d523610b94daa7b3173ca464999879e26624bcc23112f125a61168968a66b03bc9ec45f58bea4cd2b7cc403081a46dab7bc3ad076a5bd60cd83a0ade719542878ec6ade30224340827eaddf15f42234159808e076c1928158aa6f1d84a9b50358aa640d219dc74d067554ee2e6951e8c07180ca9d8490addb06742ca56eb844e183ab72c7a52dc95ba603383f0adcf07fc0fc81deadcb067426e85d10b29138600c816709c15b8e3468448adbf19ac1f94a85902620342fb816b0a6e297e031820c94b34cac52c8a5f096237e252cc4c5095a2962530ca85098a130c25c8a60950b5b7c54284bb14bd5b7e26384bd1c3d4b7e0ab81dea30f0894075820ca0f714342899186a0cf419c96f92d5081241ea96fd06720ee41a42019070a0cf419c96a92df20f5419e83b9066a5bf4b5420d928ea0f741ec95452d5881e5b7a91bc3fd081a471a8b3d16707fa0fe49845167a5be103496a42618cc6098276ecedd05ee0c0c9204edd9dba45ca89dd13b05f20bdc8b3513ba2760c0c91b56e1adc249241819140adc30be417b918eadbf10541ff92d0a0f7106c2029292a0ef41ec84483fd20ed41ee20683f920f55b7638782eaadb717e4077820c9ceb086c0c2499d846e0f5c33993b69337266c4ce863e941f085410f821b141d282e497890c93f727ec2a48a0a961b17ac2f78e7495c35b6c5708d41027a2c32570c145027e2b82b6dca91172a050c5d356d98daa18faa62c5c908665314b6bc61303ee07ec2cb880926894da64169368adab1a7440e86eeada71c2c39e56d1814616142234ec780763b1ab67c099051d5b3640188090fc55b2e4178786aa0316ac3ca953f2ac6260c0f09500ad93089406593ccad8f064c10b81b8ad8b0854a3456c38dfe0b4aae5c0372b955b066328c75096631dab5fc65b064e092ab5ec6570d165ab2b5dcb6b09662dcab5cc2fd04895ade18e8384a87b047437f943d2c194f5e116896927ae25e2190c65b06415ad600f8448ad67502c37c56b1956e2acc29e8ab0ad5f0c9cad856ad8fba1aea774c2991dd15aae0eb9524a95300dca5456a980820932b53c04100f959a608f84f32cd15a9627f8728ad4713f4b075003915e08cc31182d50cf6400ab50cc892d3f12b4636569d80825892ae1d5c304895a6e02181d701015a66184938cad2f026414656958d16236ab1ec6572c795a4e0eb965aad23075c0aa4f6189ea11547b0568f80ba4e4601e9390ad1b0114b42568b880e0ff47cf562f8462190cb17425f8662097ab44c32504915a1ea8b8184ad0b0c6499f5683808a57c2b40c01f001e054a9bfc3cf0a1a4df49bf8998acff1bf4394567d85861ad41da567b82460b52b3cc1db2ceb0c6c0aa566d8e060cc4169534d808e4d32b31c1db0fc2596e18d83b49f6b1a2c1474ebb882a0ff42068fb52c8a3aeab26cbf3298f088c41683cb274245d2268d4c709210f9626883e5107959162fb85f927f958c601f962580ba01f2b0ac68b0d753ea63858129062e0baa072c0e51f510c86190824a9ff3311c1b28c2881cb17cc2fb80e50ad23fe2421c90f10855096a128774ac27058410e8549103e510c3004fbf88ae19fc486890f11e22384217800112fd211642288e081cb03941fd8fbeac231894b2d560f88b20f7a763c3df297a3b1a9bec29726f9582631b84ea9d9f3b3c47255ef814a1a5422455d18e160baaadcc7df0bc13b2e00b80ce81cb17dc2fc841307e2017c76540e181c2039441e557ba99a1ee2424c03b109155e623783dea04b0c743f14b51a04a55e45a585bb16a155e62d185af16ad4efe56885a115b14c8e416932301ce1b2c9df544fa89e1bc2a7ec82b079151aea3588d4a9c753343dd54138e12504aa68c6590632092aa5fc041281552a61818244a92b1964a49c32529c550de3448440a7fb017c1f853d58d7e1aec3448480a70f1d2c0b0882706e20f2c4698871123e25bc0c4937b8a3a10243ba534990421e54a68504f80d2525281ac5eb0b661c749c394250ee1409654c95791535408e41a878e8f2320c43c8500faaea5032805c1f72925401e41b9460a007) (ReplayFast.packedGroup 6 0x12946e157d782da5f5c1ad5817874a0a2a80ec415203960566e584a51b795fae368881310222034a1386c309c25faac09c3710ac216e4a6357ed827e170440f85552fd917662ec95a4a6f70dc49bd57b386e25eca57fcaff2b555ece2ad97feae17005c1f955358aaa16d4bd94d4f8b6e16846a751a78b76469ca9a4773ae161dcabfec13f0b7e5ff2c08c13f0b525ff2c07c4a9084a4b9ac06c81b0422156c09f871d2ff5602e25784bb1bfd50a609f8c1683d3508c0f49428b0131ccc38b5429827e50a219dc15f0e9a0ceac03c01b07e523fe07384ad11fd5e8610a83caa2cf459cbd057dd844212d43024f25842a0cac79297dcb00b18c431b86deb00704f4bfe537b82c21d2c2b1821b104e0cac8e788d3123e25bc9bd57fd84225ff41e5580183f2184abffc13f0436170419597fd91a6235c43888812ed55fee0af874d2c955fe613a83a0ad9b0dac60e45db8bb61ad4b6657f790262024408880d284e4e8c11c823b2f095fd61ab835502d24ed2beac809101a0b8cbc2d7f506b51dde3bb8ad72f0a34223bbc7772faa33c29f0c19127c15fd60ff83a0afe71a1435d57f1846e08ec1aa57ef8d1e5a5abf6c2110c0224ec49c887110f65daebb581849117222c3cb897b0f755faeace820caa53566c0c89528afd31a1435e56d98db25b62bf3c17922395f7640d871d0ee145ee0b697dd1d9945768bd84ef22b95f961b28cbeafc7175ca3057e1902620440928152ad0f0dacb43496b92d639d2befd7df15ae156467a57df8ac6155c566568784365a1abeec71506b55a1e09e9686afb7010c0a957d98a6a14cc0b583f2acbb0f6c1eb8532997b597465e57d784760f6c38a863eafab1ddcbc28accafa7003400b81c701ad510e16d835681770d9c05d51a585f64692a11c555043a04fca219422ae6b5cd42ae854b19f533f667e854b0a7e33d267ecced0aae33f25bdd1cb07fe4702560c67717fd2a2e5bd8ac1159a051454547778ab6154c56947738eee1f9c3b956c581665b12390c5cf0b2d1c7e390871f18f55b1e2d885b319c917fe10b85ff127202cc43d96c6924314dc4908532afa3027414652cfa5f64a941fe92ceaf9f158c71057cd8b3207fc29c57cb82862db2be3c1632f8d5f0607388ff82c623fa4c2c985036d4e9640d821b274a5f02be4c161239d5f1e25288feaf6f206cbdb8776af8b38242528e30af8712e42568b1aaf830dc4195572186e25c8247fc3e30e9e23fabdfc55f103e5102bdec81b2aca1c7c9d24ce9af7a33a42528cdeaf7b12e42568cd8a4bb49b492e83fd249d4a5e94b837106da2b0294bcac706de328a8b3d1672592100c94b54f3843a40d438e87ef29e55eee09f818aaf73174ca4c57b792da1f02b25d64b0ee15ed61c8828a81f7007c00c80faaf67510c2ff57b185ae4de2b70d21b082a482a653c16d06b52e160b1851a96f7329c5c28b7a994f04f409f8ca6a77316e462f51eb843a086451d51a7a7721802892c825191d410eb709125234e47aa76ecedd23b2447417d91a283c7078c82157afa1fa1dac88057ada0365eae87e841521b1469e17d8303234d5ea61fc91c0af4f057cbbe57a58c2607dc2ca48ff91fe1242a32c4cf0a3536761b883651b39460691b91d49243059c274490182be0f8c3a7851d12422494480887728ca07940c45163a2ae458c1fe9180a5bf007c0cc92dea427484c1fe920aaf4712bc67457a1a2ce4ab291bd23723714e4e0f49392af3f04fc73a579d8b2e16440d0940caf37515c73a57998e9614724b6c96312d944ee4148604a24b5b84892511ba276446abcbc5cb0b2d4fee0f78490a0f34fec83c579586565334a9f5793882a10248db5791a07a46e420a91d4909f213c03a578f8aba5e36256972caf17152472a578980760f7abc3c12502dd33de67b85b719b55e162aa856119e95cc64169730af0704c4106577b81de5dea9d2d3a511a15e061fc92c6aeff12bc2618ce8aefb20a42619730aef7025c04d96db2e9212721f3c66907cd5de60d3819f09d15dde0c4896b0ee15dd60b68358aee715943c748cd919a2572bb8d22524220ff490b576fa226438c1fe90ecab2b157caca576da1324b1c1ff92dcabf357e44484fd38cd23f4aba3c1f926bd22e62b188b8a487460417b9242aa5704c4ba3536faaea13a282cc0331f0658da000c0331f0600027c2c1932a5654fa0f1c23d1f0a40c417b9058837b4dbc21741bb87220cb20c5c1bb03c206f20c3c18b03c6061abb5c1e9036d5da618185131d8d5d9e1c883b0aecb209c8e74df1962a0dbc6f85763988a12cc62654b99572313c1b28c2e966f152c2ab8b36a39f086ca5c51a196fa197288dd1cf22360bec8d05733812e5ccab84cab918ee155464450b5ae12470c23290b4aec30c649dd575f9c0e1a747055425904a5092baec5cf0fc55d6e2dd94c6aeb3069c1d0575780d24ed2baacdd1095a37aaba9c31d0f060e12b97c0652e5d5d4634e869f18c5410e7c29042ae9f086cba6c3cb1e4a1dd2ba5cddd2e5a398283cd09320f241b2ba4c0670a4e0fd2ba3c39305d52e362af8b8cae2f3224b8b8c4e867721c445d896f0676061417d8770ae8b456c83d918eae870a34ba0c00f2e7f005c03e573d90361d340af93daae771e0c32e573980ba016c1ad4ecb801a3b2ab9bc36b17e55cd656b8d090a9233f2b99c1c5019d)) (q (ReplayFast.packedGroup 6 0x1f84c26473b8dfa1caa399d1bb223213fc8e246339006203482694c1150a0adc3678633061a0c9c18c97f50f126292319c1132b1641340658a85101220341d280c90186200c319873730ce5b2c3f191a10b9e4e8a319d58b209a53045428809101a0adc40197eb0fc6409439d8733062218cc1aa98a58ae26292c56cb8d26ed5fae089958b209a032c54283a50192030c2e787df0cba4e8e83386d107ae60ccb6f801b003206a4bf54a85a09a5304401880d2dc22a149cf83190cb61e242b8830d171a0d549d14a85b14e2a1415d58abaeaa506ca5d8d39895e31aa542c3a5209a030c065958b2982044c0858d390e76419c54298a98e6e15c269cc6db1026202440888030fc6173c32e9067150a5b7cba48d38b14f1b7415d58a5971a4e8e4c39376a44b1cec912463390262024408880d0c664e8a912c733284d413682686d124495f3ebe784b90986279abe7c9e509762822826c80d209a5f4c15d904d2f9e0ea45c686dd30365b7c83c504daf9e0aec36b86db0dba4ecc82658a397fa506c5f954bb9912506c627504dab16044c0858809100615c439b83a90fc64134a5d5809860a0c64c04865d27fd62861c18305194d627e36a93a930795f3e40181130c26172cacb83a90216419c33597cf209962762578c54b033493c82f841524d95f4e39b96caab175f4c35b989d0226032c061958b20ce2a1636e86db07ae0fbcb6f98190036006454293ff09ba0e940d4589d8dea0aeaac5c6f52fa6530415d85692b16419ac36d4c10ae1562e36d97490dba032406586b702260f5cb6f801b00320e94ac557d38dea0ea4c0d82bb0dba5b7c83356e185660aea912c3a920ce606cb6f504d90262044ba496df2fa60832824d15b081e40b2820d04120924134206904aa0835b8420d986ca027404c14a9010a0430a4c9124f9ba0423e6c82058178d1e605a860c2952181626e401880d30c5626624980d8a62b4c5495e92cb09e24ad298ad89909de141c98a5899a63613ec986585184766142a75c03529d5625e14c9488b12b1bf43924a578e2a295aafbc089052657dac49c037204d62463278244b11f1f7c19654eb8d020a5c04494eb0171623632693cab117411c14a9036b10747fc14a91aab04315a4c1085deae4f1cec32e54bb9026204440685690bbe620cb9397cca48752ec921588986e22c8ac12c80910066092812c80910064092c35d86b0976130c6e1546b905651aca4058878b46380ac42c82703223d52c41c1ff0ad2177c2c08538ae5332f4b948ad6b1034a2414c91b0a5df4974206840324952e7e6e38dbd17462c246e28d71104604fc10883692ff52a3e5478b9ea487490c977587f90262044c3ed57509c92a3e1b88a8eb0f7004c01080d6a89f44ec33b944eb0f319dc3785819901a19acbec9832af9f0e94be7536f902620449b757cf90261b5436c93a92ef6127406b974900225f3a8bbd17709f64562baad7632ea96026404880d30112e365c698191676155c5aa587786ce0dc45795875823a1bcac39c82b0ddd61c670f83dd1cc136666cc836516a561be1ff90eaab171a1440988091022567408b820d08f611f406181a90b22147c26e958b0cda18fac36c40f241d516e414945ab0d7371425c8deaa743088c41686052742552ac34c47d022d1bae41586eab0cf200c40698658e6e1e22c31c7370f15618641586eb2ab7257ca3f4add95ba2b4c5a5955b160934a66788db11cb2556c694585f8186032499b505985264162bc1c1f9040e045aa5dd2430436085454d548f8b56523a94ec797032226164c287bc973f2e7c1b28a9e9d0f5e0c1764e4d8b5e54fa724ce4d1d0e12bc724522b8e46459a8a5d14b235e0bdc9154d39841a00640d445538e3a154c2d99532938b34e494e89c508e611bc950548f904252eca4795aa908f1754244418f831e211ac2ed3a71d99616e02b8262925b170449658598d3656aa57fcaff29b1049e01f812702a552662e694989447086c1088a22b0af1a1435c58558b422ea2c29c2230c096146bc1802494af04d42744a4d8b961f8a524c5e108fd0f9e02b83e6943f00f403c4a15943e28541b883691491287e52b8a1f06ca2932301c81f0c05613e0fb8612b033158cc0c5621801a5882c26c591035159ee37f967ab09715b430a57cd90122034be657c3af862cbc2528b22951f2a441b38a8ea4bf0ff488d5253a4be494c93e5849898612bc597584782da15b2bc1c813102204b4bc1584590560f2ac21c57126ed5326a648420b08319ac1fb583f8e160ba2c1ec0ef093960ee413974c80d703ac03555f395fa0d9c58a4d9d9b3a57caba7c8272e9d490e1118217043a2a425a4d24323c12b7e56f9376966f2cdc2a685630ab2395a59bcb37167e14fc5a45839a10a4a9420a92fab06f54dcabb5835803e0baa6f8cdf11a8d60ce33583ee8c2308a430846df8c4a1b7abe7c1a92db55606be78b22aaef55dcac052ef962608445d54f61a5c24a949778f6125f11b7e31386deab17204c408880d00d614e41ed958ab0631a3422253eb8e164faac17c097012a083251bca3b095a28dac16c06307e54fee3a583e327f61472c15c68f051960a62dc8c56b04f02841065825864e1f8ac11c30d0741608626e8538b03f18f4274581d899a5682c0dc00d002e035ac0cc55f0ab2398a6e7cdcf097212b46dd4dcf9b9e) (q (ReplayFast.packedGroup 6 0x4c00a81a930120834291987ea54309bcba081150dbe4f5c950807ca7af0e941d490251026204400e801b00324fc4c04858103514a862b486df06325c9c13781110db61b5c1d283a9204a20340098015301218fc291982127ae120a8c9c47928cd42ee85d8299052e464a85dd0bb052a42aa8f4c68d088140868f49021222543d687a845308ca4a8287ad0e3089a43d2968c3832aee5f5c9b34407a5a24a3c20392a8a5a310441fd92d0ae2f4cb496754a5a54a3d8623790f89877004c00d807c8dbf629c1d486de950b017cb6f46df8dbe5304921880d18765f4c1c1826f0d320d7436283052e725b7ca9b95772e2d1b7e1d498a72fd21b7c076826f0c4a5bfc3148a849c930fec208840b25a12a164018c3b0fc21844182880d2fa60d74137806d10262024408974107062e3478b97392a6e5e7403e84e31ec20044c3597c31c922a1408a94a52ec9257e10d895eaf8f4c44896850909de45f28ccd1991cc15e8e6ed8ba70b463762bc5d40309015dfe25d8c88aed700fcbf04c3b98760aeab62c18928ae0f1aac5c66b09265bfaab3c05d2b1551b62e288df925e237a989c45521dd30ee3f0880328c24c4c13786dd07521f841d28c290a760d742b48523187612049ebc0ed1026204408a9575041a4e8e051858b035130ee92186990d8a30ea989c3a90fc230a434c880328c209bc36d86dd2dfe14ec1ae88090d8a203492185690a7207fc0b5859500fa003cb718481187544a6bbf8bfea23f13fc86d50b18fc2184a80fd31309fa463a694cd29274644a2694c4fb0a26447a05bc1b10296002405b4c3ba65a407a61cc29327ad30a6088826e95bb16d42d48c808c67026c23d80d684df2b7431989772f0630a430a880d2fa61b4c367826f06b2261c5b74c31b032102c20c905a96df2e3493e426f901a5f4c1378b6f0cd92bbe8588aee9853203456e863312ee5f4c1c186150d9e5e0cc57826f16df54dcabb907895bb18cc4bb86d10d9e2b74114811716c360b48334addb16618cc4bb86f50da61b4456e82290bb25304bc18117074a036c075958b204a172c2cd835d0a761b1461483830aca2d846188c23188a310cbe38c4896c32d845b584a516d12b761d4924306ba14ec4bb86d30da218cc37a90250632605c2cd83a516de2b74c5a8c4d181630d46228277095a487256ec59b28da173c56e4c3198720ee410a83c711ae220447581b9186217c40fa8c3b016632dcab34adda8360f1c46988d7119e21c444088c515ba34a409f976aa8db506c1e388d711022ff462e96c51879487685f921c98532034c524b6f96e6531c5b34b6586ce30a25b0cb6f16c22dacbe08b64a8a30c1c1ad4c6784524f3261dcaad02c2316261cc193032230ea618cc6518d230e46188c668cdb19b4136495f92be61128ccd199167a4ee629e8b46a3331554bc546ef9052514437749378322039c49b5197a6de14e2826c54318f925de4bb82290c6663024bbd3b912ee0c64c12859b0c662034c3396e105761b748268b8d315660624bbc6333186465c9dc8809100625dc39b989b0fc614ec2cd98a3232e0aec36e880310124ee44bb87370fc6166cc4d853b315646cc31990bf233125de15d86dd0d8a25dc5f98bff18022ff4bbf946c92ef465c15d82a123665b84319880d2332404c82690bf083625da8ccd19723664662a36c82b0cee1574111946c9a0f5d54a0d97a31a0d465e31998c3101a62c439b96cb0a764ee4c6390250b360d7431982bb236662d436e98ab217f465c14a90bea32f42bc14b919699db2b342a68cecb18f18cc15d86dd01da045c1078229044a62c41ae86c5318e14ecb8b58c7901a5f4a612caad18860d946124977a40a25dc86758c598c261dc621553597e62a8c1b88c00a40f419492c8415251146ce15782baa33318cc9dc96e12332430686091b2a33320343199867209943068688293240d40ce10b813f2a69404e8199012a16343048cc82972161488e621936918b940ce14b8299206525064a0846b08c6435a577d22322160a4c8f1497792ee2bbcb78527da4d2418420d927ca773200c9dc87e10c220ea4c62880d2fa61a6431986c52dc20aec82686dd24862e34b8b58c5901a4ee4be998b092bf257c37553b98c664ee4c61c22931830aecc5fc0ed022d4136bc1904cb0e761cca3f58bd991e313c1b88ab8a7734ee4c59d8670ae14ee61ae853b0c661b141d493b929820aec36e80ed316562ee5f9972d17f962ce34c8117041e5c5e80f96a1ad4212bc2618c6aa03f62ccb8b5019a0320ff480f58b9901a62842b658b796da02cc5fc538784364e1a9dcc6330d3214ec15d80ed0dba1b1408b822927724cb699696a0b0e7257cc39562d812658b2a19d4331e2d424628684f5212162cec5b945b16e54ee61d498b3248662dca5d93b9191162dea2d94ad189962d65f994c717f962ce5448b7316ea2dac10e84b328b562c631996e12f0662be4068383314b0c141ad51df89de477ac26c997137615244df57eb955a31841b88c42a2a3450c8a884fb2291588e326864723d1570e324864f0caa4b1aac5c66d276949e633682b327694946ae1873aa06340c428984fd24f140c692d84ff24a140aeac59027205613ec818558bab16144c27e9090ab1741d427f906aa74713f48ef4fbf9f7e588a8d0c6ff0e5541361ac89869a77004469d4a85874a) (ReplayFast.packedGroup 6 0x17c42f58427089611f47d686e931b2241426598dd81fa287a213c111084d043e08796da81a300f49d4849501361614106810f01a1282e2f685ef0dfa13dcc6e8a0b09a5637e4cd8152b1bb17b42f587b709ee1712c6dc05f27216366316862b0bda17bc473890b3196136c7c6811931af026c01258d5a8123c02c69d82f021e287a806c5ed0bde13ec37e900d12fd63463db85c4b19f00940878124a01b51342694fb1a01a3ec2c66c09501364d12c65c5f10bda19fc214442b811610aa806c40d2019632626580fd00f5631e0d885c689ab17b42f7811f09a9630e0958024b18320e4306463383ae18cac5cc70305a5541689d95050a394fce36893f32a9962ce39787352db162c61e18757102d3c1e0528f06b15f01a4aa057938eaa1e22994c8390da2184c0fd84a0a273004c01080d2a2334ca4139503ba2320c0c17c913896f740ecbc98b7aaa8319cc1f9503ba07e40e41fe903aa33f0e64aa05119a2320bec8cf55c58ca65712c55c7110e1a205ac53c759102e1c4429c58a58e0e1c1440b58a3842602b40dc589b8f460e827bdc14d029e03c2154c0e705513de67bd8f7904195c56415822309865c52c47c7530ea218fac46c3cb03de234c4389542a72b087c1b29517272961fe3f887b8b0f31a2cb675867906a50d43a8872f0f1151e610f9479020d56460b0874b104e0f2c4698871123e25bc73a959109fe1dc2bccc1610a9e5e62c12c6dd27f64d52aa1c2192a856086a2b9844ad6720a4b595817905e1f8ac04c7f50de15ace11084c90c09263e41886d12a1a03bcb599335131e017c368934510621be4355932f28120894bf4c7e103bd5ace088898f81de1b449a293350bf220c411281172d92031cc0496b30bf21b444c780a92fd16026407866f30124cbc9d4820d2fae17d2c04c8310d121be24c7c831131e205c3d093a8b00f1cbcb6557e983ae09eabecc8310df15f5e296806707e95ee63aa8536aeeb18bc31b9774af2f189431497d912425dd6274801907e55d5e3448448ae4f0fbcc19966f8cde205a38fc71f2cdd5c5e2fa87a129e21f8ab70c31d075959de80f92b32e8959be60e8c790e46324ab2ac677183558ae11b82b4a7f7500c15a47738cee1dcc9fd54dda9ba0d6a031c06307e1588e10f8746a7f7208cc3c49578d8e208c33b86f112ae257448f93faac0b51e40825161a2c245ba9b2c037048a4d940a353fb92064fea772c6571dca1aeaafbc70909c5407e80f92c8abc718d4c03555581e20afaa50d4a10211554e363933a854f1e5c15354ef8c4a18bc35d54eb851e0ad2a6fc3ef07ea018c9a2407b80be01eaa55cc790cee31daa33c6771909513e10980ad1f09510e3488440a7d71a1c35d53d790121ffc37c53b19046130ca2748ad870a4de21c7c82704464fbc2ae94de854f09dc41586c9071e0a9c0f281eb2aa50e3e45688ab118e233c1c781e128fd4d4641b935ea67720aca5583c8a5df195427e811f2b994ba6b15823ea2c3454c1fe9160a1eb0f5c87a4df39052207c6f952d18b6a16745d452a1a49e1044936525da4ba4bbc92b83f924c1494e0159676a49b1954b11521d83b24cea8f8c6993119288e10c8a22862b0c549f551b38f425e5a8cbc75b288545ee3b0917a89c31d642705191805a256a883c64f2cdd43463d097b89d0f1d84bba4c298ce65d5a4c6c3d726a10f961af95e287a30f441f243bb878a53ba137c26f185226341dd97410912120c2e7881193425b8a1ddc8111006565c137974118520eec408989b131a2684c1889412fd662b24d0c6dd0da20aea408c9a1100609bca3085cb131a0ea408a810d02220eec07e9867101a5d0461d899b2ed615b44088041049a47c403e86290d86017c8cb4811b0ce1ec4c4783a50ada204c40881a9041a149c0b689871d0e42c431b92ef051e434494449a1877662ca4c6c8031342565c4d083bb04de1bd415d96e10dba1b6cb7f9867101a441c4c3898d2eea1adcabb9716a20f619c36e86db2dfe2e3492949a18776619c40189a10ae143d6335863e92834ec44a090f4a1a3495c32690cf240a53ac92b50b1a1624344231846b219143468658471249d42c6937925908ca4342812c2992321341e228924c93f74ae4883845925d1268611490b0931b20344c3898d2fe20d5416d93fe926f00ccafb46dfa196480414991ac877720341dd89372fa609bc4cd974106f2341c1d283a9204a204c40886df0452172c2b2810d03524fc4aaa499b8022006403e46df84de5d0468390250dbe1b442b4899b0b9e5b8c241499b84de5d0436f86d1306230ec6838319204a1b3cb7f85df2f9a0f6c26e9727284d24de13797411a0e0e941d490251026204401e810f126e01f42e79466877730a436f86d31a0e605c812859b063209bcab386d106ba01b440698b9315e628430a815d2aee0eea49bc26f007a5d04b2a45478a8e27ec4d045478a8e267c2a789f88a8f15842a3899a87770e94577921d23663344b028cc11936332441283bb126d487668494c719a946cea63976515a5341e37a86dfb14e0c7415d88030dbe09bc54291b32dc2044436d86d7204a166c18c880d2542565c68350ffa17e487487f829323ad341eb9397d325a22bbc68392cea54309bcba0811501da1b7c1d283a9204a204c40892a10b964f5c03e9467803206a49f853d7874a0ea440988110022))))) (q (q (q (ReplayFast.packedGroup 6 0x3a3a76fc7f703ce07c43f593609d1f17849e985709c5b203424985389a0303fc483c51f07f23ef204fc0d10d463ec42f885ed0bd217ac48385231a02112471f84411c5a003c04f85d70a263e94748820c9a03241c28f8d010416204c2504d0181a2241c291851f07b23ec42f685e90bd60834b6d809f092e03dc68089fd1cb2144c2f483f9081e3c14759812b2a31340628f85e90c0e62ac274801100f20fe42078eb2920f03443518fb10bda17a448393a90882340427d8e0308ca3a3c1fc8ee91dbd34062f48e9d1dd20fe47db49079a02034407f8fb1120e3912774c527092a0832722c1390b3614ec2f681ed03ce07c42f58e590bae2ce45e6840f1c8751740c14d018d460344484c0ff1f623fbc78d84fb084e243c470936d089611949d48ef081a31a8c07f8fb10bd215f42c28a0b1c86242421f8e450c12181c2e68ea11fde13ec213890f11c2034407f8ea107b2043c2f48d011dd21b0c1068495092e14e4c538f1c9dd303fc01f8e8d881e3b2272dc40f1d19034678d936d08ca0fe42078ef11f7a3b2429380d09c8b3ec407f8a0b0afa241c4848fb1021e03fc3518a0b1c860f642f485eb1c0a27d423184651c8a63c48044e459d1e259c75149099f6203fc3518a0b1c864ecc48484651de1390e2be85f10bd6172421989071c5d3406009802302a52c3674d810f0bd2004c0218edb08d663c47d64905861a4cf2351c0ff1f621a243518439087a24142658908941703fc7d349098be217ac6fc85cb0aca37d46ff871d1bf91a8e34486a3120b03fc80446a39f6224243468691120a1a8a484c5f10bda17ac21a8e3f0aca17547168e430e3a3912482c0ff1f6217b42f489050c0e3a847d3881708c61484701890789f63fba482c5ed0bd6385c34f8d008d471a34344869101fe3ec42f685e91d421a8c30386f9102e396c29088659fde13ec7d346a38d1a1a242f885ed0bd639ec71f86f9106210d42ee44cb88c63e9a07fcfb10bda17a42f588650dd21034c7c98ff0d463a6c07f844b08a211ac7c68edb0996241429289070d221a3440b8607265610f425e8a7e920f149c74d85e92e1a4ea424a8585041a074c06898fc920b3e3404d86191f321a64482970d2752124c2f785eb120e394c7398b0d0df21c744188e76920f17bc30385cd319e1be478084ff1ca924162f885ef0bd618bc34688ef087a0fdc71b85cd2c4123be2f685ef0bd639acc708e6c8c33147c2be96ef0c6e138a265c40d0836044475640ff8d4663fcc7c8fb110ca10342f685ef01fe3b6c30c8f8d0996241448588ef1f321bf421384db03ba13fc08c97db1e0123be28f99028997103437485f10bd6132c20d80fd1d5a017c50f4619881a1ba42f885eb319623bc20d89071d5a132c02f98dc81ff63fc432840d0dd217c42f586191f1a632c47788e7120e253c2658ee901fe3caa30fc2ab18511866c7f8fb110ca1034087841b1d5a1864b548f2a8c33103420d8ead00be6354206841b1d5a186437485f10bd63f3444a89093191186614c840d0dd21914007803f1e020c0c7e6888d112225447818eb70c32187430f8f4b28060e447af811d20051a8ec7f98f91f62219420686e90d3219142f785eb1f46119c50587b71f321a8c28f8f8d08363ab4b0b958b0c626364c7d8e151c1e384441986f8b1ff1034c7f59038bda17bc23c857d1c19640609585cf09c963fe2018f86b1fb106c75658fb8bda17bc28f93fd08663942c7cc417081a3e727e4c9310b8d3f16344863e9e131bd440b4ee39dc63f247848fc4886317c42f680930d0610c2c7bc6bf31eb20ccacb58f38da2127ac78c6bd0d821b4441887a1102e1d6478e4f0f811209fa432cfb1081a100c20d84171f5a3e1c7568f9d297e3cacc788f991e1e13fc43258f180be3a6cb0b851f0c624ff4271940d0342004409780790ad208a4b6d561d80825872787c4271226225c7878864a68f20cc306400183560002351c67f31964d1c3514f0f806e3c3ac77c46714152c362f885ef0bd638dc58686d131db20d437c58eb906a63a63aa8786b1cf00640a958e5892a60b2c71c1db061e055207fc0fd01fe3ab403dc04100f5638630386f89d8b3b143919382b1b313dc2888f992b923c02319c0430c65634e23d809b01a5043e0878fb0b1a317bc70058cf80860c2c0a94f09a43a3c22ab6c03f1f4918ae3f086be885717c42f6842a885317b42f598d0884f17b42f786fd09a5043e316862b0c4e190431285ed0bd217bc213840f081a102c1fc8ec91d423fdc7de96ff2e92017c7a3851f1fde13ec37e84d3121e238421480ef021e0f7c9b68027006a3c6c77898d3319d043e750844b08ca11842268ef120023f2c0878585275110a650f80791de2009c23283de884f3e9c20d8ead00fe3e9c2018f8708363ab420b8f9d084e18947a3851f1f325bfc02f974901de10a408a8edb00be3a6c2f496a71e5600ccc6c84ff2ada3c02c6cc6fd0bda17bc2698913112e3c3c432d51d1e0110a637e8e9b0c5a18ac2f685e90bde06ac112820d032e009c01f80411e023cac27f830309a621949b544278c4a3d1cb7f805f1d3618b43158427143e03bc060822529e9109e3128f470a3e3e64b7f98d91f46109c2f786fd0bda13dc269890d11e2189c2f8844b14163eb423d8f8d26aa5a5c21486831e95636601e86251e8e147c7cc86fd00be) (ReplayFast.packedGroup 6 0x79c0f887eb253a01c40db497b8bd603442f8809f01fe24246fc49078be217ac06884cb013e03fc7d890d10f42107c2e78df9120e16640d085eb0be22f1c5978ee3027e3e34780845302a6010c76d49078be217ac0688fb101fe027c265841f0b9e37e48688bc7165e3b8c09f8f8d1e02114c90e8eda899703442f885eb1c5e03442f785eb1ca6241c26580d1013e043c2f589f513ee399474787a10da25b6473084dd097616442e78e04920f03442f685eb1cb1132e06885ed0bd6396406885f10bd638bc087809f01a2132c2f5890709360f5c4fa8e8e920f1b44404880d021e027c06884cb0fe61fac2f589f513ee3984b6c84bb098e13747028a6f2f9a164477a85990e2e03bc1f5859b179e07dc0d281a7058a61446d8959b019223144bd87bd0d32120a43ec4dd2db1132e06885ef0bd6394a068c09f0be217bc48380d110fa132c71594c51c0212ec47798f31ca921f650585f10bde38f4a628e15097612f473c98f314f9132e07f8fb10996182443944cb81a2132c41b8907013e17c42f786130b9221f458f8b2d097612f45a398f3143521f604f8907099620dc068947d0c26172443e89858be217bc5db8bc5097612f45eb98f3145121f626580d10b923ec4391883728fa241c04f85ef027e21f46a681551dc63c0243ec59b013e14ec7d8813f0e461fcc0f681e703e21fac496898500e321f44388183081e01c47c68f0108a2632c19288f51e56225cc4840d1920e027c2f681ed03ce1fac2f78e51168638d470680d10bae17545ea8e711bc624b443d9472941720cc50549099f9611347d344cb920e027c7d885f10bde38b477d85c90b963c0c4848e2b11de132c24f490994f63ec438e890894f717c42f78e3b099612f424f8a7a92133ec42f885ef1c7a12f4265849f12113c0e7098e150e3a380277dc5ed0bde39bc71a8e0d0baa394438e8e709c6b17bc2f685f11c6a12ec25e8e6d31e629da716c90701a2027c716952f2dad38b648380ff1f6217c42f78e2c9417172cc2791b2920f282c07f8fb11f4e13ec4838fee9dc7118427d8465089a144c7714edf858a54a2747c49b268a147c1f482010f4a166272dc525102d3406be6849a8f4b1e943d4863e9417282c2b2809f0a7603fc3fb85f103ce29ac2e48e5b1d7a3a3c6804ebd8fee079c58e8e431b793a3e2f8809f0aca282c07f8a6b0b92396c2e5853b0fee079c25e84cb093e29447218a18899703fc08786d130ae132c8044e5b9c62382425d84bd1cce63cc5394a0b8aca03fc2f88a6b141638c4a628e8f1c11282e07f853b0aca29ac3fb85f103ce282ca628d019b96390c5954a0b81fe14ec7478b1d1a0236f2474c6d12689027e29d809f11d2396c75e856501fe3ec474788731f4e36f47048b1d06e2282a75ec8e9013e03fc7d885eb20023e9c230850d1c09396e474809f0bde17ac72d8e0f1d1f03fc80084611f4d396e474809f1cb663442f784bb1d1e51844774e8f8bde20e472a4e5b813e03fc4398fb09c8b17bc25e83dd145216fc7d14e4386e260ea4fcc5ef0bd617c471b883728c212f453248e9813e03fc7d885f10bde23a421989f91c5b21cc7154d0186e23e9c505c40f1dbd27e64fc88e90866027c07f8fb1083e17c42b288731c6127e64748433013e14ec07f8fb10be240044398dcb165627e4505441fa00217c42f5841f1c5d29ae29d87f70bda079c3f58e5d167237641b8974c91d3027c06888e90a7603fc7d885ed200221cc72e89f916723764505cfef06e2147c76f84051f7927e607f8fb131de109c804890f08f623847d38ef10ca255e24b5c0ef094123a604f80d101fe3ec42f685eb0aca3964439d001083f14347d340d18a7603fc7d885f10bda17a40f381f10bde17ac71a8e6b01a239b4ad2951f26521b4441c8a7717aa0f8430981fd16863944039813f030621cc474841f09f614347f598ab09c503462f785ed1bc614ec07f8fb101a239bc72885ed0bd617bc73587f703e21fac38e8e7128b22d0c5ea813f06e225ac3ba40d18bda17ac2f78e6b200e131c53b409f8a7617c42f681ed03ce07c42f785eb0b36027c068847908ee27e471a8e6b0c0e175c7288bd5168604fc5058e6d098e29dc633806d1c85282e2f685ef0be24f3c71a49f98be217bc2f585c9086638da351c5f10bde17ac7078e37097612f4739933514f1034606886a2921329f438e8a7a91df12f453546a381fe159e7de83f91f4d034604f85ed0bde17ac0688e0f11de3832068c09f07b217c42f785eb01a2160c35188ef1c6e124c4848567097639ca2b3c5ef0bd627e408785e90ace623c77d490981fe3a82477c5850b06027c07f85e90c12181c477849509262424ba48f47041a396c74d49098bd219bc750881691df17a475097268d4718bc21e83ee81a3027c2f885ed0bde38d424984bb097a29dc068868911dd03462f785ed0be238d42f58e6b01fe4ea42238c67003e3d1ca8e863109d624247d3409f941603fc1fc8fbd1f62034468086a31e06027c0518447081e175c28f81271c8a2422093c51309f63c440938ebc9a03340406886a31e06027c0518449040207fc1ec810f1f6238b4250852507d217ac2f689fd040617a472c8e8f0a2613ec0e18f109e0703441ec810f1f6217c42f685e90bd607e40fd81fd0c1227f471f8d011c5a128429283e91cb2144c27d8f11039e)) (q (ReplayFast.packedGroup 6 0x27c13c8741028201e4a62947d0a761fdc26d84a10a4a28245948a9316121704792987707861c8a504c09f0e321fdc3f981ed03ce07c43f58a051746281e1b8977708365d3a502c719027e592c1ae836914023624501c31126f128062e09527125909e603c88730b962804505414180f221cca3e814104f2172c500c61303ee056c28f89f789b6128213cc87300f251f40a0809f298a15942f482790b36184ca3081fd09b6629439e86570df2277471284c714c5277623084671f5909e6439807928fa05042b284db0942149428f8278916f195c39e98a51d3a3a6c27e88b684f3027c3a082790e4717a440b8583200210347d14279813e3a7474d84fd06523a420a0c09f298a159429d9345093a282c368851f2ca216444fa859b0e4601c604f874105de2c9c5df8e2900e236a203cc56710e6027c2f6814104f24d1424e86d50da20f5c28f83eb13ba159403c8a05169e3a0487a84bb098e195c70d8a8308fe521424185d504520324bf08bdf1d0a340c09f869d1e3d01e62f6807910ca12ec500863e80f317b44fb840d083619dc7cc8ead169a386403c94852ed62f7409f8f0093ef14ec04f87190fee17b40f381f10fd63e9c3b78fef081e25cc27e84f51d9221d478d9001030600fc3048b21290a5f824eec6d10daa027c2f685eb13fa39ec87a84bb098e195c70b8a7f090611fc06595b884f321cc13c89098a3e114a2b3c6d907d2128213cc27909b7124c229d8ff0acd09e643984530bd2128413c83c312123e9c7f7840f09b5242643984a10a4a17a41e188170d220fac2298141013e103420d8f991d5a01e43098ee90f8a210e1cd87ae84f312841f5887308a609e4421840d08363e64756890900f318241148fa300f213e401f8f00921321cc25085250bd2103474d88170d22149c0a0809f0bda184cb2387c50df23eb43d786e92ac22d347408bdd1b2a3a0c4ea980c90873e9c43984a108a617a42078ea11fde136e76484fd09ea3c6c800803f0c123ba409281c302a5114e439857104f317b42f5856519010506439809f0bda17a42f5870b08a6050439887830aca35949bc8b4b1b260d8474c8f81314a100c2498f72828317b404f87090e161bec2f485ef1212280c5038b4f13ba62941e283c307823ac4b1a8e9d1d2e3a5445b8d2b1b2e36cc12a812309b6050413c884293bb17b436884931d02519c2b349d5956a0da461548b78e121c2c37d85ed0bde0f0c7588e9d1d2e3a4409184db19de244c74c88b715e259b2484c09f0e1614ec48485ed156924262f6890706ba0dc41b493791aed241e04f87190fee079c0f887eb11671dc44b988750312106c2078fa688a74d54229887d813e1c2438586fb121221f2229c09f0e121c2c31b86fb081a3e347af89071166114c76d48b38bda17bc7c68f991db6048c26d88b30855241e2f685ef2d2e3e347cc8f4b0246136c459843090fb17b42f78fcb1ed63fbc09184db121a23c4c658431085640247ac954f1de10f661ec86571f8921ce4398f9d082e3e9a439c40d08163fda432c09f0cae1c8e26e86a39f9e11347d644dd88a2118c7c644cb8342009221cc4390b9e1abc23f441f883e3e742078ec0883f10642058eac87b7080424a8598857b08949e6410fa99e0f2a07fc0ff150212ec52e40ff897a131c70c409f813e03fc7fb840b1f4d03462f585ed1901027e2f885ed0bde17ac04f80d1021e39ac71f935507b6147c24d983d0da20af21edc4cb01fe21947d8412784021662087c41f01a2027c08785ef0bd6137409383db0e461a8c73b8a0d10f91a8e20f809f01a2137409387230da20f6c0878873120e173c35197cf10f921ce04f841f01a2137409387230da2132c07f8fb10bde17ac28f8e730976383c2e788728e4717bc2f5934509360804077851f14f239dc25e93d91c1d049e26e841f01a2027c08785eb0e4634041eb8127268a3a3c1008a0d0f421662093c09f1012166477a841f01a213743918d0107d614941eb859113ea132c07f8fb10bd6275425d84c713ba173c5438a0d024d277636888090b36132c068810f0fe607b40f385eb2f9e179c5dd8da714c25b6413787171aa20b149f093ab10f1275604f88090b3206840d2841f0da21b5406884dd0e4634041f583d70b22132c7d885eb14123a2401285cf1c3e61c45868f9909fe3c02391c5910bde17ac73b87a10b9e1664707820109764d143688e7289bb03442b4809f09ba27d47d8810f01a2132c20f89f70e4614ec2f58d0107ae28a49a28e8f01de27544ee8995097a267c4f2897b0ba2269a514c10f01a2132c20f8fb101fe027c4fb859b09ba27d468083d70a4a202477a8a290f62179c2cc83eb0e4614ec2f584c71456049c4ea89dd134e25ec4cf4127834206940fb83d7004a03249e6806d024e3e9a514c6d11012079c2f58a091b6a2f8cb6c8a2916a528ae40481e70bd626545158a4f2db22874514c717027e3b7a26ec10f013e034420f85eb07b615a428f84dd093660f436896d9132a131c50449f78b22241c28f8568920f126c24e88092a4116462c88593101254b220fc0d101fe3ec4483841e92f7170403849078be217ac06885ef1c6e03fc483851f0acd01c609f8070920f166c2f885eb01a23ec426589071c962cbc3918d59013e14ec4bd85d1178e04fc4fa80711b5912de25b938293eb069ca5a407183da) (q (ReplayFast.packedGroup 6 0x13f478a441f80da107a26dc07110de027a13cc5eb07b617b40388e17097639ec41a827887b71dbc03887ff1006027c38483db0866136c31b89dd0f9e1bdc35c476f8ede01c43ff8803013e1c241ed843309b616540ff88010bde17ac707853510df1dfc2b8476f80e21ffc401809f0e120f6c21984db2dda16540fb86290fee079c41b88391066183cafd853b13ba1dbc5de8a9317462efc33b8e428edf027c29d876f0e1621bc9bc835d18c621f47048b272ffe371a43ec53b013e1c643fb81e70fd61dc44ba88d910fa2c94c228b0890fb14ec483486f8a76027c38c81e70fd62e7c4378e0b165238a46c4813f06e25fea437c09f0e321fcc0f681e70fd621bc43e8e0914022c9a43ec53b0fee145c351486f9b02361cbd98af28edf17bc7008e1307d62eda1edc49b07b64d1226dc071013e21cc3bf86070ae101c62f5807109b631d235cc6570d711c8ead38037023a4fa226dc4db00e217bc63844db80e221cc26d94c50b31136e26d88730aca14ec038872289b721cc03885ed09b631ca2ccc5ed0aca397459c853b013e1c643fb81e703e21fac6ec859914d5136ea62807109b6315a351cb1d013e1c643fb81e703e21fac6de8ebd0b330dc420d977689b7027ca6285990b96159403885e90976136c35183b30e7a1dbc50498a48d47027ca6285cb0aca18242f48a712ca203bc24f8a090942161477444db89761b4426d8a7101de1a8a3b7cd27013d1666038809f0e321fdc0f381f10fd61834a30853b0b3215943b78a1914e629441b888b28edf166430685650a7601c404f87190fee17b40f381f10fd61dbca628723813e1c643fb81e703e21fac25e8b1d1b7a1c8c704476f9bb22ce472e872380e61c8a2ccc0710bda17bc7288071298a1664c68472386e25dda2ccc07128c217bc47745918bda17bc6f183711685145e1b38f2487d736fc70a97b3163d060e2f685ef17aa53145db40798e0e1c24b76407180f201c42f785eb18f901e603c94c528fa060c038809f0bde2c7c54b83dd097a12ec2df8fa314362d1c0778590830701c404f94c510e651f42f485ef0ada1de422981411e8e189431886d907d61d140c18bd9130a2edc2de84950e460f74afd85911f45060e17785e9013e1de41f59399028201b429d947d0e32079c0f885ef027e060c43789170ede166c28a8517099a0f742cc8e1512f636923b7c1f10a76079c0a0806d027e060c437887b0bde51847228dbf186e38542e0942e87d71e842e5881701ff07f430940798bda01c42f78b43013e1c643f981ed03ce1fac1f5807914ee51842c88e6d09763834a4294c101fd164636886f9268a195c3ed849988ee3cf203cc071013e1c643f985ed03da079c3f585ef097a131c7068e6d290a1b4437c8bd50d6a01e21f5c071013e1c643f985ed03da079c3f585ef03f603bc3098a77097a3834a4285d501ff2f5403cca011ce101c604f85ed0bd201e40fd820b01de01c407f83eb26be15943098a83098e3a0436898a52c8e1be21f5c09f0bda17a42f589ff13fa29fc73e8755098e39ec36898a5102e1be432b86870c7e0fa422940ff80e203fc06843b38cae1be207fc0ff00f203bc1d983eb07f201fc75943eb80fe3ab21d9c40f080a3e1a07fc07903f6184c3b2807101ee03bc105809f0bda17a424c8495314a591c37c80ff0906287c0a0c9f71d1a3e9a038c07901de082c0fd809f0e321fdc3f985e903da079c0f887eb028262941d983eb26be51f42b286130b9614ec2cd96470e821cf437c859109362194292939900e21dbc5028a25098e2ef22c8c49508a513762328ef287d7050403c83b307d6114c403852b07b50fae077820b040e17a440b84dd07ae0fa404f85eb07d61e9432b86f914c1137629c858909350fae4f284bd13290ecea628279028210cc24d807904024f6410585e9013e629407b80ef040e1fcc0f681e70fd617ac3aa9399102e1ea41d985350afe120450f841e87670fa41eb94c508661c6428f85910ba2267c1d9863e828301e424c845280f313740a080790ace21cc04f85e90bd622dc28f852507d64d1421989e50b323a6c7d398a507b21be47d686e91c3d16662f4840d1fde3a8427a88170b0640021f5c873028215c403c880910e6050426e88b70a3e124c2cc81a1034a27d42c88ef50dba1b4436a83eb07ae027c38c87f303da079c3f585eb12da173c43e899f941a267c50089a690fb0f5c012809f10fa120c32b97f2945736646f5487d813e00f41d990f510fa27de20698fc87671ce41d9496d93ca62cc2f344dd89ba22de4fb849c89bb28ac04f8079116e1e8443983d70a3e14941f58a4f092613742cc8591034a06843ed896d0049293e3d0809f0bd24d1439188170fb6080c2ca4a2b889601e445b87a1028221cc2f497cf0da20f742508e9b1cb528a6316863d0e7927764ee8a28916f112c03c8873013e1a8c21e88b70ef2136c39186570d8128a67d18463200922de0a082798ae221ca0a0c07910e6027c2f494c50aca09e40a086a309b6128428f8525116e1c8e4ee872314133a6c2318ea292db3fc47d684fd08ca3c7c0218ef28d474d1426e88650da2615c351414190e6159404f82790e82050403c947d298a14ec38c87f70fe607b40f381f10fd628249a2849d0da2147c2c8859b0ede28145b4476f96522c9433b93f712da1dba504c8730aca) (ReplayFast.packedGroup 6 0x9ea2f4c6b90c163ca4405880503fa080c1e183c50ede3b6413d81d72bda1dc47a4829504ee3eac5c785e912ce3e842cb86131a32168c68d47bb87862fbc3f98f5d0d72182c7948eb1059a0cc47b8831b063a3bfc13d8faf006e59844b4888d13563ac411783c50f751fceb3883c305de2fbc3f3c3c3078257f47cb83d50c163ca4758808f0066598408f822f078a08fc44687bb907a09545f546b98c163ca4758822f07820f0c1e286b90f763bfc13d80372cc21dbc64c89cb04aa1f9c177823f111a20f408e811f1eba57f47cb47e78c161eec13d876f1dfe3ca41e08ca105ee58e23ddc6b907822fc43b8ceb107821dbc76c808f03ae3d741d5833106363dc23b7c60b1e5202a414c966b2bca3eaa35cc3c307823082354c70127b5182e1e288051026579cadf8f5d1d621ae47b883310d520f041e1880f18422fbc13b8f492bca500cb5f8fab09061e2430598c48d730c641e282b9277609249de46a98d521ae47f68f5c8d730f041e28c090d721aa41e282c70632301235cc3c3078a301a354ceb107860f147b895bf1eba0cc460346a3845e01440bc95a28c770c6c13d460f8c9e4e2c883460b8782500caf68f8b08be3b622f4ced90c6609ea2ccd35908ca118488845958b2a460c95e84fd261916568ae850909e64ad22bcc21b043e287228bc6cb2f81137e34086a889bb2ed470585bb1c0908c611880891079136675d80e48997194c928445390421a74c3f933a87b7047c27f86fd09b106860d0813683db30a407c98ae82cf16a4a91409f988620b4410882718ba318c630809f18ae15940b3945916d1060e06e94ec82cf31640b38c5b103207e430985cb18c620846214167903207e40ae85a90326050429d853d26be31720a0c7e70fca133c28d85791252247204fc8192e8d01e61e286db102d01c62f8807900e217b46344079830621cc038809f0e321fdc2f881e703e21fac0b3856500f22c2c6e98dcb02822e941ed835d06de0da469f8a031ae505060c181410b9221cc0b3947d033a1ffc484859480f3060c43981670aca05042e4809f0bd207b4113953b28b251f40ce807914521ffc40295310b2a1cf426f85230cae083424480cd019655520f6c18310e6059c2b28071013e1c643fb87f30be207b40f381f10fd6114c26e8e311792132c59944dd90e614ec038809f0e321fdc2f881e703e21fac26e8a07152913760c188730aca14ec038809f0e321fdc2f881e703e21fac26e8a07165513763a087190fee1fcc2f881ed03ce07c43f584cb166a3c9428b835d14062bd2265ca010b31114e0b3887303060504a8181f71212056a0b3c18302821724439853b00e2027c38c87f30be207b40f381f10fd617bc4f689eb1c5637342b68837200e52145968a65178a131cb438a011c72355c71e92252a1905060a08167030601c404f8453044e5164a3e819d00f21d043ff85970e7a189c9d9832903bd114e0a0816700e2027c38c87f70be2079c0f887eb08a6132c3ee89dc89b70ca40aa44cb97662c6c6fa8dbb09b637f2229c14102ce060c038809f0e321fcc2f881ed03ce1fac22989dd09b9114e32b96510e7a20e438387092f49059e439818300e217c42f7856513f237da0a0c873030601c40b3856508a64ff40a04167830617c403885cd16d6060c43985cd0b96132c04f85f10fee01c429d81672da6182c5958b3516662c2c792851706ba4de457a460b813e060c2e587eb03e2079c0f685f10fe61fdc38c80710b36166450098152f8a0dc420f45999c66393c6ea84db86e20f6a265c09f0bde1fac0f381ed0be21fcc03884da82cf060c038809f0e321fcc2f881ed03ce1fac2e484cb013e195c313807110ca5c340b344db89b62f122c8c5cd2dd5136e71e8e2b0e32136a26ec4cb1765136e5008b2c899737fc58d8a011be9056e2e5815a82cf059c26e8fac834b069426543eb807a635a1edc13f0ab6592a0c1c0710be217ac635416788d6118c76d40d191be171a038c873013e01c43bf857101a201c404f88391066531443986072a5e10f435c89dd01a201c443986072a5e10fc305853b298a20cc41c883702ce20143ff809f0e321fcc0f681e70fd6060c1ed84530a3e136c35183eb1c4e37145de97b31649136e7148b271c1228045df43eb8cee1a8c7d3900109ea3fba1edc873013e01c43ff880502ce034441b88330c0e182ca97843f030617a40ce8ee908a5060ea6285ef1c2638041ed8183033a5bb4a78940d201e077c00880ef01a50f6e2f783ea81a301c4068883309b60d741ed8765013e17b43a085911406275226dc3db013e1c643fb85ed03ce07c43f588730a761dc44ba88d909b622cc58844db83ce1fac1e543db80e20f6c038809f0bda17ac73e877f10e50f6e2f68837190909e6114860e82cf01c42f683db02ce20dc642816710e6027c38c80710e160f6c41b853b09b617b413c835d26f2275213cc07102ce20dc04f88730e320f6c29d84db0b3220e43fb85ed03ce07c43f5877112e621d413c8b111bce592cbbb9543097604fc0368a531b825b245d444db8fee17b40f387eb0bde378c73785911da1107e3dd94cd1d4d09e638c87f703ce1fac768416787b6027c384863d0c7601c44028803100217b42f785eb1cd609e426d853503fe07e4103816716964d1421b841f0bda17a42f58e590ab23fa476095191f3a)))) (q (q (ReplayFast.packedGroup 6 0x344c2eb87971a36088ca9942579e263bac75881fd04060f0c1e2848703be3fcc0d88b9304ae2e62189cfc702923ff440582031a1e165c7f995b71fce15d427a8fbe829319341e78eb1045e3a7c1e083b7078a052427d85130a1a3f9c7898ff32bfe04ac7b386ff06260f4479b803b0aee3d4cb1995ed1f8e3bac33f8457011612dc9c182992916223444a87b30f6a239c3118859085a19a433386650172037c268457787a23cdc01d81490a263c4c2868ff309f63f9c09595ff1ece0c4c37f864d079e3ac41178681052a091c446934f0c4615dc1e18bee8aef3ac4104820b03fa080c12b83312de23de4775831b264d0f460a484fb1fce144c789812b0a1a27f2189c2f902b23cda0a4c64d079e0f041e183c513ca3d4cb198fc70cfe115caf68eeb006a266404588dd11ca2384473886b12aa10bc21683131e26052417782fb1ece0b9c31b97b48293242c33f8eb1045e3a7c1db89eb1ece57fc7f386fd023e135c39d857707a2188c39481490e965e643da8665124527ae457822f0dfe0474311883d04b65b0a189c8971d6208bc4f58f3706263d9c37f89f893d70f041e1938305de0be44f549e593da27fc7f38a0113c927b6340864d1d3e3ac41db8f13140e11c44cc89ed140a3cdc4fb8f66940f3c4c340864d1d3e3ac41db808f1ece2814500936c940b0bec08e86ff00720f3c11788dd11ca2384457862310d63cbc4aa96c305aa199449581490e521cac0c8838b04225cf2500c4631fad27fe09589ff08e2115c2368eeb1f8e3fcc2be8f230c6e13a24ffc3c113da3cdc4ff8eeb064a577a4ffc12b26fe27f60ac8ff293cb27b479b89f71ece1bfc26689e513fa26649cf8eea93fb1a0432683cf1d6208bc46e89f98c46198c7fa49f78d0219341e78eb1045e0c4caff808f1e263f9c01a80891332047c37e88dd107a4d3c31182592de127b61e083c3052a3b1c177830305f23c4c4f5d5391ecd2796104880f0a6a18947fa84151d7e0ff47a38fb893bb43a41fc90dc939717dca7249c98e1e0bb24d5c0b31ea9269e37e811f2bc1267e1c982ec932b08a404d849f1006204c36c977b2b2d07966ce8b58821300fcc6141038206079408449859046234c46a896f12b260243ba497b9042064c2d78f5492eb1d6c1ac835b05b60e124b9c81d30b125b631286310e89255e144809d304d25163ab878e9253157c30249218afe138a25bc64f096d24768189150922f1b647a3487d90fa445487284632201242652b8ecc920f241cb668b26920f0db41b88ae291df061c10d951691bf1d842b6446788d2119c87148b7824662e2459c123059e62e243ec87d08ca11c4985487da59611ac956487390e61194238930690e74b1c23592a88f771a242234771961235c41b08d3c8b335e1c106459188ca11647e045578c7218b4360454b89025d5c244453788c61662299c5912dd6175c113935f100214cc2a588051032166c30a935128b217cc29b816d0222057435f806d0aae0e0c3dd45578d7e21cc2ab87711b7a2c747018e0b04364d222abc5571b8e35c46e48dc516120da434e871d0ab64bf495e840d2f6d155e2ab8e251c362c9c714821b10eb1a749a44557b0ee0f2446889630aae2c94594871d2af921ce6638ce319b62b24b9485578ab6473a29bd65d0a6a14dc02f85570266607c0cb486f847a40ec91882f722bd2196630867718bd1fde232847123ad1fce277850722091f9e9e3846b08c643723ddc987216112de0198299096d1dc6baf8cda8d731094a094557821a08322a5c1112dd6175c299822726be200c2c8854b1e0e155cb9f84428aaf185407784a1209e0ad415d454b8c2a5bac2eb94590d7e089c9af8805100616449a885f3093e25049fe854b09ca0434aba454b83b61afc2a5855719b2338467e86b88a9738047048e071bea152c35cc4af259d155e2ca86b91c3238946fd8e11099e155c1f192d68d731a7470a8e291bfe602c29f89568d4b08e4b154533844e4d7c40196eb0bae18542c8935128b200340078011018e00fc02087bb01da1afc29984e50d72557422189412fd649741c2831d0ee114ce113935f10025bac2eb859126a2516403687e70a6e14cc49095370e121a923f3c22726be200c40096eb0bae16449a8945900da17cc3f393552a825e5cb7f82b50c5e18c414784e90e7a55849b386a587061a923f3c4471e0e18dc15a84e926ce35f23ddc61505751dc68b3912d1e061dbe7048dbd270e2c7235cc3f107ea127c31784468d5354dc6148e868d4b05b435289870aca567a352c6bf03f242c435493510d4a4a0486991b5251a0a64bef46a98a4e4972352c1f902ba4d4492e852d225a38246de8b1d0ac65d92151c75706ad08fe16c8352824342ec90891c30526438a003c033047e22349a796f105461a04327889112a222bc44c8897045e416475b8213103a0484131800700aa1aa444441218c36199c1698945024207d2305c1f511ae25142f48d7f28fe1a922f4c82110360dca166c4ff2b9e5712163c60b1e520f0c35c85e90f761dbcb308033059a3bfc1638f5d2c760c0c3f38c9e858f3ac41e182f70ee20b1c64f42cd8c163ca43b780332cc217a43dd86b91d620f041e195391eba1dc41638c9f05f20bc47d795b31ee10b1e11782cd058e09544e492e88ee30f0c1e28c95058e325a3b7c5e90f76182c1e08ed92bbe) (q (ReplayFast.packedGroup 6 0x1a64a694a73896629ca28ec4090a392c8614990cc8203217408044f389e64ac2276c4ed22a92c7e20b9292963708540c981b6961b02b47aa4205840a205a585c62321b92bf614c90cc95eb1d5c1aa4af1a59e0fe420692d8952f047c9b248498caa21224fdc9fb152e4a6c22e90dc952f115423790f0950f207c8d34a83905e618a334c66930b52a068c284fd261d29fe29d97c694fb0d1c1384a7b8d7a250253cc549288129de22b92e294e71b1ca2d4a718aba4ec2535c0f926a5299638884e2943b287462e4a638b822eea530c3792f612976008800f039206a2529c8170b12095a3eac7d50f92205a527c477268928a68a7925709fa49da512c5c909d1287e50c8358943b2da4bad8c6294370b5c1c24a198cde1d847a34a0d8f965842504c8290cee1574a644a07a54a4bfc289916a940b45cc27e92f69403167c2dc85b1179927fe2dd8217283d27f641789f98ad21e3a4fbc0a3089127b633787551e8d27962db85b118f5259e2568d6892a71b4454242cda0760b324a7c22926a1248e1b58361184523f632b87868d0b1a143438816890f121ca52846921b923a62d98c6290e7015c640486f86de304a433d18522420be489f4857905e1e3a429c57d0bc120f639c865c8f33110c4a0466588ae498a319c6330cca0d941b08d468f17155473947298e1213a238fc80d10061e3a351d5c3249a470c32191c08ccf1cbc39a863e8ccb2bb41af8b1487031d543b083808c6734dc57e836b1af5140e8af850322b1188e3f9910309f644322f4c66f0eaa0fda2bbc873222621cc2bb90fc8aeb118c2ba457790e6118c870457588a24a7a28dc7550a69134623d96488933022c05c448b8dfe0b52243c4611ec10f96368984087a303bc47443b7906e1594acb4313945a01cc55142d18ec2329a166c86f23890b2e2be8a5685931a442c1844684b3029434a828c84af62ac274422f8b06510a105c709041315f4274416785de1c7a0a4d81d0a35023e10f80ad2941015e2d78f8480a761749bc400b8c4e18dc3a24007858e3ac4104820b03fa080c1e780071ff6002caf28f5300a600d4044808f1e26052417781671ece047419383191ffa3de428986a300ad059e0a4800b0412082c40281fd04060f0c4079363060e3de43c589868293023c02980a9000e3fec1e081fd04060eacbf483ac811f001c7fd94950015015ea5f8ebe80a7001c7fd800b288e3baa005c14900163bac13d8329011d002e0038ffb02921f7400582ef2ba9002e0038ffb2bca3d4c79b829302921f7401d8655048e225442c800b1fe611bcb7995db1e2606ac12b400b9e6e001c7fd95e51ea60a4c32a803b048e22544718859111a239c9a780890292002c7b383cf1d6208bc6878f13023a20f402b805304b21a0cb07845927ba25e4b169593085e58dcaed838b054a12c424888fd02cd09663ee865709323f1a0a4cf371ffa05240058f671ffa0be401d8655000e3fec1e095e51ea60a4c123889511c6096c7f987e104b2144c7a08f1284b3001c7fd8ffd00163d9c17c95e51ea60a4c12c425b8a1a55e20a4cf3700163d9c17c803b0caa001c7fd8eeb04f6259c3198ff31f8e269428684551e71023e1e095de80170f041e1800b1ffa023c17783032a723c4a047d5ff1fce002c7fe86fd09f6023c01d865504120f0410581fd04060f0c1e281492a720b9c1728f130c6e046400f8d311a820a441f28f531ef20a4c16642599d8e11947eb41498016023c0038ffb0412082c40281fd04060f0c40795e5060a3d4c7bc878b017b0a4cb8e400b87820f0c7dd400787820f0c0a48ffd000e3d9c9b195ff011e3ea43858f371fce11c478982e7053213f41778ec6800f001c00595e91e6d002e00380a9047a09ec0eb800b1ea60a54326803b017a091c4488951000e02a411e827b02923ff412c8a0109bd09663d88257878235d205ec007015208f413d81491ffa082410581fd04060bc4ad98f78800f002c7a986810c9a0f3c7588eeb08e200d414b808904ae3cdc00381ab2bb6214c42c934f112a3b54b788259048d001e0058f531dd6095c79b8089052e00d4238868102923ff432683cf1d3e3ac410483c104160edc0fe820304b64d3c76a96f107120e2c15282592706522c44a87b110b20ebc05e831d1ef20cc40034259845e0b2c164862304b220f212dc3c1111a253c12384df05de1ec41d742579dd600d4238800b1ea605247fe864d04ae06ac1e083270755095e14b83c12bb6216c4a9832709be09563d883ac80170f141e096331f8e115c0a48ffd0c9a1a641e78eb1045e0f0caf68eeb006a022c1898f13023a002cb0387df090e3fcc0d8850f17262e64b07825528c5002e0a48ffd078a0f04b198fc71d6257b477583131e26002c22b8e9f0412082c1db81fd040606ac0ef87df04ae3de419883d104b60a641d683271e6d096e1798331023a022c01a84570cfe19341e7822f017a214c42b885b115e239c311883d10ce230c4a982d1085e10b43cc870100aa014c0a395d9032a1b2c0bb85e927b5095e3ef83c12dc1002e1e283c12c660c4c789811d2bda3bac7e3845702923ff434c8eb10cd23ee412b87df2c0e002c12d825907a1002e1e283c12c663f1c045803508ae19fc32683cf1d6208bc00588e511ea564c217842d1fce15cc245977505150f462cd83c107860f1468a8d111a3a) (ReplayFast.packedGroup 6 0x35566a78d549c7338e42da98869c732ee42ce8bb49c6f18dc31486bc8e2f1c5c31f457b801a15ea595cb2b0df1040610c81009c6b172ca304a03863a280a5c2c74f170912a625495529c671bdc7844e318d5a1acc31f4e2f8d5e1adc6e04e2d807a5152715c7390e6218fa6b2cc292a6d269e0e8808092ff0c040bc89a689af047c27e84d6908b1944286846d0f6e21144bf4d4f9a9e35442d58d649c532234c484e27815a5522712c3f520cd387e26085b728e1386e18191369c331e84bae454f8a9e5f2270ac8372909384e8bf932522b123be09f88ee9c2321ecc514dff8ba206746ff4e0dac321e1a52fc06714bd38262d7944e922f03bc633849f122e127242ecd9903bd1fa60cb81de820b04143f494e710b937fe11294169bfb506c6244dfb81ee00926fcc26529b9154e11085529bef208435097949beb30a49aa98ae9be7425495e840f25f9014e02998af1d0d37ae40688030f110f8e11692e88203037c0b0807307c604026f1c14306d6150c0b0979b078d374e29e93a08ccf19acb374015802a199a084c01502110fae00a83ea8f4b00543d241a5802a06926e6c01529e9065e00a81969b970054c334dc1802a623a6dfc0151ef536ee00a94b69b6b0054c2f4db3802a5b626d8c0152fed36b600a959c9b530054ac44da7802a4e726d2c01527fd366600a95189b130054a1a4d87802a509a6c0c01527a535fe00a93c09aef00549db4d75802a4cda361c0150d85009600a80248c7f005431f4c05a99a124253cc161105a29e2011c0370dfe3012009c0230026055a6b9c54f1a5535c621989929aaf08ec11b837915e9351e40095968a8f14ec30a85469a4f01dc150823b046e18d411c8d269a6f09bc47d4d2b84365b12693c3532fea07fc40383a0935b26b42414d1d85a20e0a68dc6f50dee08161018204968f20845a34a87842e2a1a527c0ef149d24a610e89288a8b1924b2f401d8a8a007268cc32928893456416985292431c44490499f8262267a390c7a10e41096e328825a9a271924b5c4579844615e211fc165047d344623e971a9a1f1d44c034d03905a37ca680c099233d33f60388f0c99df01c47c94ca780e23ae2650c0711fbd32660388fdc992f01c47a24c0980e23dda5dbc0711e6529ee0388ee693e701c47f049f180e23f0a4f7c0711fa9278e0388fe493c301c47d9436380e23f62078c015054201dc07840b7806202da19dc363067517fe2cf85fe92031534480492db13e25aa412c211125907a641281e893b70dacc0149d7adf248da4e6c709201d211e35a88468177209c05d49ad89121744224499381de4d124c8c23b046e057c0b089af05a226ea4bbc0711ea11f060388f648d4b01dc15082b88c7b1554a6345478c7a08ec3168639046e18d416886a506f2151a352c23b046e0b4431e862d0c7218d457a854680ef26b403b86a50f82264c25a89908f83326415b89b709662702352c077135a08d411c89cd13220adc07686a5135226c44e086c51012088c3e098730d3e42fc34e89b50222032c4e3897707551f063e08425137a268c2d19470939b26c44d68077139a1b844e9c0fd058527364c980df138220b411a8239135251c4a5794cb015226d487f86b5138e16cc4dc4993993226da03bc077137d23ee418950c90eb468c8d682f32239109611d82392de90e3613783aa80ef26b41c6842500ee530407686a510065184a42859b0b92268c4e089b11352271c4de821510e91e6e168856c895708ec11c81f703f60e8440486a480ef01dc4d6448f8b92112203bcc9900ed109664c82b700ef01dcaf1906680ef006c0098076871b26b464c8237047226d453d8c090da60ad406d8201132218e4010844509560e3489c82350472123c4e680b121de10944f191b3192d123e31c8021088a087c4d480b129d204144e3885d10be46cc47d88d5137a1094b1187e9091d0e3611d82370472264c4e989e1043e02c45db83b929d2217442f89f3118a23548d9989b13de276c2f681950f36588ca76838d104e0f1c19989f106ba2bd44eb44ab936e12ac4c84c9f906e184a604ca7b193218e431686bd22720084222894094f718e464c8021088a18b415b80ed0d4a1af44048a7b30f65264a2c8639004211144e089b7137a3024c074a7b8c7218b453d4c9981f21b743524c978aae43fa5eec81d0d3a1ee23e0c1a717b91efe36b82b489231f043f287be87c70f8c47d891b09221fd4b914c95802a402c063819698d31b74c184c5b8a3e413a62cc2ab057530ae3bc877f102d290e6af84c9148530264da89c10d36271a603c80d10061e1a540c7530ce929fe896931114fe2a021e4c82129c60f22602c2f92b892f7e2d485c10b6a39fa5eec23b04721eb41d04bd998ea2db4623975b18f52f5e2b8953697ab283c1e34bc98436608473a4bc7a35e49fc5e2c295240523fe204924a87af0b3492f9042803b1b2c47f4015802a007403e83d720cd2efe5df905c87ff0ffc20a9260977f0fe482f4bbdb1164192597c74f165d2ede058810497671f6c3604ba9905e61925d1c3110f112e7e8098f9a9183230444742bf906a0afa5ccc6fd09f657125c9c75706b12e3e425887903652dae40f8600969f1d0c1d2873c9357064c2d689aa968f56aca0e917496871a644a04b3384366112596d0d9165a43da597c4cf17092cb627d91009657))) (q (ReplayFast.packedGroup 6 0x3f060638f0c9f7f0d641ad8fbd860a0e127ddc63128193ee63ab837917513ede4178e8e9e2b4cfc125800d1e2928c65188a109f671b4c1508077078a20d46e0881694630d945184c3386ca30ca7d8c53b306d37a66f78dc91baa56646f44faf96f2314c55e8c93191a604c6314fad9cfa09c27d5c8171cfa1d6c1384fa9a1aa438420490169f4f0d1c40b4fa584560e0c1a2820c9f47143c7594fa19d66144c8fc43619a8a0d8458942dd85ba0e8247ec80711fa3e7e3438f9d8f4e18fa768c9cb0eba18fa23ac0b30b8611d2704c81b1c11219e4338ed1234a47927cdd043059a103476e4de5a372105c8e04dd78ae25e4c2b44b0f961e2ac46eb85491bb52c3e58785550a8637927ccceed04ae29fa2a9c2210aa61fbc81a4f97843a285a7cac4b92e413e4e985876b260d06060c0902f02fa42527c6c57d2bdd3e2e2b4882f2f253e2629084e29f0f13f428991049f0b3a04a064f838fb2205a7c0c1dd010139a6350956e9cc70e5c0e283b090a7179c429848297d32fa4287851124b52fa692a8513250d2f467318e690b762f425f2cbe90b662f927bdc5130a224ae27bcc5090a1614149624f778cce0fca3adc75f0eb618fa7b9c525255d1a4634888169ee30c741da4f6b841a272c0b74f678ef61e0440b4f658c222e327b1d0e721b20ff487e4f618d1618fa7afc01f02dd061e2ad8143030d3d761508077078a0a3c3618f529d0b3a140e681c11e013d661cb80a11f693d4e1cb820c9ea31f2c3eb88168f0b1df43c2881697972f2c2568be69e9709bcbf9453180ce14c2789c6850d7609bc7894f498a4e08327a2d21324353d068ff9205081a480279ed76d2e3241cc1fe907c9e7320d47158f379b821e22799d7af21953cbe884901d21b93cae9a298af20cd3ca634287d50d813c969ad8940819f025c0674f1f8eae1e2278ec01730553c6e32c96149e2b18941384a7d8ce229f2789ceff0d7506060c0817923053c461298eb10e1e0d34342863e9e1b09c40cb8d7504193c2640387ff0f113586bc88d612072106c8e04d61881a103c81f41d383a6071c1064a4394863582782cd9d22393c0e17e95cc9e0305bc1064bb38cae2eca77fcdc11b013bf629383f08f234ed433887912c213bee74e80d29deb408c3c686571b813bce09480249de3044c085820c9dd75004b1b4ee9844a066c0ef4acf8402081c09b443b8876029a561cd770fc52afe363946a8a2f2b0c55f8acb0a2e2b3a773c3b52ece0cb2771c6c30a71367617e830123b107966ce95f303c9356e41c856e9a87194ca54449980663e0c24c4d339a862ba41b28d32893300cc24c45f7853217da0dec67f03792e0e6ad85bb095a2e0a6adccd11a122b4c9bd8cfa9ab31c3c17440239fc63d8c79880231e15259e6ac84af12cd35666ad84c31ab13b7e2c78cbe9d933b2476f90ed0526485a76fc295053242f265fc691089116362c68204993b163c224401d99fe33ac64e8d0b003a32fa76dce1903513b6604585f69da3219c18182f7248d3b3e76782fd05e244f2767d14705ee48a2764d0ad239a0a5c8ca4ec38346067c0124a37946e12c42628c6a8a6314c4a894ec1a49e05f48a94407880e4b3a68ac165026d1ea62618d14894736b408b443d844a3a0a093c43d0f52049c2514ebf8caa5e22078c0f105693af6155825880cb0bd4729406180ca01841064ebb84024f0c99786d50941135e37e84d69d7304541064eb785f65402759ceb31d6e45f428691549d6f13d427b915e9d6745dc8c54eaf9772531a756c0a10419002e32b961900161c143838e330d75297e406866f13260fca120c64f048103960728a5e9c5b0394716466781ca199a42ec0e510b938ce0728e3298570394615468581ca1a12529c0e514a5095e07282568fab03943ea459981ca1662753c0e52a35255e0728956939303944e4407981ca01e2751c0e530f93a8607298a69d3f0394b6e4e9d81ca60ba74dc0e531553a6607298a49d2f0394b934e9581ca4462748c0e528a93a3e07298b09d1b03948c3479181ca1e42744c0e51df91c3e072870e931b03944c64e8581ca555a741c0e52ac1369e0728da69d030394aba4d9981ca36621ddc0e5077539fe07293f09cfb0394a084e7b81ca4b526c0c0e51b011eae07287aa824b0394092481781ca205a106c0e5041939e607298ab2e212c3e589853d161d39deb588e7718ea15246384e778aaa4132739c0e5037e4d72738d3552a29358e0728a5f07e52ee6ab98bb890ab20dc2b298e889b31a2c14582592905039626c80e48be715546b140e58be659147c48f95080603922fcc03d02224f4406945f7a70600cc42a45f381ca39c42f985f70ad217e2738c5f30bee10542b484111d8539be18c83b49cdb531c6a04e6b8dfa58ba730c00d27693976187938c9cb74db446e88af023a1bfca80865126da38fc47083692c85137e14a84de9ca70cc445b4d798caa0bf4722436186c235e2727c65505e23912656d609089117e6b4585f70bf23e7c7c4841d27fa3aba654cca9195616846564e4b8ca60be48d04e45af1252f44d24e438c8e00e41ef4e3fa6da00e47674e3d934a1954a5e978897c716742d385a917ce1ad45f14e3b8ca250ecbc44157801e007c0ab4d058b6616746824e1d86ca360a483c9071b8e2c241b78d3c9773168c5e085a11771168e2d185bb1c39) (q (ReplayFast.packedGroup 6 0xc349dd4afda4b249bc20692888d530a2c60682b716f630a43548383070a0cbc57e90151fda408402f90a707ca2bbc6ad86f8a02b1aa41c18c0d056e2dec61491811fdb5e0c7df4afd8d520e1460682b716f630a4c5046a9981a0adc5bd8c2915fa3a1c1ac806707ca1be441c8fed0ade1aa27f6cc0d056e2dec6148afd06b24604bc14afd851644b44c3910d2512460420d9036851730345bd828b15fa20d49e786f90d9a1b3c78e878907e63db600696849e3b08d432d8e2b049530364008f6c95fb0a2c5bd8f1d21de2bf4bc1828b056e2dec61493cf181a20041ac835b060e0e1278ecfed202a2bf4bc1828b056e2dec61493cf100230341ac90f1070930366068afd1e393fb66068afd20164ef4bc1828b001a3a34126933f211e3fb4418826f0df140566068afd05160adc5bd8c2907e6189412590f11e3b0e0c4c39065202a103c8234c0d856e09644a0848307a209d457e93bd16f6466c1148c0d106a4f5c37c8f1d1eed43ce82d840d20c52bf6145961d16f50a2e8798afd05161b445bd82b7234360ac00b96dea33b0ec41da901385ae0e82145d0f305162bf680990ff08364672145d7830df220e441a88050ffe200415b8b7b185209641e8828b1436261c1c18b8d1d122bf250dc35914360d6a8cdd00b022e358c3179438a06f261c1c19036a1e743cc8c0cb7b056e09641e896ff0c5e5d0a879d0ff233a10340904b7ba336419c5bd90f325ba4b4c2069294a1e72dec88984032f012dee5bd86f90d9a0adc8d082b716f61be4366880d230208f487951a1a3025abcbb08deaa33b3d5c861c2950532430a8c0c9d7052a0a64ba1918096f72dec8cdc11120cd46560ff88730182462e0639174a30f0494bed4fed861a3fb289ac1c507260ec2893cdb52fd5445618d8384a18f0c3c7f650a7ad6e0c6c1829127226a0a4c88a90a7287a431a89ad1fd244e50f489a5127a24e47b4a1e91a8a2a358948a84ec39d860ec28c2d62527352dee15b8801100a20d441c8b7a9cc3092c99f86251cc11cf631286310e793036bf58c0c96f72dec8795113a5a64aac1fe9306a1e7419c4eb96a90c4a528c0209761273640664c3925c96f708f45bd90ff1d92100c8108295053246025bdc259047a2dec2418941022a4064bb782932ee243cc8898406a03308f45bd9019052a0a648799181a1fe3b2420190c2a1e75d04879856f2fd60a34006925d0c5e4ed48bed8a1070925fe015897ea2ef088ca3b51759aea0e0a8aec0c9004945662f09155876a0ec41828f7ea2a35d046ba8fbea27f3a1c2b6513da0960a5481e513987f20482889d113252a100495e511388160fe496d5019a226406414c89dd93ba100420590d4a0334064200840b236d444e8899139053243641fd90e6a273471c8dc5065a4b2432414b91fea08f4804865829724dd40568239065052e40524dbc4a7136d44de1e1863f0eb61c3cbfa512d930e0e0c7d451199aa2531c69e4c558ec215aa606cc4318ba31549918c0ca22f1a4c40b5113a3a24bf414c90f8a06f405481b829920c9444614c9258a21b46b4865829924dd430641a8787101e4302859c29923c13d5e859829723353cee79d82931ead441664693a118a5440e62e93a118853bf60728efd041943d678497931d2d430641a878731d64302879c07d2e8239fc1cb8288a1e31d840b68359060e0b42877c3ef07e21894b2c50ed861a3dfa860c8071d2d1aa657786a92aed42e6abb8fb1315e0b42854caa515560db455d5025983a304c60c972115493ea68608fa9052e40927d4d0a9052a42e257ed27f15fa46ba79ec28b072e358a5bdcb7b1e7a0a647d450e9861a0c641ab50e382da1d8416b835a85170a2c144862f2e1543763e586870d81434e41a87cb0d621e147fa4f0582da3a0a6cecf051b3a0bfc8b950d1ad025aaa866c75b06ad42fe1d89823076902860509724a17b01cc51041518636054285dc4890b9257ba856c39105ce18dcb6750058eb60d6a71fc5131c7d14ae295881690e70ed480283b08bff490c7d7887318862d9c6e78c4b0bfe3132439ca1d1d5e1a844398b72a12b0d6c4ba88071b123fb283ecc3d0f2e3232839d03b07694176328865523e247b2826cf79231540fe0bc9170a0770b5c1d84137860a0c6c09b50358782205c3d58f9ca06337cc81890730816422a818c41308324aaa488d67b1222571a80ec7a7074140668de83f923913d4e7a98956a01f55347ac95e501d20832804d24f0ed64ab27facdc10f0d297602f88311fea205a2c3c39b0b0e2972802c3050741400e2dd9854a003451c9339271249e4db4a2684d69ffb11348794ffb8fba195c34286ba9fef27b42504dcd818237327f8c6931fe13dfe3d6975893af275c8c097a923953dd692e8f771eea3dfc20682c69c5b00f4b998e2c85bb030c06580250762067c16e4251ad2e189c1284f5f802e3d7a7fac66707ea1d646c44ff3a6f2413a7f8c39905153fbe74d940c9fdb0e841d84feb886e4d127f4cf77141a0fca7f3c531092a08327f2cdff0f5d3f8607283f49fbf01841354fdd844a077a3e6c7cd0f42510c4e24fd9900e0e541ad4f838f9a3e0a271d79d09c53f5e35588311fab1ac43e58fcf8eb6205a7e6c807072a0d5a7e5c3791c561e221c6c38d07613f1e09e8c149f8b46d48ce82fb222d3ea67d49019082a61ba7e1c0e507e1) (ReplayFast.packedGroup 6 0x4f941d883ad061e37fa578c2370476349c1a983b101965e0a4ddc63f144a26ec8664a259b6a5e0a4ddd19705c60eb20cfc021080e26ec04b95a50fc2067c83349dda76a00343b78060833f025c2ab89dd1f7a025cb088557056e30a47438a2515e20fdc07783d1163e089415e80c1018e067a58fc3b507620b5c7bf83532ce65e0a578c3c3001a05a43b783531d1a41ca512d3f32a9a005c1fb49c3876a0ec47e690129377101c01089bb13860e14182906713bb025c64a9611056e0f0c61482d107ea0fbc006816927e61dbc74690949387025c20389bb192a58445c68097056e101c1e180211ac2419c6148e870ade0fd41f7800d02d24fcc3b790411de20a4c79749bb936226d44cb89c31f2a26fa4c8c3b12732179242ec39b0761101e01084068edf5cac805440787062ef2200c40708022bc49488403257510067248401163d068e23784651fb5008608a80970dee1bd415b81a3046e0174ad78c29294609ac99a86250c5e19c473e8c9521ba13ac0104769a6ae56ea38dd20f05264382275d741133632fc64e8d991bfe4e641d84021856e068ca518625012e56bc37b8e7d21ba08dc02e826b0c6230a40868111022a1bd4010819f00221204275856d056e068cad780970dee528c73e805d04d604446148ff10c2a2772275cbd7144a3b320d1c10d0222045404b86f70dea0adc036876f0d6a1ab435981a308ee569438d89bb0eb63efc0ff87690c6219d47df816d02ca07fc1e197412dd215bcabb8d9910ba51241da83b109d60b5c5a7835514fe2f123b4c75b226e40d41c283b106363f7238dc98707061dbc04b81a308ee569415b8259022215c459041a3812e0adc37a86f7022a0444086876f0042553435a844b00da1a64240859b1b6226c40d189bb132e26444e389c3070634ac9d2855b0e365ef43b48a5d1c8a46c26d8c76f0222025c15b86f50dee045408680212a9a0f4435986ad0d6a36c43ad8fbf02d205b41f88675206a0ec4a7f875d13bb3ec44ee4db18706025c37b8115021a1dbc4c383d10d6a287402f8db10eba0ec41e08f7707363bf26d8c097056e1bd437b8115022204343b780212a9a1854590cb8d24062c848d74d7388164dd23acc6b30dee1bd40538e310eb240d23aed4ff0ae1029e3ae86748043025c35986ad0d6a003c00b801f0042029caf280a11fe2403c40b875b1ed63d7c3ae8e30937708ec4d881a305a2265c4c889c31ae626ea0cfc3c3192a00946ba819f0419068e4d8899706e2270a04fc15d013e310c8e78aac833f065c0cf83b0814f029c0cb81a3076129768ff90c9052646aa4fdc1611a551dbe04b82b72e82553461d81110ede00fc52e8c952c2236c41c2830505a23d1c99a89fa9be737cc1fc840d089a4b326f9c6f3149136c604b8c3b0ede00fc52e8c952c220adcba0954d02223a1c7a3984b171a15c44ee4c9587861bdc37a86ab1fa9297604b82b72e8255344cd81150dee1bd41c18a5d143a2f1e04b96112dfe0f4434484470d8218a432b8bc705da267c1e08fe727312f1e1968f7f075929764c38383012e0adcba0954d1876044437a87cb24ba3d0452e8ed705263c9a3b7c097056e5d04aa68c3b1336044408a86f70dea01f402f805b266a3c5c50e83c322a225d473f875f0ec236243b789fbb09627ea5bdc9d722c248b401b98749493431414991fa93f742e42b789dd93ae101c57889dd052648323b7c761078654ac1c9830f06220ec40e4819d309615c47cc8fb113f61dbc7004a1d87064062427ca1d18850f962f0854a85170f041064097981a0a2c1f28835012e0114af8968d0f111126427841b082a4aaa04bc3e5106a1be436786cd10124f3c2ff828b022630345bd8d63012e07141c681a708922f1c1da8c951eee0fbcc0d856514912f1e1f288350df20a2c5bd81130bfe4f3c3678d63038a0e3415b8c292fde1b34606826f178e578c00a4c958f0e0c7438f4bc7906a1e2432e837b2faa36c25e2c35d17b1213e983840f2681204e016884e900b075c86383b48bff201440986f887cb0a2c60682b716f630a41f280670bfe09245e2945107052f1615b8b7b18520a2c08883e5001a006c60680171b762ef64c38afdb0321aa6879841b081e495a2ffcb7b07ca019c60682b7185217fc7df83828bff0f9400d8017001a1aa41458111181a0adc5bd8c291b762bf21f2c6a90516044c0858b7b07ca08d4124939f008a189484783f307ea4f3c1e888051062026c6bf82dd01ad0f9660682b716f630a42ff83831f7e17fc1c186a905162dec0b683e507ea1be431a87ff106246522ffc6a90516044460682b716f630a42ff835915fb261c5de92073106103cc0c45ff8516044415b8b7b185217fc9e78839171a0f4404d88310d5230345e283f50ade18d46f98afd130e36ec8938db5018e1a847d74bc58d520adc5bd8c291d0e149c4c38bc695fb2f148d745ff8516044415b8b7b18521aa4089810b2bc65b7c1f886f91d0e206440288311072261c5c6927d0a4e3bf474e8c95171a02a489a83b11efe067c8ae85fe8d530a2c15b96972bda18bc08580992a2a044c79e8b7a85172dec35488350df2254c35488350df21b3c36693cf0516303415b8b7b23422bf478e87891eda5b7a57ed0ff2042106c5cf46a98d522bf418c838495fb1aa41458c0d056e2dec6148afd130e0d641aa97831ab7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x155c41a8ff531d618d400d83f5309a41e25e3d4c729a62d5a524c5b317c1280606584eba0163f72230c097013e1acc35686b5004220d43b286e108c22b6c61d8ef51e6e2e441778f3909d6197c36795a50aca293c08893fd1502589401389d7149219245004a498e3629241fc90eb052648525c8c3b5075a066c9fa961889d7008441a8461012e027c35986ad1876370479b8ef515b61ad479c83290e6215a43678115022204342b38b91185626f427589c709012e465e382c695b70adc04b86b30d5a08e4af28ff11b8238ca402c8fd00163cda230c11108c1161e6928b911a465fb456d4461813e0adc04b86b52e82553423095d5193a0b1a230c021013e025c35a8805022a04344cd86f50f0a345c41a8c3b0efa01b43568587266a13ac2304d178aca53fc1da83b106f20e6c42d44618f0a1df429d856908c20ed45a0c3ad1e0a0dea230c4812cf20d744e383b1137a072474d8ea102ba11846268c451556314c25697be938f0e8c9cc85e08b0f00843c28097013e0adc03686b50dc2017ca8e807d0b0e56942b28a4f27f9161e0138c290f0614ec1ae87650ad2149c28f820d0736161c1d883ad1bfe0bbc1bc89c7225646fcb3b86490cc62806a70895a938f311c4e38d6d1a2e363ca3a8d8c938f271c4dc8b39167616845a049c78d0e531c0af8b3a9373057c69548fd936226fc4dc89c72abe265a402c097013e1acc35686b5004220d461d86e78aae3fd231dc31d0015155e18e86e7001511a60548203101628020fec6570dce11a204fc097013e008441a82b72a9e07f431d96110aae23f4089880516f72dec83348058152195c3bc90dd1c66346c4024b7b8f125e4c407819f07e923f604b809f03fa155c31d961101525a4c13d80210efa38cc86e89a310d73bc4ba490668aaf008441a81fd013e025c31d96110aae1e343c78f3f1a7d155e04b80210c761bd404f80a92d2609ec4358021012e18ec2ab96111f2207f404f811301525a4c13d88fd2182419a47ec09707a24cd41ec819f31d60fd20fec111013f027c833863b16f608941d880970dea58442ab8021106a07f447e87552f26195c81a48fd83fa36c45bd82290ad1213e55b8c4d06ca30b20fec02116f618ec11283b1012e584441a82b7013e08a40fe81f70dea155cb2d88fd0efa1e149cc83990ad2178c29d83b5063a0d7428f8d61109e2f6481583dd2cee106c4b248fd876a0c741d8883511fa43049f988729b9f358c8334db1812e027c31d96110aae008441a8ef50f1e1a2469fc75507a20fbc8334d279f963f641d64b7b812e027c31d9611022e4f345b04ae5a1ba30aa524d21b052643f2435c65708d343747b344619a5621ac2cd8fdd0b262d42227c469089e118486b486b9a56531c55b4687a98e34ac59d44d7824a054a04fc10d022a025c31d9611004220d415b806d0aae5d044cd954d10d6201c40590dd0d0e190432b87890f0e0d7429d89a31cfe083403e815d2e92009c99a8f17013e36641a0832f1f960f5c8b384d7149212945728d2b1a7d29264eb916114922dec08e8df289af2b8c6958d3c813f08340ae853b06ba266c036876506f60bbc182831b10b6148c28c85651a4e275c8b391611492027c26b8965a1b20a4c90544d78a2656ec4b08965121621a426b892b016643da693d7c31a56373a4d1c39b076206749f1486b812e008441a82b72e8255344cd81150dea18ec747886b1c66575416389a3193b0c6c5e3c27b1e7610347a782931e6126de7f185131e15268e04b8021106a0adcaa6863b0f120ca413d8bc7193921ae01089ed10d61df4200486b804227b44358779080121ae31d8097004220d415b97412a9a3e4437a8e8f022a04344cd880f0eaa216c4cf96f7065a00fc0e0815290b739fc780463b812e1f2c01086f51f6e216c43580a90d621aac3ee883513461e2431d8e3293471d4c3aa8dc10036389231dc63b06f521ae04b87e12b4a1f2c35886ab004220d442d86f5277a205c3aa8dc1136a26c4435984d137e263c4db93a090b7025c01087cb10b60f0c3ab8e3290d726d44d889bf134661342dc941a90b7025c35880210f961aac3f087dd0f6220d43b280fd18763cdc6e0837b06360bbc7199657058e09ec0d18d27016f02dc287850d1e4102de01a83df11ca2384435885b12aa02dc3968f209a4f3f6c2068ffe993b0b1c4eb82931e9a0fe47a74bdb8b6a16cc5bc4bd797ae2f8c5ef8bda97af39945a78e5897772dcc6408c4d191a08545ef934894035794402c80504f504de09b8dac937726ec70b8e050b522eea4ddca011c711dbe90c829323a5151e2a38b690b622db22a3c5b53051101e6268c8b187a62145b9419f801a1dbc07240218042025c203819f0d6a1ab44dd85472b4a08a415b94ff08fa045c1d89783201650e44398fd9178b30a48334b4f8b4216bc5f18bce8ebf2f8cac38bd28a8f0084203819f0a8e18d43af8a251f7e2c863399066937b3f941d845478042101c0cf89bb070a0c1404b86b5164208dc00d854705a226f423d83d107ee419a4dec23704720e1418d9783201626c47df89bf138e201ca0d85a110e637fc4de4b218042101c0cf80970d661ab435a83c30eb6289431f8fbf1642032c1d887a71c652c8604b86f520160adc37b93b5206a3a341d849bb812e1acc35686b507862bc43ad8a25137643347198b1f872a) (ReplayFast.packedGroup 6 0x96424483d707060f0c1c28305021a0454036835d004218545e9957722b2166c0e4826b041913861eb8383078600740868115004226a435686b30eb638cc270875d07620e6cc23820c89c30f5c1c183c3003a1ab401089a90d661d6c7199741056e553437b86f5070a0c1418d96b7021a04541ae86e10c2a2f4cabb84e122aa39e453f89bf15e233c2270c31b074637fc9f28bcc87af20d400e974102220adc1eb84830912096425385d122a90f5e1eb877d106a00744cd810d022a00844d482b70dea1acc27083b507620de41e090352b5a1e14540839b1dfa0fa442d44e18d320f5c29d801d021a0454036802129fe15a42708e83074605b41bd44e186ba0eb418d83791bfe13846688ac719ae3304665821d0f2e341436544e189c22b4c4dc8cba89c3531c9df8d05137232d21ebc835003a5d0408883d70906122424385d1094f1be49e796e2890f20d41da831d1edd0f5e41a802113520adcaa686ad0d663fd418e8b90803b5d040868111022a0adc010801d076a0ec418283c107ae0e0c243853b0ada1d840b682d12e723d4c61495670f22455499a86f9088620e42f389c50b46025a1ebc01d07620f041da9741021a044408a835d00420adc41a837917ae14ec3be87ab094e0a342b283d722aa490c2f39335088233a427093591376025a270c6991c661e4c2708bfc894f20d41d883c113365d040868111022a01b4010885b034e0e6c2f28bdf266a110c4db8e33138900760868111022a0d7415b8021090e00741c28383060a0f0c011816d05a2083461494a31d76072499a96112b4a25046638ce319b25e3c66f4023b09615ba00ec10d022a00745a08487003a15943be87652ea614ec4cd810d02220454bb0806d06ba008418d830500460f5c99a84a703fe3aec0ce853909d23e444a08cc719b25e3466f44a7841a077c0ae859b094d0f5e3be883512a6149c37c8785041a1a144d186c0803b121c3be88352ea614ec4cd9741021a044408a976100da0d7401089a9056e26dc5ef9335003a0f0c1bc83ad03363a0c3d58d9902ba0d0414684451efe250434c851707ae328a28bcd2b0d71007641a848717be4cd4010835d00da14ec4db974102220adc1bd83a3003a51f45f9844316862b2a00ecce9003a2ff428b881f196e51025efc05f12a60fd4b0886f8890f0d7415b8bd7070a0e0c1828bd30802044430a9577004201b44db8487056e30a450c8fbf04d705741358bc697af20d45eb86f912a610025ebc6f52c2207f4c758bcd9e8e1002242d00b179a12125c4cd0b15a6342467897b317110f2650083a30b360f225e9cd6505a12f3612c83a08793531c6858d0919e2331438e879707912b2e4db86b91a5605846618cff19f2523c67346b995b22b2c35c8ad09797008429d86152e692f1e6688cd5158e335ca798cca977333445698cfb195633c410d8de295e3531c5788ac7199604fc5bf4b4f9402166cb264b2bac9a5b1c67b4af1a98e3334563961319ad129e253826b19a2207c66b4a5f8706402cbc182bd1f7e201c43949b7959233740b08ac91a56331a2d1ccdf0b462e02253c09704d633446648ac7094e5102135d4c71a562b4a011c20307820b1c13d83b11fba166c04b8465136e008a04bccdf2836331a010c097004252fca239783056e1964125940b001a297c9da826b0ce243a252fc0970042511c32c824b063252fcbc18a5f061a2b6e1a98bbc94bf008404b940b001a52fc32c824b06325afc37b82351e6e1e243448a5f20cd0b8e9538d2d21bd0b7e16f82e306f52986114811694931d6c50d4593834a164a4dfc9bf17ae5e8c68b8bd3169e2f324dfcbe317be29245eb49b1ab1a2db24d7cbe30b66321a3acc7591656506c64647598eb231324cbc0c1018e18d21fbd8cd07ed23f6ab18eaf1901201610d94d28f731ac435586f71b823cdc3e18e328ebf1a2cba14635878635d4012820d02620d6a2f1c1252ad513862f18eaf17721b2c6f444618b061eba04fc7570d0a3f2a010c021013e025c23084e12b4a1854114856508ee11f408b83d111f9138604f84e108c2025c35a863515e2265c4d889bf135e157c9d083650d5118d62708021106a025c04f86b30d5a3cdc38c8ef50a76370456d8461056e1ad437085690c6a0ed41d8924306221cc45308f3907823dfc6c38c9d1c6617843c9839b1a3619d41f0875f189a311c0738c0a8ebf2f1c427941b2a96533434c8bd7105a1ee43af8e5f0b6a2f8231ac835012e1acc3568f371b821ad406593bd0dea38cc4028e9906520e8c4de44e188c2008404f80970dea18d427095a50452159423e8a4f022e23f607583f120cd138604f80970d6a23f42704bbba0061d6662986cb903e50aa301d4c729a63232270c021013e118441a82b70c6a1df404b86f50d661ad427083ad06f640d47478a25163e161e5e2835a89c3008404f8461106a0adc31a85690efa14ec04b86f506ba1acc35686b50d320de427083b124860f049cc89c7206a1e143c9839b193a346c3ac83e1178e2f642c38bbb01cf4b446228c530d96039c2568602978f490c34c8bcb178d346e1358fdf002e044cbab848097971a645ec8bbb274250c4aaf8bca978f2d445e34d17ab0e5d6c72f4c9d87d24cd2270c31b01960894b6483a3277a5e0c80581170f0a3a340748049137a13840124635812e1acc35686b50c2a)) (q (ReplayFast.packedGroup 6 0x49740ae81a19852287a073c0b7003a2ef40868115034602dc00e8987034234dc92e805f0ae2569441c94ff01ce3dd41d8856d10160e6c7a441a1834602dc13595a510720684137949c8343044400e81a12e8215b4b08827b2dfe287213dc6f5107256941e893350f761494a3e899084d702dc2b881a2832f065c76141a3816e007430a8021130e1ddc9bb41a18042261c8588bf482d300fcc6f4141abf2091a09bcbf315460d945f740b7906a007401089a901d21be434c8169026e569430a82290aca166c29d80b707863a3c3ab8685013e1e4c784892117662c7c38c96bf065253fc2e4847d094e01b40a08c03100a2a8a0a0cccd158e332c5bf8ccf042204fc2678914816f18542b282292b4a00844d4883501d21be40b482b702825afc3988779016e53fc71880e707620f04719839b1fbe3f0c33a40b78e620ca4b0880b6828320d401089a90f121d4c3a88e3116f600844d487510ea638c440782b7021a266c3af885b0392267c1d88f7f0bc904de01089a9003a20d407486f902d21a6437081a10a76068c3aa979306521cc409b86ad1c62327413581410762490c1e093991c661e4c5fe8bf9135e1d62135c53b02225d0413583b1138e4e642a5426b874637fc2a5859b17fa2fcc6018b4717e1068e00e8569034102de05b83d904f60b1c2c88bf4834320d401089a901d21be43c78ef50ea61d5434483d1033f0fbc20041699b961d4c5d441418746032c4de93bd102d04de29d826b17fa2fcc4f2941a81d31b343678e2b1bd502de39c8ae4812f3ac473e401d81d214ec09b801d10620d7401089a92ea6025c1d5837b070a1e8c64a87e30b3602dc2b298b4816f007441880e92ea600844d4809706f6325409b83ab0f461f8c2cd853b06ba02dca608e191772531c6668ac719962dfc66781612846064c0a040b7803a20c407480211352025c1bd8c95026e0eac3d183851d1e1b3c9e7835d07de15a471a91e920ce14ec0368111128226da04bc01d106200844d4826f012e05a41c1409786320c6c00e826f05de03a4ba9853b10621ec401089a901fa1d9469b86f90fc2067cad282c704f6595c0d180b7012d067e37a86ab0fba434a074c01d106200844d480e9070a0e0c1378169992a1be2074c021135203a41bd826f10625f4c68786f90ea6362209bc01d07520e1409b801d07520dec01089a9192a1e0c29d85d9131e20c41ae86f90bb6068209bc01d075200844d4837b01d31d5cb658d0f0f8e1cd46c38fb680d7071477840238cce3f8200ec2b7003a008c07483b500d6185409b83830ada1d845e298a0826f56942e48839045218541d88e6f2cb60ed401089a90aca039c09b983320cd04de1e087850df20e6c532847d2f06045c024813681cf1b4452793ce80d701ac2b8802300d60e0c07483b5060a0d7415b8bd3179600845e38b8915e25cb4bc68b8728de2e0c675406b81d2490c1da83050762008c00e835d004226a415b883506f205a429d877d0f560f2424384690bc2067c40486f50cda121406180c92d2e0b74361806b07c213846688bd901ce326a270cbfd18065d6c5af419f81d200844d4802302d20adc41a83b10a7611a492183c106ba1b843c286f90f261a644df8603033d11a61d8835d22aa069c3d6825908d2165a243d3350da24f3c1f486b320690f2601089a9004603a42b48168833f33445dd8cd682d320d41da831d090e1e1c35686b31b8103a6011801d06ba0084a7f80e9070a2e345e3831b079103a60108023003a26a4a7f82250196045c07493bd2f06402c74696c9056e20d40cf853b2ea61df42b4816906f20eb42708a01063e152cb7287ad2732361c719865c89c30eb441a85d10b0e0e5452b8f771d9911a62cd98b4833f20d400e802301964ef4bc1900b1d1a5b240cf97b92dbe1be431d90c0833f007401180cb277a5e0c8058e8d29fe5b2401080bf07e241e20b4c35d06f60c6c5a78bfc8047008c0b4838307860e1400e82b7033e11a4ad28229107215b43b098a113ba1b3c4c844a7a016045c0248d151b5911a600e8169004615c40cfc383065e0e14182831906360bbcb5b82b7004218545e9957708d20adc1e8933504b230a48aa8a5f2752606c31783f4804705a41c2830506320c6c17796b7070600740cf80230ec2628415b82250786277436796110a2e1be20cfc2b70c2a2f4cabb8615065e00840cf846999d2474497f908522d648ec3299501005a3aa20cfc225078600844d482b701de0f4499a82bd1852067c0e28fe7132d0f5e77483ac834333a4c5d4169834205a441a801d0df24f3c36783d730360fcc83343d782d2068441a86f927ae4f3c00e82b7201621cc8d09066834305a400e81a084d72b246728cc719be557c66d41a1844a20d437c93cf0bfe1b3c0d081c51b9d06868058dce82d320d41ae80210d321bd4135853b0efa05a41d893990bca56949218bf3180623f45fa416984d61df4b0886f5106a007401089a9056e08940d083c31d1e1a144ee8d27040e5e0c0b48996834309ac7c8961129a21bd441a801d004226a41bd831b060a0e8c0d08469038a21aa0d0c2250efa402cbc193bd0092045c7ee87850d0a36b43d7857f034109ae37a81fd06ba63ac30a8021017e2cac5fe401d87ae0074ba08111056e1384241825904d61d748aa84a70a2f20e42b8426b856e044400e84e10906) (q (ReplayFast.packedGroup 6 0x28764d68a1c91df1b4c00e86a50d5a26443ad82670ce91cce6708cc715922e0466d882b11dd14de85d848288d7120c24489f70c0e1a32233d1e323060bdc922445da6b214dc23392c308d6437a227cd290e650b8e171844f17d611723afc6070ebe179265acda505692b3665a8ccb13722b32619cc3307553306a60856a93f7380458e89fb1b790b3e98d918323c649141678968967f395c59f89fb1bbd32de1378f82979f399472c85af179d32ce8ea90fd05324c1a64ec65326411efe31794150f7d326e1cc83ac992b4ab417c922c990f20241a282b49527007435f42e785ce36020a2c14502862a4a61cc2b928f60b0a61ac01d057530cebc28b9186820e4c10649b7972226da613cc27238913c627890da984f46f427891ba8fef42d43fb4c21a7ca199a605cf0726a92fc64d0984086933d441a48347041a3d6415a4beb88de4c4a5f3d0fb23a645b4971921918724c125f1d19f056907560ea81c90419245648a86f897c352e42578a0097bf12e4bbf4b1f897235a2523c49d12d61b54b684a4586ba2e4c2ff4a13909e52e42598a008c0707440e2820c825b04b430147cf8f9e1afa3d2c01d163e1afa3afc7a5102d13862708eb30a221d7a4a2c83712891e1e3ab878690cf376cbbe8ab08f172a9c1af8aaa859b0b3443346bb8cae1a143e186ba8b1b1e2c8cc454998f6155455e44cf948e284c2a48a4485cf099c540428b8b1a133a098d83f0e1604c4096828b05cd2f5eb2a8c1c8fef46e43fb90ae97a720bc3c44b478b92401a4dfd745168e26fa348c745300a3a62346c68d0d212f365178c1b099230625e5cc77098631d25e3cc5f098631725e2c7810f061d5c1e1958b1ece3a645299367209e3d1c1ad86252ba21e8c3a24b53997e5b8c7474b31b0922cc42568b52978339b46af44e58afa13925ddc6811dd52ee6c4e8c5e88bb436422e92989723352c6a984b31aa12e2eb9b8aa2971338146de97151c0d2e1e9fe8f470db2264a437d0a910de2e0e1b896cc90df21bc6284b7f9f6e0dea5bdce8f1f592d9640689930bd12d5e39a8d808be7150c2f9468f8d261a3c7b34b4f8d7e20bc3e7878694cb00ec532483d907a3fd2252c4bb094a31b24e2c9c5189d2d1eba2907b0a1e4c7a5a1c7f129a52d064178f36967b0f0c7e74b2baaba1f9a58fc26f0fa92c26c188afb8592205a2ecc5d918a526a628989a895e31d5c4354ae5a0760cb23c5c78b27722d4a3c5c5430f152b2e4a78a1c94cb00cc01b90a094bf33c4665971519e5287e5648ce119665e9c66f4a1d90a61222504c4831f1a1222167c2cf1d6d123e247848894032abc6138365188916462c897ff0f2a2ad2480cc49189e2aac622890118450cee417833a93bb18a435d49c787b21202250cdb30941271633b8c50937f4b2428892c08f9f195c3e786850d79153e59e8e671bba153c72a49bd9b7a38147008a79163926de69e8d4d1aa229e457149af92aa58324d4c2fb1cb525fe27f897e8a9f0dc42a745ab8b5637da080c4b10201150610d85408b2f16e42cb49a38a163dea0c3c36f030d1c4e00e8f4a89bf193c26f42dd8e260b724cfc2172759049e36a8126932f20cc71a49919c620074352498f861a0e443148627306a0a3a48ac6b10d560074352863e812f094c04b45418a82564247ec4c31411183e14c860e8ba7174cb8b486bafe236a240dcdc71b921c746de480b8b7a2f9a402c4a70b2e2f3a3f3c44b1e4919963f392bd2216119497e444d889a118c332444da4ca113493747e38a021f8a281c8051ef2140a402d2b9257e14448ab448f891e120a3f1c50720991eae6ce95a88f2338f49524635ae7218d2227c2e325c643ec22c92a685c7113c171475f89f23e8c95b475d86e22d9a3accc79188e0dc455846cf989a322c1b88ab68d9b1c54bbc93a6883f206c20f46b9afe236ea1b0c3610d722bac1af8afa8d730d941b58d348cdb2d5c1b28d9a8c773874591461598f22d946234603826208322ffcff9156117de41a87888bb730d46108367188117666198abc8b47213c2c345978b7e170c7324591842a043a2c3cc8d156e31d462697ff16e5043e410810e8ac353ec0c5432b904255ec195453988be3b6228bc21d161113868fc8fa1285a3aca253c5fb2ad2129a267ce8104ad129e26e85b30b6a2f02171c2e31a5a3ff2243d087254e10549804485a52e2b5cb668cd488d31ac44188d891aee272a21ed08702f245b21e8ced1102d0f260219664859b446c1fd82cc85db0cb41d282ec867737047fa87c3102d0b761ca82e6858f028c22142b7876a10f41d640bf8a7654dc05f41a3876a0eb4b7b83411d05053e0d18cf4829b05340a7802485530894065811684f72ff4551855517f1068e66a8ad717165ffc68640e7811217da05bccdf2742331a010ce330d0a195c3e186c0803b008405b8bed17e60074551821b06d60f1c46988cf1156068c13d8c01104e0b1c19d938701cd09ee0108bf3016e2fb4551836b04360f1c46788ab0346007413d82a902ba057c5c98bee85532fb41b5821b078e234c43882a90309068e01082b703462faa163c0210a76158430a8bfc8553050c5fc427b804214ec30a826ba0461d5405f41a384a630a4154933517ed039e5fd8e8717dd02de05b80e700420adc00e8c0117e6068c57e83711545068e5f9882700da2a8c2b18371239e) (ReplayFast.packedGroup 6 0x286403f801d05760434ba096ff315e18bc50d94ea87cb122424183e50b92175c303868d0ace06a47ce8b3c866f017c03e803f072e01fc00e869929de1afcb7f8a4f09c2068e03f801d18ee311c5588c79043619dcc3087f53075009e20080b7070a0e0c03f8115021a5d0461d856d0ec2009c01f83092c6218d2013c07f003a02dc1c1856d0ec2009c62c917c804f5d044cd807f003a04440868115016e0e1415d955d03460cdc1c1856d02da3b343b0820d07ca100c29d865d05de30ec1ae806d088258941598267004e1d7c1d8915508ba5de416388650e661bec8b384b7024221148104441a2f632d2201c20d074606749e184e9128218dc432828f03aa26fc66d8e0b1c0e1a7481043e58912120c2c2846a866f01fc00e8383022a0434088899b0d7e2774173856d08010b9e0b68ecd041a13a4130c5810b1612020d1c0b702bb15c420040b780fe007415d810d13365d0405b878102ba0dec0d183971ece3a6413086250c5e099c3a282b50f460a3a130c05f07ea5bfc0b68bc526a9068e3c1840082bb0c7405b40bf8912120c2c18cbe816f01fc00e82bb022a0434ba08c3b02ba0dec3ab80b7129e20dc2b29461017e5cec0d194c128b209847db82e705922e1a130c809055e0acc61941a3816e01fc41b894f0aca05741bd801d05760434ba081a3072e413c5f18e8e834701fc05b894f017e20dca30853b0aca05741bd8757003a0aec088974106ba01b4aae81a3161225044fd8261066e0abc8cf8e8e866f00745dc90fe84c332949158ce4834720dc5a38336817f02dc03f883728c205743f0807f106e007435f9485076902de4cd815d2a160dec03f801d05760434088974118760d740368261034602dc02f83971f6e1e743cf87a10f4613a4175828f27be0ad477f83f5068a5cec28d40b7aaba0f94201983112824cb415790ff017e02da201c7571f6e3e0c3ce87a10f9a13a49968ecd09c226f21f2c82f1c320cde5a98482834709844cd815d2a160dec03f801d0576045408681112e820d740d18397066e0ed415b919f02da0d04b738785170e13942cd8a7f1f362faa19bc37b056a0d1415b41a3aa1600741ae806d2aba068c5958337265a0adc0b68341136d0cde2448483141257bc76685d10ad22b2a0d1c2b7190e068a130c15d06f61d5c03f801d057604540868261066e3d441cbc9a115090cde41787572d9615a40b68ecd041a1b3414582b306b50b363d18fb684c3266c0ae950b06f601fc08a810d022200741ae94ef0d7e0ed415b8dff02da0d04b738ea30ad23d1c2cd8a7f0599057603f801d05760454086811113365d041bc815d04c2253c41b85650efa518442d8cb703920ec41cd81a7072e39ec2f28811090509861bc807f003a0aec086974104c209bc417833713da35f45f18816866f098403f826f02ba007415d810d0222266cba08c3b2aba0cdc8cf8686866f20bc18d837906ba1efc15a805d14fa39ec41e8f830f4232fc29d8257159109860ae830506f201fc00e82bb022a04344cd9741187609841d8833713da35f41f293551022467c1cb828710b6083432e85670a5a1c5a1f2c33702ba09841d8838706360c141bc82ef00fe007415d8115021a0444ba0835d27fa2a141f28519233e0e5c3c2820d0a5a29fc52f8bd907f232cc20892ad2546244491643f9882e102c87091c105324b1a19bc15d04c20c6c1bc807f003a0aec08681112e82557419b83e5854245543df83e50bc2110422e89bb265a2f9a130c37900fe007415d810d06ba0e8c1fc8d7d304a5d04b7f92ed04c10fe603f801d05765d041ae955d04c20cde8cf86c284c301fc0868111003a5d0403687bf135a11144a08a1f265a43fa0aec31b060a0de4177876500fe007415d82a1022a0434088899b2e8230ec1ae806d0d321c4ca7786bf13ba0574a0a844b200e2d1c4a788370aca2e042cd85d709d214ec3be8f1310b655743208f5922ce275c5328261159a0cdc4b28e3b0dfa1bfc91c4337866e0fe471d840d0dfe48d21fcd0d50526482219bc40307f21c6a130c06d22562404122888d113209846958a890b222af2130cfd300aa0974130833724691c4e137882f074a1f2c7da8e7b0569057618d830506f20bbc03f801d05760454086811113365d041ae94ef0d7e50540ae83b1070e336428c871309021a2440880a1233e0abc106878510ce5574a43852d09c22f644958b510abe2f3a495c92b247a4c1448892f09257105c20592c090cf5bfc2004811856a4554408471386ba0de4182831b02ba0ec403f801d0d7e53bc15d84770bc24d547bf87ad2dfe1b0e15786878f0a10020aec07f003a1afca77941513ba0bbc15d82a1021a04444cd9741187601b40d583a31bfe3ed427482b50e2626846038a850c82152c29d85690b3607540ae86c3004e459c4eb8b3122c224acba5868710cd24ae8958245111a225444c88691fa648cc495928e96635d546958b3094bf09ec52f4cd990b63d1c0d3955d07c9277631b89dc99ab4aec76391e0896f4c748f3910f25d612dc9804ccdab06322a662d23f05ee4752610cc2107e926de76e89b6998731342618c4e859b0b345f54acb929e12242cd835d159617849b38a7f0b0a10cc10693fd17d60d041664beb9abe2f042af8ae6971310448ea4b8180be51842b28b8707ea11dc16486669593138424082e31711)))) (q (q (ReplayFast.packedGroup 6 0x28666688365197528463a48b69015a28d24fdc26b003a1a9407498ec938728c451949bd94665cb451d49bbabda445cb6749b7815a24ae5478b9715220da45d748ffa4ae23fc82d44b9897a12e451d426b8ae209aa30bc01d0d4a5fac4c386ad0c2d248e49589b712462c4a4dbc36f06d637b24d6d0ed076925d66e198891c41251633a903485b70b6c6c34251aba60e8c128492b983a35141b88aea92470db45aa491597e64e845fe49118a76001a480c35f15f1230657a84728f1f193c9c582468c8301a435c447389363042226d2fd21f211cc97c43f7889a4964683924e850f35f4133816d07ee35d20cfc0190c81001e14380070586253c0cf97df2a6a49f2143c007003a067c1898287128a04dc831905b08224182143c19f003a0a1a382cbff18061a6c5fa4287862654d4bef9060833f001c14388c10f1a20dc3c787550ea61c1438f894f26a21a940fd83d9268a067a460c007050e20dc4609597058523061438007106e1c7c37c437786ee2304122483d907a02cc0588a26907b2ed40568a5a850f0a1c003883d0346240441d82c310726304a03935f0fc207dc0fc89c317792406003883d03460a1c15582ad14c20b0c41c98c1280e4d7c3f083b103f20e4456d48678d261eba422d881219d14be2978f84907b0a1c00381a30fc60b0c41dc229317d0a1e003828710760b0c114810b31ea09e4c3486be9077007468898c0850f0a1c00381a30fc62bf4c5e97eb0d3e40c2143c00703461f8c1619597100609e40858479050e3cac15a4287800e068c3f182c301860324c7a827903ba0ec4acb8801021608a462c8391050e0d547ae8987166e49f2337d8af0cdd152606b80990a91206623e80d490230b0c0d187e3907251ea3e6cbfd18022fcc2ae93a08f1753e499c97dc887709940d1427b804a10ec31f40078e36001c13d426b800e09ac3e688350e3e4fe47478137003a1e2a3e6c007003a09aca9a878b86264182135c00704d61e2a3cfc4c317fd1e76569958f15a91e2e00387768f03261c3afc75b06b119be74383ef2dd219bc1ac4749816602c45104733a322347c770472d8dba1c5a393c75507e9001e003871bb0721c6c849840d20d91c6e20d840f25751c5e07c82b48e27284451e837114651b3615581a2800f2e3400390230eaa39da361c54d18f91a1e40b86670ec5190600b81a900c118d600698e68c2f1d6c1aa459183460b0c07682b48b03191c32692888acf2c9434e8b288a9f1a745ae454983460b0c08582b48a7f075c276c28b02a512460d480e482a7010c86881530216044c09243cd8132035a195c53f1675058e39686170e4d001e5c6800702c60cacb84878d0e321cdc73b85490d3a12445588aab0b6630141e644918aaa280c2ff432b82c6001c3c68e771406213a0b1c0070f1a1c6439b9709065615240b184ed15550caeb848ab718ea3234626869d04366114468832b12c641f424885c107462dca279c287034513b62aa8c46896f1a7463d449b92461e2a229c09908830abcc1544039b66264a0b1d3ef11a2258c22985fd2af9049e2619470800f001c4378b6f000f001c93e8c31000f13cc201849b09e61a94201800708821c7c9fc834909da2adc5088127157220d48118e991d1e1d4c3aa8aa71566058c48a8abc82c7284411084c5103e181449d891f29620f8483c4127844213149fc871f0e325acc49d8939127a247c4b18959096e2af442b87351f6e1d243aa8dc115622a9c55994b3170a058ca828b2f155e13341f08127156912de25b96d489db4fe438f871923d60dac626854f124613b441a8e8e8aa31a7437644f3803a100c2798c19154a306c10e84c32276250c46c871f27f2154460f8fb7182115461e68c1289e700742018441069213cc55b8ab909864e8455544f3a7f21c7c38c836b189a13cc2a7cfb7124513ce1b5801d043a13b66618c4f18a644ec34e893928b6258c25bc7f117b911063c684413159126e5178c19154a1314039908488d72aec33b8ab888831e34437440388062adc2a88ab0880715642af8c7487cb03b4be84397906a0b0a096c12d05d50d265c58bec866f5d44b8042cf9b66126a160d761004d0aeeba0848e857355741604027804e0a2e1e281a3986a0ae20a7d325029e1414276414fa64a13cc70940e78fc6140a05bd40326a9009e05b96b7016e0e141c1807f003a0aec08a810d0222266cba0802704de039c0a781a30ec205b4a9b8535041a100c9aa858b09d218dc7c1944a834710041378b87209e0e949fd414f80fe0e141378383003a0aec08a810d0691039e2b8856d1066265ca2c876102da205c10687a30351009e05b838505de0e0c197807f003a0aec08a810d022203f44cd835d004e017c50c839700fa00fc0d1833702da14d4106840305164d5441d858b0a6609e42f284e914ae11dc225897518b2039cbef83f921fd039e577814f059e2b0488491e101ce488219bc05f00fa00fc1cb8a1905de01fc00e82bb021a04444cd974100da2cdc7a3904f0c6253bc15a940d0cca467c53f807910322cfc2a783370cee44248599318866f2b0466a41a3804e017c03e803f072e02dc1c18a1900fe04341ae853b0ada149c28f83370806159c61d9741133601fc088810d0ae215b408a820d003a19741f2853b088211742708cdb1c16381c34e81a2888307543af4403872e) (ReplayFast.packedGroup 6 0x2f664198610978f199c1fa444797be2f1a102c0a3088e08124e2cbd91389308e29c92e49377451c92784fd24cd02de05b85f2921324249bc439f840a0e7c4dd4c13a0ba4f2a608c23700d200922c7c6590d79111e2c7844698170acc7d34c058542068a207c40f20aa1034828440f8836103c91748759d9e21d21fdcec915de0fec0904beb86025902163c585058d2f9e82782b50e5a60ca5f2c13317c91aee40387ff0d752f96051858b195912a663584a91911261633b898497c7045c5edc0ed03452f66b968ccc95832b046004ba7a0423d5c861902096270914c488c9c8af347549838295243508862bc822094ab15e4589821914a92c4e2bc8221162529e66af8ae71aba29e46a04a519bbe37845288dd91c122e9a110c2211f2d0b961728d5896130a2c1e8496592ca46e2521c4e117b11a1e74d8686941f283c54849c397b6290a087cb091386323203ccc4d021e323200ac0151b8201e25edcd551a9e167c6b34ba3a83e4da46294b3196623072567c2b5159e03c25cacd571745080e1018b9481cf14ec073430bac420c2a0a7c53b029d2bc61bc8af08a730a6429c41018a9a04022a0c3710a812abe36c8aae8f0320dc3c04bd181463b7a5e7c23b1de52f2611c8f6093cf1a9400e89e693831a9400e89c0978b08947e04bbf846e3c324f5c2fb13d50a367ae828c977b57ac87a44498cb211225d1c7571f952e5e11d8f10972b07dc73949b986ca26e25c5c95502c52e262208816970b4de42b547179e0e1c5a5c0c0af14812de628391de96df02bc5fa4b5598161cb2456c8ad06fd2cfe007954c8f7750342704717a86e1eec36e8b3f0e2d2d4e4c3891c967f005c138480f9002203a59dd0092551294e529906e96632e541b88a8c893b4d1424e86d907e9078e8218edd0836078a1e0c3c11f3e1e12593cc95237124de87d91d3126e4862172c3c105c91e463c891d08abb56042ae855f164d2cbe01280f31fd50fae3358f4686171a9418583ea96575b6c7e14b2990665182569c0e514c52b2e5658ad3081a103c84d4b25a2a645bc20a902896132f6c4d84afb97a22f942da85c11d1514ae74d852a85233a0c1484af9906e3fd2575c60715f52b6e6468c5319265c8455e4635839e18d256ac51f09cd1c6e28f92ae86b707fc1c9835a88171c6c2058ad5082210748344ad588164aa4209908895a741d420d92c8959b2af455a85a1156d03ce0798dfa95974c24956841521192b263a68ef6956750cca1b4aaf87d2029a29ac80f0a6910668ed84fb23c9102e20c840b082e41c22bfc5650709073e0e781c3041914aea0c857f0a56297a553c9551c952a3e329960b048d2a16542840d081e4202542d2e5082a41fa3cdc79b07052a066be943f167929fe1e783d5254529f66ba835a94d726145994a6590424e52531c56507e1297e74d940e94b755fc6484a5794ae17042df8c6294af2de42de8b6894a7424483584f720e926c64d88c749487353c6b54a35985a2adc6448c4d02be2f22402cc75188e31dc51a8c5689bb201426e4a35897e5cb2518cc752e5a311a1dfc1332745060e1df8182945f2e246f24a27806a42ba407c807101a203c1e845f3aaba35f439644cf9336542a264ca430b1a133c2f984c915d5287e60993a11831286e80f92b322f213ec8ad4a19998e5cb466f48e998ba23a462b49fb9f0e447c87249f98d6a30e24e1c5c116e525fe51a84b9098a3172488cf072b42500a248cc21002e006424848ff8442389a3dcc4a714c6388a3d7c32507691d26350872a85b7160c2f2426b8b6a531a04ec09d1d5903fe008971281d33a74a92409f82523a7a010c26b10720b6c3c080e9122203fcb08809f044e501ca8f81c9004257ac3a44021851600823a4cfe120cd027e48882db003a1a94074826b01fe584457e883907620ed41e0809f01aa04dc2ff8c2507ba1d2487090170836436207fc839003a1a9435586b11e6e1ee45d980fe8f031d54bb940e984d60b6c4888839003a1a94a7f86b50d661ab46e08ef50aca0ed41d880e91e720f0440b8a810732068c38b80f507e11c4e3b5864512fd0b6e57e801d0f020b6c38995352fd602c425e97ac8c2f0e4c1a942db92222bf4135801d0d4a112c359898710de185c16d87ae8f03244457e826b003a23fc41c801d0d4a1acc356847d0c2607e43c0491195fa09ac41c86f9279e419cc19866f000e15944c348ff81aa3444a8f43ff91fe0ffc5df47af930e0f0c4378839003a1a9422586b50d5a185c59e875b0e1e0b5c3d783590b926002232c46525ea13f48b8489d8a42294a167c89d270109ae167826b106a2442167cafd059e11ca393c7530e4d24463ab8e8713f1008641a8779004123de41a801d0d4a1cbc39a8d870df10b3e167826b15ea20d43ab8ba2859f0a2c167460583aa179a167c26b106a2bf416787890ea61d44bc9801d0d4a24444fd87b913221764612884f1386387c260860518911e2e07486f88c0b213c9d08c23003a270c110881f0c0a24ec48f94b107c2213c2db89c30442207c302893911ee04dc0d1878b2666108c53542cf84d6007435280e912221c6439b884f138617642ff85b3044254cc3c98c2b000d03de9a282cf01ee0fd2500cad92fca335a3c5c137109e270c40f80b10f1518ee31d8dc28f1728043c589c28cdb19b46f7486794322b4a1cec39d10cd)) (q (ReplayFast.packedGroup 6 0x8e408a9741133636640dd8ce88293102c075c6990a76068c157814901d60a1417383c519d6500c4c9828c878b068c07582e702920aac15783c5070628d41a1879a85cf068c15582e71d0e03ac2b642e7834603ac4c382851c6e1a2cb278149055e0f140508f510ec614a42928cf307fd0a3699684a8850b052435b94c101d6068c157868b04720a14407856a850b0f147a840eb82925af43458239050a03ac35b8b4081d70a140a481a3055603b41e280eb0a765af43458cf9051a0b9c5aa899709b220143f083a517d205548a68547136113661d2847285cf33e4417979305ce04544cd80a110b50b9e5de9066851b5af40a4828519f220bcbc98bd303460f14a018fb5002e027408a8b6520cd0a160a481a3055e0f143be8f5082d308e40508d991dcd05260b480eb03460a1492186bf055614ec13a8699051a52ec0a484d905ce506c4158c8d16e62adc57f89db187a306487185a289b337f463e4149a4860524173ca7318a63134365948718950526a0d882b28fe32345b98ab711a64d2457f94d302c2247c6408c3d0fde0522146c0eb050a043a0b4c2850d7e277478d81a301d65af423b81690bc20a34b408fb513ea5724833428d855e0f1477383b107321e142b842858d7e3c6c0d180ed01d65af4114828502d261a2142c6bf04521a2c78d81a301da03acb5e900705220a140b4883b01920a342b64169858205a47734291b0f25e2a0b5c2ff1c7903ae075816b074e53520b5c0eb2bca51640b582910f920abc3ea8fb718a90a4607582250d160ea41d38fb502ae336a0b5c0eb01da5794112868b01420e9c1068fb5013a14a41578f5081d70894b5e868b1e3603ac1e280ed0d7e028422580cb13ba53bc106816b03b6175cc34847726aa2de4ba0899b058234e4b7f85691f6a06ec173851908e640020b5c22501da032c08b83c501963f741128e7f281103ae075954f044a1a2c11c86bf2a9a5794a6a97d1001e005c1d198691d4e1fa2075c0eb02d61afcaa685d72ab21e520b5c5cd09b103ae59f868b0ad201f4112801701d605ac1484d3f95d25fac7dc8c2499ab33548d84d399a7e34e400e8c889a7f0074261969e9a7b406c825829320791dbe3b790fa9a6f40b420690269a6b11547214d2f805a00dc8144d2da6aa068a67dc4ff19f5192632491d50c8e46e2324c6490caa4aa23dcc7b909b934ae36c899300fd1be641c86f91e52184a311c03d0222634a0dec45f0116441c0de867f08be0a645c085af0c4534a68b9915f081a463a693c11100fd2826504935a97cf1b447444795abde026424046cb8f2a16843654b97840207ec0ef49cba6f22e5c74346dd8cae01a433983f50a4a0fccb1482370efe1a1431f870713961b74614432386465c3c0aa94591e69018e827872d00c62f9a692d7b1209e0d52119c2332ca5348e31293b49a3f36441b28de08ebb1d745bb45b78b6616dc42441d983b2206268dc2c303461b4c15a4d178a1e343e01c814b212e0f7a254c01d220629cc9d086cf095129ce00e8a73155523ce18788f29a1b00cc14996369a17342cbe58b629a1704f4a144d09875221ba622c3112ba129ce6278c4d188a0874539409d9ebe0272136c8071002025c1364d078efa15b2682c6fd2d4933fe00e807f0815330e661840091e704a411d84a3039a23ca078c01f001e0a140784b8ba6da0c045c588e0860f0c1c19f8f1499f700ac18184ca99f31d5c5e942a386f20a8a67bd249246210349204cf59a222a4e23e87e1152533ce0868eb899e300f4b999371126a3a42672c38519c933ae1d2838499d321bc673cb8d308533964378ce3aaee15ac9bb4ce1b15e008266fc52500452b0e31786272a122b0a66dd6cf19b5337639b856c99b702840ef4cd996f2083264ac66f1d992e06019961b1929194e32982ff2c160912585cb8119b513c62788b0a99af14bc1064cd585264812669d3972b4254f2668c3d51cd533368cf98168f53157c3d44cc9898e32ea5abc19328a5094e1298eb1046e2d5a663c1d9230d330eb7f840a9843007403f43c3906e3a3c1e1849f28c225ac2c1904f18420e5457a4cbf8f121be43a88753132129ae1b88a6a997708640398563104e0dc4c469478996f32dc4149124996f32244118c8a82a707640a94b89a35644448644b23a33e2e22574cc43155a0dac60a48c1918221ba480d0ff22723b2228bc90115d1088e1118dc304362c8a111c2230a2d28ae00e8a2a8a734b848e890f90a724bf265ac7551dc532b644c8e28994b0d941b58d2e88b74aac94c845b254d29de2368a76946b1f5459444efa4e6495493a84ef24f526c64278a34821f043c4d84c9d80fe001a105ce81041532560198242984f0becb7e47f38a4e309a3c8ca070f21029e28f80a684db0d1c13644f18fe613c487247058626294a19bc3370e09321e293856e98d733242598cd298c7032c0a947738d921dca624c40f20a648fc20a922c986b1fd4a124c338d9261ca611d16f26120c0c8ea4b1f984612ec58f4c239aa2130c6a946af984643f21e8c7d70f961abc1e84c23a3aa308c9834c318cd662625efd1d926160a64880477797be1dda613c06702dd2f7e5d3841d173d159e00e8e69003a159a3cec01d0f392de62918f84873b1c3c1ce881684c7198c131441996f2106461346238c9e625c88344f18c4613c25bccb79184d) (q (ReplayFast.packedGroup 6 0x53043fa84b70dd52c4e18c837a95ef12a4274435f96262bdc1af8ae696270dac1b28d3086830d0450846ef8d3a1bba391c2f70e4528563279489048526de4db8a1492b7256c5894b7ba306429414c912092f3005c8cf80f485270a4c4bc4b799f8a2de469482f719ed2de617c8e1a96df53041614683a26245348a4909f0d0645125b2c17502f22e3a3a4cc512e5a322a36fcf330e922d943b591ad0dbe0a641c88fb524dd2d965ef91d905263da490f4749996647541498f6924350a2e14587488bc70a2c2f14805851620125abc28b17cd135e14584d6813b0a2c04e46f985161be25a7c28b198d2d161458cd6967f0a2c66f4ad385162b4a595c28b19e52c961458c6296470a2c5914b1d85162f1a585c28b1721082e145820a95ff0a2c8c3439d85160e72579c28b18151a1e145868695d70a2c7eb4ae385162caa52fc28b14bd18d6145863495730a2c575452b851614aa302c28b0c09073e14581ce88cb0a2c232409f8516027a248c28b0921074e14581d295030a2c77d42e785160b9a53bc28b1fdd04b6145812c833f0a2c0cf41d5851607521e8c28b07a11aee14586ba8d1f0a2c34746038516180a53ac28b169d1a36145868c8f4b0a2c3d24a7385162dea536c28b1ff51f3e14587ce94b30a2c7a8433b85160cea42dc28b10b5008e145802294ab0a2c77e406b851601aa529c28b1f0529461458fe0949b0a2c7d24a47851638b2522c28b1d0929061458fe889b30a2c26c4a3585163eb2511c28b1ecd1e16145878480c30a2c0304a1d85163ca250bc28b177d28461458ef080170a2c00549c98516358a072c28b01c9199e145866693870a2c719498d851630aa342c28b0d09095e14582568b330a2c2cc49578516255a41ec28b1391206e1458e9c902f0a2c74c470f85163a5a382c28b1d291b7614596da8d870a2c74645dd85161c3a2c1c28b131912a61458e8088d30a2c8ee43b3851639fa1ccc28b1b010cae1458d7e824b0a2c09243138516205a106c28b04190b6e159956683db1b0c1958b4481d707b407541e385163eaa075c6f700fe03ac83386b10d56078a0f6c28b0dee1bd403f86a503460ac4833840b1e5607b482786730a4a11dc23482db102d07b6145906708163cac82786730a4a149c23b8689040a11a440b820d0b06089c2ee41e3933a12a2075c28b0dee1bd403f840b20ce14ec8278c5b0ce6149429388170d0a03aca8f85710dba5e4c1ae93c903da35f45ca949b075a1e9cad08e83132207340f189c3178103ae14586f700fe102c833904f0a4a1a1437a88170a4e62bc3398c5b0d321a9407583b107320ed43d390351322423c1d98c2901aa17cc5ca8fcd06262b2c1d887a72b422644701881b176a382c41e897a86270d74225807f1ac2410438297ad097a0c4cb2d915509c2294453685ab14e90c4e03f831314a62902382c07f107a0a4c3824a0f851633624fac28b037e05340e580e48ac3143c2b049eb85fe34a24edc2192985273600e932c93634cb400e8a58934729c433b84c31869251e571835f15e52466652877092271eacaee8874828b06ac7e38b1d028a2b8a0c3d56528ae061a348c28b0d2123be08e82f31a2d232e145851f139923261458cf08a13141c2848d2888c7028406a445588c64b9c22a93028ac31434694413d83560dac09e856117a9185e0ff8616907b20f45858b5e918f105498348bb91062462451cd131126255417e876b0a221edc0b1489d9126255468240eb81d6288c5074147823a051a407c7092b91201632b8ef51b0e30aa3dac51f2ccd1d3641597a08e5720d4a3d46838d064f744518fd08cfb007455c46198a3e186219ec9a1132500e62898039079e1bfc08e84710e56266471f8d0f0f6a1ecc46e88e1042206b445789551d6e309cadd815f29b21d3446488cb118e22ec0fa8947067a021433e89ea8fd301141e6461989ca007c30c47d59afa068c68d85f330591f2628189a301ce143c98b4795964a4124592841b1a6d1cae325872b225e26623b1c04523251d2673f96a681af011406b44a5894a2ee239dcc1f0d3a2fb2015cd2f223a00ac81e46cb86f22e4a2bac64f1226242c44b89610d96091a228c57508ae114495446cb8d421cea2f3c32f04e515d62ba92e48bc7179c7768f8289ff0c0c32586fd09fe0f6c489890b112e25843a489688acf112c2b3801d2ae10f562878d3484670f5411941bd8c9e06f20a9c28b02a5168e2d48b5688c7118c53b42e783f20b9a101c201040515ae1458da682d320cc0b4422194aa17ec110452f8d1650e2050c01d014114a62478a1c850f08dc14344d9846e2f1207bcdb301ed12a611b8a8088cb22747f743ff88e211921f2c6b311dd0f461128dcc878b29143ac40e9851603a2173c2070a5d0a361008a46850b032c24441bb8cde54da0b4c7a1149905265088b5f16de28b2075c2110426085450b40a18d1603ac050822902920f940b4986904f105260a48169814203acc7b41498d160f94af280a1045203acb5e94c11e3614cc16085e31dcd02860dd814902d258543eb87cb0d1602841f295e504725d044cd811508820f4459e885a82d30524160868b01d606ec35b865902925794b5e878d2e82266c62c81151f6a05a41c883a31182339a0ddc149058205243458285014206ea142d7411f6906ee07596bd02921e347ad86592bca) (ReplayFast.packedGroup 6 0x1bd43c2840a836300742bd86f5106a079a0acc6f5106a00740ac857b0362079e7848a730bf200820d8c01d02b23bbc37a88350bba0c1417282eb072a3a3a0acc6f5106a32fc182801d2cfa007435286ad0d6637044e188351fea1bd465f85dd13221ad423d847d019a53fc06282dd067e19d42b4851f07da164c01282e127c904ce520906680e333bc40c8ca702b2017c9c8807081a300b4121407181a204cc0388d1919f904ce0688cfd19de01c42f685ef086204cc4f981e70fba0ca4a4a81b1176e27bc75f88dd1216134c37d961883cf04cc4f98c9901a233f4677807109ea27bc0d8c709065258f2099cc9919de034467e80710266140427a836313de1c24ae4815993c206c4650413399de326421880d119fa29ec03885ed0bd6266447089310b8e06ac26d40d194f633bc01a85ed0bd603444f984710266326428787f91d2504ce6778ca108de03444f98ca103622784038815913de29ec67784710e1217bc2f587b50a3e04ccada89210906383c3038609004506c61fe8cee81a332840ac89ef19de29ec2f685eb0c8e079c2188c990a1e06c4068957883cf33bc03886570fb6580c20883fd082a0d8c4f08ca70efe074e02f851f12422c720acca7b19de01c427e84d5121a243c478892f11c226644f981d302b2079c22c89f10d122eca0f3ce431941056667784fd09aa24344978a7b0bda17ac218815883a717b42f5844b085627c423b8159b18e32620a8c6bb2fe62634772407182b2278c53d815100e2074c4f78cef0a260f520e9c4fb19dd01c6677815113c601c44f9864b02b229ec2f681e7176e00ec16589ef03a60f7c46e88e707a227c423c81f083a70b2c4f781d303ba115c4f88f230c6e112c52541d388ae27c4791862f089615f49e2892d01de1864beb836303a6104c12d8ca6859700ec2f68427201a13fc2ba8cfd05f239743e041e782a2056453d807113e6278c0f38ca7005e192c0ee82cb07be237447383d10ec627c2165c04508ae0b2a0f3c15914f605444f1807113e6079c67e81dd008a096c9b688dd11ce0f44165d19313e1096e225845713e2044418541e782b25a2453d415193c601c44f9815914f632640f38cef08da10a449888e102a1079e4f1815914f6144429f8cfc82b3278c03889f302b232643db862319dd05664f1807113e6096c4f783e706c605645db8cef03ce33f409582cb13e2139428f88e48597192c2f8842d08c505664f1807113e6056467781e784b627bc1f383630c9602a42f685ef08e24db4289877511ba23842be82cb107e22bc4aa8e510f82147c17d8eb72b7627840f38b3882b3278c03889f304b627bc0ac8cfc87cf33bc2088ca082b304ac0ac425b99de00d41f341f18afa380a0f3c3690ac6079c0f887eb04b622e4ac28409117910b621688f5112e192c14c8ec487cf11c4806425b8be217bc1f3407199de096c4f1865100e2118c2868c9910c633f412d807113c6194423184fb0a0e27bc315852b11ca572428f990113b918ae4f1865104b601c423184fb13de18ac295c6f70dea14ac472cca107fa2782038c07114f5141e12d807113c629ec67783630ca2141c231425b84b627c2431c25b00e21dd44f147f991c206c47e4477594f627c467786510a26118a12dc07113c629ec6778ca104b61ec431187e11931096e344825b193211dc3608f910cb22edc3ba851309f633f44e789ee8eeb00d41fe89e10eea224c2a28b908eeb243c21389ef0c3211be208836284b700d42f685eb04b611bc28688e511c2225c49885c7035606c467e9495176e1514b2d8c088c4717b42f5825b08de1434a36446388b210ac476960e886329ec64c846f19dd01c60388cef194204445c743d5a43a33f20a8cebf26da2edcb448cfc80e30b0c0389447176d01c66778ca108c625dc00e89e3007601c40f989f1086223d4473889711ba15146048d1102a232641ea8cfc83e70074b39847b2a760352038ccef003a278c2f580711a2232642868a6e80e302a403881f30fd652bc2f58c4c88c702a44f1807103e61fac2f580a108c6188c3708cef2d2a19446508c97288e198c5db803b11f228ec3ba8c4c8c47278c34c80a90142118c3fc80990d1633bca1c8e710c46329c40cc41519411fe603887f90be2079c0f987eb0bd629a44318e4688c7553c05080a90d3201c43fc85f10bda079c0f987eb172a118c23d93551032299c4318e40972b1b8467796950ca2328464b94470cc62edc01d88f9172330241608b8f882a329a231c46328b21afa40cd8790f5a0284a41949910310f4622b98ca857b03bc1e882bc93b7138423a493d906e5f8a49dc22517c51146228930691f31daca70854491d7202416493448feb1bac1f7870f03364f923bac21f2c091bae07283f0896f0a8423a41ef80e6086449d893d10e2217c0c481ef13b511d6623847518ea2ac410d801d18ee51fc46b893f0f5111d66238ab10436007463b882b181e2fe411486eb11ae234446a88eb11f2258c4ac877518f611d45b687f50976315cbf18837295612da3fac69d0aa25b54a5587f1106e4fb223ac69d0d8e31949aa8423292231cca628c57097611d2363c6c7095e52b23bac01d18ee20aca60945918ae2db44d5899718e51baea4f948118f651645b644b79562086c00e8c77105631e43ac8563308a261446988d5097625bc4ac8c570eea))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c3e78cf8820b07040e6820c81bf087c06f8105295d11f60608d750c0504b6585812c88df0cfc68a446d91d2119e4f28c8d0b7a31d2035c06b03a22a02231c30f2e3d11865bf838488b744cc89182952311116644c88af102a551222bc39508c1067e0cf827088ab428c8a9847122e11136241894116d111163278299170110c6177800a885b450c8a3840d229d10ae1c88b7881a3193c06842eb8dee03fa0efc3912d9e0264856863703be0baca95812d0022059450889a682cf0bbc3a0816702aa34a2075c13f0b6a03aa214cf910e7d00d63bd81f10e5e1cd46d2402f806a00bc01d9010884f1b348ce4125808604946084413957a0dc462943fb82c251921f6cd0906ba004c67c83a908e50f9e0e380c7018235d450843df8f8a1f4418943db801a005c21d86b887ab544416541898a9a058410d83650e9e2ccc4698871123e14740c443d189ee59fa02dc38506f61d5c1a28a59056d016602c805b0c690e9e00e8b9d153a0d945d6437f802e19021b1cc1517da1a7c60d436184ca2bc21afc8070eaa2c721a7c3051a390d3695291d1140e21221a1c01d0d4a2cba19dc02d31250cae01b8d43112a21a4446890b0606132c1ed85af26d50a2617e89ea8483115422d41e788e221220a7c2f11166090204bc0992a8d014e3e3809700a61f4c747870b0e6a08ec6d281a280a7025c00987c70fba014c38583112a561f4c99897052bba0ba49cb851b0722004400c8b1d2be2053c0f382891516458a144ca1115dd053e04b87df0f8e1f74385831105d20044aee95f10fa6006402993972e0a146c58e8391266254ac0a78ced065628441fd409780a60c4404b828906fe2b7a144c7df00a61f4c3ee8f6503cd025e029870b062254ac3ee809703e20d0c1a781e71656001a04bc3110e16025c3a180530c4a0b0c3688cc281b30c4438594f6812f025c02987d30fbe18441888ce4812f014c18887df0e161d849b3953703e204d49d384e92906124c1c2866e80a71f7c3e9832b28c215c4385832b0fa61f7ca30833b04760a243e385690ec207c46d28db302da00741888783172632540298097026a13a406c948286771cd42b8432b8fba079a144c33b06225774aeb870b05d20044af882890fba0e441958fa90fa61f7c00f83a7070e334c9cb933104762b0c545944b0d050cee18895dd2bae1c2c17480112be20a243ee839106563ea400f83a7070e1f7c669939726621f1c4c68a8b2d461a0a195c31108e50a2638583112e0a54ac3ee8a1103cd081e38583110e8507b654f8a9106da2a320f3c7d31871077e156828882af0d343388271003220f2066c5910362068a009c7dd0e5e1cd419587370f8e077c0e681c12c7e20bc0f88e8f074e1cd40668755002616646e082070d2e0ab44ab40cd8f8e1f7c06681f103be20bc3aa85d30e6e303474781e702ae122422141e7838207343aa81e7092a039452241e792d60ae20efc3a70e6e20bc3e38e8f2bba288c066833b0fbe06ac0ef81e7089a4bec91d926925f245ac97e864311de4a920f3c1ed0e6e07c460680cd0fbe51645e6896709d603bc7fb41df83da03343ef87c7144620bc39b81f1181a1d5474794590b1a079c264822509d634e40ef8ff683cf2c3c0f383611a66374c1af41e783ce451c2828ae702f629e20f6c33b0fbe1f1c511882f0e6e07c460683a71d1e57743aa945906c616341ea81ed07a221d21eacb0f06c20dac1af853d0a2d07b60f385fd03d90d8e1d395dd06c60f46ad8840a86c7244c5a484670dd218cc8a540cd86761f1c397873503460c2c51180cd05860444003433b8f8e1cbc39a898d0657068c185c2a100ee3692100c00f25bd077e10087df03bd01c60388b64807301c401c418380e2060a170c0710c150b76038888a859701c4443426980e222120fac07103e9096e038884a845701c43fe41f18fa61f1c18941e7a4d64a14374928283632bcc1c140e781ce140c3e4856122fd04ce7848a7281ff1bd407f813302b355740d141338d62007435286890f962c243f084451566007c53b40ff803a1a943e58aeb0cce03fc38b81a281ff1f843e586b1003a1a943448a591b822c2457586871566568405b81a281d720a49c99032819b23dc053c01d0d4a029c06680eb0e5e1aac3e1880481d703340538657003a1a9407590231dea1d443a987550d1203dc66140eb803a01fc0538657106a1de434286c101d603344c88b21004103ae05387790e0e270a066c0a7019a03a641a877b0d0a1e0c32b801d0d4a1cbc6c3833a819b155c053c01d0d4a04cc23d86ad0d6637044e180eb014e3e7cc3c801d00fe068c68d935516c1029e075801d0d4a04cc35686b31b82270c37a8835197e3fd429d835d0d6a11ec23e81590cea068c9aa80a71d960fc4531851f0a4e08ac0748a42814f19d406680c514fa0dec4fa919f159e029c03140eb8dea20d40998cbf003a1ab435286b31b82270c35a81a3056203ac7cf972f0c060ec2075c1a30562007435286ad0d6637044e188351fea1ad431882692d2603ac0d8885d03cd03ae00e847d10aa53fc07f87bb01d5079e35a969303460ac400e847d0d4a06c41158a0f09c203aa0d8c0cd018a0744195856882671bd441a801d0af604cc5398a0d0362007409981a305620354b9786028267079c2fc801d0af620d40d18d010e5a04ca0f3c1b10bf2) (ReplayFast.packedGroup 6 0x346c312827126e2001c2b7816d00d5095e00e8c3883a300743528835014e1e2a067c3db10d50316124808103a2011400e9733018a0c649cf81a30c4a018412b802080c30ac40308a168103011400e80cf01020bd485f87ff288e30e217ac01d01aa20c44fc4015905e0052002c2f500090fee22f8444865713dc19543438a860fea144c6d10685055e4008156840b201c144413d8d1a0812097c12f02790dfe006837e867700ec19d42038086080a013c319004d0b9e38682e6850f0c941938d2880cf019c14343958182136216bc2d71a490ae62898b8a8513200459f428586ba2302130c2971775095e0888a46843f1c345a24217876256842a5932905710726437898703830b5c1a94151876a087c1d8405d9842068c15081510586044408a810d2e8207040e4805d2c6249e410b8b290d7e27744ed8c5b12d6152c1308a0e842f0b0c0e4805d24f258c40e0899b03460a8416094bf02a21f8430386bf29de52142e4941508ea095c5728f1f042d07260e082c3021a045405081a305420b040a88591100637ac30987e100b21afc4ee856d0b923a1c23a936f16a5070616180a103460a840a8828500ba58c493c81c1092634e42238c5b149e276a0e0c2c302a202841428111022a017493c963113365d0408681a3058252fc29d87ab05120e540e08cf9143e112c3d580fd054214ec1968ae50776072448a893712ca158423a43958ade02b49bc86df0f990a26b1882a100ee52fc3df94150c4a18c4a778b4105da4092142c2c303460b0429d85910e5a37ac69c856f015a3a1c4d989c524d9087e1ca832c842f247450d844f05122f5a02cc0592811054632b8c210fba05420f5c9dd0d7e53bc4e34167897225fa09ec52d1f765f5a06fc81707b102ce7a3904f004102b605680df18a2323c415813d191631e40598c93024e089c55d821b0e8e274c46b8a3d1206059c63085d701965184b7587ff100615b40f585a7190a06746b894992dda5b946378423141e036ca4b41eb82b61a6424441678d3616f40adcb4330e502ce62880ad191e04f4645945916ee520446b888102b631842df8abb2f7602cc600415b815a04f45b78c8a81bf02b46478c51027a322c26384bb095e28f46308c6f2982531455d8c93024e321410d85d7050a1a649a485a718f102b609e8c8b015a2ddca2c8c9329fe3184628801d147a087c60086a12ac654ec64240ad980231440d580df18c231e42df801d01aa056c6498a3d015a04f464584bd21f6068c3f087e281bf04f406f415b803a28f4258821f293e235c05685c3097a4eba09ecc01027a17ec0ad8afb19262ddc2138c8f003a28f40b388ff291a07ac708893882cf109c647801d098a28f20adc13d16ee056c2fd8167196e323c09e8b77042e12d44a18b8d0c0112d646c948118a1059e00e8a3d027a2ddc0b38c61098216e4a388c5082cf007451e813d16ee3004056950f18de53e442f88d52a96314209ec427191e007451e8167098212d46308c6f0da204f447d8c92827b109c647801d147a059c2608c61027a31420b3c427191e007451e8c5102ce324c70f84b1827a3182213c6e1058631442fd8427171a4e82213c01d0986323a0b3c5fb07da2e343a4415b8b6a31e206fc0df191504f609e94ff01bd04f663c8c8b2abe2aea06fcb7718f2007451e813d0b3617042d494d7192632140fb8c510d6a1c84a628489084631bc05484b101bd04f663c8b77157604fc41c815b031a06440c98c41190a1eb42e494d70c1a07e429d8c51027a324c0b397ff183a0d744c382d7036b109c1a9413d8b92007435a8489074a02a409e8c1c82b731e45bb8abb027e20e400e8a3d042606d464285c929ae18340fb853b18a2145c64986b51c32056c2448719099a02a40dc88bb0a2906d663c8b77157604fc00e8a3d0426147464986b50baa3144423847f0152108c0da8879124e25c43f28b0d180114765bb8abb0a563142093cc9318a22ddc647851d1576049c55d855718de15cc25d8c61298a14f22b9d4db11aa25642a88c008aaf12bc55f453d990a14ae0c9851718f114766288c8b15f62e34a0d4127991e31445bb851d19162bec093451d98a2324c647821b0a3a219425d85c30d362d0ca56451d98a2324c647851d18de300434e86c68a3b3144a628c85032652ac28bd4db29f62092288c2170b761a7437787f113fd05165b4815502890b7e16f901c828b051421645078fc22ca2281d1ef0cd24a3a1b6cdf117062bb41b68b5889bb165c40584dc8a031dc448c894689ff2a7c1b58bae89d33fcc57a40158e6a0052000c0012809027e4038fcd06ae0c3c04f402f805e00ec01990d8805f289c8dc4029805e3aac81c80292155138e41b8f3689b720bc717831281e703cc01284db2689134638484e2892725ac69c42eb88f60bac31284d10816419cc7297490926180c06a981b003a389435f852514b10bae34486c105d61af225bc4b70345136e051820c89ab1d5c35c43b3802e003449a81112e660eca1afc5731e8507be2af84c503de5652129c82f209e0d7c1299792843b00745fe8aa318022ffc10e89a289a701cc5664263913a350a002c8af11320cc4b61800504c5132e188870b00a61d12264c17d1e05079e14c81e6894718e431686bc8037003400d80193036128a24ac03b1731105e9bb92a11ae6105c92b41c18d7e)) (q (ReplayFast.packedGroup 6 0x402c41d887305be1f84675830b180e1adc29d89b1090e02bc8814187830a0b0449d4185803a061406580c70d7e128c085847d07520dea0c2ccf5003a200c4068a6d071a06140d182a105660d6c1bd826f06362774bbc89da830b0e3440480a110e60e84137834106f503360d182a100ee136c06641698b2229cc066416782ce007422341618dca1ecc115415d935a0ec20a4c31d0fba07f42144109866211644a541079d0e041c1ac85690ada07e464f41078eae15b2062c6b10d56370452c40958586313c63b867d0212322408380ad317a0314a2c8c91012a306c1c28143030e10b403681d703a102560628095074630fa04ac149185e04246448107015a0314a2c8c910e3a19f42ad98bd0452086c4e087971dee107c3a580af0b4e31fc62f8c8302da37fc0ce8469012905260848c89020e02b4062945919221c7433e855b317a086c56440c58cfa04246448107015a156c41398bd16ea0314a6097fd18bd042633e8555021250c45ba41098cfa04241f6955f192104264e081490b3602bc2d985b50b3a317c6488b7519060ea411280cb1bfe17d41008be32c7e04220a4c63d0cf9041e63b8229106e19f4309810718be5214a8185c916ea324464181930a2d041e225815d106e15940a494b90eae19f41b58c1b0452184c0d181070f4a349cba0894118d22ae20a4c2290c2619f463f8c770a76086c0a48b752fc65164a3e8c5f1922320c2d58bfe820f041c57e8229106e184ca5c822917c631dc33e89c107ce13b45ba813f0f2905764a7970902ba041c9bb415d8cfa0d741b594b918361d5c5418c911042086c083949f000e235c086893f129e1c7c64489290abe111cb508b6b162e1684641414982c2086c09f97ff030a324443685cb1236249c12b8c82820f041c63f83b70cfa32242af82c106ba3224b968447095a31b4b648b7504d631da083c35d0cfa05840a4810711a62494438815d0a9a39d4a588c2f06f2306c0a18c7682bb0f8401841498cfa086c1e341078cfa086c46c887707964fbc4108c891922516463b8b750ab25e7a051c10710be09a2018c01900fe419a00cc40120ce04441608159043e00640ae8031090612240518149047257bc0528a090ba2173c2b48cb5007e3b9c8338111043e00640ae8031090610040a480a51dda05a20a4c0fd20ce04440ac8019003a5a84018844b039a028e8338111043e00c42448483003a056408a969d0516028c2c295ef2dc61642018c21f20ce0b040ac80190222057492e8115029200c4b4e804105161354612845d058e2502018c149043e419c00e82c102b20064b509113022205743b2925d0802275c351802f006211742bb89410fce08bc221983112023d144c6857d0486459c446889505fe238c130849519a219849474261a54643dc1ee89988063419c00e815900325a8408880fd00624d6c0e64031a0ce044400e82c102b20064b50821f13ae0524889815d24ba03f40e682610d5e2fd414c803084c3100417f91670ef205a63bf8b2282935d04833403182d2436200cc21f20ce0b040ac801d00321294889974124ba044419b89970f3234fa00cd0670222087c24485d70b920b040ac85370906112c92e8115021a03f420082eb22263d140e6969d0082052414596a709ae1e040ff80a317a22f9400c9161078a5b8c4c681a913f60e1c018826085d7419c160925d02b2045400e82eb2d3a052414581ff17262f82175d0670222087c0ac8537003a24045ff84af17ed087e833805d080107364eb86491e8a41647b1416987fa439a0a4c40120ce5a7489f901882070cdc2ca410188961afc22e40db894e13743dc40d396b2153c56b40b381661dac84c8179231902ce6948179213902be05780b328b2034c63a859f18e6516463a84b7147213042fa819d0f42311c41682c303462fe441886d301620c4c1d482e72742552ca57853b11ae036c430820d0c06040c0e68ab108c23522069c44b015e02cca2c85b10b4a313464087a1033a17d4080801d044a322455b8bfd03461a7c10d80ed041a087c069882f06261b144d0932d30e5034e55b8c4d015a2e342a08c7d0a4605b4069410187ba516425c8a3b156e01fc0399068816702bc23380b30b36547c16140b3889611b40598101029216f425b4149803a296a059c59b015e08940598c9f0159040605782250b36327a059c01d0eca02cc2de847518ee2ac462387590d921a6c4af40b3803a31ec6488abd18a6156c25d8a6a815f112c0478a5716da170c63d408f884e05242df8c750b3620cca30859b029216fc2d680af147212f46238c7710562ac4039808f17f102be6238c73147202bc25e934715621e844198cbb015a1594638810118ca4ca436886670f0a02ca0a4c4270b362dcc5b685a516e20d0c0a481551512342c5b683dd1066518451084bd22a505265448b6d1066112c39b816907ba183402e8a0b28c20bac85e8149202d0d0e2138b7316da16945b88a890896265c51084bd088a2dd40a480d5068511160568cc916cd109e225854686870074039807f20350bd65fe82f5068628b400e879e868713145fe42f597fa166ca388bf284af168c3f7834283a308a45f140d3930e0e0c9bb40c5803a19f46278b752f66324204ac6c3029902065a583651b2501aea23801d008a031406980952e0e15ec124831903a2020412b8839273e) (q (ReplayFast.packedGroup 6 0x1c943b580cc826701048dc829516bd047e94c894106bd04260b98171249e03ce160906881b32cec6824047808246e41818c0512f901060848047245a010407e8133249e5afc95680d923de0cc475b88b51162214444d925320d2587428140d98266493c023922d05e604e4b4e80f7154a0104079969d2f0641a4b5f804702664aa459d80ad08120a8c6be928e808f010407981331ab60c34bc192a9008e454c06c811f1cc23c5415896bf19f20ada08fc30d255203cc0208d5b008e454c06c906926965e0c07e90d90266493c8f7805124a621345c993972b7a29fc9518391023e08c49054047808e23ca084d34d22a503661868133249e2fac06c92ac8083010416140f380820b0c124810b0226044483492a90266493cb4192ad2d12454c38992a309522cec07b8409251e0c040228235061a48b408e938902124a948f78069273e348ca1f806701e61c6a0f9c6ff000a587a099c319267e003c12490d906424ab418f91532ec241a401392ab0082068c0fc82c301da482cbc182b7233e1104230404180d643640208027255604cc14b81f7241504ce020976120d24aa420e835d003a07ccc5d4041ad7e010437a86f7281652fc59d800d004204cc056404180d601044a08483249e30342fb97ea80834aac927806b21b2007410082972416500c05286cd00424eec0208c0d0bee0e8c06789b68403493c60685f72a6907f695686fd245a2c9c09182d280e305fc03841f983f201b40d182a10052227cb7841f9827201b40548307245a0bec08e86ff11420e1c18c802703463c541d683ab05660d1cbec8a5309d60b0a0fbc1a305420c6499f800f0496189ca83831f00721b344c7828f070e07e40fe81f7089107f68a9841522dd07de03681fd05f607da0fec06d189107e69848415255907de08e848b116a22c4471889b005211c49b64039804e0d740fb976106320c7c8348eb52116541c12590290c9a0a5c846904b131e414c17d803883ef009c16081ee83e7009c40841efa07a0a6484541ed84ce0b6413d41cd8ace2ab20d8c3651741067600e8338830f1a2c77a961480b7281c02d92ad0a16454a0c2cb3103da0dbc27f416998d230c20a4c72f06160e620a0c64f028103fe81f908a81ef41a40bc915281d32da409f842c818b031495540cd8d92208c37840c5a0d246e48f7922d005a0cc41788cad0a0501e60778229169e135c01f8c6680c347dc8ec93090e66423202dc509140d00a695491ef1dc241a2013c06100b6009ca6886f503460524160807926aa55740f98029019a413c6be93c910aa0cbc456831b0189033601381a300f24d540f988390582534402d80ff00521bd40a48b550e5a51f421f8fb51646596c1c880cd0efa33fa066c383065e03166b08acb189261d43ca40798062009c02d86f5029220e467f8079018a29041f7819d0e1d031642a80b1869e15fa03cd8af0061016e0138839018a01e423b94ff0d661ab435a805b0d4a0ec41da831d060a34b437a81a3019a4d7c57c81f90161033641c86090f363ecc6e0885507361bac4a240c5830a01e2058ca49070501e601394d703f607e435986ad0d6a20e402d86a50dea01e468d8291018a1d6c9cc80b0818b01e437a80270346535c0fd805b1a360a4407886b30d5a0e0c8cf8fb281631d6c1ce900480f3009ca7f86b52cb6009cc6088390dea01e4a6b81f729fe1ab435a805b016211ec062801f019a4ca40c38216819b35f462d846e818b534416080b108f6012406298af00d20a22062c2c120cd02c601398c110721bd403c81a329fe37d424080a707061ad41f287a70761009e013806080f30c4c3c281b104d9009e03c80cd004e0174058853b06ba121c0578c5d2e5a310a058c0270ae202c41bc86b5004e14ec066805b06ba26f488280c52e5a207c0f78aaa818b2adc6268a651859009e0588027081502c61c280b10dea1bdc06288170ef603a470640c58f0e0dea058c571014e033405889c30a76016c03f80790dea1bdca6886a506ba031464d83ad122a26f49cc876f09a634f2058c77d070215ba03cc6f52cc6166c066805b06ba05a4053807f00f21acc911840b2f5a14ecc5d80b1137901e6066805b02d21f842cd86f70d4a0d7434c803101ee1ab46e089c30f2608845d18078833b25e40d140f79f22584450e86c10eaa1a2407b83ee830b11dc6fa803082d3016c03f8169070a0d3c2b7840a82d3016c03f83830fc25344352834519ea068c02482b104ca07540cb8a4c82b3017c58e40cd82ce05a403080cd00b601fc0ac843708f61acc35686b529a21a9437b819d03460e141c1831b060a1d6c0c2804914f9067602d86a50dcd056636884770d661ad42b8856902b2016c35283e907820a441d683790fa9061e23285892d690616aae86b30d5a1b4459e904f04ce0d144c887110ae214d20b4cd2d019b016c51b40618586016e0c280a1003a016c06680cb0182089406381c52c9e068c0308590819b016c67a80a1003a03344ee9155076a0c7418d81130346042c1508af713b5033602d81850582028400e87d70f96044c066801b02d1016e1608be303f6061400e80a10b22016c3f086bf08ee3caa02dc2c117c607ec0c2801d0142164402d831b063a068c150818713b5039e0738474830f006462d840a830b0b04050801d101a200c4048a6d030a061c1c681a31342) (ReplayFast.packedGroup 6 0x2c95682ff00661d94324804b0f621f5c67c8bd300aa1d44951846303fa4d5cc4a404b8066000c955800b255a1d9402091b900960c3c91680652546007c09191ef0de600b4017968f20d10196013878d00aa20d44ee95c9006101566f5979314bd012e01980032556009c0058f0904ea5bdc01980032556009c005878d1bd604a402a804b15aa00c202ac2e905ca20d44ee404b80064aac013924f008246e400592ad05fe00cc7848deb04ea3a3c1da9691288a20dcb76896519524a9a005c00325561f7402583290015012e00192ab0cae012c265922c8097000c9558027249e4aa402091b922a6344c44788411126230c44688af269e0bf401987650c9209d408e804b05a60dd41b9861d0c36019410d867921b225946198f0e8097454c08e80032556009c92792a9008246e4689888f10822234473934f05fa00dc3ee865700661d94324822d1f1e0cc419991ef00965ab435d97f30d7e53bc33d8689131a112c0689299254a0a841e980932c5a3d0c76084c905060a4c070819506ee4d94282821507a9012e11b86e10dea1bdc33c88170062197c1ec8df4806702b400192ab004e493c02091b90066195c103922d05e21f7495486492c064a8c38181231b5e454c689888d115e22dc16a8369070e2a5c0d583b08067000c9558027167602b200fd2a90cc6000c9558027249e01048dc82ff0c92098c8a9830f245a00140f98331117e25244b0837306ea19e41e8821b02b50026954841d18b64a92001c00320d2002400f8041237200cc86c8ed5269e22349c182ef099d00ce29f80088007002400f8681008246e414a864f1f1e00b401990d90096493c121888d112a4d3c42882810006020c046809103ae5aac5af80fd00e201d2025c03321b20024023c31b2d2100ce02091b9003e0a5476a934f111a3c649544009a5520024834804123720a5478c801f0d0222349a78c0504f9002616080412372454c01b801f0d020a54327924f05fa091c4468895269e21a476a828104fa436400480830122044401996fb008e06ac51f9365043205cc0c14047a49e01048dc915305fa00dc18896fb245a06ac032814680670444352803d008246e48a98037249e0bf4123888d115e4ab40518c27254648b409a83b30049007e02091b9052a193c1c3801f21b2011c02580890066028c95195fd065e01048dc92ad22a625a444988c3249e0bfc59d805506e9028e02091b9255a454c4b4889312aa493c17f80d88113011c00f90d92d32454c02091b9052a012c9568047070e007c04492a3060a4e9a044c041237225a44498955112a21a418180370c9e0cac9b58d05310a0c14651404b808e0e1c18880530759011e00f90d9070e01048dc82950c9e48b40199153006e0bdc08e8247112a21a402387192552012c9278065028e1c8c0d58089089616fc06a92a70fbe0732044c2950c9e091c44889511126230c1c486810f1e137c40e86e30b823d5406682dc80cb493c02acd2701ed012e02091b9006e0a5432782471122254444a8869063a0eb41d587b128b21f7c0d584df19564a9c2d8814a808f01048dc922d0066454c01b82950c9e0bdc123889312aa2234457801f21b20e1c95686ff270a3adc953832f03ba011c92783b10f625804547404786ba0cb41d54033803e14fc86c401f870e01048dc8047255a441c44a889110b2254400f8329011200cc05482950d32012cae084de8097346422e401f808246e414a86810112011c9568065249e441c446934f04fe0a8444a885910d200cc05483870d32454c17e80c50fbe012caed80b50896250407e80dd00aa48b462283112bba4e9c00f8165075e4a8c16481d52cd203ec95293e7092e263202ac04123720bf47c78389028e042410c81790145012e02392ad0d3201048dc829501124aa4032924f220e225442c9153018a1f7c17e8681111a4d3c13f82a11122254444988c311ce22bc01980a9070e06ac0d681af075e0c44916811d0716012c19880d123de19cc018404ba45a0a8402091b9249e0a5434c814f05a64a8c31086fb0e02214c1f1804b00aa038c9bc87810e7a09ca071d5f72b6a047a02ac0e3245a493c02091b9052a053c95186810c9e3e3c8f782a500aa0b841a982e706a90346197833123de589ca51928f081241a2066c767066a0dca032c047255a01948a992a9011201048dc82950d32441c44a8859018a2df4952841d01e5031602091b9006602a4953845d26e5019695682c10646102a023c387008246e414a804722a6019491680c5061254e4197833f23de0b0483480d1111a226476992a8818b0194916804722a601048dc8033052a193c92782ff048e22444a8937d31c64a9a032c04722a6022402091b900661a0414a864f045a0be437f824712fa22344488897054222bc4a8937d254e59e492780c514fe4a8c444823300ca22dc32f804b0bce47ba062c04123720be4023915300660a543278247112225449be92a703b604cc095889510b225f41508389058a02a41c38699249e03340db820f0426343422589410afa0efc10484e50bca177c31893790fb24d7c382956d0c320312066c033052a193c17c8247112225449be889510b222344be86ff01521a0434c887910fe22044558959130603343d881410d4e112cafa894082831b244b993432c6e00144c440cd8c9e091c44989550282)))) (q (q (ReplayFast.packedGroup 6 0x2740188941155a08a405280ef093e245c1db88030cd65fac9af86132e92315c0ea807901d1029e07e91ad219649bc9318299093102961148031014e028c05280310cde0074c62886524d9029e11493512fd6105a052c3b715a64ff480540a3803a129204ec031013a0b0405198af0452402cbc1840b15a602c457140a38582319a04ec941013a0cf44d8409d8582102c04bc53b2205024e34e80948123556c376408d97fa1a74646407580ea219a045c915012a1a748824089813a2c8a041c559156d01d6515869d0cd901c61d2846080cb03b415b4055827e315a025c3d70769010600e98f6806f19dc05640298fc22f62012c025053234642ca4025a62a13c414c8418803f04140a24017aa3a005c11281a317c603b400f4017aa3a0b0c01281a3002e00a408240339afa099c36986a50ad215c46fa83970e56037cbc9402985620082012c1a305860c6c0138008802f005c2938568803f072c0df80e5041a15ac2938062802f089c00b80e5003e2fc40d1951d0dd608140318a5101f215ac3128c67058653fc37c401f802e068c1508077044e54742b28527041a36fc1c28024802f068c15080770332066c0148565002e15fc1c18309029a099416840178332066c0148565003e005a014c1a300c6500c220828f0c5e537a00bc2272a3a149c0128017041900960d180ed01f233841614017844e070c1018016803f068c1508077044e54746df856d0a4e08340e781bf002f402ca6b82c2802b42243b5905e801707bc80d40098e560e12001c009255601048dc800b21b200bc14c9107111a239c00f8009255601048dc800b21b2441c44688990006482c12c9403002a0e4491680170582493a00fd2990906250433f81bd01160fec2178a15271e4a9a00bc009255601048dc800b21b2441c44688992552000c90582591d7a0a848f7866304bd005600180172415002e001920b008246e400582ef03be48b417b82f122a6011c927400b8006482c22992a9008246e400a90692322223444c800b004a00a43ef801e8053000c9058015008246e495490692322223444c800b0d2a00940ee86370c4e18bc22980290066054c8a94033a55a41a40198003241613cc1d84033808246e4954841d254a18dc3d8843914a633ec7c492a280530774001920b255208e4b8d981b080610241f9928e804b000c9058015008246e495490692322223444c800b0d2a224c4aa809900124aac953847f0792454c01292ad11464e1492786ff245a0c140ef40258006482c04c8015008246e495490692322223444c800b0d2a002423f83c922a60904953869308a6315c00f84f90a0a07c495192a50a42134200fc6931e5a1a3c4c680068017000c905969711b6002a00ac00324160444b4d9153012e06ac04c9703007a00240208649047246e41d989351f020094953847f02320964ae582ad09f212a4951400b854200a2004d2a9004e493c005876d254a0174013800b1676000c905868b0012262c01096bc8013009c92780032416002400a888d1132068c00bc2a1055600a2005c00b0159005602091b9004e493c001920b01421924b5c824522a65a6c01740098006482c02091b905e20022005d2a9008246e40138003241619243b2801500163c243e186bb0e0e195c37080a7179200bc32f8679129a225c2188244802b009c40684410dea114c6f587cf014a195c24087db2fe5002e001920b0a5e028400582bf2a9a09641898017268a17a4018400b8006482c34580270472002c9568657002a26340c3400b8006482c15582a1004e493c05092a9008246e400598791f6a00bc2a2888d11324dc4014400b804e1c643c6924f008246e417f92a90006482c15591ef0cc60a843b2864901e2002c00f92a7006600bc2a288f9111a224c01886e111322554a77802907a2585c9514033804e493c02091b90006482c15582a1255214bc05394ef0d7e11ec73880330a8a223401888992dfe00a2019c041237200b483496ff0061007e001920b014201048dc801f006e00bc0ec9152803f009c927804123724aa4001920b055647bc33182a10a5e19242a288f9111a00c4370889929de1afc01484771ce25bfa005c027249e01048dc82ff23de1d949548003241619243d881f300130e44916400380064aac013924f008246e495480330eca002c956878d05fe007c8a98d131126230c025800900064aac013924f255201048dc801f22a6344c44688af00661d94324800b255a0bfc13192a3006e4e5c91686ff184e194c1c382548013000c9558027249e01048dc80330eca192400592ad05fe007c8a9826325460cb409a871500aa0bb4004405580064aac013924f255201048dc801f22a6344c44988c300164ab417f80330f1a1d94025c32f06ea017407b400980064aac013924f008246e401987650c92002c95682ff003e454c13192a3065a1c5409a80092f265032004c003255600cc41a94ef0096505400192ab004e493c95480412372007c8a980330eca192400592ad05fe098c951906908120024947404b80064aac0138033001637ac13a8590803f00cc00192ab004e002c00f80550fae019200fd2a30066000c9558027001601c4927804123724aa43b292ad05fe19242a2889312aa0f44953803100960cbca22801f1afa47ba038c0410a7e00ba025c0032556009c92780412372) (q (ReplayFast.packedGroup 6 0x5304a7781110575039e5298b288147141c35f406d80ba1222035c0290145010602e80408053044400c805f01de5a9c036974101e200a40359534805300e400e805d005253bc07340f181de187c73894030392261c437853105ad01b600c805f007208a400e841702225a9c0688bff09765474560842d2362495cbb4928b119628a4424403999ce00e4036801d07da0254056803107c21b3c92188fc81d3130c5fe403981d200742b88039082d039e0d1955d00be01f401f93550542268461d801d00ba1afc4ee8a4f07b2039a068c0d1081a2e240508a5c81d300c41f080c700da02b45c68adb0f9a19dc21088cd0aa102f600e81110022031c056867724da475405e921a81a3433c66a80a11089033e89e908a818f007404a4097818e11f203dc23f0196030c0648a250d7208341a981c110023b6c89a406b824210345d3403d9072033a01cc6cf098662f2010c0d114090026004803900d6008403d8033260e4754023857908a663b4b5b8c232612000c8b78385060a03c491f4021807201ac0048033196603a401c806b001200cc606857924da114cc768021003a00f404b40e9807201ac00480330d9a15e201cc0390066068c36997d90fc601ac00491d517fa300c2db80028073002498080390bf60bd2067c01d006630e201cc1a300661f8c5fe4009801200cc0d186d32fb21f8c067800317e62ff460185b728e1002600180cf00120a5401981a30fc61cac0358039181a007446490770816410430f80210706321c7df40cf800601ac61084152079025e437898726e2033a004c06b006600248eb406b80d601ea004c003012e00c41ae800901d2636c01040e9801200cc20a968f2115025e019926f082a0b04845400998420024370802f012e11c4307867f0d022a1412c9040812f308401980b080f7068c004c033007201ec18c800880f703a4019803900061b4cbec87e30e5600bc03d84712162025c3b68f930cca0c5432d824f2c060ffc5c2861480f703a401c807b005d025e019872b015901ee0198003012e0a8400e86e1082a00c403d802121161b3482082cf2de103a6019803900061f8c39582a1003a00bc983857701d200c403d80210d9a486c14b87cc81d30c6418f832104960df48b79309065e4db446e934f115e5bc475b921b131e48fa039c45d0912286201cc6d300660074017872b0fc65f6405680e906ba03cc659803901ee28ec0398ab681ef00bc056835d01e600e407b8a3318a6154c20e8a3081ef2e34b9640f397e60e3c5fe40e980661cac3f187cd21fe1b346108020814f1d74544402faf56406c0749101002200cc00e80a7215e00bc86c90fd27ae00c4208805f12a643e4a10898d2fb20b0485190cb05fa4bbc87b873d2c2d03a6bd680e90e320b0486580a7215e43f479980f880230044074c0f721f10046074876500625eb405390af005e436402f951d00fa428c160801121960bf407987b525de43da079c0a7215e03e487e40e9a1fa00bc23540a781f65eb2017d0d9005e406c20a90fc805f03cc01780a72d5e5eba017d7ad21b204241ee80a7215e1954017810521960dbc122889511c6158c87c8f33006254740744109a1b2029c8578655020a432c1b7856321f238f405790fb2f5a01fc02c90a2820b0b04bd640a7af5a0b0408297ad2d5e432c86c80f721f2041487e86472f5a42bc08e807f214600fc084807c80ff0174b5c82fd1af2224c4a08955014e01fa08ed0fd21b2042403e8011007e428c27e83fd21ee1ed4873410980be00c2074d0fd21b2428c074850f09fa1dfc87d81d321ed0416bd682c121fa5eb407b90f9219603e485780fbac3a00c207cd0d92202194401d82ff0a8a0ff4446889321ce255407c8c5b0a3e42dc00284e7218903e688090f7165a59fa07bd0d9082243f2079c2c1219503c62898d431c7a224c3508aa681c7068c157831d01c61f1c23040e3863a068c1578c9b14463a9206fc0330cb24f52019c031004e00ccc5780f3004100ce071805d0065027e189852502b100ce36880e3004e1bdc07b8673209e35f4ba485251386027c8278673004e1bdc6be89cb0cb24de42ee80e30a4a270c00e86a51bea037c078868908ae05440348673276a0074a8f803281ef009c01040f1803a1a9401386b110621aac07886d101e60084034899d03c503ce02e80e281e3038c01380f100ba0082078c0e30d623dcc4ce89c281d33afc208840d21f2428c2b684fd0a3e43da072cdd51b160d9459a40e3803a009c64e40e1998a45ba06ecb9b06ca2a6a06cca4f2dfd03560c881f481a3144c27d9168819b294c0ea85e0818b2b2c2898794816b14ec2b1894f0159029e22e805908aa112cba082c90aee007404a83dd003200dc33b958b0c32263443e816304c61a6c97a40a5945e474204ed3fd0ad215b421a84e2812f19343239306803f25040528223013a00c400e801f014e025cc6289750aba19bc9d080ef268a37146e386c514e1025e04e80a51282007c0538031155a03f404b840b0e3e2e1cb0e8993037618ec280855f05de14e204bc09d014a250400f80968163231c84540a7800600c44a08afd0b025874053401f80622ab400e97cf30d626c407793450daa19ac0588deb0e3e38acba48c57163e050c1b5801f085902c6556801d0aba55441b88afd19c601b416d89b91d0e36142618d82814b) (ReplayFast.packedGroup 6 0x2d9c055818f036d012600180010a1a2b2a01fd8b71d7d00e601491f4801f003c00ac0011ac1002e02c8025018e000400583ed002a00fc024869f00721f84047843c8093004c612403f802604da00ac00b2982068c15080770002001c012986d002a1cd4c54877913fa052423982671d0d00560058001000e61b4a608f8a8017068c07680010006003c02c8025018e0074005869901421afc22582a9002a086c1b89873024e1b142c88031076235f4034872705ae0ed200ac00116ce35843ca813f1af1002e02c8025003a00e419b81a3054201dc076800f004a0004154800b2a6a04dc01f83490eae2894805804909062b948cb86cb07b60d5c75e873903d9002e00081a301da0aa401280590072003c063801d00161a7406180c908261764629812706d613541b08c1e801f0164012801d001e4d3400a934d001e0164012801d1a7e017c01c858f288e1f8434482e280bf00940078d3f0006031c238869f005e54d409b968319f1005635f83370071003e007844b0f620164001802500024d34b5f8795159605e400a82b8801f00940018019001e0084225805e8043000411280cb2d92402c4e4400f80060074a77805b00021894205853b273e003c633808a801f031c00080250006016431294930f2a05e48448037046a0064339862f273e5e0c3af824d001e0074a77866b081602fc294898d004217fa02fc0010f5e0ed4186832718921e544d48aca80b7000405840598002001c29d805b00be2af45448aa3018e2aac02c882b2982265c55689ab1569017e02d8a891546000c01280c7103a1a7402f80a915560854a4094ad02b651dc46887f10b82170c4b1816b17b9017e55180c70a222adc114805d80022f8a02dc001044a2f8c0008aa3018e00941f68abd0d3a000c0ce80b0807f032401f405995564e8455b400b8072000400e801100160a64bf3404b87da032c0e6403f8186068c1a481372a6a36d41b08b928073000407f4029882a000a012c00115f9007e00e8bff015a2fcc551801f0ac629aa00fc01d1581004e000801d0816006429d866f00261d5cbf8837f003e413c3398781057a0094614943f0542094c2f184750202036c5b48c5d090e50c4c35402580020064009875706fe5fc4337801f209e0af4205878109d20d2c077811314222bfc62d8df5185250fc150813d0bc611d43bf84e0803f004c00e800100321d5c1bf84e90cde03bc7438e25093a1b647be85908027000420585710002102c46f80190cde03bc0008a61132a2bf4205801d012a00dcbf580af0976121c30388eb00720c4c0b4845080030b0402c80290222043401889ed00be587403e803f00b6017400080131bd61e345e9802503460a8400e832d003e3df42c88c5b1afa0d2c30289da804b068c29d8ae900960adc1d6859b0a4e446421580628027000402d8029006227b4012801317522ba40a2402580b6000462b805d0062017c03e803f00b20074012806b1df22cac097810280d700a401881a30002017402d899b00d6599c5c3891100c501ae62b899b022201ac097816d184a13ba035cb2b0a361ca42c5801e804b000402e803100b200742b4852716563be4223833708da4c0a000c031133630ec02e81110906000401296170f6a147c312809c804b0004018805d0222120cac58489005227b40868059004a413cc57852708660332012c05d0062017c03e803f2c3a044402c801d012a009403580d101d101ae00e8003002249bc8d689bb03cd0096000811100ba00c4241958b00be01f401f961d005227b4ba0801d0b22500c59183910efe0cb4142400182220174244859b090600c4b0e86a300b6017c03e803f005227b408a810d00b200743c68857041601ac2198001082e02542618bfd156e32340468c4d19020fe45bd8177269100064f68857082e029400e80110006122407e806d004a0002036c1e71af245c2035c03100ba016cb0e811100b2007469c866f0006004420b80a5093604dc0128e3c80bb00a401889ed1876044400e805d0f1a1c7c42b8a7503d653bc06c405b8062017c03e803f2c3a00a44f68059003a112c02d805d14e9016e2258111003a1a8c85885770fee111c001845508220f7403f866480b300c4ba080290f0208a464f883726a227b45c38f4707d61e2455c83df12da0434014822926a2327c02c805d1876266cba0811129822d1c49e8781106e016c035806d0eae3a3c8c280bf001a0f0a036c85b008206a2035d74102225aa4b0e862712d6123a02dc7811bd60fac398873909061284b71404187260cb41cd898c807300740514029805203ec02d8111018e00e4020803724da32cca9a405b822200e402d85330bae01b202dc10d007208a400c805f00d601e41fa805b007e135a02dc039298a00a407d8019298200740888011021a08a402d8ee51e5a1224241820b2b16027c20b80a526ce5c740128758813f08a429386070dba027c40b884280b7146401480fb0032112c001805b0a3e149c800802108ea0a840d0974101e202f202dc41700b61d6203cc03900d6531401480fb003253042258111003a18bc3398d2b155e53bc21b944b0ada01e459b873d082e36743c8406b805203ec00c80392982112c088810d04520074b7f862f29de1cf424484830a6e123c2e489f721fe5a0452a97df069900a601c801d00520064b7f862f00d6))) (q (ReplayFast.packedGroup 6 0xe60548029047a1fa4229803b00722a2201dc0030056261c5a38d710f3900e613a80a90536229c46a94db155500de00e8b1914022d6c5508b0129020d9c4688b5d114a3c24bfc829a801f00b40178029001e1762017c1ff021601140108001046a28946ba83cd013642fc40388091e560d52007c02d05de5a24b4180a900520084008802f02ba09d43f484531ae200dc4958b47001d00de0018001047a00dc01d81810072046409d87f3231a40bc20491648077000c00e869d197a1e345a3853b00ea16eca0d8c6a807302cc0218179027e00ea01bc01d17fe079414d878d168e22a429d8a2b127e267a017c029003a00bc01b83a70326379c1b28d94806f00bc0f082ef2d0602a40148011000208f440e8037007e2d7c01c8b66807f046c0bc813f0326275401f803a806f00bcb4480290022000c00080370326010c01fc69d199e0d9465c4037808e2d7a017c2ef2d12044cb4180a9005200840088003000208f401b803f050d00b61d882ef2d12044c0229683015200a401080110006000411e8235142206340d38197005a00bc01b82870bb200fe01f8b5f074e011e34e8043a31a106c817403f803a08440d9887f10f6229c46894db007e32c46bd869d053d00fe10881b310fe229c43c8927110621ec001801d077a057c165803f03ca379c6f59491084612344c98dd0807f207401f829f00ae333a01fc81d077a05843748335228100de01b803f03622ec201fc13f1a3d00de0bc8001047a00dc5b3813b027e00fc059803a807f00740498cca8077415c84c909d091619143b4403782fa05dc1b28371104200dc5af83a700731a74a3b403790421d1c46b888112f606e4543859b0102327c6cb402f88760d4a016c01d005a2c545ad8a9d12f62d32016c02b000600740168b19154220ac7aa9481042a166c5a888d328ee327c309827912de1ba406988010a7602ec1ab8b00805b207434e829f114e260446a802d15223934588402d8d3a20743a3948124862a64a9f859b193e029a015cb5f15a22b1c4bd8ad880530094010c319003f000412481a32f06019200bc30d120a0ed415b862908fa5c1200ac9cd000500460088015288e037a00ac015003a196400893eb01420004549900b217d005600e801129de1afc01080188023009c3f08b290fae1f740008dd70815003e00183a7001e12cc0728ba5152a557c5e1400f81ba2eaa002c001034620ec003886f061a2e12001c003002a0014006c0012d1a0c64bc1933f0496003431281a317c603b411282b707561e8c03889a107e600c2001c001001e044c085800506ba031c0088aa3003e2fcc59988d7127e1ea45fe894f193e000c5a78bf90f060312008c011001e02a4002835d018e1a7c34e80171556310c62980cb29822d9c62680eb0abe28c200bc0050052005c17780110c9e031c34e869f06ba03f41dc94fd11ae00ac4098abd155a013402783a5075253045548a8924860352015c011000a0d7406394fd11ae24fc00780a9005200b400b82ef0c9e091414a869d0d3e225449981130002086c3d4802b011a02d44c280ad06f20edc41b894f2082341c044402b919e231446b8881074a0ea401594a7005e2dc44cb8b72805f0644a3481b3027e1712015cc3d298230da014c0012112068c150801705de003c11e8005004e031c01b8029019e114c3668d01008e0c7418280610f0a00ac814895b20a642144d788928053001400b80c70002422401b837906ba2a8c5f78bf302be0624b988bfb076e2ff200bc00f002e042c11b800503460dec04b838505660ed416683aa802f003cb48823d000a042c089801700523b741bd823b1616025c1d54029800a004400780a906ba031c00e8aa506c61cec06594c116c630640758c16802f00a48fa800121120144007969122de1c6411e802b0022193c002835d018e03f40858113002e0914409888d02f6226497d87832bae3074197877304b9005e11e801701c100a6000800f2d220014063810b022600a4814867708161e0caeb8c1d05ee3124385812c802f1c2c0968130802300140138016801f0014013801d0022003c14c801780b6000a007c0030002001400e8011004e0d7402d840b08e2074429d807316fa59e40628848801730a4076943f0226010c09280671035001600b80050006003c32a800b01fa105400c8d7d00d2187c8278df5315e004c90d9379089610dc82c8bcf008600ba00bc0050016000400380c7003242246be943f002e01a4339904f006e094c0aa97b1076100160078003004a00e40008049211a0bfc4d2889511c6223400e800b000e00ec84381530022411400c9089002e001401f905309f62b5484140498002002c01c803b1a32421a01dc039001e002c0008007000600942cd80af020e00ec99880191892203c72784f5210500ee0578049001e000400180251c7a0bfc5654039806200e40148059004a05d40bf8003001e00ec0058001000e031c00e80fd002e13b40aa801105de26944468895115e2164471803f07ba017c05c8087010a018c035880f062e4bcc729923e80d70004003800b002e2d7c02c802502fe04e402481b680c721e443f825b12b21fb43fd86f080bf000c0078001000e002c00b801d09da00440aa82ef134a2254471803f00b201bc014802502fe00ec1168139079e031c14c86ed01220ca44ae88810092) (q (ReplayFast.packedGroup 6 0x14007800328b208940008837076e51f43fa9066801f004400780028023000c005945903ba51843ff80150216004200ac07713ce277c4e889e9084a0a9c4ec40118006180c060918b000d003e112805c8017002c000800317b60aa2005c015000b26d4001822500024f3400381a300160dec1d180b68007007c0018167000a007404a80a9003e001c1ae8003001e004400b96bb03460a8403b96c1027e5d8c3a688d71102062c2cd8019006a5ada00cc01f0022005c001801d012a5aec00796c1027e00145929129000e5a34061802723e600644178ccd1c322b7422d4019800a003c001801f003a025400880172d765b040d182a100ee030c06480a9000e0d740568385070645d40f483a51f7e28442038265034a2b72008c01103460a8400e8095003e001c1ae800308ea00642618c4d156e320441585593021004607789a1162d003e00f800f003a025400184c31919003e00f87b1021e007c9218011000a026400e8095103a1ec4054801f0006111c00c800f098603bc738801b08663202008c01d012a1ec400f80070006490c2618c4d011a4d248aa8c80800b001c00281a30542007c1ae8003003a11d404a84c30106161a002c02103460014a019355003e003a002c005003e00440118007004e00043bb8007004e0d74577821c8047007c2b84011800e068c0768021071a0ad41d58005003e0de405b8d7d000e009c001801d002244a2010c0012016001c3d1802103462f8c67584ab00e2203415786db0dae0b7c31f96cb000a001c013973a80431e8c000900b000e014c07183a0803f00040e8801f000e5a3441980270042068c32e8031004635f44ce8af28047068ca608997000600745aa84a48043007c59498f516fa001a00fc22900ba08a40108c9f003e001c00e83b51ee20c141c181a30046009443289bf18ad009600e80950976000a011c2a100ee042c00080c9144a28440cb8e631bf100860018005000e009c00080212cf22df46098d610f2a2b2c19d8303076a0ec41828387081e348461340218002102a00fd675000d004e70a85d701960aa488a8b96800f004c003801f16e62adc00e80950006111c0078c4d03465204a4388d7190222040108b1b027e2f2a010c003003a001c00f8447001e068ca438c8100262dcc2d48bca803f007404a84c30005006e0468057191900662618b72802f007404a98490005004e009800701de003a009c001000e000c1548166801f34e40014007800a001a005c10b012d001e114800117c6003c009800b0036005c06180c929820004003856d0e7a0064138876110d5006e00f810b0452068c15980210e7a006c1ca801980d2006200dc00100360004003856d0e7a280c13840218002001c11494591066337459489970f8a0f7c00d8525121228d200fc001003e000a005c0130002000c005801f90de1aa2005c00f0452068c159800b065a007c59483a502ae294a00fc1a305661b340859135077635f400c400b801e002c00c4017819653041da4013801e0edc8278018801f000400780172f063a1c003856d15ea08ec6da8012802f3a1c5c983590ada351a007c00f015a26cc0124011800600047648405173d003e114800117c6003c5a38229193e11e406594c1129e0edc41b81530216004400c801d0e1e60cc52a83f129be12445de8807073e189407a80410d210046114800f193e11e4696400f8452327c1db88370006007425280ef132a23ac00785cd038e008c496400f8002006c69d816f163a0a34508400d80664f5a002c00d02265a34b418005001e000400e8249273e001c13783a50752189431396cf0b22067c4cb8f8b0ae10036002800d1afa00c2006c00516260034000800508e62bf2006c05d044a00140078011003a0c9413783a5034602dc2c894030fce120c2268c25155a01542164005801a003c0008235000a5a0c022810b022611f467c80170492001c186826f26f2007c66080d6803f206c1a880e70add005e0028011021608d4022847d02265a0c0078001003a005c137807b0a91005e00780052d0633e4008810b046a011423e80a90006000400e823d0756185c5088a251aea026c00b818506da1214483945f097e22a445389231102235459494810b362b840c5401787ee0512002d6bf001e33e40028024801f0004010800f2f06402c00f830d002e045c11283b100523f340da40298002003c00b8117041e29840148021003a08f4015859b0346001c09b85d9109e14ec68186011272229401685f304ea024c14e402d80060074509402b801e00a4008845d0912309200bc001001e07ec5f1400f846a01140858017003e003c1c383b1019600ac022810b046a11f46128028805701140858235001e0e1c1d8847d03ba044c0148003003a00ac5ff8987097e327c433402b846a5a0c022810b02265a240078387076207740e280c1000200c42c189db054209dc1289040801f044c08580450052000c00e823d046a003c06581dd074611f42ed8c9f005636ac6dc84bf1b6d00ae065802f015200740158365005a32ba017c003003a36846d184bf1b3d00b610d8365104251dc34e8d6e805702a400e804b160e2c0c5828ac5103a45da007d683015200a4010801d047a0ec401681ff005e003c01b803902ba42fc01587931e1224ac0f2881d0d3a0a7c453898111aa1ef4a6d85af1621) (ReplayFast.packedGroup 1 0x18c21081600f4006800916ae000451b4003858600060128003000e000400580130016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37141 : (runProg 6 (evenMask 217) (s37141,get4 s37141 0) p37141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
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
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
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
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h76 h84 h86 h88 h94 h96 h98 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37141 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3249 127),(R Z6691 u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z4698,(R Z7427 u104 104),(R u79 Z748 79)⟩,⟨(R u36 Z1823 36),(R (R (R Z5206 u20 20) u84 84) u86 86),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2477,(R Z5796 u106 106),Z2477,Z2477⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3456,(R Z6860 u116 116),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1048,Z4895,Z7681,Z1048⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5303 u20 20) u84 84),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u49 Z2707 49),Z5866,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z375,Z3684,(R Z7021 u104 104),Z375⟩,⟨Z1304,(R Z4990 u76 76),(R (R Z7827 u104 104) u116 116),Z1304⟩,⟨Z2147,(R Z5408 u86 86),Z2147,Z2147⟩,⟨(R u49 Z2927 49),(R Z6131 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z585,Z3877,(R Z7164 u116 116),Z585⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5079 u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2328,(R Z5618 u106 106),Z2328,Z2328⟩,⟨Z3110,(R Z6483 u116 116),Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3268 63),Z6729,(R u65 Z29 65)⟩,⟨(R u15 Z767 15),(R (R Z4751 u20 20) u84 84),(R Z7480 u116 116),(R u15 Z767 15)⟩,⟨(R u36 Z1843 36),(R (R Z5235 u20 20) u84 84),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u49 Z2521 49),Z5812,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3521,(R Z6891 u98 98),(R u65 Z237 65)⟩,⟨Z1129,(R Z4920 u76 76),(R Z7746 u98 98),Z1129⟩,⟨(R Z2028 u104 104),(R Z5328 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2773,(R Z5943 u116 116),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z420 1),Z3721,Z7048,(R u1 Z420 1)⟩,⟨Z1329,(R Z5024 u76 76),(R Z7852 u116 116),Z1329⟩,⟨Z2218,(R (R Z5457 u96 96) u106 106),Z2218,Z2218⟩,⟨Z2981,Z6166,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z657 79),(R Z4114 u76 76),Z7218,(R u79 Z657 79)⟩,⟨Z1499,Z5126,Z1499,Z1499⟩,⟨Z2351,(R Z5659 u96 96),Z2351,Z2351⟩,⟨(R u127 Z3153 127),(R Z6554 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3320,Z6762,(R u65 Z64 65)⟩,⟨(R Z886 u20 20),(R (R Z4792 u86 86) u106 106),(R Z7617 u104 104),(R Z886 u20 20)⟩,⟨Z1918,(R (R Z5256 u20 20) u84 84),Z1918,Z1918⟩,⟨Z2541,Z5829,Z2541,Z2541⟩⟩,⟨⟨Z275,Z3582,Z6941,Z275⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4938 u76 76) u86 86),(R (R Z7763 u98 98) u116 116),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2045,(R (R Z5352 u86 86) u96 96),Z2045,Z2045⟩,⟨(R Z2804 u86 86),Z6011,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z474,Z3763,(R Z7104 u116 116),Z474⟩,⟨Z1370,(R (R Z5041 u76 76) u106 106),Z1370,Z1370⟩,⟨Z2245,(R (R Z5535 u96 96) u106 106),Z2245,Z2245⟩,⟨(R Z3014 u106 106),(R Z6254 u98 98),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4242 u20 20) u84 84),(R (R Z7254 u98 98) u116 116),(R u94 Z703 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5164,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2367,(R Z5720 u96 96),Z2367,Z2367⟩,⟨(R Z3203 u30 30),(R Z6602 u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3397,Z6824,(R u65 Z126 65)⟩,⟨(R Z940 u20 20),Z4873,(R Z7657 u116 116),(R Z940 u20 20)⟩,⟨Z1935,(R (R Z5283 u20 20) u84 84),Z1935,Z1935⟩,⟨(R u49 Z2597 49),(R Z5847 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3637,(R (R Z6998 u98 98) u116 116),(R u15 Z315 15)⟩,⟨Z1273,(R (R Z4968 u76 76) u96 96),(R Z7798 u104 104),Z1273⟩,⟨Z2125,(R Z5387 u86 86),Z2125,Z2125⟩,⟨Z2859,Z6070,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z519 15),Z3842,(R Z7138 u104 104),(R u15 Z519 15)⟩,⟨Z1397,(R (R Z5058 u20 20) u84 84),Z1397,Z1397⟩,⟨Z2261,(R Z5569 u106 106),Z2261,Z2261⟩,⟨(R u127 Z3063 127),Z6418,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4522 u96 96),(R Z7284 u116 116),(R u15 Z726 15)⟩,⟨Z1765,Z5186,Z1765,Z1765⟩,⟨(R Z2397 u106 106),(R (R Z5737 u96 96) u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u94 Z3223 94),(R Z6647 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3254 127),(R Z6703 u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z752 79),Z4710,(R Z7444 u98 98),(R u79 Z752 79)⟩,⟨(R u36 Z1828 36),(R (R Z5210 u20 20) u84 84),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2493,(R Z5800 u106 106),Z2493,Z2493⟩⟩,⟨⟨(R u1 Z200 1),Z3464,(R (R Z6866 u104 104) u116 116),(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z4904 u20 20) u76 76) u84 84),(R Z7685 u116 116),(R Z1070 u86 86)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z5307 u20 20) u84 84),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u113 Z2732 113),Z5870,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3694,(R Z7028 u116 116),(R Z379 u24 24)⟩,⟨Z1317,(R (R Z5003 u76 76) u96 96),(R (R Z7831 u104 104) u116 116),Z1317⟩,⟨Z2151,(R Z5413 u86 86),Z2151,Z2151⟩,⟨(R u113 Z2946 113),Z6139,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z590,Z3881,Z7168,Z590⟩,⟨Z1464,(R Z5084 u86 86),Z1464,Z1464⟩,⟨Z2338,Z5624,Z2338,Z2338⟩,⟨(R Z3119 u116 116),(R Z6536 u98 98),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3272 63),(R Z6741 u104 104),(R u1 Z36 1)⟩,⟨(R u79 Z793 79),Z4762,(R Z7571 u104 104),(R u79 Z793 79)⟩,⟨Z1892,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1892,Z1892⟩,⟨(R u113 Z2527 113),Z5816,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z247,Z3533,Z6905,Z247⟩,⟨(R Z1154 u24 24),(R (R (R Z4925 u20 20) u76 76) u84 84),(R (R (R Z7751 u98 98) u104 104) u116 116),(R Z1154 u24 24)⟩,⟨Z2033,(R Z5335 u86 86),Z2033,Z2033⟩,⟨Z2778,Z5978,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z3735,Z7052,(R u65 Z440 65)⟩,⟨(R u94 Z1333 94),(R Z5028 u76 76),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2225,(R Z5490 u106 106),Z2225,Z2225⟩,⟨Z2989,(R Z6194 u98 98),Z2989,Z2989⟩⟩,⟨⟨Z669,(R (R (R Z4190 u20 20) u84 84) u86 86),Z7225,Z669⟩,⟨(R u94 Z1545 94),(R Z5143 u96 96),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2355,Z5678,Z2355,Z2355⟩,⟨(R u127 Z3164 127),(R (R Z6560 u98 98) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3326,(R Z6783 u98 98),(R Z87 u98 98)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4827 u96 96),(R Z7631 u116 116),(R (R Z911 u84 84) u86 86)⟩,⟨Z1923,(R (R (R Z5262 u20 20) u84 84) u96 96),Z1923,Z1923⟩,⟨(R u49 Z2545 49),Z5833,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z286,Z3593,(R Z6972 u98 98),Z286⟩,⟨Z1241,(R (R Z4943 u76 76) u86 86),(R (R Z7767 u98 98) u116 116),Z1241⟩,⟨Z2050,(R (R Z5365 u86 86) u96 96),Z2050,Z2050⟩,⟨(R u63 Z2815 63),(R Z6019 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z483,Z3793,Z7112,Z483⟩,⟨Z1377,(R Z5045 u76 76),Z1377,Z1377⟩,⟨Z2249,(R Z5540 u96 96),Z2249,Z2249⟩,⟨Z3018,(R Z6310 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u94 Z707 94),(R Z4259 u86 86),Z7260,(R u94 Z707 94)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5170,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2376,(R Z5724 u96 96),Z2376,Z2376⟩,⟨Z3211,Z6615,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3418,(R (R Z6841 u98 98) u104 104),(R u65 Z130 65)⟩,⟨Z962,Z4879,(R Z7668 u104 104),Z962⟩,⟨Z1939,(R (R Z5287 u20 20) u84 84),Z1939,Z1939⟩,⟨(R u49 Z2610 49),(R Z5852 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3656,Z7004,(R u79 Z328 79)⟩,⟨Z1285,(R Z4973 u76 76),Z7808,Z1285⟩,⟨(R Z2134 u106 106),(R Z5393 u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2871,Z6078,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z555 79),Z3854,(R Z7152 u104 104),(R u79 Z555 79)⟩,⟨Z1404,(R (R Z5064 u20 20) u84 84),Z1404,Z1404⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),Z5581,(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3085,Z6434,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z731 15),Z4618,(R Z7290 u116 116),(R u15 Z731 15)⟩,⟨Z1808,Z5192,Z1808,Z1808⟩,⟨Z2401,(R Z5746 u96 96),Z2401,Z2401⟩,⟨(R u63 Z3234 63),Z6655,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3260 127),Z6714,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z7451 u98 98),(R u15 Z759 15)⟩,⟨(R u36 Z1832 36),(R (R Z5222 u20 20) u84 84),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2503,Z5804,Z2503,Z2503⟩⟩,⟨⟨(R u1 Z211 1),Z3491,Z6873,(R u1 Z211 1)⟩,⟨Z1075,(R (R Z4910 u76 76) u96 96),(R Z7736 u98 98),Z1075⟩,⟨Z2002,(R (R Z5311 u20 20) u84 84),Z2002,Z2002⟩,⟨(R u113 Z2743 113),Z5883,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3704,Z7032,(R u88 Z391 88)⟩,⟨(R u94 Z1321 94),(R (R Z5007 u76 76) u96 96),Z7839,(R u94 Z1321 94)⟩,⟨Z2155,Z5431,Z2155,Z2155⟩,⟨(R u113 Z2955 113),Z6147,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z3982 u20 20) u84 84),Z7190,(R u15 Z621 15)⟩,⟨(R u94 Z1478 94),(R Z5091 u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2342,(R Z5637 u106 106),Z2342,Z2342⟩,⟨(R Z3123 u116 116),(R (R Z6542 u98 98) u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3292 127),Z6747,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4771 u20 20) u84 84),(R Z7596 u98 98),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,(R (R Z5245 u20 20) u84 84),Z1897,Z1897⟩,⟨(R u113 Z2531 113),(R Z5821 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z263,Z3555,Z6912,Z263⟩,⟨(R u88 Z1161 88),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R Z7755 u98 98),(R u88 Z1161 88)⟩,⟨(R u36 Z2037 36),(R (R Z5341 u86 86) u96 96),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2790,Z5994,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z449 65),Z3746,Z7070,(R u65 Z449 65)⟩,⟨Z1343,(R Z5033 u76 76),Z1343,Z1343⟩,⟨Z2235,(R Z5514 u106 106),Z2235,Z2235⟩,⟨Z2995,(R Z6206 u104 104),Z2995,Z2995⟩⟩,⟨⟨Z689,(R (R (R Z4210 u20 20) u84 84) u96 96),(R Z7235 u116 116),Z689⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5147 u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨Z2359,(R Z5689 u106 106),Z2359,Z2359⟩,⟨Z3177,(R Z6567 u98 98),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3357,(R Z6808 u98 98),(R u1 Z91 1)⟩,⟨(R Z915 u86 86),(R (R Z4852 u96 96) u106 106),(R Z7646 u98 98),(R Z915 u86 86)⟩,⟨Z1927,(R (R (R Z5266 u20 20) u84 84) u96 96),Z1927,Z1927⟩,⟨(R u49 Z2549 49),(R Z5838 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z295,Z3615,Z6980,Z295⟩,⟨Z1256,(R (R Z4947 u76 76) u86 86),(R (R Z7779 u104 104) u116 116),Z1256⟩,⟨Z2096,(R (R Z5369 u86 86) u96 96),Z2096,Z2096⟩,⟨(R u127 Z2840 127),Z6034,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z506 u76 76),Z3813,Z7117,(R Z506 u76 76)⟩,⟨Z1387,(R Z5050 u76 76),Z1387,Z1387⟩,⟨(R u36 Z2253 36),Z5555,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u127 Z3045 127),(R Z6323 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4278 u86 86),(R Z7273 u104 104),(R u94 Z711 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5176 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2383,(R Z5729 u96 96),Z2383,Z2383⟩,⟨Z3215,Z6626,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3434,(R (R Z6845 u98 98) u116 116),(R u36 Z156 36)⟩,⟨(R Z967 u84 84),(R Z4886 u106 106),(R Z7672 u104 104),(R Z967 u84 84)⟩,⟨Z1943,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1943,Z1943⟩,⟨(R u113 Z2635 113),Z5856,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3665,Z7011,(R u79 Z340 79)⟩,⟨Z1290,(R (R Z4980 u76 76) u96 96),(R Z7819 u104 104),Z1290⟩,⟨Z2139,(R (R Z5399 u86 86) u106 106),Z2139,Z2139⟩,⟨(R Z2884 u24 24),(R Z6091 u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z567,Z3861,(R Z7156 u104 104),Z567⟩,⟨Z1413,(R (R Z5068 u20 20) u84 84),Z1413,Z1413⟩,⟨(R (R (R Z2294 u76 76) u100 100) u106 106),(R Z5599 u96 96),(R (R (R Z2294 u76 76) u100 100) u106 106),(R (R (R Z2294 u76 76) u100 100) u106 106)⟩,⟨Z3094,(R Z6454 u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z737 15),Z4642,(R Z7356 u98 98),(R u15 Z737 15)⟩,⟨(R Z1813 u100 100),(R (R (R Z5196 u20 20) u84 84) u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5750 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),Z6667,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3264,Z6722,(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R (R Z4744 u76 76) u106 106),(R Z7470 u104 104),(R u15 Z763 15)⟩,⟨(R u36 Z1836 36),(R (R Z5231 u20 20) u84 84),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2514 49),Z5808,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3498,(R Z6881 u116 116),(R u65 Z226 65)⟩,⟨Z1095,(R Z4916 u76 76),(R (R Z7741 u98 98) u104 104),Z1095⟩,⟨Z2022,(R Z5315 u86 86),Z2022,Z2022⟩,⟨Z2753,Z5907,Z2753,Z2753⟩⟩,⟨⟨Z406,Z3715,(R Z7043 u98 98),Z406⟩,⟨(R u94 Z1325 94),(R (R Z5011 u76 76) u96 96),(R Z7846 u116 116),(R u94 Z1325 94)⟩,⟨Z2189,Z5438,Z2189,Z2189⟩,⟨Z2965,(R Z6158 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4056 u20 20) u76 76) u84 84),Z7197,(R u79 Z646 79)⟩,⟨(R u94 Z1482 94),Z5118,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2347,Z5647,Z2347,Z2347⟩,⟨(R u63 Z3136 63),(R Z6547 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3298 127),(R Z6754 u98 98),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4777 u20 20) u84 84) u106 106),(R Z7612 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1905,(R (R Z5250 u20 20) u84 84),Z1905,Z1905⟩,⟨(R u113 Z2536 113),Z5825,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z270,Z3572,Z6934,Z270⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R (R Z4934 u20 20) u76 76) u84 84),(R Z7759 u98 98),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u36 Z2041 36),(R Z5347 u86 86),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2800,(R Z6003 u104 104),Z2800,Z2800⟩⟩,⟨⟨Z459,Z3759,(R Z7097 u98 98),Z459⟩,⟨Z1356,(R (R Z5037 u76 76) u106 106),Z1356,Z1356⟩,⟨Z2241,Z5519,Z2241,Z2241⟩,⟨Z3006,Z6218,Z3006,Z3006⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z4226 u20 20) u84 84) u106 106),(R (R Z7250 u98 98) u104 104),(R Z695 u30 30)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5160,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2363,Z5706,Z2363,Z2363⟩,⟨(R Z3199 u30 30),Z6582,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3378,Z6817,(R u65 Z115 65)⟩,⟨Z936,Z4868,(R Z7650 u98 98),Z936⟩,⟨Z1931,(R (R Z5279 u20 20) u84 84),Z1931,Z1931⟩,⟨(R u113 Z2574 113),(R Z5843 u106 106),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3619,(R (R Z6994 u98 98) u104 104),(R Z299 u86 86)⟩,⟨Z1264,(R (R Z4951 u76 76) u86 86),(R Z7788 u116 116),Z1264⟩,⟨Z2108,(R Z5382 u86 86),Z2108,Z2108⟩,⟨(R u127 Z2849 127),(R Z6062 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z510 u106 106),Z3829,(R Z7133 u98 98),(R Z510 u106 106)⟩,⟨Z1392,(R Z5054 u76 76),Z1392,Z1392⟩,⟨(R u36 Z2257 36),Z5562,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3056 127),(R Z6339 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z715,Z4478,(R Z7277 u104 104),Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5182,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2390,(R (R Z5733 u96 96) u106 106),Z2390,Z2390⟩,⟨(R u94 Z3219 94),(R Z6635 u104 104),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3451,Z6851,(R (R Z189 u76 76) u100 100)⟩,⟨Z1037,Z4890,Z7677,Z1037⟩,⟨Z1959,(R (R (R Z5296 u20 20) u84 84) u106 106),Z1959,Z1959⟩,⟨(R Z2669 u20 20),Z5861,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u79 Z346 79),Z3677,(R Z7017 u104 104),(R u79 Z346 79)⟩,⟨Z1297,(R Z4985 u76 76),(R Z7823 u104 104),Z1297⟩,⟨Z2143,(R Z5403 u86 86),Z2143,Z2143⟩,⟨(R (R Z2906 u104 104) u116 116),Z6110,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z579,Z3868,(R Z7160 u116 116),Z579⟩,⟨Z1424,(R (R Z5072 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2318,(R Z5604 u96 96),Z2318,Z2318⟩,⟨Z3100,Z6474,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z743 79),Z4678,Z7387,(R u79 Z743 79)⟩,⟨(R u36 Z1819 36),(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5792,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),(R Z6680 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3250 127),Z6694,(R u1 Z8 1)⟩,⟨(R u79 Z749 79),Z4701,Z7429,(R u79 Z749 79)⟩,⟨(R u36 Z1824 36),(R (R (R Z5207 u20 20) u84 84) u86 86),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2478,(R Z5797 u106 106),Z2478,Z2478⟩⟩,⟨⟨Z194,Z3458,(R Z6863 u104 104),Z194⟩,⟨Z1049,Z4896,(R Z7682 u116 116),Z1049⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5304 u20 20) u84 84),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u49 Z2719 49),Z5867,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3686,Z7022,(R Z376 u24 24)⟩,⟨Z1308,(R (R Z4991 u76 76) u96 96),(R Z7828 u104 104),Z1308⟩,⟨Z2148,(R Z5410 u86 86),Z2148,Z2148⟩,⟨(R u49 Z2932 49),Z6134,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z587,Z3878,Z7165,Z587⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5080 u86 86),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2329,Z5621,Z2329,Z2329⟩,⟨Z3113,Z6486,Z3113,Z3113⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3269 63),Z6731,(R u65 Z31 65)⟩,⟨(R u15 Z768 15),(R Z4757 u96 96),Z7481,(R u15 Z768 15)⟩,⟨Z1871,(R (R (R Z5236 u20 20) u84 84) u96 96),Z1871,Z1871⟩,⟨(R u49 Z2524 49),Z5813,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3524,(R Z6894 u104 104),(R u65 Z238 65)⟩,⟨Z1141,(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R (R Z7748 u98 98) u104 104),Z1141⟩,⟨Z2029,(R (R Z5329 u86 86) u96 96),Z2029,Z2029⟩,⟨Z2774,Z5947,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z426 1),Z3722,Z7049,(R u1 Z426 1)⟩,⟨Z1330,(R Z5025 u76 76),Z1330,Z1330⟩,⟨Z2219,(R Z5460 u96 96),Z2219,Z2219⟩,⟨Z2984,Z6174,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4122 u20 20) u84 84),(R Z7220 u104 104),(R u79 Z658 79)⟩,⟨(R u94 Z1532 94),(R Z5139 u96 96),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2352,(R Z5660 u96 96),Z2352,Z2352⟩,⟨(R u127 Z3154 127),(R Z6555 u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3323,Z6763,(R u65 Z66 65)⟩,⟨(R Z887 u20 20),(R Z4819 u106 106),(R Z7624 u116 116),(R Z887 u20 20)⟩,⟨Z1919,(R (R (R Z5259 u20 20) u84 84) u96 96),Z1919,Z1919⟩,⟨(R u49 Z2542 49),Z5830,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z277,Z3585,(R Z6943 u116 116),Z277⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z4939 u76 76) u86 86),(R Z7764 u98 98),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u36 Z2047 36),(R Z5357 u86 86),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2805 u86 86),Z6012,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z475,Z3764,(R Z7108 u98 98),Z475⟩,⟨Z1371,(R Z5042 u76 76),Z1371,Z1371⟩,⟨Z2246,(R Z5536 u96 96),Z2246,Z2246⟩,⟨(R Z3015 u106 106),(R Z6266 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z704,(R (R Z4246 u20 20) u84 84),(R Z7255 u98 98),Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5165 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2368,(R Z5721 u96 96),Z2368,Z2368⟩,⟨Z3208,(R Z6603 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3399,(R Z6826 u116 116),(R u65 Z127 65)⟩,⟨(R Z941 u20 20),Z4874,(R Z7660 u104 104),(R Z941 u20 20)⟩,⟨Z1936,(R (R Z5284 u20 20) u84 84),Z1936,Z1936⟩,⟨(R u49 Z2598 49),(R Z5848 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3639,(R Z6999 u98 98),(R u15 Z317 15)⟩,⟨Z1274,(R Z4970 u76 76),(R Z7799 u104 104),Z1274⟩,⟨(R Z2130 u106 106),(R Z5388 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2860,Z6071,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z531 15),Z3847,Z7140,(R u15 Z531 15)⟩,⟨Z1398,(R (R Z5059 u20 20) u84 84),Z1398,Z1398⟩,⟨(R u36 Z2262 36),Z5573,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3068,(R Z6422 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z727 15),(R Z4534 u96 96),Z7285,(R u15 Z727 15)⟩,⟨(R u36 Z1770 36),Z5187,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2398,(R Z5738 u96 96),Z2398,Z2398⟩,⟨Z3224,(R Z6650 u104 104),Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3256 127),(R Z6706 u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z754 79),Z4714,(R (R Z7446 u98 98) u104 104),(R u79 Z754 79)⟩,⟨(R u36 Z1829 36),(R (R (R Z5211 u20 20) u84 84) u96 96),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2499,(R Z5801 u106 106),Z2499,Z2499⟩⟩,⟨⟨(R u1 Z201 1),Z3465,(R Z6867 u104 104),(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),(R (R Z4905 u76 76) u86 86),(R Z7686 u116 116),(R Z1071 u86 86)⟩,⟨Z1977,(R (R Z5308 u20 20) u84 84),Z1977,Z1977⟩,⟨(R u113 Z2733 113),Z5871,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3697,Z7029,(R u88 Z382 88)⟩,⟨Z1318,(R (R Z5004 u76 76) u96 96),(R Z7832 u104 104),Z1318⟩,⟨Z2152,(R Z5414 u86 86),Z2152,Z2152⟩,⟨(R u113 Z2947 113),(R Z6142 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z591,Z3882,Z7169,Z591⟩,⟨Z1465,(R Z5086 u86 86),Z1465,Z1465⟩,⟨Z2339,Z5631,Z2339,Z2339⟩,⟨Z3120,(R Z6538 u98 98),Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3273 63),Z6742,(R u1 Z37 1)⟩,⟨(R (R Z810 u76 76) u96 96),Z4764,Z7573,(R (R Z810 u76 76) u96 96)⟩,⟨Z1893,(R (R Z5242 u20 20) u84 84),Z1893,Z1893⟩,⟨(R u113 Z2528 113),(R Z5817 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z255,Z3536,(R Z6907 u98 98),Z255⟩,⟨(R u88 Z1156 88),(R (R (R (R Z4926 u20 20) u76 76) u84 84) u96 96),(R (R Z7752 u98 98) u104 104),(R u88 Z1156 88)⟩,⟨Z2034,(R Z5336 u86 86),Z2034,Z2034⟩,⟨Z2781,(R Z5990 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z441 65),Z3739,(R Z7058 u98 98),(R u65 Z441 65)⟩,⟨Z1334,(R (R Z5029 u76 76) u106 106),Z1334,Z1334⟩,⟨Z2229,Z5501,Z2229,Z2229⟩,⟨Z2990,(R Z6195 u98 98),Z2990,Z2990⟩⟩,⟨⟨Z671,(R (R (R Z4191 u20 20) u84 84) u86 86),(R Z7228 u98 98),Z671⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R Z5144 u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨Z2356,Z5679,Z2356,Z2356⟩,⟨(R u127 Z3165 127),(R Z6562 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z88,Z3327,(R Z6786 u104 104),Z88⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4831 u106 106),(R Z7643 u98 98),(R (R Z912 u84 84) u86 86)⟩,⟨Z1924,(R (R (R Z5263 u20 20) u84 84) u96 96),Z1924,Z1924⟩,⟨(R u49 Z2546 49),Z5834,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z288,Z3595,(R Z6975 u104 104),Z288⟩,⟨Z1242,(R (R Z4944 u76 76) u86 86),(R Z7768 u98 98),Z1242⟩,⟨Z2054,(R (R (R Z5366 u86 86) u96 96) u106 106),Z2054,Z2054⟩,⟨(R u63 Z2826 63),(R Z6020 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z484,Z3794,Z7113,Z484⟩,⟨Z1381,(R Z5047 u76 76),Z1381,Z1381⟩,⟨(R u36 Z2250 36),Z5551,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3024 63),(R Z6311 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z708,(R Z4267 u86 86),(R Z7262 u116 116),Z708⟩,⟨(R Z1629 u30 30),Z5171,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2377,(R (R Z5725 u96 96) u106 106),Z2377,Z2377⟩,⟨(R u94 Z3212 94),(R Z6619 u116 116),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨Z139,Z3420,(R Z6842 u98 98),Z139⟩,⟨(R Z964 u84 84),(R Z4883 u106 106),(R Z7669 u104 104),(R Z964 u84 84)⟩,⟨Z1940,(R (R Z5288 u20 20) u84 84),Z1940,Z1940⟩,⟨(R u113 Z2632 113),Z5853,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3658,(R Z7006 u116 116),(R u79 Z331 79)⟩,⟨Z1286,(R Z4975 u76 76),(R Z7812 u116 116),Z1286⟩,⟨Z2135,(R Z5396 u86 86),Z2135,Z2135⟩,⟨(R Z2881 u24 24),Z6082,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z556 79),Z3858,(R Z7153 u104 104),(R u79 Z556 79)⟩,⟨Z1406,(R (R Z5065 u20 20) u84 84),Z1406,Z1406⟩,⟨(R (R Z2291 u76 76) u106 106),Z5583,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3086,(R Z6439 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z732 15),Z4626,(R Z7291 u116 116),(R u15 Z732 15)⟩,⟨Z1809,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1809,Z1809⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5747 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3235 63),Z6659,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3261 127),Z6716,(R u65 Z22 65)⟩,⟨(R u15 Z760 15),(R Z4737 u76 76),(R Z7454 u104 104),(R u15 Z760 15)⟩,⟨(R u36 Z1833 36),(R (R (R Z5224 u20 20) u84 84) u96 96),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2504 u104 104),Z5805,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨(R u1 Z213 1),Z3493,(R Z6875 u116 116),(R u1 Z213 1)⟩,⟨Z1082,(R Z4912 u76 76),(R (R Z7738 u98 98) u116 116),Z1082⟩,⟨Z2015,(R (R Z5312 u20 20) u84 84),Z2015,Z2015⟩,⟨(R u113 Z2744 113),Z5887,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3706,(R Z7034 u116 116),(R u88 Z393 88)⟩,⟨Z1322,(R (R Z5008 u76 76) u96 96),(R Z7841 u116 116),Z1322⟩,⟨Z2156,(R Z5432 u96 96),Z2156,Z2156⟩,⟨(R u113 Z2956 113),Z6150,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4018,(R Z7192 u98 98),(R u15 Z622 15)⟩,⟨(R u94 Z1479 94),Z5093,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2343,Z5643,Z2343,Z2343⟩,⟨Z3124,(R (R Z6543 u98 98) u104 104),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3293 127),Z6749,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4773 u20 20) u84 84) u96 96),(R Z7598 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1899,(R (R Z5246 u20 20) u84 84),Z1899,Z1899⟩,⟨(R u113 Z2532 113),(R Z5822 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z267,Z3557,(R Z6914 u116 116),Z267⟩,⟨(R u88 Z1162 88),(R (R (R Z4931 u20 20) u76 76) u84 84),(R (R Z7756 u98 98) u116 116),(R u88 Z1162 88)⟩,⟨Z2038,(R Z5343 u86 86),Z2038,Z2038⟩,⟨Z2791,Z5995,Z2791,Z2791⟩⟩,⟨⟨(R u65 Z450 65),Z3747,Z7078,(R u65 Z450 65)⟩,⟨Z1344,(R Z5034 u76 76),Z1344,Z1344⟩,⟨Z2236,Z5515,Z2236,Z2236⟩,⟨Z2998,(R Z6207 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z692 u30 30),(R (R (R Z4212 u20 20) u84 84) u96 96),Z7236,(R Z692 u30 30)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5157,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2360,Z5700,Z2360,Z2360⟩,⟨Z3182,(R Z6575 u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,(R Z6811 u104 104),(R u1 Z100 1)⟩,⟨Z917,(R Z4854 u96 96),(R Z7647 u98 98),Z917⟩,⟨Z1928,(R (R (R Z5267 u20 20) u84 84) u96 96),Z1928,Z1928⟩,⟨(R u49 Z2550 49),(R Z5839 u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3616,Z6981,(R Z296 u86 86)⟩,⟨Z1259,(R (R Z4948 u76 76) u86 86),(R Z7780 u104 104),Z1259⟩,⟨Z2104,(R (R Z5370 u86 86) u96 96),Z2104,Z2104⟩,⟨(R u127 Z2841 127),Z6042,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3817,(R (R Z7130 u98 98) u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1388,(R Z5051 u76 76),Z1388,Z1388⟩,⟨Z2254,Z5556,Z2254,Z2254⟩,⟨(R u127 Z3049 127),Z6330,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z712,(R Z4282 u86 86),(R Z7274 u104 104),Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5177 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2384,(R Z5730 u96 96),Z2384,Z2384⟩,⟨(R u94 Z3216 94),(R Z6630 u104 104),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3436,(R Z6846 u98 98),(R u36 Z159 36)⟩,⟨Z969,(R Z4887 u106 106),Z7673,Z969⟩,⟨Z1944,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1944,Z1944⟩,⟨(R u113 Z2636 113),Z5857,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3668,Z7012,(R u79 Z341 79)⟩,⟨Z1291,(R Z4982 u76 76),(R (R Z7820 u104 104) u116 116),Z1291⟩,⟨Z2140,(R (R Z5400 u86 86) u106 106),Z2140,Z2140⟩,⟨(R Z2885 u24 24),Z6095,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z568,Z3863,(R Z7157 u104 104),Z568⟩,⟨(R Z1416 u20 20),(R (R Z5069 u20 20) u84 84),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2295,(R Z5600 u96 96),Z2295,Z2295⟩,⟨Z3095,Z6459,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z739 15),Z4646,(R Z7361 u98 98),(R u15 Z739 15)⟩,⟨(R Z1814 u100 100),(R (R (R (R Z5197 u20 20) u84 84) u86 86) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5751 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3239 63),Z6674,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3265 63),(R Z6724 u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z764 15),(R Z4745 u76 76),(R (R Z7471 u104 104) u116 116),(R u15 Z764 15)⟩,⟨(R u36 Z1837 36),(R (R Z5232 u20 20) u84 84),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2515 49),Z5809,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3500,(R Z6882 u116 116),(R u65 Z227 65)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4917 u76 76),(R Z7743 u98 98),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z2024 u104 104),(R (R Z5316 u86 86) u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2767,(R Z5915 u98 98),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z411 1),Z3716,Z7044,(R u1 Z411 1)⟩,⟨(R u94 Z1326 94),(R Z5021 u76 76),Z7848,(R u94 Z1326 94)⟩,⟨Z2212,Z5439,Z2212,Z2212⟩,⟨Z2976,(R Z6159 u116 116),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z647 79),(R Z4098 u76 76),(R Z7199 u116 116),(R u79 Z647 79)⟩,⟨(R u94 Z1483 94),Z5123,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2348,Z5649,Z2348,Z2348⟩,⟨(R u63 Z3140 63),(R Z6550 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3316 u96 96),Z6755,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4780 u20 20) u84 84),(R Z7613 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1907,(R (R Z5253 u20 20) u84 84),Z1907,Z1907⟩,⟨(R u113 Z2537 113),Z5826,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z271,Z3575,(R Z6936 u98 98),Z271⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R (R Z4935 u20 20) u76 76) u84 84),(R (R Z7760 u98 98) u116 116),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u36 Z2042 36),(R Z5348 u86 86),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2801 u86 86),(R Z6004 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z460,Z3760,Z7098,Z460⟩,⟨Z1364,(R (R Z5038 u76 76) u106 106),Z1364,Z1364⟩,⟨Z2242,(R Z5525 u106 106),Z2242,Z2242⟩,⟨Z3009,(R Z6222 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4230 u20 20) u84 84),(R Z7251 u98 98),(R Z696 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5161,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2364,(R Z5717 u96 96),Z2364,Z2364⟩,⟨(R Z3200 u30 30),(R Z6590 u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3380,(R Z6819 u98 98),(R u65 Z116 65)⟩,⟨Z937,(R Z4869 u106 106),(R Z7651 u98 98),Z937⟩,⟨Z1932,(R (R Z5280 u20 20) u84 84),Z1932,Z1932⟩,⟨(R u113 Z2576 113),(R Z5844 u106 106),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z300,Z3620,(R Z6995 u98 98),Z300⟩,⟨Z1265,(R (R Z4955 u76 76) u96 96),Z7789,Z1265⟩,⟨Z2109,(R (R Z5383 u86 86) u106 106),Z2109,Z2109⟩,⟨(R u127 Z2850 127),(R Z6063 u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3830,(R (R Z7134 u98 98) u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨Z1393,(R Z5055 u76 76),Z1393,Z1393⟩,⟨Z2258,Z5563,Z2258,Z2258⟩,⟨(R u127 Z3057 127),Z6346,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4482,Z7278,(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5183,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2394,(R (R Z5734 u96 96) u106 106),Z2394,Z2394⟩,⟨Z3220,(R Z6638 u104 104),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3452,(R Z6853 u116 116),(R (R Z190 u84 84) u100 100)⟩,⟨Z1038,Z4892,Z7678,Z1038⟩,⟨Z1960,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1960,Z1960⟩,⟨Z2700,Z5863,Z2700,Z2700⟩⟩,⟨⟨Z349,Z3680,(R Z7018 u104 104),Z349⟩,⟨Z1298,(R Z4987 u76 76),(R (R Z7824 u104 104) u116 116),Z1298⟩,⟨Z2144,(R Z5404 u86 86),Z2144,Z2144⟩,⟨Z2912,Z6118,Z2912,Z2912⟩⟩,⟨⟨Z580,Z3873,Z7161,Z580⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5074 u86 86),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2319,(R Z5605 u96 96),Z2319,Z2319⟩,⟨Z3101,Z6476,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z744 79),Z4686,(R Z7416 u104 104),(R u79 Z744 79)⟩,⟨(R u36 Z1820 36),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2454,Z5793,Z2454,Z2454⟩,⟨(R u63 Z3245 63),Z6682,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3252 127),Z6695,(R u1 Z9 1)⟩,⟨(R u79 Z750 79),Z4702,(R Z7431 u116 116),(R u79 Z750 79)⟩,⟨(R u36 Z1825 36),(R (R Z5208 u20 20) u84 84),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2479,(R Z5798 u106 106),Z2479,Z2479⟩⟩,⟨⟨(R u1 Z195 1),Z3460,(R Z6864 u104 104),(R u1 Z195 1)⟩,⟨Z1063,Z4898,Z7683,Z1063⟩,⟨(R Z1974 u104 104),(R (R Z5305 u20 20) u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2727 113),Z5868,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3689,Z7026,(R Z377 u24 24)⟩,⟨(R u94 Z1315 94),(R Z4998 u76 76),(R Z7829 u104 104),(R u94 Z1315 94)⟩,⟨Z2149,(R Z5411 u86 86),Z2149,Z2149⟩,⟨(R u113 Z2940 113),Z6135,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z588,Z3879,Z7166,Z588⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5081 u86 86) u106 106),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2330,Z5622,Z2330,Z2330⟩,⟨Z3116,(R Z6534 u98 98),Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3270 63),Z6735,(R u65 Z34 65)⟩,⟨(R u79 Z786 79),Z4759,(R Z7486 u116 116),(R u79 Z786 79)⟩,⟨Z1873,(R (R Z5238 u20 20) u84 84),Z1873,Z1873⟩,⟨(R u113 Z2525 113),Z5814,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3528,Z6896,(R u65 Z239 65)⟩,⟨Z1142,(R (R (R Z4923 u20 20) u76 76) u84 84),(R (R Z7749 u98 98) u104 104),Z1142⟩,⟨(R u36 Z2031 36),(R Z5331 u86 86),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2775,Z5958,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),Z3724,(R Z7050 u116 116),(R u65 Z434 65)⟩,⟨(R u94 Z1331 94),(R Z5026 u76 76),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2223,(R Z5463 u96 96),Z2223,Z2223⟩,⟨Z2987,Z6182,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z659 79),(R Z4127 u86 86),Z7222,(R u79 Z659 79)⟩,⟨(R u94 Z1533 94),(R Z5140 u96 96),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2353,Z5674,Z2353,Z2353⟩,⟨(R u127 Z3162 127),(R (R Z6558 u98 98) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3324,(R Z6772 u104 104),(R u65 Z67 65)⟩,⟨(R Z888 u20 20),Z4820,Z7625,(R Z888 u20 20)⟩,⟨Z1920,(R (R (R Z5260 u20 20) u84 84) u96 96),Z1920,Z1920⟩,⟨(R u49 Z2543 49),Z5831,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z282,Z3589,(R Z6964 u104 104),Z282⟩,⟨Z1235,(R (R Z4940 u76 76) u86 86),(R Z7765 u98 98),Z1235⟩,⟨(R u36 Z2048 36),(R Z5359 u86 86),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2806,Z6014,Z2806,Z2806⟩⟩,⟨⟨Z478,Z3765,Z7110,Z478⟩,⟨Z1375,(R Z5043 u76 76),Z1375,Z1375⟩,⟨(R u36 Z2247 36),(R Z5538 u96 96),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R Z3016 u106 106),(R Z6267 u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4248 u20 20) u84 84),(R Z7256 u98 98),(R u94 Z705 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5166,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2369,(R Z5722 u96 96),Z2369,Z2369⟩,⟨Z3209,Z6607,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3412,Z6827,(R u65 Z128 65)⟩,⟨Z960,Z4877,Z7665,Z960⟩,⟨Z1937,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1937,Z1937⟩,⟨(R u49 Z2607 49),(R Z5849 u106 106),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3641,(R Z7000 u98 98),(R u15 Z318 15)⟩,⟨Z1282,(R Z4971 u76 76),(R (R Z7800 u104 104) u116 116),Z1282⟩,⟨(R Z2131 u106 106),(R Z5389 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2862,(R Z6074 u104 104),Z2862,Z2862⟩⟩,⟨⟨(R u79 Z550 79),Z3848,Z7143,(R u79 Z550 79)⟩,⟨Z1400,(R (R Z5060 u20 20) u84 84),Z1400,Z1400⟩,⟨Z2274,Z5577,Z2274,Z2274⟩,⟨Z3071,(R Z6423 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z728 15),Z4606,Z7286,(R u15 Z728 15)⟩,⟨Z1783,Z5188,Z1783,Z1783⟩,⟨(R Z2399 u106 106),(R Z5739 u96 96),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3232 63),(R Z6651 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3257 127),(R Z6707 u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z757 79),Z4718,(R Z7448 u98 98),(R u79 Z757 79)⟩,⟨(R u36 Z1830 36),(R (R Z5213 u20 20) u84 84),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2501 u104 104),Z5802,(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u1 Z206 1),Z3488,(R Z6868 u104 104),(R u1 Z206 1)⟩,⟨(R Z1072 u86 86),(R Z4907 u76 76),Z7687,(R Z1072 u86 86)⟩,⟨Z1981,(R (R Z5309 u20 20) u84 84),Z1981,Z1981⟩,⟨(R u113 Z2738 113),Z5875,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3701,Z7030,(R u88 Z385 88)⟩,⟨(R u94 Z1319 94),(R (R (R Z5005 u76 76) u96 96) u106 106),Z7835,(R u94 Z1319 94)⟩,⟨Z2153,(R Z5417 u86 86),Z2153,Z2153⟩,⟨(R u113 Z2952 113),(R Z6143 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z618,Z3885,(R Z7170 u116 116),Z618⟩,⟨(R Z1470 u30 30),(R Z5087 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2340,(R Z5633 u106 106),Z2340,Z2340⟩,⟨(R Z3121 u116 116),(R Z6539 u98 98),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3274 63),(R Z6745 u116 116),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4768 u20 20) u84 84) u86 86),(R (R Z7590 u98 98) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1894,(R (R Z5243 u20 20) u84 84),Z1894,Z1894⟩,⟨(R u113 Z2529 113),(R Z5818 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z261,Z3538,Z6908,Z261⟩,⟨(R u88 Z1158 88),(R (R (R Z4928 u20 20) u76 76) u84 84),(R (R Z7753 u98 98) u104 104),(R u88 Z1158 88)⟩,⟨(R u36 Z2035 36),(R Z5339 u86 86),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2782,(R Z5991 u98 98),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z446 65),Z3741,Z7062,(R u65 Z446 65)⟩,⟨Z1338,(R Z5030 u76 76),Z1338,Z1338⟩,⟨Z2230,(R Z5510 u96 96),Z2230,Z2230⟩,⟨Z2991,Z6198,Z2991,Z2991⟩⟩,⟨⟨Z676,(R (R Z4194 u20 20) u84 84),(R Z7231 u104 104),Z676⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R Z5145 u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨Z2357,Z5683,Z2357,Z2357⟩,⟨(R u127 Z3166 127),(R Z6563 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,(R Z6790 u116 116),(R u1 Z89 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4836,(R Z7644 u98 98),(R (R Z913 u84 84) u86 86)⟩,⟨Z1925,(R (R (R Z5264 u20 20) u84 84) u96 96),Z1925,Z1925⟩,⟨(R u49 Z2547 49),Z5835,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z291,Z3613,Z6977,Z291⟩,⟨Z1247,(R (R (R Z4945 u76 76) u86 86) u106 106),(R Z7773 u116 116),Z1247⟩,⟨Z2083,(R (R Z5367 u86 86) u96 96),Z2083,Z2083⟩,⟨(R u127 Z2834 127),Z6022,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z491,Z3800,Z7114,Z491⟩,⟨Z1382,(R Z5048 u76 76),Z1382,Z1382⟩,⟨(R u36 Z2251 36),Z5553,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3025 63),Z6314,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4270 u86 86) u96 96),Z7263,(R u94 Z709 94)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5173 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2378,(R Z5726 u96 96),Z2378,Z2378⟩,⟨(R u94 Z3213 94),Z6622,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨Z141,Z3432,(R Z6843 u98 98),Z141⟩,⟨(R Z965 u84 84),(R Z4884 u106 106),(R (R Z7670 u104 104) u116 116),(R Z965 u84 84)⟩,⟨Z1941,(R (R Z5289 u20 20) u84 84),Z1941,Z1941⟩,⟨(R u113 Z2633 113),Z5854,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3661,Z7007,(R u79 Z334 79)⟩,⟨Z1287,(R Z4976 u76 76),Z7813,Z1287⟩,⟨Z2137,(R (R Z5397 u86 86) u106 106),Z2137,Z2137⟩,⟨(R Z2882 u24 24),Z6086,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z557 79),Z3859,(R Z7154 u104 104),(R u79 Z557 79)⟩,⟨Z1407,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1407,Z1407⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z5591 u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3091,Z6442,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z734 15),Z4628,Z7292,(R u15 Z734 15)⟩,⟨Z1811,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1811,Z1811⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5748 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3236 63),(R Z6662 u116 116),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3262 127),Z6719,(R u65 Z23 65)⟩,⟨(R u15 Z761 15),(R Z4738 u76 76),(R Z7458 u116 116),(R u15 Z761 15)⟩,⟨(R u36 Z1834 36),(R (R Z5226 u20 20) u84 84),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2505 u104 104),Z5806,(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z3495,Z6876,(R u65 Z221 65)⟩,⟨Z1083,(R Z4913 u76 76),(R Z7739 u98 98),Z1083⟩,⟨Z2016,(R Z5313 u86 86),Z2016,Z2016⟩,⟨(R u113 Z2745 113),Z5895,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3707,Z7036,(R u88 Z396 88)⟩,⟨Z1323,(R (R Z5009 u76 76) u96 96),Z7842,Z1323⟩,⟨Z2159,Z5434,Z2159,Z2159⟩,⟨(R u113 Z2958 113),Z6151,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4034,Z7193,(R u15 Z634 15)⟩,⟨(R u94 Z1480 94),(R Z5104 u96 96),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2344,Z5644,Z2344,Z2344⟩,⟨(R u63 Z3127 63),(R (R Z6544 u98 98) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3295 127),Z6751,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4775 u20 20) u84 84),(R Z7602 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1900,(R (R (R Z5247 u20 20) u84 84) u96 96),Z1900,Z1900⟩,⟨(R u113 Z2533 113),Z5823,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z268,Z3560,Z6915,Z268⟩,⟨Z1181,(R (R (R Z4932 u20 20) u76 76) u84 84),(R Z7757 u98 98),Z1181⟩,⟨Z2039,(R (R Z5345 u86 86) u106 106),Z2039,Z2039⟩,⟨Z2793,(R Z6001 u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z452 65),Z3756,Z7080,(R u65 Z452 65)⟩,⟨Z1345,(R Z5035 u76 76),Z1345,Z1345⟩,⟨Z2238,Z5517,Z2238,Z2238⟩,⟨Z3002,Z6210,Z3002,Z3002⟩⟩,⟨⟨Z693,(R (R Z4218 u20 20) u84 84),Z7237,Z693⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R Z5158 u106 106),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨Z2361,Z5702,Z2361,Z2361⟩,⟨Z3188,(R Z6576 u104 104),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,(R Z6815 u116 116),(R u1 Z102 1)⟩,⟨Z934,(R Z4855 u96 96),(R Z7648 u98 98),Z934⟩,⟨Z1929,(R (R Z5277 u20 20) u84 84),Z1929,Z1929⟩,⟨(R u49 Z2551 49),(R Z5840 u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3617,(R Z6992 u98 98),(R Z297 u86 86)⟩,⟨Z1260,(R (R Z4949 u76 76) u86 86),(R Z7781 u104 104),Z1260⟩,⟨Z2105,(R (R Z5371 u86 86) u96 96),Z2105,Z2105⟩,⟨(R u127 Z2846 127),Z6050,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3823,(R Z7131 u98 98),(R (R Z508 u76 76) u106 106)⟩,⟨Z1389,(R Z5052 u76 76),Z1389,Z1389⟩,⟨Z2255,Z5558,Z2255,Z2255⟩,⟨(R u127 Z3050 127),Z6334,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4406,(R (R Z7275 u104 104) u116 116),(R u94 Z713 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5178,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2388,(R Z5731 u96 96),Z2388,Z2388⟩,⟨Z3217,(R Z6631 u104 104),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3437,(R Z6847 u98 98),(R Z162 u20 20)⟩,⟨Z1023,(R Z4888 u106 106),Z7674,Z1023⟩,⟨Z1948,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1948,Z1948⟩,⟨(R Z2645 u116 116),Z5858,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z3670,Z7014,(R u79 Z343 79)⟩,⟨Z1292,(R Z4983 u76 76),(R Z7821 u104 104),Z1292⟩,⟨Z2141,(R (R Z5401 u86 86) u106 106),Z2141,Z2141⟩,⟨(R u88 Z2889 88),Z6098,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z573,Z3864,Z7158,Z573⟩,⟨(R Z1418 u20 20),(R (R Z5070 u20 20) u84 84),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2300,(R (R Z5601 u96 96) u106 106),Z2300,Z2300⟩,⟨Z3096,(R Z6466 u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z741 15),(R Z4658 u106 106),(R (R Z7380 u104 104) u116 116),(R u15 Z741 15)⟩,⟨(R Z1815 u100 100),(R (R (R Z5199 u20 20) u84 84) u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5789 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R Z6678 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3266 63),Z6726,(R u65 Z27 65)⟩,⟨(R u15 Z765 15),(R Z4747 u76 76),(R Z7472 u104 104),(R u15 Z765 15)⟩,⟨(R u36 Z1838 36),(R (R Z5233 u20 20) u84 84),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2518 49),Z5810,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3517,Z6883,(R u65 Z232 65)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4918 u76 76),(R Z7744 u98 98),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2025 u104 104),(R Z5326 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2768,Z5931,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z414 1),Z3718,(R Z7046 u104 104),(R u1 Z414 1)⟩,⟨(R u94 Z1327 94),(R (R Z5022 u76 76) u106 106),(R Z7849 u116 116),(R u94 Z1327 94)⟩,⟨Z2214,Z5442,Z2214,Z2214⟩,⟨Z2977,Z6162,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z648 79),(R Z4100 u76 76),Z7215,(R u79 Z648 79)⟩,⟨Z1491,Z5124,Z1491,Z1491⟩,⟨Z2349,Z5650,Z2349,Z2349⟩,⟨(R u127 Z3151 127),(R Z6551 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,(R Z6757 u104 104),(R u65 Z62 65)⟩,⟨Z864,(R (R Z4782 u20 20) u84 84),(R Z7614 u104 104),Z864⟩,⟨Z1911,(R (R Z5254 u20 20) u84 84),Z1911,Z1911⟩,⟨(R u113 Z2538 113),Z5827,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z272,Z3578,Z6937,Z272⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z4936 u20 20) u76 76) u84 84),(R Z7761 u98 98),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u36 Z2043 36),(R Z5350 u86 86),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R Z2802 u86 86),Z6007,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z471,Z3761,(R Z7100 u104 104),Z471⟩,⟨Z1366,(R (R Z5039 u76 76) u106 106),Z1366,Z1366⟩,⟨Z2243,(R Z5533 u96 96),Z2243,Z2243⟩,⟨(R Z3012 u106 106),Z6226,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4234 u20 20) u84 84),(R Z7252 u98 98),(R Z697 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5162,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2365,(R (R Z5718 u96 96) u106 106),Z2365,Z2365⟩,⟨(R Z3201 u30 30),(R Z6591 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3392,Z6820,(R u65 Z117 65)⟩,⟨(R Z938 u20 20),Z4871,(R Z7653 u104 104),(R Z938 u20 20)⟩,⟨Z1933,(R (R Z5281 u20 20) u84 84),Z1933,Z1933⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z5845 u106 106),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u15 Z308 15),Z3632,(R Z6996 u98 98),(R u15 Z308 15)⟩,⟨Z1267,(R Z4962 u76 76),(R Z7794 u116 116),Z1267⟩,⟨Z2121,(R Z5384 u86 86),Z2121,Z2121⟩,⟨(R u127 Z2852 127),Z6066,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z512,Z3831,(R Z7135 u98 98),Z512⟩,⟨Z1394,(R Z5056 u76 76),Z1394,Z1394⟩,⟨(R u36 Z2259 36),(R Z5566 u106 106),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3061 127),(R Z6410 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u94 Z717 94),Z4498,Z7279,(R u94 Z717 94)⟩,⟨(R u36 Z1723 36),Z5184,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2395 u106 106),(R (R Z5735 u96 96) u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u94 Z3221 94),(R Z6639 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3454,Z6854,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1045,Z4893,(R Z7679 u116 116),Z1045⟩,⟨Z1970,(R (R Z5299 u20 20) u84 84),Z1970,Z1970⟩,⟨(R u49 Z2701 49),Z5864,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z353,Z3682,(R (R Z7019 u104 104) u116 116),Z353⟩,⟨Z1302,(R Z4988 u76 76),(R Z7825 u104 104),Z1302⟩,⟨Z2145,(R Z5406 u86 86),Z2145,Z2145⟩,⟨(R u49 Z2920 49),Z6122,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z581,Z3874,Z7162,Z581⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5075 u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2326,(R Z5606 u96 96),Z2326,Z2326⟩,⟨Z3107,Z6478,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z745 79),Z4694,Z7421,(R u79 Z745 79)⟩,⟨(R u36 Z1821 36),(R (R (R Z5204 u20 20) u84 84) u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2465,Z5794,Z2465,Z2465⟩,⟨(R u63 Z3247 63),Z6686,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3253 127),Z6698,(R u1 Z11 1)⟩,⟨(R u79 Z751 79),Z4703,Z7432,(R u79 Z751 79)⟩,⟨(R u36 Z1826 36),(R (R Z5209 u20 20) u84 84),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2492,(R Z5799 u106 106),Z2492,Z2492⟩⟩,⟨⟨(R u1 Z199 1),Z3462,(R Z6865 u104 104),(R u1 Z199 1)⟩,⟨Z1064,Z4900,Z7684,Z1064⟩,⟨(R Z1975 u98 98),(R (R Z5306 u20 20) u84 84),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2731 113),Z5869,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3690,Z7027,(R Z378 u24 24)⟩,⟨Z1316,(R Z4999 u76 76),(R (R Z7830 u104 104) u116 116),Z1316⟩,⟨Z2150,(R Z5412 u86 86),Z2150,Z2150⟩,⟨(R u113 Z2943 113),Z6138,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z589,Z3880,(R Z7167 u116 116),Z589⟩,⟨Z1447,(R Z5083 u86 86),Z1447,Z1447⟩,⟨Z2331,Z5623,Z2331,Z2331⟩,⟨(R Z3118 u116 116),(R Z6535 u98 98),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3271 63),(R Z6738 u98 98),Z35⟩,⟨(R u79 Z788 79),(R Z4761 u106 106),Z7488,(R u79 Z788 79)⟩,⟨Z1879,(R (R Z5239 u20 20) u84 84),Z1879,Z1879⟩,⟨(R u113 Z2526 113),Z5815,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z244,Z3531,Z6899,Z244⟩,⟨(R Z1153 u24 24),(R (R (R Z4924 u20 20) u76 76) u84 84),(R (R Z7750 u98 98) u104 104),(R Z1153 u24 24)⟩,⟨Z2032,(R (R Z5333 u86 86) u106 106),Z2032,Z2032⟩,⟨Z2776,Z5962,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z437 65),Z3733,Z7051,(R u65 Z437 65)⟩,⟨(R u94 Z1332 94),(R Z5027 u76 76),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2224,(R Z5489 u106 106),Z2224,Z2224⟩,⟨Z2988,Z6186,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z660 79),Z4174,(R Z7224 u116 116),(R u79 Z660 79)⟩,⟨(R u94 Z1536 94),(R (R Z5141 u96 96) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2354,Z5676,Z2354,Z2354⟩,⟨(R u127 Z3163 127),(R (R Z6559 u98 98) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3325,Z6781,(R u65 Z69 65)⟩,⟨Z889,Z4822,Z7626,Z889⟩,⟨Z1922,(R (R (R (R Z5261 u20 20) u84 84) u96 96) u106 106),Z1922,Z1922⟩,⟨(R u49 Z2544 49),Z5832,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z284,Z3591,Z6969,Z284⟩,⟨Z1236,(R (R (R Z4941 u76 76) u86 86) u96 96),(R (R Z7766 u98 98) u116 116),Z1236⟩,⟨(R u36 Z2049 36),(R (R Z5364 u86 86) u96 96),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u63 Z2814 63),(R Z6018 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z480,Z3774,(R Z7111 u104 104),Z480⟩,⟨Z1376,(R Z5044 u76 76),Z1376,Z1376⟩,⟨Z2248,(R Z5539 u96 96),Z2248,Z2248⟩,⟨(R Z3017 u106 106),(R Z6282 u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z706,(R (R Z4250 u20 20) u84 84),(R Z7258 u104 104),Z706⟩,⟨(R (R Z1627 u24 24) u30 30),Z5168,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2370,(R Z5723 u96 96),Z2370,Z2370⟩,⟨(R u94 Z3210 94),Z6610,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3417,(R Z6839 u98 98),(R u65 Z129 65)⟩,⟨Z961,Z4878,(R Z7667 u104 104),Z961⟩,⟨Z1938,(R (R Z5286 u20 20) u84 84),Z1938,Z1938⟩,⟨(R u49 Z2609 49),(R Z5850 u106 106),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3642,(R Z7002 u104 104),(R u15 Z320 15)⟩,⟨Z1283,(R (R Z4972 u76 76) u106 106),(R Z7801 u104 104),Z1283⟩,⟨(R Z2133 u106 106),(R Z5391 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2870,(R Z6075 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z551 79),Z3849,Z7144,(R u79 Z551 79)⟩,⟨Z1401,(R (R (R Z5062 u20 20) u84 84) u96 96),Z1401,Z1401⟩,⟨(R (R Z2289 u100 100) u106 106),Z5580,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3080,Z6430,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z730 15),Z4610,(R Z7287 u116 116),(R u15 Z730 15)⟩,⟨Z1791,Z5189,Z1791,Z1791⟩,⟨(R Z2400 u106 106),(R Z5744 u96 96),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3233 63),Z6654,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3259 127),Z6710,(R u65 Z20 65)⟩,⟨Z758,(R Z4733 u76 76),(R (R Z7450 u98 98) u116 116),Z758⟩,⟨(R u36 Z1831 36),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2502 u104 104),Z5803,(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u1 Z207 1),Z3489,Z6870,(R u1 Z207 1)⟩,⟨(R Z1074 u86 86),(R Z4908 u76 76),(R (R Z7734 u98 98) u104 104),(R Z1074 u86 86)⟩,⟨Z2001,(R (R Z5310 u20 20) u84 84),Z2001,Z2001⟩,⟨(R u113 Z2739 113),Z5879,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z390,Z3703,(R Z7031 u116 116),Z390⟩,⟨(R u94 Z1320 94),(R (R Z5006 u76 76) u96 96),Z7836,(R u94 Z1320 94)⟩,⟨Z2154,(R Z5424 u106 106),Z2154,Z2154⟩,⟨(R u113 Z2953 113),Z6146,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3886,(R Z7171 u116 116),(R u15 Z619 15)⟩,⟨(R Z1471 u30 30),Z5089,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2341,(R Z5634 u106 106),Z2341,Z2341⟩,⟨(R Z3122 u116 116),(R (R Z6541 u98 98) u104 104),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3291 127),Z6746,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4770 u20 20) u84 84),(R (R Z7594 u98 98) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,(R (R Z5244 u20 20) u84 84),Z1896,Z1896⟩,⟨(R u113 Z2530 113),(R Z5819 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z262,Z3553,(R Z6910 u104 104),Z262⟩,⟨(R u88 Z1159 88),(R (R (R Z4929 u20 20) u76 76) u84 84),(R Z7754 u98 98),(R u88 Z1159 88)⟩,⟨(R u36 Z2036 36),(R Z5340 u86 86),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2787,(R Z5992 u98 98),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),Z3745,Z7067,(R u65 Z447 65)⟩,⟨Z1341,(R Z5032 u76 76),Z1341,Z1341⟩,⟨Z2231,Z5512,Z2231,Z2231⟩,⟨Z2992,Z6202,Z2992,Z2992⟩⟩,⟨⟨Z682,(R (R Z4202 u20 20) u84 84),Z7233,Z682⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5146 u96 96),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨Z2358,(R Z5688 u106 106),Z2358,Z2358⟩,⟨Z3175,(R Z6566 u98 98),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,Z6791,(R u1 Z90 1)⟩,⟨(R Z914 u84 84),Z4845,(R (R Z7645 u98 98) u104 104),(R Z914 u84 84)⟩,⟨Z1926,(R (R (R Z5265 u20 20) u84 84) u96 96),Z1926,Z1926⟩,⟨(R u49 Z2548 49),Z5837,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3614,(R Z6979 u116 116),(R Z294 u86 86)⟩,⟨Z1248,(R (R Z4946 u76 76) u86 86),(R Z7777 u104 104),Z1248⟩,⟨Z2084,(R (R Z5368 u86 86) u96 96),Z2084,Z2084⟩,⟨(R u127 Z2837 127),Z6030,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z502,Z3810,(R Z7115 u116 116),Z502⟩,⟨Z1383,(R Z5049 u76 76),Z1383,Z1383⟩,⟨Z2252,Z5554,Z2252,Z2252⟩,⟨(R u63 Z3037 63),(R Z6322 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z710,(R (R Z4271 u86 86) u96 96),Z7264,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5174 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2382,(R Z5728 u96 96),Z2382,Z2382⟩,⟨Z3214,Z6623,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3433,(R Z6844 u98 98),(R u36 Z150 36)⟩,⟨(R Z966 u84 84),(R Z4885 u106 106),(R Z7671 u104 104),(R Z966 u84 84)⟩,⟨Z1942,(R (R Z5290 u20 20) u84 84),Z1942,Z1942⟩,⟨(R u113 Z2634 113),Z5855,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3663,(R Z7009 u104 104),(R u79 Z335 79)⟩,⟨Z1288,(R Z4977 u76 76),(R Z7818 u104 104),Z1288⟩,⟨Z2138,(R (R Z5398 u86 86) u106 106),Z2138,Z2138⟩,⟨(R Z2883 u24 24),(R Z6090 u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z562 u76 76),Z3860,(R (R Z7155 u104 104) u116 116),(R Z562 u76 76)⟩,⟨Z1410,(R (R Z5067 u20 20) u84 84),Z1410,Z1410⟩,⟨(R (R Z2293 u76 76) u100 100),Z5595,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3092,Z6446,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z735 15),Z4630,(R (R Z7355 u98 98) u104 104),(R u15 Z735 15)⟩,⟨(R Z1812 u100 100),(R (R (R Z5195 u20 20) u84 84) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5749 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R Z6663 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3263 127),(R Z6721 u98 98),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R (R Z4740 u76 76) u96 96),Z7459,(R u15 Z762 15)⟩,⟨(R u36 Z1835 36),(R (R (R Z5228 u20 20) u84 84) u106 106),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2511 49),Z5807,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3496,Z6880,(R u65 Z225 65)⟩,⟨Z1086,(R Z4915 u76 76),(R Z7740 u98 98),Z1086⟩,⟨Z2019,(R Z5314 u86 86),Z2019,Z2019⟩,⟨Z2750,Z5903,Z2750,Z2750⟩⟩,⟨⟨(R Z401 u104 104),Z3708,Z7041,(R Z401 u104 104)⟩,⟨Z1324,(R (R Z5010 u76 76) u96 96),Z7845,Z1324⟩,⟨Z2162,(R Z5436 u106 106),Z2162,Z2162⟩,⟨Z2961,Z6154,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z7195 u104 104),(R u79 Z645 79)⟩,⟨(R u94 Z1481 94),(R Z5116 u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2345,Z5645,Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R Z6546 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3296 127),Z6752,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4776 u20 20) u84 84),Z7604,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1901,(R (R Z5249 u20 20) u84 84),Z1901,Z1901⟩,⟨(R u113 Z2534 113),Z5824,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z269,Z3561,(R Z6925 u104 104),Z269⟩,⟨(R u88 Z1218 88),(R (R (R Z4933 u20 20) u76 76) u84 84),(R Z7758 u98 98),(R u88 Z1218 88)⟩,⟨Z2040,(R Z5346 u86 86),Z2040,Z2040⟩,⟨Z2796,(R Z6002 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z455,Z3758,Z7095,Z455⟩,⟨Z1355,(R (R Z5036 u76 76) u106 106),Z1355,Z1355⟩,⟨Z2240,Z5518,Z2240,Z2240⟩,⟨Z3004,Z6214,Z3004,Z3004⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4222 u20 20) u84 84),(R Z7248 u98 98),(R Z694 u30 30)⟩,⟨Z1553,Z5159,Z1553,Z1553⟩,⟨Z2362,Z5704,Z2362,Z2362⟩,⟨Z3194,Z6579,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3376,Z6816,(R u1 Z104 1)⟩,⟨Z935,(R Z4857 u96 96),(R (R Z7649 u98 98) u116 116),Z935⟩,⟨Z1930,(R (R (R Z5278 u20 20) u84 84) u106 106),Z1930,Z1930⟩,⟨(R u113 Z2572 113),(R Z5841 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3618,(R Z6993 u98 98),(R Z298 u86 86)⟩,⟨Z1262,(R (R Z4950 u76 76) u86 86),Z7782,Z1262⟩,⟨Z2107,(R (R Z5372 u86 86) u96 96),Z2107,Z2107⟩,⟨(R u127 Z2847 127),Z6054,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3828,(R Z7132 u98 98),(R (R Z509 u76 76) u106 106)⟩,⟨Z1390,(R Z5053 u76 76),Z1390,Z1390⟩,⟨(R u36 Z2256 36),Z5560,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3051 127),(R Z6338 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4438,(R Z7276 u104 104),(R u94 Z714 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5180,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2389,(R (R Z5732 u96 96) u106 106),Z2389,Z2389⟩,⟨(R u94 Z3218 94),(R Z6634 u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3439,(R Z6849 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1025,Z4889,(R Z7675 u116 116),Z1025⟩,⟨Z1958,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1958,Z1958⟩,⟨(R u36 Z2664 36),Z5859,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 Z344 79),Z3672,(R Z7016 u104 104),(R u79 Z344 79)⟩,⟨Z1296,(R (R Z4984 u76 76) u106 106),(R Z7822 u104 104),Z1296⟩,⟨Z2142,(R (R Z5402 u86 86) u106 106),Z2142,Z2142⟩,⟨(R u88 Z2900 88),Z6102,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z577,Z3866,Z7159,Z577⟩,⟨(R Z1420 u20 20),(R (R Z5071 u20 20) u84 84),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2312,(R Z5603 u96 96),Z2312,Z2312⟩,⟨Z3097,(R Z6467 u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z742 79),(R Z4660 u106 106),(R Z7382 u104 104),(R u79 Z742 79)⟩,⟨Z1817,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1817,Z1817⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5790,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3242 63),(R Z6679 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u63 Z3267 63),(R Z6728 u116 116),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),(R Z4749 u76 76),(R Z7473 u104 104),(R u15 Z766 15)⟩,⟨(R u36 Z1842 36),(R (R Z5234 u20 20) u84 84),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u49 Z2519 49),Z5811,(R u49 Z2519 49),(R u49 Z2519 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3519,Z6889,(R u65 Z233 65)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4919 u76 76),(R (R Z7745 u98 98) u116 116),(R (R Z1102 u24 24) u30 30)⟩,⟨(R Z2027 u104 104),(R Z5327 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2769,Z5935,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z415 1),Z3719,Z7047,(R u1 Z415 1)⟩,⟨Z1328,(R Z5023 u76 76),(R Z7850 u116 116),Z1328⟩,⟨Z2217,(R Z5447 u106 106),Z2217,Z2217⟩,⟨Z2978,Z6163,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z656 79),(R Z4106 u76 76),(R Z7217 u98 98),(R u79 Z656 79)⟩,⟨Z1493,Z5125,Z1493,Z1493⟩,⟨Z2350,(R Z5654 u96 96),Z2350,Z2350⟩,⟨(R u127 Z3152 127),(R Z6552 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3318,(R Z6761 u116 116),(R u65 Z63 65)⟩,⟨(R Z885 u20 20),(R Z4785 u86 86),(R (R Z7615 u104 104) u116 116),(R Z885 u20 20)⟩,⟨Z1912,(R (R Z5255 u20 20) u84 84),Z1912,Z1912⟩,⟨(R u113 Z2540 113),Z5828,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z273,Z3581,(R Z6939 u104 104),Z273⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4937 u76 76) u86 86),(R Z7762 u98 98),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2044,(R Z5351 u86 86),Z2044,Z2044⟩,⟨(R Z2803 u86 86),Z6010,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z472,Z3762,Z7102,Z472⟩,⟨Z1369,(R (R Z5040 u76 76) u106 106),Z1369,Z1369⟩,⟨(R u36 Z2244 36),(R Z5534 u96 96),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3013,Z6230,Z3013,Z3013⟩⟩,⟨⟨Z702,(R (R Z4238 u20 20) u84 84),(R Z7253 u98 98),Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5163,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2366,(R Z5719 u96 96),Z2366,Z2366⟩,⟨(R Z3202 u30 30),(R Z6592 u116 116),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3395,(R Z6822 u104 104),(R u65 Z118 65)⟩,⟨(R Z939 u20 20),Z4872,Z7655,(R Z939 u20 20)⟩,⟨Z1934,(R (R Z5282 u20 20) u84 84),Z1934,Z1934⟩,⟨Z2594,(R Z5846 u106 106),Z2594,Z2594⟩⟩,⟨⟨(R u15 Z309 15),Z3635,(R Z6997 u98 98),(R u15 Z309 15)⟩,⟨Z1268,(R Z4966 u76 76),(R Z7795 u116 116),Z1268⟩,⟨Z2122,(R Z5386 u86 86),Z2122,Z2122⟩,⟨Z2855,Z6067,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z518 15),Z3832,(R Z7136 u98 98),(R u15 Z518 15)⟩,⟨Z1395,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1395,Z1395⟩,⟨(R u36 Z2260 36),(R Z5568 u106 106),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3062 127),(R Z6411 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z719,(R Z4518 u96 96),Z7282,Z719⟩,⟨Z1737,Z5185,Z1737,Z1737⟩,⟨(R Z2396 u106 106),(R (R Z5736 u96 96) u106 106),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u94 Z3222 94),(R (R Z6643 u104 104) u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3455,(R Z6856 u104 104),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1046,Z4894,Z7680,Z1046⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5300 u20 20) u84 84),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u49 Z2706 49),Z5865,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z366,Z3683,(R Z7020 u104 104),Z366⟩,⟨Z1303,(R Z4989 u76 76),(R Z7826 u104 104),Z1303⟩,⟨Z2146,(R Z5407 u86 86),Z2146,Z2146⟩,⟨(R u49 Z2921 49),(R Z6130 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z582,Z3875,Z7163,Z582⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5077 u86 86) u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2327,(R Z5607 u96 96),Z2327,Z2327⟩,⟨Z3109,(R Z6482 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z747 79),Z4696,(R Z7424 u98 98),(R u79 Z747 79)⟩,⟨(R u36 Z1822 36),(R (R (R Z5205 u20 20) u84 84) u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2476,Z5795,Z2476,Z2476⟩,⟨(R u127 Z3248 127),(R Z6690 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37141 ok37141)
