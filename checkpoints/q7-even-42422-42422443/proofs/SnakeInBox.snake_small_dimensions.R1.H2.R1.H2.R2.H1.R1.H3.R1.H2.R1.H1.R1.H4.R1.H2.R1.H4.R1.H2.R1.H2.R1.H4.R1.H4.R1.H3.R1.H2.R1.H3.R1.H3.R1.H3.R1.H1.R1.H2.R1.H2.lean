import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s34494 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 990902974870536228) (lf 57349)) (node (lf 1564833) (lf 98966247243792) (lf 1564833) (lf 1564833)) (node (lf 99740291233316286277107722) (lf 113261777895488) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117020816129425608) (lf 778296) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 40133315338245) (lf 3228003) (lf 129754318340146) (lf 40133315338245)) (node (lf 1053944578863022218) (lf 7379400274593406222360) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 133605361344659) (lf 9150485882748046737466) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880243) (lf 1099000918718709842) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784716) (lf 89620398735384) (lf 111063828348996) (lf 1224996691971784716)) (node (lf 1107989974220161190) (lf 927825091759816728) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51133398212635) (lf 9150593979034708475980) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846315739) (lf 81373255860236) (lf 16846315739) (lf 16846315739))) (node (node (lf 720660063086346376) (lf 136351522422851) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1663171) (lf 102266661453870) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 122605478903828) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 846758097832935444) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1138823) (lf 3260741) (lf 990883183661088806) (lf 1138823)) (node (lf 2214797329) (lf 1008892084880637968) (lf 2214797329) (lf 2214797329)) (node (lf 51132458688581) (lf 112162266546252) (lf 51132458688581) (lf 51132458688581)) (node (lf 15772246187) (lf 13154902084) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 3482023) (lf 1044943972181000248) (lf 1006739467)) (node (lf 1466419) (lf 1116976278525034520) (lf 1466419) (lf 1466419)) (node (lf 6241820741) (lf 1008916274136809536) (lf 6241820741) (lf 6241820741)) (node (lf 16712114357) (lf 81372987424776) (lf 16712114357) (lf 16712114357))) (node (node (lf 46731190509587) (lf 837759151358033948) (lf 8707854102468317904964) (lf 46731190509587)) (node (lf 32439015923739) (lf 85767544487964) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555816989) (lf 119854284357716) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248788669) (lf 846753699786588172) (lf 17248788669) (lf 17248788669))) (node (node (lf 12550627475) (lf 102265521045562) (lf 12550627475) (lf 12550627475)) (node (lf 1026930679425286276) (lf 1008908577555300398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 93464864047140) (lf 7047258181) (lf 7047258181)) (node (lf 3490065) (lf 7748515297854340235284) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3457359) (lf 111061815083046) (lf 4630618117)) (node (lf 1400995) (lf 100059853537296) (lf 1400995) (lf 1400995)) (node (lf 130306960629957) (lf 837769590544482358) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941709) (lf 14966898758) (lf 1941709) (lf 1941709))) (node (node (lf 1155085) (lf 3359103) (lf 1098999263142838328) (lf 1155085)) (node (lf 6863008549520194945170) (lf 7600878297068635340824) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999917328870719638) (lf 1117015860944044096) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 882780298319167496) (lf 16577781943) (lf 16577781943))) (node (node (lf 702645114753925252) (lf 12080930862) (lf 129755928952906) (lf 702645114753925252)) (node (lf 1423172670715281436) (lf 9150404801462079504412) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 14832853197) (lf 105012487553032) (lf 14832853197) (lf 14832853197)) (node (lf 2105595) (lf 7305793435686459179020) (lf 2105595) (lf 2105595))) (node (node (lf 85837127537679366701088780) (lf 136350381572160) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 7896134315035445444742) (lf 1117005965339246638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449944167) (lf 134155384815652) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 11140382756) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3490139) (lf 127554758180906) (lf 2617434119)) (node (lf 1035927981061849222) (lf 109956800512016) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1071978770998051014) (lf 918834385179476022) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200723048) (lf 14093639762) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 918820095354028164) (lf 100066497314832) (lf 115461338054716) (lf 918820095354028164)) (node (lf 31339772796951) (lf 83570400428056) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510256153) (lf 963880278936961096) (lf 6510256153) (lf 6510256153)) (node (lf 113643749955258445950943288) (lf 111059801817096) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 102266662314042) (lf 8560280157574954451026) (lf 12282159239)) (node (lf 516151) (lf 8265060165114212745244) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 105012756152332) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 9002920912068589207564) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730829) (lf 13087146068) (lf 121508719730829) (lf 121508719730829)) (node (lf 110514274869385) (lf 100067638411318) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 12819185706) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 891816085010481188) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548869) (lf 3277117) (lf 15838576676) (lf 548869)) (node (lf 1564827) (lf 900803493189845008) (lf 1564827) (lf 1564827)) (node (lf 113813212455051) (lf 123157382692928) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742795) (lf 127556167467064) (lf 7315742795) (lf 7315742795))) (node (node (lf 9740205143286557491204) (lf 3211625) (lf 1044938474622779448) (lf 9740205143286557491204)) (node (lf 1548429) (lf 7895909108658213191704) (lf 1548429) (lf 1548429)) (node (lf 1089990970752647314) (lf 918836586081779770) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9224480056519836713138) (lf 630578717038575624) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 918817891968114712) (lf 8707773037675025088580) (lf 3422724115)) (node (lf 35737953558553) (lf 83570400591896) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139091) (lf 1008919572671791182) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 846753699786424332) (lf 16846119099) (lf 16846119099))) (node (node (lf 87971199107208) (lf 107214598045750) (lf 87971199107208) (lf 87971199107208)) (node (lf 97926681115943860034904130) (lf 113261777895470) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990887) (lf 1004410478975811604) (lf 1990887) (lf 1990887)) (node (lf 3383707) (lf 7231871355800711905300) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3211591) (lf 103365233573926) (lf 1335435)) (node (lf 6509830161) (lf 123151745138704) (lf 6509830161) (lf 6509830161)) (node (lf 51132458688525) (lf 117659824472148) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129722662989) (lf 945863680263340100) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 2885902347) (lf 3178869) (lf 990902974870536248) (lf 2885902347)) (node (lf 11289920815357227327522) (lf 900818891721736216) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5704818709) (lf 963882476215304256) (lf 5704818709) (lf 5704818709)) (node (lf 2023543) (lf 74770549080072) (lf 2023543) (lf 2023543))) (node (node (lf 10182981046451145187346) (lf 918820090991108124) (lf 111063962566726) (lf 10182981046451145187346)) (node (lf 94905178124558541550665754) (lf 98966516006940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767885) (lf 136347495825492) (lf 53332555767885) (lf 53332555767885)) (node (lf 15906611389) (lf 945832893065134092) (lf 15906611389) (lf 15906611389))) (node (node (lf 14698373275) (lf 112163272884288) (lf 14698373275) (lf 14698373275)) (node (lf 98530627489893313900199942) (lf 5637668910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693605) (lf 103360468844580) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 108861583835156) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9463472261) (lf 3195219) (lf 127554489745446) (lf 9463472261)) (node (lf 1315106069256880132) (lf 102258876825616) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 990904631520952460) (lf 9150422830154240180278) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211023) (lf 1099000917913403462) (lf 7584211023) (lf 7584211023))) (node (node (lf 42333143965709) (lf 3506559) (lf 7453367414664683094076) (lf 42333143965709)) (node (lf 8929061901273685835922) (lf 9150404799263056248856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510272597) (lf 7896125307828606435400) (lf 6510272597) (lf 6510272597)) (node (lf 8121147509) (lf 8117414143935113560072) (lf 8121147509) (lf 8121147509))) (node (node (lf 810733705035423876) (lf 13086752814) (lf 8707854105766852788298) (lf 810733705035423876)) (node (lf 12685107381) (lf 1008892084880932892) (lf 12685107381) (lf 12685107381)) (node (lf 123709890863261) (lf 909832137216704520) (lf 123709890863261) (lf 123709890863261)) (node (lf 2105535) (lf 8117450174931155845132) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736230924) (lf 1008916280780783688) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1646665) (lf 7516880942) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1004413778718703654) (lf 7986798631) (lf 7986798631)) (node (lf 3326245) (lf 11945787428) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208302727) (lf 3277149) (lf 1044932977064607794) (lf 11208302727)) (node (lf 1908873) (lf 1008918473160097808) (lf 1908873) (lf 1908873)) (node (lf 8781650092016033906830) (lf 100063075008566) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255348851) (lf 14967079004) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301739535) (lf 112161125400592) (lf 134153036005436) (lf 5301739535)) (node (lf 65424767508503) (lf 900803493995544600) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120967241) (lf 1117002666804641864) (lf 8120967241) (lf 8120967241)) (node (lf 1153058410315284712) (lf 127552476479496) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1253401) (lf 109963243708488) (lf 8707908158857985982556) (lf 1253401)) (node (lf 70922862567481) (lf 8265069172313467502620) (lf 70922862567481) (lf 70922862567481)) (node (lf 1153045214564941984) (lf 909832137485139980) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969217) (lf 129751768203276) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117414157133615939724) (lf 117658683834454) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 110514207752328) (lf 100067638640694) (lf 110514207752328) (lf 110514207752328)) (node (lf 66528037642313) (lf 882803389875388466) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522863) (lf 1062952873400696868) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548875) (lf 3440961) (lf 1062977062656868388) (lf 548875)) (node (lf 1826967) (lf 963853888912556048) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 109963243061320) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 1004410481660166204) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370119) (lf 3178861) (lf 909834881834975288) (lf 110511187370119)) (node (lf 25841409253391) (lf 98966247424024) (lf 25841409253391) (lf 25841409253391)) (node (lf 7852433491) (lf 1116994970223018042) (lf 7852433491) (lf 7852433491)) (node (lf 1675405039932162132) (lf 7453115184498247565320) (lf 1675405039932162132) (lf 1675405039932162132))) (node (node (lf 10403094675) (lf 1008895936929988632) (lf 127556503011396) (lf 10403094675)) (node (lf 1405158271937331224) (lf 9150548914451132366872) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9224371956933029675210) (lf 9150548944137946316878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846266589) (lf 990868890009763852) (lf 16846266589) (lf 16846266589))) (node (node (lf 3959660571) (lf 100066497790006) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115943859833552900) (lf 100059853537326) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 9932890132) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 846758097833099284) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7453367402570055188518) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 12080119824) (lf 15100813465) (lf 15100813465)) (node (lf 59928551661581) (lf 136351522422868) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639370194860933196) (lf 1044942872669577284) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 11476770955) (lf 3342709) (lf 14764703800) (lf 11476770955)) (node (lf 100617462112403) (lf 981883685014552600) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135043605) (lf 1117005965339246656) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 9127100424) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657363) (lf 89620667334684) (lf 129755660517446) (lf 86321931657363)) (node (lf 138001260109995) (lf 963869286773473308) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839366271999406669900) (lf 9150593984532266614870) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 1153058959399813308) (lf 1098955282677432332) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 33537051025421) (lf 117658683621440) (lf 33537051025421) (lf 33537051025421)) (node (lf 118211393167559) (lf 109956800512046) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906709733) (lf 111057050353700) (lf 15906709733) (lf 15906709733)) (node (lf 3490077) (lf 120956211920916) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3342675) (lf 846770192461004842) (lf 13221601413)) (node (lf 30239724199943) (lf 1008908577555300368) (lf 30239724199943) (lf 30239724199943)) (node (lf 1062970472097415308) (lf 100061195796534) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943823) (lf 1004418179181199434) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797112474035109892) (lf 10939293742) (lf 8707746011679214305340) (lf 9887797112474035109892)) (node (lf 134702859460757) (lf 837753101091291160) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510272585) (lf 9150503904843137646664) (lf 6510272585) (lf 6510272585)) (node (lf 70926621122617) (lf 7748515291257270468616) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 3691175955) (lf 123151745138723) (lf 129756465823826) (lf 3691175955)) (node (lf 12685107357) (lf 8043681221830785957916) (lf 12685107357) (lf 12685107357)) (node (lf 794719) (lf 945860934235734024) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 7453376395475658784780) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230797) (lf 1008918477656555596) (lf 121506572230797) (lf 121506572230797)) (node (lf 7047028807) (lf 1008926169741606958) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 1004418176765280294) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 111055640920100) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3375457) (lf 8707709977384637136946) (lf 11208417415)) (node (lf 58827831894059) (lf 7516880912) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 900822184887844922) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332403) (lf 15839256684) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892706443) (lf 123156241842192) (lf 9003056046445689634876) (lf 13892706443)) (node (lf 65424633159703) (lf 9150485864056349065240) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691900407449786155080) (lf 981896874993287244) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 140754200461544) (lf 9002956938666584981512) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 31337759285257) (lf 12080283715) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705568800) (lf 85769423847452) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876645) (lf 14966423564) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 9002956940865608237068) (lf 17249018081) (lf 17249018081))) (node (node (lf 270351) (lf 119857707090010) (lf 270351) (lf 270351)) (node (lf 127556839309448) (lf 918836590645182522) (lf 127556839309448) (lf 127556839309448)) (node (lf 13282196226605860028488) (lf 14966734898) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326259) (lf 945863679390810148) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 6936777503711955402790) (lf 1138821)) (node (lf 2214830105) (lf 98966515712016) (lf 2214830105) (lf 2214830105)) (node (lf 8634004080183119200394) (lf 927853685504589900) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 1004411581708681284) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490004101) (lf 3342701) (lf 1044942872669356088) (lf 13490004101)) (node (lf 11142328850567594852390) (lf 918817891967942680) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132995624981) (lf 918844280247222336) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114419) (lf 666607514057605128) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161207443) (lf 1116999920173121560) (lf 8560235113882099269700) (lf 14161207443)) (node (lf 33539064487979) (lf 1116976278525575192) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 1008923970718318676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248985309) (lf 91268860657676) (lf 17248985309) (lf 17248985309))) (node (node (lf 10537361555) (lf 918836589504331834) (lf 10537361555) (lf 10537361555)) (node (lf 125907840311429) (lf 1116992771199516718) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 1062954525352886292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 990873288056438804) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 9002893904764476096550) (lf 2483101701)) (node (lf 319523) (lf 117659824472080) (lf 319523) (lf 319523)) (node (lf 130305886871749) (lf 1117012566435889242) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726093) (lf 1099000917779185732) (lf 15906726093) (lf 15906726093))) (node (node (lf 11476885643) (lf 3539321) (lf 990907372917112888) (lf 11476885643)) (node (lf 102816619585683) (lf 6863008534118911098904) (lf 102816619585683) (lf 102816619585683)) (node (lf 5839052823) (lf 136347495596096) (lf 5839052823) (lf 5839052823)) (node (lf 16712130743) (lf 7305676339897124077576) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339658901) (lf 1008913529384468508) (lf 9003056051943247773766) (lf 99516339658901)) (node (lf 9224227824150619963546) (lf 819740898383806492) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839352759550854397980) (lf 105013293342740) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1056863) (lf 103363488743436) (lf 1056863) (lf 1056863))) (node (node (lf 51129237020685) (lf 123156241842240) (lf 51129237020685) (lf 51129237020685)) (node (lf 118210990497927) (lf 112155823800366) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676933) (lf 1826852) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 8117513229723985657876) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1006706695) (lf 3293529) (lf 7305793452179133595690) (lf 1006706695)) (node (lf 10847144912192639614982) (lf 5637668880) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920488879339913230) (lf 900819986669961270) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926084186217) (lf 1062972121162809418) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13758472331) (lf 89620398407696) (lf 8560181066288524214332) (lf 13758472331)) (node (lf 1098981675319574676) (lf 927825091357048856) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5839069209) (lf 1008916274136907848) (lf 5839069209) (lf 5839069209)) (node (lf 8658034793) (lf 9002893888271801679880) (lf 8658034793) (lf 8658034793))) (node (node (lf 12282175639) (lf 136347495284771) (lf 134155183489116) (lf 12282175639)) (node (lf 1548445) (lf 7600977378459460927516) (lf 1548445) (lf 1548445)) (node (lf 1843423) (lf 1098983321566609416) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 111060070252556) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682637) (lf 1117005970372755534) (lf 121506840682637) (lf 121506840682637)) (node (lf 4899512329) (lf 837769598329110582) (lf 4899512329) (lf 4899512329)) (node (lf 16577781959) (lf 105014769418282) (lf 16577781959) (lf 16577781959)) (node (lf 3244331) (lf 127550328602660) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3514795) (lf 111062620389426) (lf 1122313)) (node (lf 12550758539) (lf 1117015860944044048) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222074355730) (lf 102262098100282) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 16375513183) (lf 16846332147) (lf 16846332147))) (node (node (lf 18143082815497) (lf 136352529055760) (lf 8117459212916736180292) (lf 18143082815497)) (node (lf 100617327796375) (lf 8043699234030272217112) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691900407449651839000) (lf 8265105227498765598796) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2056435) (lf 666609713080860684) (lf 2056435) (lf 2056435))) (node (node (lf 3825410057) (lf 123158390014048) (lf 3825410057) (lf 3825410057)) (node (lf 614467) (lf 8265123215508996046876) (lf 614467) (lf 614467)) (node (lf 942187) (lf 1062954524816015372) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 8707908114877520871436) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 1117015863829921888) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 50033081278475) (lf 102266661896250) (lf 50033081278475) (lf 50033081278475)) (node (lf 136904835899593) (lf 111063492804664) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211577) (lf 1098986069003108388) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 14093533220) (lf 90117)) (node (lf 1826977) (lf 819738698689216528) (lf 1826977) (lf 1826977)) (node (lf 99740291233317385788735498) (lf 12080283712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 1826872) (lf 1925227) (lf 1925227))) (node (node (lf 40133852274697) (lf 3260771) (lf 134152364916786) (lf 40133852274697)) (node (lf 1548459) (lf 7526974227183351070744) (lf 1548459) (lf 1548459)) (node (lf 1089990970954113218) (lf 7600977394952135344186) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 1099005865245966440) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784712) (lf 900827138058944536) (lf 7748542345840383574084) (lf 1224996691971784712)) (node (lf 1107989974220161174) (lf 9150512885654113337368) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608357357961242) (lf 1117004865827897420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 8117234002149041668108) (lf 16846315707) (lf 16846315707))) (node (node (lf 720660063086346376) (lf 136352529547384) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1728707) (lf 12080119854) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 860280997248581652) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 882786895388770324) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204359) (lf 3293509) (lf 7231970444888118886438) (lf 1204359)) (node (lf 4362346521) (lf 1116978477548142608) (lf 4362346521) (lf 4362346521)) (node (lf 59928551710789) (lf 1117004869854494796) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 13154115652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3506545) (lf 1062958370958917688) (lf 2885787659)) (node (lf 32439284424723) (lf 819754098428919832) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852499029) (lf 109958679560256) (lf 7852499029) (lf 7852499029)) (node (lf 136905641205941) (lf 7748299118475156291592) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46731190542357) (lf 89620667170844) (lf 8707908145663846449220) (lf 46731190542357)) (node (lf 67623924949035) (lf 1008892084880785436) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294605) (lf 1117012562409111636) (lf 51133398294605) (lf 51133398294605)) (node (lf 16443613405) (lf 882782497342423052) (lf 16443613405) (lf 16443613405))) (node (node (lf 14698111123) (lf 1116994973108994106) (lf 14698111123) (lf 14698111123)) (node (lf 1026932878448541828) (lf 1116994970222805038) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 122606955348004) (lf 7047258149) (lf 7047258149)) (node (lf 3522833) (lf 8117450179329202356244) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3490127) (lf 8707773021182350671910) (lf 2483200005)) (node (lf 1466531) (lf 900819985864507408) (lf 1466531) (lf 1466531)) (node (lf 121509793800333) (lf 7379535399074901999670) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1004418178912763974) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 3383707) (lf 1062977062656868408) (lf 15944059559947)) (node (lf 8929061901273753084066) (lf 819738700702728216) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553951382) (lf 136347495825472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 891787497708126216) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733705035423890) (lf 100066497314862) (lf 134153975529546) (lf 810733705035423890)) (node (lf 173727132655674) (lf 900805692213428252) (lf 173727132655674) (lf 173727132655674)) (node (lf 121510733389981) (lf 860280996443275272) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105591) (lf 7453367388276404027404) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280084) (lf 109956800512035) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486430125394151096454) (lf 117653516222510) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986815079) (lf 122606687027238) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 846770192460890148) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3178845) (lf 134151828045866) (lf 4765048839)) (node (lf 1368201) (lf 109958679560208) (lf 1368201) (lf 1368201)) (node (lf 999912930287337614) (lf 9150503894947532996662) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200706664) (lf 14966997074) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1140973579) (lf 102265520603152) (lf 120958896275516) (lf 1140973579)) (node (lf 65424767508531) (lf 1116976278525181976) (lf 65424767508531) (lf 65424767508531)) (node (lf 8120868937) (lf 9150548940839411433544) (lf 8120868937) (lf 8120868937)) (node (lf 136905775554793) (lf 8560199052099731406856) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642887) (lf 102266661527610) (lf 9003002015344788996178) (lf 14429642887)) (node (lf 516143) (lf 918820093407363100) (lf 516143) (lf 516143)) (node (lf 12987084341976450695200) (lf 882810539720867852) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034785) (lf 115458116829196) (lf 8658034785) (lf 8658034785))) (node (node (lf 6936696433977169445004) (lf 136352529055828) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 128106595147913) (lf 963870387895713846) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642343) (lf 11409285162) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 12616957988) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 16375513124) (lf 90119)) (node (lf 1826971) (lf 918817891967762448) (lf 1826971) (lf 1826971)) (node (lf 129207314784459) (lf 12080513088) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742763) (lf 127550328922168) (lf 7315742763) (lf 7315742763))) (node (node (lf 9740205143287027277830) (lf 3260777) (lf 1062952873400696888) (lf 9740205143287027277830)) (node (lf 1941693) (lf 8264843990133075312664) (lf 1941693) (lf 1941693)) (node (lf 8929206034056095482002) (lf 9150503897146556252218) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 630578718380752904) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 107212584943640) (lf 9002920942854914785348) (lf 5570207763)) (node (lf 66524816023607) (lf 1116976278525345816) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439131) (lf 113257214541902) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846332141) (lf 882782497342259212) (lf 16846332141) (lf 16846332141))) (node (node (lf 87971199090824) (lf 918834390481076278) (lf 87971199090824) (lf 87971199090824)) (node (lf 97926090784102505085681668) (lf 12080283694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 909832138022010900) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 91269397528596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3227975) (lf 8560136018197622521894) (lf 1597579)) (node (lf 6510092321) (lf 136347495284752) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710733) (lf 119858847760468) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639371844329750628) (lf 1004418178778546244) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5033517067) (lf 3195253) (lf 1062960569982206008) (lf 5033517067)) (node (lf 11289920813158002606098) (lf 918833290231250968) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7852433429) (lf 1008918473160097856) (lf 7852433429) (lf 7852433429)) (node (lf 8121147447) (lf 846751500763168776) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981044251920580612) (lf 918823944650850332) (lf 8707773038774536716358) (lf 10182981044251920580612)) (node (lf 94905178124558541550600218) (lf 900818891990171676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767837) (lf 8265123247394833252438) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153058959936815324) (lf 990868890009927692) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 8043618171440365453450) (lf 113260637044800) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217785703672605851654) (lf 123151745286190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564549) (lf 122608700391460) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 111060607123476) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 129753513033766) (lf 10000343173)) (node (lf 1315106069256880132) (lf 900822184887795728) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1062962225558880396) (lf 900819985864589366) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584210991) (lf 13557555274) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 107764756545596) (lf 9887580933094851559428)) (node (lf 103915996995733) (lf 837753097870065688) (lf 103915996995733) (lf 103915996995733)) (node (lf 5839167561) (lf 8043699260418551283784) (lf 5839167561) (lf 5839167561)) (node (lf 66528440393785) (lf 8707709954294892953608) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1237015) (lf 112161125400622) (lf 9003074068540780544074) (lf 1237015)) (node (lf 103916399665309) (lf 1116978477548437532) (lf 103916399665309) (lf 103916399665309)) (node (lf 15101304989) (lf 12818907144) (lf 15101304989) (lf 15101304989)) (node (lf 2056439) (lf 8560172032700990390284) (lf 2056439) (lf 2056439))) (node (node (lf 86322065875085) (lf 1117002671837872200) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899528773) (lf 136347495596078) (lf 4899528773) (lf 4899528773)) (node (lf 6912794663) (lf 12819152934) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 103358120001572) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355786375) (lf 3293533) (lf 103366038880306) (lf 13355786375)) (node (lf 15570616456) (lf 1117004865827602448) (lf 15570616456) (lf 15570616456)) (node (lf 1728595) (lf 1116992771199762486) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 15570821224) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154239499) (lf 10939432976) (lf 8707854098070271393852) (lf 3154239499)) (node (lf 30239992635415) (lf 7896107267041817853976) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510157849) (lf 927853679062138956) (lf 6510157849) (lf 6510157849)) (node (lf 140754200477940) (lf 129751499767816) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1677910037) (lf 112162266964044) (lf 9003056064037875679324) (lf 1677910037)) (node (lf 11806208975238779568160) (lf 963856087936303132) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1153045214564941984) (lf 9395757068) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657838145) (lf 134149814779916) (lf 8657838145) (lf 8657838145))) (node (node (lf 8117414155484147122316) (lf 1117010366271782998) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1044945627757707400) (lf 1116992775226589238) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282160193960349040712) (lf 1004410480989077554) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162419) (lf 891820483057057828) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 548883) (lf 3473729) (lf 1099005860212703268) (lf 548883)) (node (lf 1564815) (lf 981868287690473488) (lf 1564815) (lf 1564815)) (node (lf 129206509461643) (lf 963880283500363848) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846266603) (lf 12819333180) (lf 16846266603) (lf 16846266603))) (node (node (lf 13490004103) (lf 3195245) (lf 13153894456) (lf 13490004103)) (node (lf 61026049810471) (lf 819738698689396760) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704933397) (lf 9150566947541339553850) (lf 5704933397) (lf 5704933397)) (node (lf 13724918087124272316500) (lf 76974940848136) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 1008913529116033048) (lf 129755526299716) (lf 12013707411)) (node (lf 1405189058262908952) (lf 9150566928849641881624) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 8191345281055680184474) (lf 8265123242996786741326) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846266557) (lf 6936723446222775697420) (lf 16846266557) (lf 16846266557))) (node (node (lf 6107144219) (lf 1116992774085738550) (lf 6107144219) (lf 6107144219)) (node (lf 125907840344261) (lf 900819985864507438) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 14966489108) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 882786895388934164) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3162443) (lf 107763280150566) (lf 1089541)) (node (lf 123156108116120) (lf 109963242962960) (lf 123156108116120) (lf 123156108116120)) (node (lf 59929625468941) (lf 1008923976355545174) (lf 59929625468941) (lf 59929625468941)) (node (lf 1639371844329701452) (lf 1062957277017636932) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 13624254603) (lf 3252619) (lf 15570108472) (lf 13624254603)) (node (lf 133602945179827) (lf 1008905282778824728) (lf 133602945179827) (lf 133602945179827)) (node (lf 1761367) (lf 117653516222528) (lf 1761367) (lf 1761367)) (node (lf 16712130803) (lf 1044909887320260616) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516071190675) (lf 963859940924637212) (lf 134153707094086) (lf 99516071190675)) (node (lf 7010609527555859234970) (lf 1008905283047260188) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 105180088500219139439820828) (lf 1117010363386036310) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1126034063100707004) (lf 7231970430594467725324) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 51129237069837) (lf 117660831105088) (lf 51129237069837) (lf 51129237069837)) (node (lf 127007486189767) (lf 1008916274136809518) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443580645) (lf 122609103093796) (lf 16443580645) (lf 16443580645)) (node (lf 3522845) (lf 127553281785876) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 1044928579018096682) (lf 13221666949)) (node (lf 56628540203047) (lf 1116994970222805008) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 1008906378532094006) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 990902981514461258) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797112474236461060) (lf 13086752803) (lf 9002893916859104002108) (lf 9887797112474236461060)) (node (lf 103366241173652) (lf 9150422813661565763608) (lf 103366241173652) (lf 103366241173652)) (node (lf 8120967255) (lf 927851480038883400) (lf 8120967255) (lf 8120967255)) (node (lf 8121131113) (lf 8117450172732132589576) (lf 8121131113) (lf 8121131113))) (node (node (lf 5838921751) (lf 123151745310766) (lf 134154512400466) (lf 5838921751)) (node (lf 12685058205) (lf 8265042150715703230492) (lf 12685058205) (lf 12685058205)) (node (lf 778331) (lf 990896930509520904) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 108861046964236) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 1008918479804039244) (lf 88521223348365) (lf 88521223348365)) (node (lf 4899528713) (lf 123152819290158) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 1004423674323501094) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 458788) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 107764085456946) (lf 13355901063)) (node (lf 10994736881380318601250) (lf 136347495596048) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102157552558725185994768402) (lf 918836583665762362) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7718199347) (lf 15838576735) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 123158389325840) (lf 7453376426261984362564) (lf 13892706439)) (node (lf 93696104730989123407855654) (lf 7600977376260437671960) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792315561036808216) (lf 1008918473160163404) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 2056315) (lf 9003001974662858768392) (lf 2056315) (lf 2056315))) (node (node (lf 1677893641) (lf 13087703124) (lf 1677893641) (lf 1677893641)) (node (lf 1597507) (lf 1116978477548601372) (lf 1597507) (lf 1597507)) (node (lf 942181) (lf 945860934504169484) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 8560280119092047478796) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 1117012567442522202) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 102266661666874) (lf 1663051) (lf 1663051)) (node (lf 136904835915977) (lf 1004418177570586674) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424567) (lf 990899676335603748) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 97867675353126) (lf 1204357)) (node (lf 2214830097) (lf 85766202163216) (lf 2214830097) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 112162266316876) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943787) (lf 909834883244310596) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490135177) (lf 3285391) (lf 1062957271447273528) (lf 13490135177)) (node (lf 11142328850567594852366) (lf 83568521232408) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158341) (lf 109956800512064) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641320629) (lf 666607515399782408) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013756563) (lf 89620667023388) (lf 8707809066472044118084) (lf 12013756563)) (node (lf 33539064487963) (lf 98966515859484) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810525) (lf 117655261069396) (lf 1810525) (lf 1810525)) (node (lf 17248985277) (lf 8707610877302113878028) (lf 17248985277) (lf 17248985277))) (node (node (lf 10537361547) (lf 107214866645050) (lf 10537361547) (lf 10537361547)) (node (lf 1026932878649893058) (lf 102258876825646) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 1062972117538930708) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 103364025614356) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 108862791794726) (lf 4630585349)) (node (lf 352291) (lf 123157382692880) (lf 352291) (lf 352291)) (node (lf 112713566560397) (lf 123157382824032) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 1004413780866187334) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624369291) (lf 3187075) (lf 1062964968028782648) (lf 13624369291)) (node (lf 133603213631667) (lf 819738699360550936) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116164807) (lf 1008923970718318656) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 8560054936911655288840) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516071190661) (lf 89620667564060) (lf 115462277578826) (lf 99516071190661)) (node (lf 9224227823600260169882) (lf 7379517370382741323804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977997) (lf 12818571320) (lf 123709890977997) (lf 123709890977997)) (node (lf 1007727) (lf 7748479264659274694668) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569877) (lf 123158389325888) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023109831) (lf 1008918473160097838) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547845) (lf 122609640030244) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 9002956945263654748180) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543577607) (lf 3342681) (lf 107763548586026) (lf 1543577607)) (node (lf 12282290311) (lf 123151745286160) (lf 12282290311) (lf 12282290311)) (node (lf 131405532717255) (lf 8265042165009354391606) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242088) (lf 1098989372571549770) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10537246853) (lf 89620666875920) (lf 111063291478076) (lf 10537246853)) (node (lf 134153036538004) (lf 83568521379864) (lf 134153036538004) (lf 134153036538004)) (node (lf 8120885273) (lf 109958679658568) (lf 8120885273) (lf 8120885273)) (node (lf 70926621024313) (lf 108860778528776) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14429659287) (lf 136350381572142) (lf 129757942218856) (lf 14429659287)) (node (lf 1564735) (lf 918820091528314908) (lf 1564735) (lf 1564735)) (node (lf 1827035) (lf 860268902083624972) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 7748542315054057996300) (lf 1958079) (lf 1958079))) (node (node (lf 103914386137229) (lf 117660831105108) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259970569) (lf 100067638247478) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 882810541734133802) (lf 16577781927) (lf 16577781927)) (node (lf 3260715) (lf 129749620293668) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13745036271623) (lf 3539297) (lf 115460666966066) (lf 13745036271623)) (node (lf 15772115115) (lf 810733705034432536) (lf 15772115115) (lf 15772115115)) (node (lf 133605361377491) (lf 1116994970222854202) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662547) (lf 16376389748) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035172900632860393480) (lf 89620398587928) (lf 8560181070686570725444) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 8265060162915189489688) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 963882477960216652) (lf 1794139) (lf 1794139)) (node (lf 2056427) (lf 666609714423037964) (lf 2056427) (lf 2056427))) (node (node (lf 84626873552489231146975240) (lf 12080930928) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 680003) (lf 9150593952646429409308) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 1062972117002059788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 9003056020057410568204) (lf 3227907) (lf 3227907))) (node (node (lf 1319067) (lf 1117015865977405536) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385855918146) (lf 1116994974249844794) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712016101) (lf 122609103093816) (lf 16712016101) (lf 16712016101)) (node (lf 3277113) (lf 13288128548) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155653) (lf 3178813) (lf 14764703780) (lf 155653)) (node (lf 1269911) (lf 837753097467133968) (lf 1269911) (lf 1269911)) (node (lf 120410416455883) (lf 117659824472128) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449976939) (lf 115461539381304) (lf 7449976939) (lf 7449976939))) (node (node (lf 9739988966106397196292) (lf 3342691) (lf 12616958008) (lf 9739988966106397196292)) (node (lf 1400973) (lf 7600761203478323494936) (lf 1400973) (lf 1400973)) (node (lf 981902380672499858) (lf 918836584202731578) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315699) (lf 1099008064269221996) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971768328) (lf 918817891967852568) (lf 8117477227315245695044) (lf 1224996691971768328)) (node (lf 1107989974220062870) (lf 963853888913047576) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608357357895706) (lf 963883575726997582) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 8707529812508821061644) (lf 16846250203) (lf 16846250203))) (node (node (lf 87971199107220) (lf 837769597188259894) (lf 87971199107220) (lf 87971199107220)) (node (lf 1613893) (lf 109963242962990) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1004406080929234964) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 9932406804) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3342661) (lf 7305757421183091310630) (lf 1597575)) (node (lf 6509830169) (lf 102258474074128) (lf 6509830169) (lf 6509830169)) (node (lf 42336231399437) (lf 113261777944654) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 14966882372) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3539313) (lf 1098987168514752568) (lf 5033271307)) (node (lf 63225878470707) (lf 837768496938434584) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241820693) (lf 1117002666804314176) (lf 6241820693) (lf 6241820693)) (node (lf 16443547829) (lf 8707529810309797806088) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182728842672787832836) (lf 107212853215260) (lf 9003056050843736145988) (lf 10182728842672787832836)) (node (lf 67623924883483) (lf 1116978477548290076) (lf 67623924883483) (lf 67623924883483)) (node (lf 51133398294557) (lf 123152819290196) (lf 51133398294557) (lf 51133398294557)) (node (lf 16443613373) (lf 909804095509299212) (lf 16443613373) (lf 16443613373))) (node (node (lf 12550627467) (lf 109962102112320) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 109955995140142) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 97862910623780) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 8560172037099036901396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3539279) (lf 115459861659686) (lf 4630683653)) (node (lf 160531180961796) (lf 100061195714576) (lf 160531180961796) (lf 160531180961796)) (node (lf 130305886822541) (lf 7527109351664846848054) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211051) (lf 990900776048754758) (lf 7584211051) (lf 7584211051))) (node (node (lf 42333143932939) (lf 3441023) (lf 1099008059235991608) (lf 42333143932939)) (node (lf 8929043885775664726162) (lf 8264961083723387158552) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553853078) (lf 7600977402648716738632) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 9127264264) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 810731505810817156) (lf 102265520603182) (lf 8707809069770579001418) (lf 810731505810817156)) (node (lf 173726931304476) (lf 918820090991345692) (lf 173726931304476) (lf 173726931304476)) (node (lf 14832853149) (lf 882810539452432392) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 107761535320076) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280076) (lf 109964249694280) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8486466154191170060422) (lf 119852807913518) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 882796792805621798) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 11408850980) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9597689991) (lf 3195229) (lf 846774590507515954) (lf 9597689991)) (node (lf 1908903) (lf 1117002666804314128) (lf 1908903) (lf 1908903)) (node (lf 1071978770998050958) (lf 9150512902146787754038) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 14765514844) (lf 1990771) (lf 1990771))) (node (node (lf 1140973575) (lf 10939269136) (lf 127555966140476) (lf 1140973575)) (node (lf 31339772698647) (lf 7527172385566955733016) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704851481) (lf 1008916275210747976) (lf 5704851481) (lf 5704851481)) (node (lf 141303956283625) (lf 115457848393736) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429905047) (lf 12080930880) (lf 9003056058540317540434) (lf 14429905047)) (node (lf 1564859) (lf 9150503880653881835548) (lf 1564859) (lf 1564859)) (node (lf 140752589668572) (lf 1004410478438940684) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658034753) (lf 120955675049996) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117288054694580748428) (lf 1008923975214694486) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128106595131529) (lf 981884786405228598) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129454243913) (lf 14966669354) (lf 62129454243913) (lf 62129454243913)) (node (lf 3457327) (lf 990895278289027108) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 1098993765584617508) (lf 155655)) (node (lf 1237135) (lf 927825091356721168) (lf 1237135) (lf 1237135)) (node (lf 120410282221707) (lf 136351522422848) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255266859) (lf 129755190755384) (lf 8255266859) (lf 8255266859))) (node (node (lf 9740205143287027277828) (lf 3309929) (lf 1098981670956531768) (lf 9740205143287027277828)) (node (lf 1941645) (lf 702645112269930520) (lf 1941645) (lf 1941645)) (node (lf 6241820755) (lf 1008908577555513402) (lf 6241820755) (lf 6241820755)) (node (lf 13724918087124272316500) (lf 7231754255613330292744) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5570453523) (lf 963859940656201752) (lf 115461874925636) (lf 5570453523)) (node (lf 66524279136281) (lf 8265105198911463276568) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139083) (lf 1117005965339295822) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846332125) (lf 909804095509135372) (lf 16846332125) (lf 16846332125))) (node (node (lf 1269787) (lf 963870386754863158) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 123157382692910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1004413777510744084) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 9002758786880050085908) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3260743) (lf 8707709970787567370278) (lf 1335443)) (node (lf 10805813401) (lf 100067638165520) (lf 10805813401) (lf 10805813401)) (node (lf 59929625468997) (lf 123157382692948) (lf 59929625468997) (lf 59929625468997)) (node (lf 13429734148749317144652) (lf 990899682979577924) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9597722763) (lf 3277173) (lf 1098989367538040888) (lf 9597722763)) (node (lf 11289920815357025861650) (lf 98966247735320) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045637) (lf 112157702848576) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896951) (lf 882780298319003656) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981046450943836164) (lf 918820090991370268) (lf 115462009143366) (lf 10182981046450943836164)) (node (lf 103916399648923) (lf 918833290499686428) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555702301) (lf 9150566962934502342742) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153058959936815292) (lf 1044912086343680012) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 1286173) (lf 10939433024) (lf 1286173) (lf 1286173)) (node (lf 98531217821732469624815622) (lf 136347495432238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564517) (lf 108858027065380) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 8560199058696801173524) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 134151559610406) (lf 13221568645)) (node (lf 1315106069256880132) (lf 918836583665713168) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1062970472097464460) (lf 918834384642506806) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449927727) (lf 13556768842) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887797105876965343236) (lf 10939293712) (lf 7748515319844572790844) (lf 9887797105876965343236)) (node (lf 134702859460787) (lf 7527109335172172431384) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120885333) (lf 8265060189303468556360) (lf 8120885333) (lf 8120885333)) (node (lf 8121147497) (lf 7305793433487435923464) (lf 8121147497) (lf 8121147497))) (node (node (lf 3691192343) (lf 10939433006) (lf 120960372670546) (lf 3691192343)) (node (lf 12685107381) (lf 7527172387765978988572) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 9127583752) (lf 14832738461) (lf 14832738461)) (node (lf 2056431) (lf 8707745985290935238668) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186389) (lf 112161125466188) (lf 103914386186389) (lf 103914386186389)) (node (lf 57729259987013) (lf 1008923970718318638) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 11140849702) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 107756703383588) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3342685) (lf 8117414167024857743410) (lf 11208351879)) (node (lf 1400875) (lf 117653516222480) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 9150593966940080570422) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679219) (lf 15570108511) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239495) (lf 13086916624) (lf 9003002003250161090620) (lf 3154239495)) (node (lf 65424633258023) (lf 8265042148516679974936) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120967193) (lf 9150512914241415659596) (lf 8120967193) (lf 8120967193)) (node (lf 136905708437736) (lf 134149546344456) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 31337759301641) (lf 12080283683) (lf 9003074085033454960744) (lf 31337759301641)) (node (lf 96718788228421268288241696) (lf 981870486714220572) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 140752589668512) (lf 12818939916) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105593) (lf 8117513225325939146764) (lf 2105593) (lf 2105593))) (node (node (lf 8117414157133615890572) (lf 1117010368419266646) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1044945627757707400) (lf 102266661503034) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13282196222757368004680) (lf 12819251250) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195187) (lf 909834881834975268) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 1099008059235991588) (lf 77978150488493595035746308)) (node (lf 8191210140627507527822) (lf 1008889885857349648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 1008916279774150728) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726091) (lf 12617244732) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268778629) (lf 3244397) (lf 945863679390810168) (lf 10268778629)) (node (lf 61026049810447) (lf 83567179055128) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132995625029) (lf 9150593969139103825978) (lf 51132995625029) (lf 51132995625029)) (node (lf 1675403390463279188) (lf 8559919828922833928200) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 14161191059) (lf 89620399128600) (lf 134153572876356) (lf 14161191059)) (node (lf 1405189058732695576) (lf 1008889886931681304) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 9224371956933029675162) (lf 9150593980134220103758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846135485) (lf 7231871351402665394188) (lf 16846135485) (lf 16846135485))) (node (node (lf 3959644179) (lf 102265520652346) (lf 3959644179) (lf 3959644179)) (node (lf 112713432342661) (lf 100061195714606) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 1004418175557320724) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 9932570644) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3195211) (lf 8117450189224807006246) (lf 872488965)) (node (lf 1335331) (lf 112162266251280) (lf 1335331) (lf 1335331)) (node (lf 12249124504285601103884) (lf 117659824685142) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 15906726093) (lf 1062972120760156228) (lf 15906726093) (lf 15906726093))) (node (node (lf 11476787339) (lf 3424633) (lf 15838576696) (lf 11476787339)) (node (lf 102816485367955) (lf 98966247964696) (lf 102816485367955) (lf 102816485367955)) (node (lf 5839151175) (lf 123151745450048) (lf 5839151175) (lf 5839151175)) (node (lf 16712130791) (lf 91268592222216) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626131) (lf 963877533110681628) (lf 9003002008747719229510) (lf 99516339626131)) (node (lf 9224227824150620029098) (lf 98966516400156) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839366271999406669852) (lf 9150593986731289870426) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153055660864929980) (lf 7305757406889440149516) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 33537319477269) (lf 119857706909760) (lf 33537319477269) (lf 33537319477269)) (node (lf 113812943986823) (lf 109958679560238) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638241477) (lf 1564708) (lf 15638241477) (lf 15638241477)) (node (lf 3359007) (lf 129752305074196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 882786900221427845) (lf 3211609) (lf 103365502009386) (lf 882786900221427845)) (node (lf 10846928735012479320070) (lf 109955995140112) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 43435743043599) (lf 100063074844726) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407344877774) (lf 1004423676739420234) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10537246859) (lf 10939293760) (lf 7453376421863937851452) (lf 10537246859)) (node (lf 134153036538034) (lf 900803493190172696) (lf 134153036538034) (lf 134153036538034)) (node (lf 6510272537) (lf 963880277192114248) (lf 6510272537) (lf 6510272537)) (node (lf 66528306077753) (lf 8560172030501967134728) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893331) (lf 123158389325870) (lf 127558113624156) (lf 10268893331)) (node (lf 1548469) (lf 900805694897848348) (lf 1548469) (lf 1548469)) (node (lf 778327) (lf 1044940126038065160) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 8560181039900245147660) (lf 2023647) (lf 2023647))) (node (node (lf 103914654638229) (lf 112161125695564) (lf 103914654638229) (lf 103914654638229)) (node (lf 57729259986953) (lf 1117015860944044078) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1099000915765919782) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 115454224302116) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 8707746006181656166450) (lf 13356032135)) (node (lf 10994736874783047434250) (lf 1008923970718318608) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438002440724053245970) (lf 102260219052090) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 111830139851395719213236274) (lf 15839518828) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 113259295359110) (lf 10939662352) (lf 108864805060676) (lf 113259295359110)) (node (lf 93696104730989123407855638) (lf 918817892505059352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900407449786155032) (lf 112157702914124) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 8255332443) (lf 8707908112678497615880) (lf 8255332443) (lf 8255332443))) (node (node (lf 3825410069) (lf 119858848358490) (lf 3825410069) (lf 3825410069)) (node (lf 565315) (lf 8265105201110486532124) (lf 565315) (lf 565315)) (node (lf 876647) (lf 990896930777956364) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 8707854071681992327180) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 123156241973344) (lf 221199) (lf 221199)) (node (lf 50033081294923) (lf 963872586918969402) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712016103) (lf 107764957872184) (lf 16712016103) (lf 16712016103)) (node (lf 3506487) (lf 1044942872669356068) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 846767993437749286) (lf 1335429)) (node (lf 4362346525) (lf 918820090991050768) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 981896881033134156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 1004413780731969604) (lf 16846250187) (lf 16846250187))) (node (node (lf 900803497552822404) (lf 3375473) (lf 1098986069003108408) (lf 900803497552822404)) (node (lf 11142328850567594819598) (lf 963853888912736280) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 963880277192015936) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662517) (lf 6936642379230459625480) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161436819) (lf 98966986522652) (lf 9002956971651933814852) (lf 14161436819)) (node (lf 33539064422427) (lf 837755296490569756) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555817045) (lf 1117010363385823316) (lf 53332555817045) (lf 53332555817045)) (node (lf 17248919773) (lf 6936777489418304241676) (lf 17248919773) (lf 17248919773))) (node (node (lf 12550643867) (lf 1008908582051905594) (lf 12550643867) (lf 12550643867)) (node (lf 918844288368394372) (lf 918836583665713198) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315726437) (lf 1099000914557960212) (lf 7315726437) (lf 7315726437)) (node (lf 3408145) (lf 8707709960891962720276) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 8707755006783841157158) (lf 1409392645)) (node (lf 417827) (lf 12080513040) (lf 417827) (lf 417827)) (node (lf 130306960629963) (lf 1117015864970772576) (lf 130306960629963) (lf 130306960629963)) (node (lf 1941733) (lf 13289119814) (lf 1941733) (lf 1941733))) (node (node (lf 13624500363) (lf 3219847) (lf 1098993765584617528) (lf 13624500363)) (node (lf 133602945163411) (lf 7379517368183718068248) (lf 133602945163411) (lf 133602945163411)) (node (lf 118211661586583) (lf 1117010363385823296) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 97865662087176) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626117) (lf 1116982328255512604) (lf 120959835799626) (lf 99516339626117)) (node (lf 1548349) (lf 7527091322972686172188) (lf 1548349) (lf 1548349)) (node (lf 15101305051) (lf 107764958093380) (lf 15101305051) (lf 15101305051)) (node (lf 974959) (lf 8117414146134136815628) (lf 974959) (lf 974959))) (node (node (lf 51131384569869) (lf 10939662400) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393151111) (lf 1117004865827602478) (lf 118211393151111) (lf 118211393151111)) (node (lf 1099008067021611204) (lf 120959097602084) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522847) (lf 8707854076080038838292) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 8560172049193664806954) (lf 2617319431)) (node (lf 15503646887) (lf 136347495432208) (lf 15503646887) (lf 15503646887)) (node (lf 113813078204559) (lf 900819988549009462) (lf 113813078204559) (lf 113813078204559)) (node (lf 1657386792662171752) (lf 1099000918181838922) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 13758472325) (lf 10939121680) (lf 7748542341442337062972) (lf 13758472325)) (node (lf 1499191) (lf 963853888912883736) (lf 1499191) (lf 1499191)) (node (lf 6510256201) (lf 1117002666804412488) (lf 6510256201) (lf 6510256201)) (node (lf 8658034745) (lf 8560181037701221892104) (lf 8658034745) (lf 8658034745))) (node (node (lf 12282159251) (lf 136347495456814) (lf 134155988795496) (lf 12282159251)) (node (lf 532543) (lf 7896125283639350624284) (lf 532543) (lf 532543)) (node (lf 1827031) (lf 1004393985764278284) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 8117477196528920117260) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572181645) (lf 123158389325908) (lf 121506572181645) (lf 121506572181645)) (node (lf 7047028745) (lf 900819993112412214) (lf 7047028745) (lf 7047028745)) (node (lf 15503777959) (lf 882798991828877354) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 134148203675684) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133315338247) (lf 3162467) (lf 120958225186866) (lf 40133315338247)) (node (lf 15771984011) (lf 6715317487938654404632) (lf 15771984011) (lf 15771984011)) (node (lf 120410953375891) (lf 7527172404258653405242) (lf 120410953375891) (lf 120410953375891)) (node (lf 16443662515) (lf 1044950575089516626) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035172900632860393480) (lf 98966986489880) (lf 8707755023276515573828) (lf 10035172900632860393480)) (node (lf 135801968418967) (lf 918817894384107544) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398278219) (lf 9150548943038434689100) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056411) (lf 7231790286609372577804) (lf 2056411) (lf 2056411))) (node (node (lf 84122774184073) (lf 136351522422819) (lf 84122774184073) (lf 84122774184073)) (node (lf 1614019) (lf 1116978477548830748) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 1098983321835044876) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 9003074034455920082956) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 136350381572208) (lf 1319063) (lf 1319063)) (node (lf 99739700883462732043010058) (lf 109963242963008) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638241481) (lf 516152) (lf 15638241481) (lf 15638241481)) (node (lf 3309881) (lf 1044943972181000228) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 286725) (lf 3244349) (lf 15570108452) (lf 286725)) (node (lf 1269903) (lf 83567178874896) (lf 1269903) (lf 1269903)) (node (lf 129206509478091) (lf 119858847760448) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255283307) (lf 120959097602104) (lf 8255283307) (lf 8255283307))) (node (node (lf 9740205138888510980100) (lf 3178857) (lf 990895278289027128) (lf 9740205138888510980100)) (node (lf 1941675) (lf 702645110390882328) (lf 1941675) (lf 1941675)) (node (lf 1089988771729391762) (lf 8265060181606887161914) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 5460866824533992112136) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 918823944382414872) (lf 8560199085085080240196) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1008889885857841176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 981897974504915022) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 76969572335628) (lf 16846250171) (lf 16846250171))) (node (node (lf 84122707067016) (lf 100066497396790) (lf 84122707067016) (lf 84122707067016)) (node (lf 46734412161093) (lf 112162266251310) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 882810540257738772) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 945837291111481364) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3162439) (lf 7453331373773036159014) (lf 1204363)) (node (lf 4362346513) (lf 5637521424) (lf 4362346513) (lf 4362346513)) (node (lf 59929625469003) (lf 963883582035247182) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722712141) (lf 945863686705791044) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 2885804043) (lf 3424627) (lf 13556596792) (lf 2885804043)) (node (lf 11289668611578869858322) (lf 98966247571480) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 7852433477) (lf 112155823800384) (lf 7852433477) (lf 7852433477)) (node (lf 1117027414004498612) (lf 9002677715489687502856) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 83418980732527781374738436) (lf 900809546141335580) (lf 9003074065242245660740) (lf 83418980732527781374738436)) (node (lf 94902964506261946789871642) (lf 819754098697355292) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398229021) (lf 1117015860944044116) (lf 51133398229021) (lf 51133398229021)) (node (lf 16443482301) (lf 9395699724) (lf 16443482301) (lf 16443482301))) (node (node (lf 14698111115) (lf 112161125400640) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768226848834) (lf 112155286831150) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315693637) (lf 12818251812) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 9002893894868871446548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630814725) (lf 3162451) (lf 120957419880486) (lf 4630814725)) (node (lf 160535408844834) (lf 1116992771199516688) (lf 160535408844834) (lf 160535408844834)) (node (lf 1062970472097464516) (lf 837769591886659638) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211047) (lf 1004423676470984774) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559941) (lf 3473791) (lf 7305793462074738245692) (lf 15944059559941)) (node (lf 8929061900174174208146) (lf 819738702581776408) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798001593970114710) (lf 918844280784126024) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 103363220307976) (lf 2039929) (lf 2039929))) (node (node (lf 810733704834072708) (lf 10939269166) (lf 8560280153176907939914) (lf 810733704834072708)) (node (lf 173727132655644) (lf 85767544635420) (lf 173727132655644) (lf 173727132655644)) (node (lf 15101305037) (lf 882780300131205128) (lf 15101305037) (lf 15101305037)) (node (lf 2105567) (lf 7748515293456293724172) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663780156267462668) (lf 963880284506996808) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466157489704943750) (lf 123151745450030) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 1004410480183771174) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 846774590507466788) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134560903) (lf 3244381) (lf 11945836594) (lf 10134560903)) (node (lf 15637733513) (lf 112155823800336) (lf 15637733513) (lf 15637733513)) (node (lf 1071978770998018190) (lf 1008906378532257846) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986913395) (lf 14764728412) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154255887) (lf 13086752784) (lf 129754989428796) (lf 3154255887)) (node (lf 65424767508519) (lf 7600959361861928157208) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120868889) (lf 9150593976835685220424) (lf 8120868889) (lf 8120868889)) (node (lf 1153058410315284712) (lf 120955406614536) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7896026202252887867526) (lf 13087703104) (lf 9003074072938827055186) (lf 7896026202252887867526)) (node (lf 1564855) (lf 8043708243428550230044) (lf 1564855) (lf 1564855)) (node (lf 123709958095008) (lf 1004411577950584844) (lf 123709958095008) (lf 123709958095008)) (node (lf 8657969249) (lf 127552744914956) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414157133615939732) (lf 1008923977362178134) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127556839325892) (lf 1008906384169500726) (lf 127556839325892) (lf 127556839325892)) (node (lf 66528037642341) (lf 882810542271004722) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506479) (lf 1044938474622779428) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 1098999263142838308) (lf 155659)) (node (lf 1564823) (lf 83568521052176) (lf 1564823) (lf 1564823)) (node (lf 129206375243915) (lf 918844287226576968) (lf 129206375243915) (lf 129206375243915)) (node (lf 7181262891) (lf 134153237332024) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268778631) (lf 3342697) (lf 891820483057057848) (lf 10268778631)) (node (lf 129754989936780) (lf 9150287705672744402968) (lf 129754989936780) (lf 129754989936780)) (node (lf 5704933445) (lf 102262098264122) (lf 5704933445) (lf 5704933445)) (node (lf 1675405039932162148) (lf 7305541231908302716936) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10134659219) (lf 963877532842246168) (lf 120959433146436) (lf 10134659219)) (node (lf 66524816023577) (lf 963853890657894424) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510733373595) (lf 8265105228598277226574) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846332093) (lf 9395535884) (lf 16846332093) (lf 16846332093))) (node (node (lf 1946378259) (lf 1008906383028650038) (lf 1946378259) (lf 1946378259)) (node (lf 97926681115941660810297348) (lf 136351522422830) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 12819005460) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 97866467393556) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3293511) (lf 7305793449980110340134) (lf 1597587)) (node (lf 15100813469) (lf 102266661453840) (lf 15100813469) (lf 15100813469)) (node (lf 51132458639373) (lf 12080513108) (lf 51132458639373) (lf 51132458639373)) (node (lf 1639371844329750604) (lf 1004423676336767044) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 10403029131) (lf 3309941) (lf 14093533240) (lf 10403029131)) (node (lf 102816619602099) (lf 963869286505037848) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995510293) (lf 1117004865827602496) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798647) (lf 891787497707962376) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046451145187332) (lf 927831143905607708) (lf 127556637229126) (lf 10182981046451145187332)) (node (lf 102816351084699) (lf 98966516170780) (lf 102816351084699) (lf 102816351084699)) (node (lf 51132995575837) (lf 1008923971792142422) (lf 51132995575837) (lf 51132995575837)) (node (lf 1153058959936684220) (lf 1062926485121597452) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 33537051025429) (lf 13086916672) (lf 33537051025429) (lf 33537051025429)) (node (lf 98531217821735768159698950) (lf 918844280247222318) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 122608834625572) (lf 6778560549) (lf 6778560549)) (node (lf 3473693) (lf 115458653700116) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000375941) (lf 3293523) (lf 6936777505910978658346) (lf 10000375941)) (node (lf 1368103) (lf 102260219002896) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 927841584031465526) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 14966931530) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887797112474236461066) (lf 89620667195420) (lf 8117450201319434911804) (lf 9887797112474236461066)) (node (lf 134702322573461) (lf 837753099212242968) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167513) (lf 918844282663174216) (lf 5839167513) (lf 5839167513)) (node (lf 66528440295481) (lf 107761266884616) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838675991) (lf 13086916654) (lf 127557442535506) (lf 5838675991)) (node (lf 1548475) (lf 7600959364060951412764) (lf 1548475) (lf 1548475)) (node (lf 1008927827197264028) (lf 14966390792) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2056415) (lf 9002893890470824935436) (lf 2056415) (lf 2056415))) (node (node (lf 121506572230805) (lf 112163272949836) (lf 121506572230805) (lf 121506572230805)) (node (lf 40136939708425) (lf 1117010363385823278) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 14966636582) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 108856349229092) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355835527) (lf 3318163) (lf 8560136024794692288562) (lf 13355835527)) (node (lf 32438747488267) (lf 123151745450000) (lf 32438747488267) (lf 32438747488267)) (node (lf 63227757748243) (lf 1116992771199991862) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896947) (lf 15571083368) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 119857706909712) (lf 8707908141265799938108) (lf 5301985295)) (node (lf 65424633258007) (lf 900803495874592792) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120770585) (lf 963882476215369804) (lf 8120770585) (lf 8120770585)) (node (lf 140754200477928) (lf 8117513223126915891208) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1677910025) (lf 12080930900) (lf 1677910025) (lf 1677910025)) (node (lf 11806492703664705601568) (lf 1008892084881096732) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843877) (lf 9396019212) (lf 843877) (lf 843877)) (node (lf 2105569) (lf 8707809035685718540300) (lf 2105569) (lf 2105569))) (node (node (lf 270363) (lf 1008926176385433690) (lf 270363) (lf 270363)) (node (lf 127556839325832) (lf 900822192135667770) (lf 127556839325832) (lf 127556839325832)) (node (lf 13282196226605860044872) (lf 11946156082) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227955) (lf 13153894436) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 6936741474914936373286) (lf 1106053)) (node (lf 1318945) (lf 1116976278524854288) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 109963243290696) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726059) (lf 1062952873400983612) (lf 15906726059) (lf 15906726059))) (node (node (lf 110511187370117) (lf 3309933) (lf 990899676335603768) (lf 110511187370117)) (node (lf 11142112669538808283150) (lf 900803493190025240) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327672045651) (lf 1116994970223247418) (lf 64327672045651) (lf 64327672045651)) (node (lf 1675405039932047444) (lf 8707493781512778776584) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 12013723795) (lf 1116982327987077144) (lf 8117513256112264724548) (lf 12013723795)) (node (lf 1531963) (lf 9150593950447406153752) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 981902372551442516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248985325) (lf 7453232280287582666764) (lf 17248985325) (lf 17248985325))) (node (node (lf 6107389979) (lf 107214866481210) (lf 6107389979) (lf 6107389979)) (node (lf 125907571875973) (lf 1008906378532012078) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 1004423673115541524) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 945837291111645204) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 8707745999584586399782) (lf 1409359877)) (node (lf 303139) (lf 12080283664) (lf 303139) (lf 303139)) (node (lf 121509793849541) (lf 1008926175378800730) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941739) (lf 1098986074036666436) (lf 1941739) (lf 1941739))) (node (node (lf 13624270987) (lf 3449251) (lf 16375513144) (lf 13624270987)) (node (lf 133603213615283) (lf 1116991673835913240) (lf 133603213615283) (lf 133603213615283)) (node (lf 7986667591) (lf 7516880960) (lf 7986667591) (lf 7986667591)) (node (lf 16712130775) (lf 7231889363602151653384) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657349) (lf 1008895937198424092) (lf 8707908146763358076998) (lf 86321931657349)) (node (lf 9224227824150620029082) (lf 1116991674104348700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839366271999406604316) (lf 1117015860944175200) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1056879) (lf 7453331359479384997900) (lf 1056879) (lf 1056879))) (node (node (lf 33537050976269) (lf 119859854393408) (lf 33537050976269) (lf 33537050976269)) (node (lf 127008023060679) (lf 1117002666804314158) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443613413) (lf 778276) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 134150351650836) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3277145) (lf 8707709972986590625834) (lf 1105927)) (node (lf 10847144907794593103878) (lf 112155286831120) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339945998) (lf 7527172402059630149686) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 1062960575552520266) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112710479093899) (lf 112161125400643) (lf 108864268189756) (lf 112710479093899)) (node (lf 134152566751380) (lf 918817891968090136) (lf 134152566751380) (lf 134152566751380)) (node (lf 8120885321) (lf 981894675970031688) (lf 8120885321) (lf 8120885321)) (node (lf 8121131065) (lf 8707745983091911983112) (lf 8121131065) (lf 8121131065))) (node (node (lf 10268893319) (lf 10939662382) (lf 129757136912476) (lf 10268893319)) (node (lf 12685058205) (lf 9150485866255372320796) (lf 12685058205) (lf 12685058205)) (node (lf 778319) (lf 1062954524547579912) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 8707754992490189996044) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682645) (lf 1117004870861127756) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047028805) (lf 136347495825454) (lf 7047028805) (lf 7047028805)) (node (lf 16040911015) (lf 860285396771553322) (lf 16040911015) (lf 16040911015)) (node (lf 3195179) (lf 120952453529636) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 108863597101106) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 1117010363385823248) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020455122562727954) (lf 1008908577555349562) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 16376127604) (lf 16577896691) (lf 16577896691))) (node (node (lf 9346855575561) (lf 136350381572112) (lf 7748524331441874059332) (lf 9346855575561)) (node (lf 93696104730989123407757334) (lf 7896125281440327368728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900407449786056728) (lf 1117004865827668044) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 8255135803) (lf 9003056017858387312648) (lf 8255135803) (lf 8255135803))) (node (node (lf 31338296188937) (lf 123157383241824) (lf 31338296188937) (lf 31338296188937)) (node (lf 581699) (lf 9150548916650155622428) (lf 581699) (lf 581699)) (node (lf 942183) (lf 1044940126306500620) (lf 942183) (lf 942183)) (node (lf 3195139) (lf 9003001976861882023948) (lf 3195139) (lf 3195139))) (node (node (lf 188431) (lf 123158389456992) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 1008908583192756282) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638257865) (lf 122608834625592) (lf 15638257865) (lf 15638257865)) (node (lf 3178809) (lf 1062957271447273508) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 11140530214) (lf 1597573)) (node (lf 6509830173) (lf 85767544340496) (lf 6509830173) (lf 6509830173)) (node (lf 1679437) (lf 1008918478797406284) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 13153894463) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3457393) (lf 13288128568) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 1008889885857529880) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135158293) (lf 981894675969933376) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114405) (lf 7231790284410349322248) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 819744752848519196) (lf 8560280149878373056580) (lf 1220629)) (node (lf 67624059232299) (lf 918820090991198236) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555817037) (lf 1008926169741606996) (lf 53332555817037) (lf 53332555817037)) (node (lf 17248919741) (lf 97865930522636) (lf 17248919741) (lf 17248919741))) (node (node (lf 14698127515) (lf 1008913531397734458) (lf 14698127515) (lf 14698127515)) (node (lf 8412634141899923931268) (lf 102260219002926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 122606686879780) (lf 7852597349) (lf 7852597349)) (node (lf 3457297) (lf 107762072190996) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 9002902911963730853926) (lf 2483134469)) (node (lf 1368227) (lf 136351522422800) (lf 1368227) (lf 1368227)) (node (lf 121509793849485) (lf 136351522422896) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 13288333382) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 1062970465587003448) (lf 7453250302387237781643)) (node (lf 133603213598867) (lf 7527091320773662916632) (lf 133603213598867) (lf 133603213598867)) (node (lf 1108007568553951430) (lf 123152819290176) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 846751500763332616) (lf 16577781975) (lf 16577781975))) (node (node (lf 6641530511650192507012) (lf 1116999920441557020) (lf 127556905664586) (lf 6641530511650192507012)) (node (lf 35738222026781) (lf 819740899725983772) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890977949) (lf 860264503768612872) (lf 123709890977949) (lf 123709890977949)) (node (lf 115457138689183988937637950) (lf 8707709956493916209164) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85835946946058649289785356) (lf 13087146048) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466157489772093634) (lf 113255335444526) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892455) (lf 129755190755364) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 846767993437601828) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 8560181056392919564330) (lf 4764803079)) (node (lf 15503515783) (lf 918844280247222288) (lf 15503515783) (lf 15503515783)) (node (lf 131405532684431) (lf 9150485880549023481910) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657395039200723052) (lf 14094426194) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13758603405) (lf 12080930832) (lf 8707773033276978577468) (lf 13758603405)) (node (lf 31339772796967) (lf 1008889885857677336) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120967253) (lf 8265105225299742343240) (lf 8120967253) (lf 8120967253)) (node (lf 8121032761) (lf 8707754990291166740488) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429642899) (lf 100067639058486) (lf 134156257230956) (lf 14429642899)) (node (lf 516155) (lf 8043699236229295472668) (lf 516155) (lf 516155)) (node (lf 1827023) (lf 860285394758287372) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 8707773006888699510796) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730837) (lf 10939662420) (lf 121508719730837) (lf 121508719730837)) (node (lf 128106595147973) (lf 918834391621926966) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1004410480452206634) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 882808885621522468) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40133852209159) (lf 3195235) (lf 127555295051826) (lf 40133852209159)) (node (lf 129205167022219) (lf 702645109048705048) (lf 129205167022219) (lf 129205167022219)) (node (lf 133605092909203) (lf 900822187572265018) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880275) (lf 1098993770618060882) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224988445433233416) (lf 819744752580083736) (lf 9002902928456405270596) (lf 1224988445433233416)) (node (lf 855784546461073558) (lf 9150503878454858579992) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 67626206978123) (lf 8265123241897275113548) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056379) (lf 7453151215494289850380) (lf 2056379) (lf 2056379))) (node (node (lf 88520954912905) (lf 136351522775160) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630403) (lf 100067638165550) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 105013292859412) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 81367618846740) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 702645106632753168) (lf 1319055) (lf 1319055)) (node (lf 99740291179273090748661770) (lf 112162266251328) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016073) (lf 1564728) (lf 16712016073) (lf 16712016073)) (node (lf 3326265) (lf 13556596772) (lf 3326265) (lf 3326265)))))))
set_option maxRecDepth 524288 in
private def p34494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f41555273845a0602938cb7319220cfc65c526f87060454243526d8dfe0cda935ccaf16ca0cfc64552698706121a933c5c500be17b404491d3911a1e4643787908fc319843c2d1d30fc119be073829c8b93172433782ed0af609643c2888486730d9419c526586ca1bfc19c5263833a07a2930c5a10bd90e2e1ba838aa4bf08ec0518276a4bb13bc66f4f5f89b6135426c8ce69ebb05e40b98efa9e873d0c7ae8f4908463dd27aecf431eba10847a64f5d884e3d0e7af8f5d085a3d0a551caa324ba2f6c1878beaa4bb0c241868c0c95472adc551830b154d496e3a587410ddd49660ad84c2a24310a42129120a4af0104928525583f608140c15253847602ac13b52518b4e0e42411c86f1045493e0fd820503113bbe0858043093e4724440c7a502551e9e43787a68fb320943d4c80b0f511f3e7778ef309363b4a3cfc2290ece1544325836301ce0c5c4388875118622843da87e111821e7c44f924d053a0404081865f0cc209b42e3805d014600d4305859d04ee1f743ec886f11661dfc44087cf002a15ec12c81510d5a07e439f818d0de60ce2926c64b06c6039c14d524b8aa21d9c2b1407181be0354038806d006149262d2924780720922922c5a50c61490e2d4860b0476028c8f582752483471c3df523fa4521db43ae47eb91761faa91ed23d222616ac8af523d8b4a169c88a418b8d3216620c3c18703fa062a245c11d09150bd61b082f4a4771e3440e52398992135457a520786ba481a91bc03b07190af6018918f057a0c0a91ac0b3082d341e23e8d06a4672034918c8c30fc148be2a88563038221cc3d6c8bf0f5948b60ad8188a4571d9c2a8864908b219848e9883ea4531bec37c8598a44f186432a52258166106290bd2232226485c8805223a44610942118f68a44745042188f58a443187420c841500521c042cc521f9d9e3bac2118ee0a43b07d4080521b8dfa151439852198326141290bc42b08463d1290ac0b30835484e2a283590e6548467678eeb08623a4a907d20f222610bc7b4520f885a10cc7a2520d9eca455c218910ea417154411592070ac6482640a887790f221da903c22b06e1481637b81970651480e029839ea4031a1c08e82c483db19dc2cc86b50d4d07ae0f581fb03d947b62bd91ed0c6147fe25881090259092e2d1824aa3fb172c03183aca3f709248fcc08723ef1f043c6c8bd0f191bc611b87bf04951bb637887430dd947d644a87c2a3e7013c0ee80e0a3e310cc31851ef904e206a8f6c891117621f2123c237048d47ae11b803f049947a6304862ca3cf06b409651e5845a06128f1d19f112147861c68631103e225645988948f03208c3c091df8f8e09223bec77d115a1a528eec6c302ca0c0a419c8331176206a8edc17f02fa08528ecc5ab008a12c41c851d78b2a16048e6c4430745472e24f810b025947262d6824ca37b1b0c0b284c28f4b1f1444d87a4a3671b8c372875c8fab01441cf41498dfa14520a1c1490036050a2b6c5590ad918ce1c087d48c5f18cc2b8862e9073182421386308fab188405e84188f9715d42f54007800e00148ec47758222043c10a4009801246948d9803923960df401983a3007216e480447358bda02068e687ca8013039c04080e9234a1cd48d980390012000c3ba841f08763ffc30483ff10721e043ee91c523711dd68e491b9238a1f543ba91bc873b0df41ce51bd9152221c2ce86d3235317b42bb868e8e6b1cd48d940718396074c06a8215021e01c239ac039200e46f42da837d0066475c8d447338e661d0439a4071847e038401881cb03a601c28c1c243059e460a8ddc009000646ea8ecc66d05551f4e0ac818088cb157c23247858f0a1f4a8ebc009000e00042e5825707561f44417c86f105d46ae8d587d4a3ab1cfc33088c123a7230c44e51d1917620ca8e7c37d0745209e3ba8826a39b22ec44351cb888a40228e4c0332016469e1be91a6a38f22ec3ea4835905220d28d8c60b2361471600380030c1609d28e1c15b04291ffe3c287fe909b1df442651c18b8a0eaa444c44107451de63bc8888a37f17b42bb868ca37b09947e048298ef220a28ddc60907fd46e61428fc4a36f20dc459884aa36b0df41d051b3807600e47f751b1912218c28d7c631235b20cc8d5c8bb11211f3645e87cca3533fec1ef83a0a34f16ec1d151a5807200d478751a38226051a8d0c7cd117a1f5a8cfc8bb0f9546763e588bb0fed1fbe3f788b30fb1466e2e385eca33304540a35197820a465643a919391421e7a8c8c15f02c600c28c7c16102ba00c20aac15702aa00c28c6c6fd033e14523c4c0e702050dbe1ae836e8f0f192c3b3855301ce08a42b1887110ea1e243c3885d0f3e227c28281010856197a8c5c0b5050134d61a88d34a313138426f84c91621461e5398a6f09a629b28c2c48d094242528c1c1130cfa0b128c0c1fd040a07a28bfd17f212e1094854517f885210bc848517d845a05640c4517b8336067c20d5179a2f242ac2189090a2f310ac212909aa19310c486451778e921d1c0e781d7042945d60ff820703d1092611b82489a6b1d243a0819d066d01c603882149a5b34b426f84cd1a5534b669a84c91a5945c60289170a2e7013c0a34fb9891e12847dc4ef9a2e645d401a80391df145d68b98e99007e3a1a8b9c037007a010c744517188760e8a8b7c22b06d9) (ReplayFast.packedGroup 6 0x4b8e8fa8630a5c306a43848516a5bf0ec423146638ea6131232ec6630e6e197296ec21f0ac54b6e10e92d6a5b30cf410f852d259e303296bc76906dd4b563d08814a5a714a461852d18ed60dba967c76b06de48269048562a59b03a422b52cb85121142964c89f0cc14b1e2958c30a58b1bf428b48a5902e2292961c2310ad94b062978c30a57f158c95ec87711454aee9078102a57320fc3cd52b78c9e0a7295ac103241e1982954d1930f5d4a3e4268820a4cf10947f75257841a0622928d2af246f4654081522f80ca019c10a5197a32e4aba910c1f911094866080865f241f1e8c452520d8b564aa2905c89b0af547fe1d884c4a3f703a408151f1823a1a1c16351e1802e008c0a3479f86ca1e7a038c04f00e10af61b382bc831716dc0c551c986ea47828dfc59f237d1e1e28f87868b9308e42e451c187aa499a8b7c21f245d448601c91fa9f4f4a5c7d34eef8b5a1a52465c5a523e123261ae920a918f483c90648c58aa64a3a461c42b22412306218925687470e041d1466f86c619ba45fc2371ddd22f61ba925091770dd491b48b78aa64862459c377238122b602191c8914316b4124424b846e092a43cc381244121be02291fe854f08f41534245846e09121b8c35d06e10a6e1b1829a84e708ec1394277847609da13ac23b04e9100e1bc840290c3089c3c445638aa2158a1d3c377074d0eb61bb83ac85ef0d8417b42598472096212bc23904ad095611c8254853b0d8c14e429786c60a5a1ffc37907fd0bce1b082f2853f0d8c14f429986c60a62156c23d05590aa611e82a890330d748b7436d86ba0db21b5c35d06d50e361ba838c87130dd41c4439186ea0e4223ac37b08e90ea61bb83a887570ddc1d543af86ee0eba238c37b08e111e61bd847888e70dec23945058aa6141222bc55708ad1ede40c87b6902f206440b47e990321fa23d1c8190f4507e643c81f88f6321e43d8484390f2210a405c87910c11e8643c87a0802b202c00a47c990161f223ccc80b0f311e4e40587928fe3202c3f8477f90de1dfa435c86f10d5216643788588f2f21bc3cb484f90de213a44fc8a1113d210645088408fcb22843f24675916e19d242fc8bf10bd20f645f883c900722fc401487f918621fa3c1c8c30f052176461885c907f230c41f48019186200244dc89b115921a644d886890af226c42b4809913620223fdc89b0ff5219e4598866906f22cc41b48079166201a3cac8b30f29215645e88548ff322f43fc47bd91761ef23b9c8bb0ee5211e45d88468e7f231c39f48a791961cfa442c8c90e7d220e462873e90ff230439f4675914e19d22bdc8830af521f643f857a8f7b21f42bd47bb910a15ea0fcc7bb03f11ee63dc81f88f6f1ef40fc47b58f6e07e23c1c7b503f100563c180148eff1dfc00a477b8ef600523bbc77700291dce3b98014a567114420d424d846e169412652b180a6473a193c35f064d0ca61af832886570d7c19545038aa6140a22cc55708b10ff61bc83fc88030de420043fb86f20fea23bc37b08ed3ee62548fb891130df444452a18ab64a82946c36525190e861be83a08293156c0a4527b8ab249ea8e6c37d239949662ae9258a4fb090493e526d86ca49b293bc38324ed4abe114924aa40f1dac90352538c1e494a91ac3812469122e343848aa42b0e0490a51d986ea4762956c5a923d548161af9204a44b0e0491251fd86ee47f28ebc05123ad480e1be92028fab0df43ea518d8a8a4632234c55f08d145c61c09170873f0df41cf45118ab614421cdc37d073510761c0841c882f0e0420b441587021052231c55f08c511862af846088cf157c233430186ce0c02182c36706090c1e1b3830689070e0c241433b86ca0cea19ac36506690cce1b2833284c308fc130518b8482462a160c24305810b1612182c4890b0e0c24243c586fe0f12263c55d098d13162ae84c48987157426142ff86ce0bfa181c36706050b2612182c88587090c16142c784860b1a140c24105010f1e1bf83c687870dfc1e143bf86fe0efa1e0c37f078110661c0841888370e0420d44898706122225fc55d097d13062ae84c08a33156c28c45158ab61452289c55b0a25145e2ad8516a2f70e048bd45678ab2159a2b2c5590ac915ae2ac856aa53b0dfc94e5275870649d28dec55d237948061219200a3bb0d9c8ee503980a6469a7c6c1df02851eae45b87aa9f133e247c684a920714aae09687d9071d1fce45b87f2a54b4a9434952a98d264a9e1c792a5904622ba941c10925054a8e3d388ae911316e444452a1834e052294fc06900ea0fb294ec0750bba0f1a94dc2430dfe1be4164438f86ea0e3a94cc3670d7205641815297892212ac2538fa0a52b1bf42a2872e890f0e0c2434f898956129c7c4529382b649fa948c21d067e06440e147b3843e21ec0e188190f654a3e0cb86f708da140a946c6ff06694a2e90e81c0874301341d0528989ce137c2668b0ca50f0d9c0ac82fe916b22dc45a4f61884610c47b04fa79f4e124c88e52858e861d2c395528386ea011409587d9071d121e3438486a503066c06a81e2a4ff157435f83b70989121e08e8486a4fb0e0431085988ad31564118876f0ad1473602891cc866f0d9419b527b846215a23efc80b0fbd0e8e21b83a2a4f349cc116820503cd49de08a8488a4eb156c2ae84828baf176c2eb875c8557)) (q (ReplayFast.packedGroup 6 0x4fbe44a862aa7db4f7c06653eb99860c3462a53e9913a19829f3c67d05854f9605180d0a7c70c649f0c60b24bd4f7e3ca87c2a7bb19ec4be53db83ba45ca9ecc12b0f4a092a9ebc5b908820e6a9eac3d50b8a017c1d653d38b760e829dec20f04024ef49e8c09b03114f3e021812b279b1e9412453bd8b6a083c10093bca7970f342e29260a79317441e253c78ce6043423a53c5822a05129e1c2490d264f0644d87c4a7770f949dd53bf8cda1a4a9ded1b52776014c0c053bb8b6a0e829dcc67b24ed4ede325865ea76b1da4980c22726014ece40b88a6a76311fc26353398d0a4ce29d7c04304894eb6064821b03894eae3258660a753178499283eca67b03bc99e53a782b6060a9d2c0b7015a112a9d1c0390b5a4e86044939fa3ee09229cec1a90e1214529cdc7710dd54e463b89390a73308c4439c76f10e54e5e96a8370a72b0d3c93253938a8e1dbc320834f0e614e46117856a8d6308a44c142f78d62054c17b538f8b5e0e3a9c6d18f00620ac4181538b856a0cda9c4c30d270b053435582f6a4bb136c2738d189ebf3d7c58b8aed09ae2c327afcf5f24ba34c29bfd37f161613745785383a70a13ac9c1538782ca131a9c2d38519c613b4575538589a61354578538389d2134458851498332078a882cf431186441421891489513134c544538189d6138466e537f89d2137c574537d833a0d2c0f1537b86ca067410a5379833a0ce29bbc19f0816145a9afc15326bd4dd60ea8774901f014c0a248038656200c4074c3f987e0e329a8c35126a14b4611592d0a5f71bdc97d5373833a49b29b8c67d0d4d4dbe113924d0ed248c44068370a6a721fc9a9521d84361e843d8921ca32b465408047f582a61ac40fc87f505e91ee63dc810082d708a42a881030f3605ac3c1536d80ba09629b5c74b0d7a1b0c9378514a6d3012c04e4841908221d29b3c11305814d960b284c4a6c7056c2624bc181d2039c5e05361833a079a9afc6b105e9103620681a70a2d4d5e324879b0f4220fc4519356a6bb0274011813ea5d31014974533b82a61ac4910532580f2040a95cd2b902054ba63a087450a2e081c23252e782b647fa969c35f10021e0c194814b05420c0a963c1930a0534d610385168f331e644124c3f8bda30f63bc881c98731d443984c3180960512611c70704f60ce2606c36526752fee025922f00612fae026839c971f1bf49734ab7833e14fc0f44a3f8afe163c35342b984f20ae24bfd32508ad25f62d986a690e7151c2b54505971e141451f897d181a089c060930f187a1dac06f8c232646464c43a92d30ac514162828c3e90bf08b40f4450592fa28fc2828c23261e30f46068beb171d14169878c3d156e19042a6873308a211342dd83f318621a9c37c867d0cf61cc43a38d35231a30fc5fd8c390dee065c28e8505255e217c439497d987e25f4142897ea3c70dbc0e28b378f6220524c1c0e9020125fe606876901820d7451f8b3704362adc4c1897f171e039c99193290c964c143cd91930f420cfc918881311462fec926866f06e21984932860b049e17842ce85c7031a06a40d081a504d630e4024855301c200c43c1841f00ae0b9431891e304b125f661f8c0d0ed225f46118b37156e28fc064821b171e4c8c994879b0c4a48c4926898184da0a3a4becb370c8230fc5c78ab7130230f44be8c0c93031dbc2a3873308a21cc42dd86f90d4d25f651f821b156e26044be92e9067e2fec3cf92c7255d4d6e98b838e85730ae401853598332066c018535788b20f4433053558cf649ba3dcd1930f714d4e44e865ea6a30674932534f8b761a9a9a6c3a508b12fae9a68ab723024b4c32583630ece08a42a88ab7130225f495788c9259e21c43cf923117f64934337831f049e21fc35482e717d54d3655b898112fa146c2a292af18721e7c5fd934b832e1e1e37b8786a6931d0c3a58730a68f1e6444c534585020a3a9a1c76f0dfe1cc29a0c6bb0eb94cfe1fa933d8c9e115a99dc703066e4ce6340875ca66f193c14d53358bda4cce3bc87c0a6630104068532f8c3e0a02996c70706714cae37e853d0e611bc63b986f0a653039c3259218a64f064419f81c4a64b4ae4080532381ce0402990d265263f09b4926531d8b7646d28e1c55d23854c6e09b813100612ade1ac8ab6a61f1dbc97852d98106040a960c22b259d2ade61f8a3f166e086c19e8c0d25b620543d087b1156e308c06492c124392ade96c8c3d0ede151c59b8c0d0ed20cf496d88150f42204c44f856b04622adc20f880d24620d3c5fd8b8f0c964bfc430924d0cde198404182710b8e167431885ed0ef2224a96ccc3f147e2cdc96c8551181a2cdc19e834f17f64c3c5c7531980a20e7298bc7c910494c56918879aa627463c182531181de1162987d2db1026227c4069231102a1e843b48191043a0d74073864b05360a7497f930510c21e0c3308271018e01740b7859d07ba18c4044879311314c36384851897d70c145f5530b82b20c0a984c3f3259b1924966530781d211641ea8660a60b039c9805303809e0382980c36f25aa040297fc64b25b6229432f52fd838a4aa69548100a5f7065c28252f985720bfa97bc1ff041a060a97ac1590609487690e81c4a5e716e41cd52f1845e152c2b552ef833e145a976c64908ad4bae2ee83c4a5d34b1c96752e7880a145a972c5a9255a) (q (ReplayFast.packedGroup 6 0xa441758251275e1efc3b98a2f0152355269cc2df06252f6e0b9808882d70b4c0b5431b801e0ab20b5cded0b5e011c6e5836506b6080410483671a72360c0848e0f05be2dfc5ec8bdb1ab2092418d833f03ce1f1c3d3854b024a28b45f3817101ce05aa707c2851bb1360e2d780471b065144a4494591b16366430184231a774b8c1244d398b5e011c6e5836506b60d9c18c824917022fb45ec87bf05220bac8e38d3b1a720a345178d99044e182c13b80a90f7134ee18c836506ce2f646e58b8105d60b7c148825117da0dd411c835b02121dcc0548d3b1aaa28ba704c8171171381621f940e8fe30ab43f887ba9beb1d941b84d7d8a0e3a142444d73885a22f26acc36506ce2f645ed833f164d311659e8c4d067e31126aac2270f7134fe69f8db49aa3467c12b4d3fa7fa0a8469f85af0b5a16a4713945b1c6e38cc1678df51b0e010c73f93af0f8e1e9ca3f84990e4638b269fd3fd06ca0d9c72d8d5128e2011c6aa8d731ab6042c24e8d591afa19f41648d610036008c12487c70f4e208c095838f02d205c41e4809d1a7d3566a388d511cb635546ad93fd1c0a35ca6aad3fd1b1e356473e8d551c0b011ca4e4d55a7fa39f424e810b008e0d941b38e830cfa0b24704801b004609243e387a7104604ac1c7816902e20f2404e8d549ab3381436394a123ce4ff48ec8e7f2942107c023836506ce09243e387a7104604ac096838f02d206b41e48e8528520b2433e8d5902e2383a8f3c41f008e0d941b384b104921f1c3e287a711361a4c33282c9020e479c74254a1808e4ff48ec94249c0b4ff470291d9893a397a702c04727fa0d9ca50868b04921f1c3d3882323b2528c0d691cb025e38140b48aa306a60b6aa51c41f0d160d941b38e8527ea0b02a50c04706ca0d9c73f82490f8e1e9c411812d07220e3c0d6841f07923a14164949f8b1216043005429809250a273fc1071cfd3146186830f18a151c66a88d6328e2361aa4ec2490cd6127ca4dc77d0f89526602e8171010951c61468e3300864ff4713836506ce09243e387c50f861e9c44d8895284638dc33e82c90036009ca3881ad01c2107ca4982851bb5524e3058630a8e3042c249812ca847127ca154d519cb60d941b3918326ce0b2c6a88d631aef1d443a4828d0e5935460238d51284622c26a8c04706ce51c42c086650b12460c9fe8d511aee35cc6be849b0d26092436387c71046524c1c74d5186ce51c48c193fd1aa25244a4d949895270c2c1878a92a9371994777549984d23a0aa2cc36528b135461b394710cca460c6a8868f1ced3546363804f008e0d9c1b29367059651c42c085890226460c9fe8dcb0ea21d2412487c70f22208ca4b9493071e354402e808902d205040ee872ea92f372ca4ac24f04d5524e1e48600a923397c24d8e76a91f01740444d519aa2126c6ac4e5ba7fa0d9c71080471cb6460ca38866504961f1444d8e5f1cee37fc24d948d8daa1a4a72dce5b1b1d522e03c826a9cb7388402393fd04961f1444d8e5b0962397ca15c66b0d29396e6b68e5b050a378272dc04704964ff472f87c710461e9c6e585c706ca0d9c085849d025a0e440d6841f1cb60b24742c01b004e038272dc6650cfa0dd46e582390f7e1f1c42387bd104611dc305860f072213ec7428e5b083e50aaa44c3650c2e5162a43c7c90495232e30588caa90713f42004e659cca4f92a26d1f50c59511e1ea9466a863508c44c4dcba90636d4a2385a31b96098ca188d4b07aa5132a18d4311b95521636f85eca62f4c5c12554839b96098c6da80391a9552061f791b4a8ff05d40955447a88e39aa6a2cd45007600d46b14d459a8a010469f45eb8b8a17aaa3ec0d1268e20e2a3dc67b24d14e8e0bc93a2a8f3008c00b82d1028938f61e78e3ca8ef312c1868ca4a8eb163c1404e7f82160d941b393fd059219f473f47b58fe61ed2447d41f111d51ce0868772a8e30d941b3946f82260b22a36d3b728d71e1433754698a0e120a941c4b12505519e02f8088a8cb2a8c6ff54638daa1412a30c04302e24e82a2fc01700460512a2ec02304c1516e1b283671c6e4f9c6f3545981620a02a2bc0a3019951563c0838ca86350c471e54538b0e09824bfc03b07aa1f1c41188bb0862108c2e283d500be1efc3e387c1104e1e443bc88b30112021c2f5822101d2195c4bf545186ca513e31080bd050151362e2805f04921efc3e387c1104e1e443bc83ad0112136c2f6544b8072092aa24c60b0f79511e1328dcaa88b183c1ff544395fe50fea1f8c62a883006c8e74e659cca06e46c7543f86120c34657543d84c2005c8e7543b875a15dc23a5439909a20b299ac5a3266a092aa1bc26507dd50d62ab80ef03f1280e501830b140d4f6608493d8818b1efc3e387730f4e03140965433909e1f1aa18c367285f177403a8260a85b0084130542b8c2a4852a14c09d284f008407054258f020e42a11c7c9049150863168899283f1f24123541d966e070aa0dc179011150662da92b0a82f0294a0ac7c70f2e0342a09d35b049150462e283a6a81f141c90a540d80d60f12a05c0ab0c1e1002a04c0a501a1501e36984ab0d25501600c8280a80716ec8e64b918f8a226c3474a9597220c3454a5401888a473a9ffc5b507354ff61b2836727f7047434382c8a7f30f949fbc04d073d4fd614482daa7e716d49f8c051239d) (ReplayFast.packedGroup 6 0x36bea4d8e6f09161c8c1438da3046e168c01f94b30f7e1f1c4118dab1c3a38e47158d9b1bbe0de4335860f0f7936ae6d58daf1ca2126c72e4daf9c7639ba6d5d4831c9d368e2ae855f1b5637046dd8db31b460dd42d080410cd6126ca41823b0c1e206c3de8d9f8b8e17146cf929d1b5d38ee2128e1987ae0e326eac799071911262248d929ba7374c6914d8d9b1a374e693852116e5112689c8e63089239a46e984971cf5374e2248e691c9e13f46e987470eaa156c3748d229ba711247378e7b0daa380a6e4c55d0abe171c2e28dc9253a38ea6e3c84308ad366e2ae855f0b8e17146e3929d1c31365689c8e2a9b1b156c6914d858aba157c6ea929d1c91360608982c68c5b15742af85c70b8a374c94e8e46889339bc6c08d851cd236347e7874f089236543168e629b2f15642ad85250a5633fa316c4950c5936562148fcf01821d3c2ac82030416156c71584fd0c5a33fc2958b5f06b207a2224c0c1089136367e780c11ca2395470e842f092a365472c84490ab2080c105855b19e233cc2908d8d16b536567e78e511caa387424a842f01821d3c3a385590ab618942278cf119e614849208b5a9b1b1c940f44d85818240e42268641207136067e780c10406082c6cb8d8d03ca365427e8d851b3616743048e9710761f248f58d809b0b10a4a5a81bd05163612a5ac55b0c822d7aa59c5a323d552c618c9252a95f19f408982cf058d52b621e8faca94f52b42ac855d294e3472a56c5590aba4972a55c43f246952a603185cb0755500602885b92801529e26a8d26a4bb13b492e54a588461824425884d106e208420080031179528e304842709fa0feaa4ec55d0abe52723bec77d104152862229038a93b01ac1f083c0a9371104a44c5b92561520e2128390a8e3006c242545b8ab6157ca2cc0bd0c421072a28c67d058d50ce21b94258ab6157c20b8415003215fc8e7448b8aba156c245540f80421072a03c04728494f362178390a73f044c0a252a3a5461a529c3c303060a0acc9b8c25d0b314bae0779336a593087c8ecd1d90ac51f663ec8126a4bf13cc42a881ca4830d6439851e78ed2192411391e3a3960dc28efc767255e476695e86608f2b03343ca877aa3974b2440951afa73e02328b6c4db186544e62ae855b1acd3f3e33d92749acf0454242448b8706122a6aecd67253a35727d6c55b0abe3dee30a84149def1c240d483389dc701d49754edd869a49b2753c3d70b425212752c59f280d213e3d3884f0256136c23a4e9b80c6095a74bc0a50852520a748c5d10785396e3cb91de87ff08dc1ff40c5809a014c0628ea08c5b11ac28d8e5a818b0134062862d1d6139fe37e85109cb7144427e842919e1270e27e8cf08c5b16b42f2c237093e19ac72d457b8c2a10621ffc7c911590e6657a84ed19e50e5e310841a818b0134776407f80a2013402985bb0b720e641cb85b500fe00cc2498fb31f6e166c7c2866b04921f1444d868f0daa3e5203fc0330032005c4e1807f07fe3c047da857f0b3615f47c28fb704921f0c44a87bf046e0dec33580c51f56182421587bd0c5a179466340c58cd609243df8847104e106c20c84fb08a611dc238800d09660f140628fa8825b0294304812c87ff166c7528e991d4e3a1c33592ad0f8a226c34986d51d3501fe2bf859b0afa00cc00c801707fe01fc758866b02160dec11b8e7f1d2e3b7423a8477096613ec1e2841b1d1e3a442e286090efa15ea76ed48710a139fe775866b29364ab203fc59b00fe39fa741c5c507aa017c1d5407f8afa166c03f866b02163b7445488af108e1e9c23a91cb025612cc7418171078a0f547e74edd8b3601fc33586930daa3f4a741ccc70192298203fc10b00fd39fe3358e7f2936092273fce7f0cd622c434986d51e0d39fe08587a9025605c47834e7d8b8e4db21ffc3ff1ed522ce2e283d50bd90ffe776859b2016042c019807f86f608dc03f8248825b10ac1ff40c587aa22ca03fc7c70f4e04ac062807b00fe2982062c7c70f4e04b43df80c50ee6030c53349c38afe15f40198019002e270c7d94e5ba93622b271bc60b0492490492f49c393860f142598e7d1c6e3bd472d916c9cfb3dec74a8e5b82e6396a71bc10b1cfa05cc71b4e7d8216396c809888191024ab272dc10b0cd611d442887a90255270e4e18ffd22723b740b988be9387042c25a89c307a638de77b8eb30cd608dc23a94331159270e25a846b1386331c66a84c102b62ba40b98ef51dee3acc74a842b1c6e1f1c4564e37896a12fc2608753041a056c71b841915d23eb40b98ee29c6f213c417845308d20ea41d3841b001a15dc27d84789c670f2c716c4310719389e3a587430d4a1cb2709c6c3270d383e0528609085646bc1ff480784920d1440387c29bcf00fc01c8e8c9bb704341568d630491361e16793709b071f343e04d798cf6357e28392769ab71dac2b1416b82d6356c6af4d638fd61efa6afc2891ac5356e0b58d3f1b96083c10083670512357c6ad8d6105be061425481751585356601382809aab108c6bc4d3d843a478a5c0d3cd02590d6e086835a945f16bc023824886b719cc23b416b9c2634fc100820902d6357c0f182d306b5258e21186090c610d6e6e58d5905be35820b5cdb51a7e05ac6c382d31a7e379c08480431a7a372c11c836506b60d9c1428ddb0632258c5c08bed17b2)))) (q (q (ReplayFast.packedGroup 6 0x44daa2ac04728a94fbe9f787c2a38b224444c91c70f9247141244e9b8b963a6aa80c1fd098946860fe856c9cb70f4c89741ef82364682067c03f1cb6033a0e4c1c91dbe0f2c76b41c987b20f4c87e41c7838e07bc0e454ff80020e32a7ecd371632135469954fb9a5232dc1858c68a9f3135c2718b04a9ef150439554f59fde0f64758537fa6fe2c6469484e11a6d53ce5718cc109c232e2a78c1a9067553ae75894eb1fdd4dfe9bf8b1509be2c229bfc4ed09ce34928d0c32d058d20be9c0937e84af468412b47d18fa220bc8fe54ef87963feaa76c42b08ad452e00c914aa9d70f3c7fd54e989b647f2a73c6f50801539608982c481a70f541ed90fc819f034c00180cea9c70f8c0358e90a47748ec45d4f379e6e108c79954e1884a3cfa8a5c02101393df6893914b084a3df2a6fc06b078553563368109055901c611f80709b5716846d554218b5250826edc6731bb5220601f88808feb15543fa54d18c324aca15ec595057947262d391c8a96b1aeca68548d8b3e52326ddc0a31b7539262d08e489c77010471d4e33808238ca4bfc5a712fd4f6602193d8a8db192ca3652ff8ed24bfa982c2272609512625394d4a8831734a5a5289a89251028c4d2892311465e1149196a80f16bca0354db80860922a41c041290552062e38ea6a79b01049e649638b4e258aa1ac36328694e062769380a67f03bc99f5323844e4c8a967c229259d4ec62d794da82c30584a404d978a5e365a6f3c0471bcd4e4e35d93b0a6ef1bfc9c945438a864dda55bc22f156d2e3e2a08b8ea9bb08c491648c186ea2302456c237115920663b58818a31b156c8c654db808e0e32a6cc5c50b8e40ea6d1c5a11b45535e1ec84a9071d53562d583d9071d534e283841aa9a3165c2ca91910062533e1dc84c4a99b1dd40a354cb881203c423154c9809616ec1f091b4a6cb1b0c9b254c78b9a173c3ae54c5846e530e3b987bf04894fe62da93f88fab16d43ea48418d560bd222cc56310821162a60c19f0a2952fe1178566a9731c04a5c54bd80e60f02a5dc20503fa0792a5cc19f08f6150c28a54b78c321072a5ac6110b621662a59c5d50785529e3ad87530aba058c262948780de0852a40c25b0609298653084dd09d6283a580c4dd09d62c02530ca0909c22982a3fd47f290251241ea9110a9035104767547fa8fe5104766547fa89243d2a2dc109170151261ed83cf225d510677483cd1db5243e99c82c6921b24344878598a8670874113822313fd27ae4f584d513f150c65948c0302462a9aa09cbd501ce29e2993c33f16652cc619f8b30a313462458b9189099e34c2983c621017a15342a2841aa5d31924074881510261e84421889f260e040a930c6510b31490629d840525d215ac0fd81ff0a2e1d34232519781ce465495748c98ed623228b6c0e90c921162890c0bb0a1e106a74bc76d0dcd397637f82af069a0cdc10282fe9cab147c9574e2b8c92477a6f2c493095612a47158e389ba308749934dc986160c2458b4485890a1604a204dc38cda0aaa68bcfcf1cc6345c2f08dd10bc2370c1e884b51b9e0e942ae8d931b92335413183ee9ba3047c6f24d179ba23f3c6e194031a2d37ae2dd93f09a2f37ac7348d171cc613f47274d179cc615742ad84b5091a345a6e8cdc3074a178472a8d932272373c6e8826307d937463aa85e10e8e1bbc1e8855d1c061b7c6e88ce29cab39541318dce9cab37246e183d1074a15642ae85e107da395472cccd509aa336272ac11f040608440c18dc3074a17841f68dc907a22ba2715cfcf1c55394608593ce9703010c5c04e47803646d2721c4b519a937de000838e9ba312d47314dc98956124c7318fcf1cf5370e2af855d1b9e4a747204d9f8216124ca3f4d9b893e1a4a6c2c04f0b7652026aec043025518b62e285c70bc2390c2248d5d1c8e37446cf848d091e12443168d9b280636126cfc5c70b8a391c6e88dc30bc2390c6cf8d930892357402786df0eaa1d1c377856f0aee15642ad8e491b3637ac6e48e511b0a37dc45488b1108e1f24124800508ee13f4316844303ba153a728c211040616ec8da94a727a22c2a724c04707ae504a723ce432272364a721c2110406047c0c285c50b8e370c0ba87550bc21d1c37786df0ab22c5c2ae8b1109922c2a6e8c55d0abe374494e8e429bef15bc2bb948c9b8715742af8df7253a370a6aec55d0abe3572717d19f0f15367e2ae855f1b3d270e24a84211385387601c805d2741386670c916d1565386626984ed155d384602891b49bd7156c2af843b246936ce6d983889bcb11246b84ddf8452465a6e0c23b0b3a51226ddc1bd01a111262248db89b6730f49304dab87ae30fa224cdab089239d26d7c05d224111266d784491cde36cc21984311cd250cc7124db3807e168ca1894929b5f1124a2d8de49b5711247d6841f007e39bc2d18daf104a38646d54daf807e521c7374dab8ab611242af8615083a027c7d68439295a00fc73785a31c5e396c20f803f01a206f41458e108f33044c09f478187221e640684449889239d4737859d1c9e182421592e31b7239bc73a87810b3a09226d1c3db11751e0601f8db8889311246c987811cde1c8ca4d9139050e368a3c0d1390e4600fc73785a31b5e1e046d54daf9cde168c11b8daf293638747158d9b1bd60de433994b30f7e1ef430782871bbd) (ReplayFast.packedGroup 6 0x6aab07c06b296558361e583d7225d582e2e68654a52f0ec49b24fa79f4e4a5c7ddc4a9091e3eeaa8ad5151a49582625184a12229581e1239605a7821a5ab01c5b907415806298881f90ce207aaffc4211eb157f6293852d1a3d57ee5cf8ba9067e2c82afcc1a52b5957de02280471f0944b68a7912d07aa3b92afac4e309ae346a643c33f190d196e32d95d6aa2b54545848b0f89922c3aa8ac4e12a294afe3b392bf0cbd57cead6928d059e4952a22d4452bad2296157928c8cb7229432d4e95a88a4b5a747ce8f079a3a52a22c8a52b9d4a8605594448af74a842bd4ef1895a125477855f1a3ee09129adca2f0b5e011c9ad500d891e4032af7c5ab202557b616d95cd05a957ae2d385a1202157a62d185a90b5e448aaf3d00908463ffaaf2c04f2b19578e2668cde95db337c2678aec989f0cfc62751d98ece4762aeed0931d8a0f6c85954a78d423a5a6e4c3bf29663724aee850b294d2b061858ac0abc3116c91355df82aa06228b3d167224e124488d5167891e129c8b355dda96637240118488a07b017c02e903ca41b0114258920cab4f19ac34753178d0e569a868c5a904913b2e169872705ad368e76590ef1fd2434401d93171b45576e02f805d207557666638ae509ce33429c0c6a50b792c465889380a3971da48e592daab9314846784c5d99d20c2c62e559189be2d6a627c1911a792d061868c4e94fb29f45a05585ab0a3402aafc223061e575aa79d4f32abe5722ac2cafb09ce33caaa4cb5b09c22a0a53ec30f14f953e62f48660a70353e4ac28cdd099e338a6e4c7530baa5524abe4b178456088c4884ac59b9256441878ac4905f20bc9c08aed160e138c58b55d78ed20dc2aeac5af28a95726ae48adeaba713147af55d186160c3c55f42f38d560bcaae7c7690cbd4af695e865cab9b044c0a04f55879e3d52ae5c23f04d5572626f8adaab8f462465c955f15b523fe187830b11fd196e3b4865aab8b05cc7c855c39a3a135458555c18b8e4cd2ad5c8a525ad559e00e802d048656aaa9fd567160d4e1eaa89386a6e355440b295072a7e4dc2724c4a71c9156fe1bf837d07d956f61bf837d07d12d065a08309151d56466e48c6c98932b4c1848c48aa4f549c16d550f884a429a884c5d52a1d44161ac921a8eb31d6c3ac861b0502564405a82149e8707cc19448c39e8644144618433085e4422addc06304b156e606485271e7956de93f8598ab6b0ec426355b380920382ad8d27f23fe195250dc2230432286aad7d0b30da642daad6c349067156ae0a082d2ab5318f42cc55a7823a1222ad2c53d0e55568e2828a31061e2802ad0d11522660f3c7764b7f86162dfaacfca310a0a0c2c516559d827249caa93c3492a4d566e1a9813905b5558e1579563066d5406a80856caa1b018ca864a4780920272501ca4714060c3c1868a40948f297450b8309148d0ef61de8076a70305a4417938109de139c66c4bcf89aa2f3a5e6c4ed09b62f32accc01d00520382acbc3b500ed509e00b9426959707f4182429f81de0a7a53eca7f061629f255ccacb06162ae2acac9c10612264aac9c69d05660b52ac8c0b92b05563e3b2836cab1b04540a054fda9fa563cac68b14ab1f13b426d8d2eab1b134c587558b980a2fb460388c518054fae33e82c497f32fe46054cbf8ec61d9465f4ac7958e0c2c5704c6f98de4faaac4cca319d20c3c577558782c24e32ac2c4e709b63352a7ccae915d613345784b119622136427784e51a392c46a7c8b0b09962c42ac1c61b050156069b28f5eaaff16ccaa7557d8baa0efa9c1cfab1f6a108c7cf4f5fa7063d7a15ec161057954eeaa3953aaaf70c3c55455798b5246baab7c7650ed233a264ecc9d2ade135c2668c9aaaef16c4aa74c93832606446494bf9966a0cfc5fc556d8eb61d343ac87452ad955d630c8418aae702bc056821481eb005c00c80f4aae301bc1e1556f994a132c65c4c9d997a32742718cb2aadb175c130556b845a04e493c81e7012a023c0cc819b006255a612182d2aacf134c5825565855e3b74ab1c20506054e069c08d2709ca339aab0c0270281557e27684e7196955760c981f8aab7044c9ed55599dee153aaabc5890b1e1952aaac04f027d554e1578336aaa308fc1218300aa9f173430052618ca64982a70c2b7066d437e86f94e121a1553634d939aaa97013c0a05549898612fc0b183c2aa8f0e0c1bf84beaa8b090c1c186870b31550e2ff86eeaa830164043553f85660c0aa9ec2b326153ff67fe83cf1fe954ee8c884c4aa7319ec3535537843e286aa9ac5410a2d54862629521097d54ce9348518aa6342cc84f83cd212554be0858b80a5df1514977552d855e4772a95c165060d54a659a8123185d1ece3d98562aa4f0b2416b55259d263d9c1ed8f449d371f4474d5523aa4633a42728d28aa4713bc2738cda98df0c3c1848c6eaa43057c244551f855e3b72a8ec205060d21060a688408eef1e343bb52098a2e14440d19268886b0e1c297843490331dac9048818aa3749dc92c4feb87b60f547f555199d623fbc1ed9006aa2f171499a551589aa346aa89c047072154463ba8166a35f00e48d7550f876219528bcd1791e5e3c8c2118f24aa1b172c1d7550b8352068424455098912130a8fcc03928960f5402f91f8aa0f05941824d519aa21efaa82c0230139540e77a9123079e)) (q (ReplayFast.packedGroup 6 0x15749a0571fa6720b22193c191064d59fe6378b1883e3012cb3f410587c24f4a07fc0ff03e20412b8ec361029a1edab8dc205066d4ae607492b922d9200e19f92db0322200ab8cc40b2411538638194e0a57b4af495757178d721bbab86d70d1ed55c564d489a700615c4e1319372ae2314141878aaaaceb0434b3a4d63821a358cb3a570f8b46091a933d2671ffd5c3688a843122bd5c2e888843122b55c2630a841aae0f17d42fd8598aa23544410a47f186321fc2a87cf272a1e424ab82c241051d5c0e98b93b905a957be2d095eea7bf10c48044f71891e129c7b840cb807e09249ef80caae035c04b818cfd099e2bfab81c4cd09ce2bdab80caf519de136c67b56ff8b0e15fc30056fd85620bfab7dc09b030d5be68e387bf25595bde01e81b701a151362d4944d25595bd63ba804b299a05140e791daade7088c1138a14ad871a84b6156f18b8e0b7c2f68887233e1fac12c800d05555bbe11d80a30ee55bb69dd8e6e88ef042c24f866b08ed5a8621d96a0a8ab16bc1ec94549aa3028c12bcd510ae215bc12b82749aa309246a887bf0aea471c13a53338b46512c99988b29aa3354412456eb84620612963c525258d5ba607387b8adcf0b440c256e58ba20efab71c67b24b15b863b7853d0ac95b7e2a0840cad8b069cb62569380925a4a40fc81f0a655b7604d83f0adb7477498b91bcadb35adc2cc84110a2d5b5e33c867b29815b560d48709066d5b4e35b91feada30f9cb5583eead9f16ec8b856cd8b760e6ab65c5b30c015afe1c085bb236a0e6c00e96bead4f0e042db96a6ad930f7c1cd56558e8a1d0cb2a56c787624b9c3a98460ad8b068c01856c38eda1baab60c40b0a8218d4223531fa4624c7a59bc4c1097e08343a9846686db2cdc1b656bf880e1662263c46108c61d4c10684c6ad7b081c28c56bb8dfa146269ac46108c61d3469a530d83524c32b5cc62508955ade38087050b315ad62d6849728555ace02991b4ad6300740168140aac30064ab056af8b9e1aec2cc438d8aae154c1c656ad90d214cab55c04d239d5aa63698d0cad4f18542cc56a5807e2282055c5570aa602ac30784029a27155c2a985550aa234ac1d88d12ad471dbc2b2568187f65a0429856a180a20382b4fc6b70dcd5a76011814090db21b4b4dc7c925594b8e30592e2871b20ac413883710360ff4001838cad13155c2a996888a63154c2a88530ad33154c2aa866b08e15a5e0249678ad2b09a46a35693816600c2b48c0af23b6291a947c5530aaa126c33588bd251e11c2b47c5550aa205cc24984f32d0a211c429568d90ae20b2b45c0ad016611921fdc5570aa618241fd54118aae1554a085689814a0ff2b43c1b90a655a162a98555021611cab41c3fd2d034744431567f822a00c2adbc37d072656dab3ec82727a959ee02f83a8acf302cc07056778ce611e20cad1c7015209dc0ca8772aceb19cc155561f8a9a587a200c6090801021e01a8086ace7467c9b656718b4a18aab18c0ef2c6120661158818a0bb1a6434f9260a0b30d9c35c875c9ffb0874325876901ce4eac45191cb0f4207e40d89322872f02f41cb4eb380ea3aca7f5c3570e653ade82c905d07aa3ada757ceaf1fd63ff2759c5dd07853abe7598ead079a3abab37c6bf098959b699c82c2a78716b49e1467f8d0619fc3ae566b8d761d7434184c6acd316e41cf56678432086c50556658cf219dc3ae52b781de4adab31c5b10c01598635a86b30b31597e3b48861241e4eaab2ec64b0cdd596e39695a98c6e56a2b2cc6490cbd4e5e1139396a56b089c07487690c924ad2b2bc51b119159561d891ff041a119a9cbd397020559462f99650aca71bf437c874b1d2e1a7ca9083b7245159462fc9228ac9f1db4395564d8d323a5ab25c4bd00e60f12951c6b709890236240851881170234000808a90df16ac437866d254559263b88564ac8f16d48da56458bba0982abec3bf2afa590e2ec875cac83531c300563fa4aa0792b1ec5b9236945963b8856a892b12542569164ac77089c74a56398c9653e2b1bc22706dd58d61a9813903d54ba6113876925d20dbab19c64b053a1e14a7cc76129f158c6327933d2c2e0a72b17d39702011e9602182490f4a0492b16c269030158ae33d8482ac53174430056278a9252fab12c67d0591588e1df9621878a01bc232561f86b21904399561d80a60e727a1c61d08290bd6408880d0fe620047a182f4ac371a84b0cc3550e65585e42187e69a2f345c73755f9846239463b8856c825f16bc24e8e50825304bc0028128a98708dc02e94c2a5931d9c964553f86fe54fa9c5c0bd289e4e2c01855eba1260f5c85954d7806e535a71dc5a11c75526601b94989c67169c71955e584f257e2af1c5af2bd554f60ee95e4aa0f1bfcad64a1b8442286a65fc761197d21061868840a623193c9885449807651229c9c6bd2a794bbe37e92eea6e71b0ca834ce382be4e4a2a1c7050a8533661a893728fe308f43f8484f8216213a66accd519b2339c2648ce2ab871ca439182daaa7f17542cc525da16a3c9c2189092a31310bc79349eba3124974ae18d2693cb27944f5891693cb54fc48884db13c954fe27684d31219497692e953e99b3335426f95e299ab336466e84d319a932266568c89067e2d8ab0ac6190829584e24e935aac1b583487a83d12221584605c832f0236) (q (ReplayFast.packedGroup 6 0xe041c190d5096a43724d9c9b32eee0dfc1c184c12a8e5df448c81fd0e8626dc2b689fa936f1384bb649b3aefa26cc27684df121526ce49f977d1226139c4ee493faa8e1d0c1bf83832342130247cc37f0706130410683812a8e1d4c23482050e961464bbe9777005e007c27384e113e627644fd930f0a8e050449f89d711f2048c06483f51dfd26be2ff83e6935308740c981c2932f13043a191a09313082c3ae49678d720c023f6c2df0fda59d24a4d19f0a951fb63f687cd0a951fbe0868319055a1fbc92944798aaa154c23c46f1846e00fc05286f0924b0b7413048e7807e3542469c2af06020bfc3a5971a918b47bc1c748b7a4760222307c74b0e821baa2a5c5cb2b750dce37481c58e961cb2012c37d070207140128641088d009601289bb06e600ac00f930f01c100960e29781136e0dcc06089bf1292239c01780250056007c8cb851f0a425c5406f8924838b0dcc06089bf11ce252428d81c5232e26ea1b9c8e706e626ec30788b70a8e152cbba48b78c1e0dcc4dd88e7116e26a4064930f124922de320978c8c1f0dcc4dd81c52f1a1904307837313765e3c4db89a90a4626ba307c37313763d940e2d78f136e154c4df894911ce039c1b1851b0a9624944d7821b032604043dc879b0f3a5e24918885d0f5a26cc92681c5118a054c136833d132e2624452896686e726fc4738949258e146c8cb88e707060dcc4db918d0a825dd21b9c8e7137e08a44a4864b0a364afc30792af23be16747078871246219bc2e3924d0c16217446983732f16107c2a691ed124a1bd445b578b89f625244df88e70a364abc4389231249a09b42b089a90a9e4d2c9a88996aeeb26a40648924a58f26fcbc0978d136e1894bba978a8c1f239c11489bf0ece252432580e711a600bc012802b06e6007c28d92bf255e477c22c887110ea16742e29231107e21748c9924d25da040c051860f085600d48f697150c6215342a08891124a26dc4d7846f258d5e4607382290201465611491950ac55e2e4a4864b2f16239abc4c14b2f115e3e29e9780af1b0df41c0844f118626a291bd2370ac55e2e11492beab7f17fcadf578986fe0e0c2605787a2ae443cbc2c42322795e0e3d08102af030e041c18e7eaeff0abc16a577d86fe0e0cbbdc15b09815de61189164aeef1adcaa357758a3a26ba6efc0c91bbd5dce10281fd03cd5dc61c184dd09ca138c265891313f65ce44f34ed3a23e3b4c1ea90f8aedf1ac498a92eaaedb13b426a976d13c61adc4ed576d89aa551c4ed5451a8a247c408d8148a6f708b49bd576b89d2137465c57698e3a1c443ae5767aece13bc2748ab2aecf30542768aa8aecb13a461657638bb21b0ca064b6d8a3e14b42948b6c9caf10c42128e568c7f176435b940c8c231844309875c8c7318fc31c859894d329ac53384df14d154a6a948ab4aec3438c865842f1e715d7e35c975d8eda1bbabadc1dd297d5d6621190a6aeaf15040a457558ee24bc2ba9cbe9156a0c246054d2f89c234baba8c4a926b55d3e0af9736a717513c1a4938aae9b19ec24455e9816a02dc31155e38ea61d14377441381e2104a7fbd5e92bc63fdc2ce8ff4ae971a6434f8598ae93057c2615747a12a124484e570bae163d9a953d2a70d293e967d284ab22495d162548f8aae8732ac26f8ca688ff0dfc1db815f098611fc2cc57418b4e0e22b9fcfd90da63f72b9ec76f0a8e1592b9dc0d52ac1213e249884e86370c6418d82768827104c232407f873a01fc1cd573982b65cde35b84c2a58f1bd49635735843e14842b157338a5a4afaa95c6c32a555cc62839316ae5f171ca42572d82f2519aa0dc05d283511be02f837b104e1dcc23793d4ad9317748ee8260824f10c40939072ac0b1874286841a9e87513c14183368d1b19fc24444758a1a3d0a093c12708ea3e3c20f961c88eb5814093842b0866107c1e4907d1f1e41e495890392832166c2c0908320fe357c83d84b50b8a1b4c248866b08ea00341d6882d11361a32b02c41f086610ac09396c92c0a0f2483e8f8f20f24ac481c858121063f2436992ad0f8a1f0444d8779237e12446af907aad9358747c75605a0fe0f7c83b44758cd6169425a86d308ea211c454868c88d703240944127885610cc20f96c90036009c8e7857f024e11acb964127883e5b2400d91cf0b6a0e741e496051f9241ec83f81730926049ab64d7312c0a5b247e4907b02e6042c44056c9ae665b24215972eae6710cc83e5731ad9210ac219849320f641f4b97d55d20f15b2620f842b0866163c2c091cf00325b24249972da0fa41e4a69907aad93107c2c091cf0032163cb028079023e10ac21981732e5a41f483f90792d92534c20c907720f62cdc25a818716095cb6b028173083e16041cd83c91f92049e2ce803d28961f1c8d787a70f220324044800d024d581620f972d1d7a107c9fc804d1f9241fc8d385a921064ab43699604ae5b3af402691a70956420ab95c67b2abb141c244445781d208741ae85572bae479c40a955d08ad4f46118815927a15ca635c92f488af204c44f881510861e843b482272cb21924074859d08ae040430480c30c6246b420052d5a5aa03fa3dac14d0f6a2102b93c21b01924ca23f0c64b0fc24932b92c33f25b55c8e1849444a35718c48d59252ae43037c0f4541fa83e22c2b7cc44325614f8eb7c93e2a683) (ReplayFast.packedGroup 6 0x259c4f2495b82b64a8a4a6c94d1201255e2f0826a929b13844d64627847e189a48ac91509c2277a4a5c361048608fc120906b20aa40a419082ed86460bac176922091d714a447549479372240426a89b0928b190c49a494381d24e5a4a0c5291359246e29589ac91f724dc19f899c91bb2394471833f11b5234611592be8fbb089caeb47d78ed2313a12bc257048625043bfc35505a91dce37e872e84af278412b46278bfe09aa13ac52d2581095e313895711ba246c1218241251a25140c88947043a25343b49637102a204c3d8889f04ae252cacc80c9275a0a3c7848f1d037e14bc31289dd27b2197212bc947129a1da4b1b88150f421ec41218241251a25140c8821d11a208fc20f86412e0a030462781bf0a3627749a488fb25ea250c9da80ff01c603940048257006e090c11f824101c6039413a9017209e3f0c08494c284eb090c11a860b04ea1dcc3ee88910efe524c15185a91f8d189e4ab83590c4e1f3632080df2e09189e4a388dd129a1da4b1b88150f42090c66c894506b2234411a823f0482252c4ad970501824ed407f80e301ca002412b86290c4e1dcc3df82491f7e3f0c7e382750fba1f5c3bf87cd13cd1dce1218235047e09048e3919f0ee609d480b904f13cf0a8c12a4257847e09048168fe904ae415a4adc94b129a0d64391828d03d640e4bb0494d928e090c120833d251a251419f894112361a844ad894d09ce23ec4f1c13905a527861aa894093bb048c4a649db848609041a6928c93b3276424784931f2527667cb84a92129275e3b2939693a709642bb82a8939f07744e5c0b326052726bb192f4938f171c2d185ec8fb301143ec49c58d6a177a4d7c04502161f663ec838e933726bc4cd83cb1db526de070930300924e9a4d9d1530ce6420a4d7cecf13370f4c1ec90f492e700ec8e4495589461284246911c929f3ce487181b91f3524fe10f821d0436296a49cc21d0436239249ac76923c524362d5838e921714a446448b78c9622da3fcc7f90f81240e1ed905e91f30cf496848f38ee2550a45bc24f05391dde35c83048b2b00ec45b4591a2fe3caa2c5c74b0e5d160e88f8f4b0852441a236cf7d1ec2442c2158f4e87071ddc044438186aa0b6a1bfc2232bad0df67b88f4486970c2c903402f86920abc169402b849e4ada012c34b26c1007e4d98381004a00ac1bf977913ba160c49c90c7005e0df400f83832f0227bc2368525222e162c25381470d42458a1c0d0c70992134c4f190c709a213241c0802a8b1700941be83831f723e8c24991168b070dfc0158025272223cc01293910b0613242658f3b1391160e012939113ba13441c0cf3b13890dfe015802506fe242c1c0856913b90e064858025099a15a44fd437f8056009447c856913cd00ae01285950b0616442c5837f120624344f3802b272225ca015c903126a16442c585830b2a2434012802f06fa007c1c189db0282048c7dc8fa3091a3e82012c9b3070200ac4aa8025127e0e0601289b30056253c4cd8f3b0701266e4a78f3b1335253e01289b3129e00aa4cdc9b3121600ae015802513cd00ae015837e92e727b427389da805725cc012c0250056007c987854701c125e6ba384a7091e42f23f7c6730fdd25ce6a889ed11e73cec4794919845a078c489c2050309242e26484d313c523e64ed84df13d923ce4ed9771138d0dfe2b085950b0616442c5894f13b61384486402586fa0e0c47c891306fe242c012894f13ba133439187291f4e26dc4b98939027225e2012c8f90992244c28d80248703275c4fd437f92260df41bf88f3070224641f3893f927e27224aac4d10992271248cc8f909a213241be837f07ce2712479c91311f227dc26489e091db1da43304381922623b44aa891906fa0e0422586250bc20df41bf88f301ce24fc4e483e900f2197445187a10206086c77f493faee22772476c5e1123223e428d837d070223b4b5c92bc91db13244764919922623e44e984c9139d244e47c89031e6a266a485c37d06fe0e0c4858913123210ac49f8f4692170dfc1c1890b13b210947b784b51ead267e118899e933723e4481899b0996135cafc89e29337271426695f9139524fe25a8f4092330df41bf8381070627ca489c43108462462485c37d06fe0e0c88d84b521f9240e489893f1206132c485493f899e13644e24913922626bc4cd491986fe0e041c18f51096a3d6a489c4cd09b6242a47cd0c712264334bbe977711f1244e49f90c691f323e448984df12314336bbe890b219a13b44ee50cdaeee278a863c9db0b2a160c2c8858b218e243427384e513da26bc4e350c7a18e279c4ed8f35138e138cafc89eca18f276c2ca85830b22162c27084df09ba24344f689c71e77026cadf4f35813656f277fc9390a9a274a4a7c94f13ba1354485494f8992133c489402593ba13444e2802504562784925887523260df41bf894f11da192c07393a923bd27661bf83810706451425a912a93af13344ee49b7936e275c21289d89aa3279c26f89da933f1dbc2b6499b9232133c4f14973835a0e041c1899f13c6009419f899b1aa225ca4cfc1ad07020e0c26489fb004a0cfc4cf89791aa34c3437f876d0d42153c320872c93e7440c25a90f293b30df41bf8383219a12d486349d786fe0e0c79a84b51e7526fea0e9636937703248cb49af86fa0dfc4d749b786fe))))) (q (q (q (ReplayFast.packedGroup 6 0x192c076893485c3090c12090690632414a076c24305aa1a842c980ec854b24544fa4291805a090c4f142538bc200b412b824305aa0b4c3508139261e27b4a79859326fe03b40dfc64b126903b647f85c9132500b612180ed005a06fc48e82692ace0b54a6e86a1126224cc266893c837f00b448e8243005a095c46d89231276572c03c956705aa026c3508927127a17a4b2f402d84ae00b447a824304824a34471819111ba239449c9725102a1ec41299569023e06fc060828f0c4a4bfa129c8df005b095c01682530436039c1218241251a0d8c11f82912a560a944d089e9032215541778783101a0b82177c243047e2772170d6370eca259c4fe429184ae00b4129821b01ce090c120928d06c608fc14882e10aa6064c15289a1132227f437b876506161aacb1b881505ea07e4175901c85c300b4129821b01da0a54b7089f0852300b412980ed0ede0a4431282e105de27c437e853d0e5e1a844bd42efa5fe095a170c2910c4a095c016825325fe0a34129899105c256e432089d485c3064c2a98253043603b42a3959913aa03244f042a584360a5614a92d685471dbc9954295962e095a148c0ed04820a3cb9e9598805b094c10d825701ce03b43b7824304824a347a389bd05220a34acc85470e661cc49a486f30dfa55444c3802d13821a844b2402d936a154c12b864b06c6165c01687610d564cec91089b102965422148c21b04ae090414786250c82269cb9380c90e721d844f089c104df27bc4c3425384de0cfc1218241251a094c07689bd05220b5435089c10ec20a549cc89a6852b095c120841f2e4e56644f2429184860904946956704a509be1218241251a094c016823f003a09bc77f898484df090c120928d04a6086c12b824304824a344ca89a105aa192c35089a3061627ecaeb425392c20cfc4b240ed84a603b4491824304824a344dc8f51137a095c137828f0182237448d919684df095c32586250c823cd495f425384a603b4195824304824a3412b836311f615447a8876b04de0a3c31286410522248449d831f0c9624749a986a90d565b0c49e429184ae0cfc4d088ef133109be1218241251a03b447d825304ae0304137833f1342258432588dd051a27ec8cb834b0a36586c4d1426f81da090c120928d123a095c49d864b11f6030412988dd051a27ec8cb834b0a36586c49e425384de094c4dc426f84a6261c121823f2a5626c426a92871201094e1298593123d094e1218241251a03b419f8593130903b62c989d101da247c4c3876b04ae090413a898b0c820a3c060930511c103b64e88f510656090c120928d04a62484137899504ae03b4148876b0486090494682751332190414780c12602238a076c24304824a3412b92d104ea0a4c40a899903ea039c07680eb0f621dea137c24304824a3412b864b1341094e4e88f510aa20cac12b8363048608fc1299019064209bc3258295137a4b4440a81f905c24072137c243047e094c80c832b06460c8412b827113a23d442a8836304de0a8c14e8f4f0fce1f940fc82ef0e7d0a8e4e88f5104ae039c15186250c82269c46d973311e90a8e11f8257065603bc7df802904820a3c81685a9054618c4448889923a21f249508a2f204e5a8481142a384821e54147426f848608fc129901905460a9419583230642095c137827113a215441b182410ed64b441498815101a039c07687b110fe1abc192828f205a1ab43cac41f2b311ab611f8fbf0b5227447a8832b046a47b4467877b11ad0c9611f8fbf046a1894320828d1e763c4c01f827511ae1e52149d2d124660a72129c32b04ae09c44e88f510aa20d8c121823505260a441298f571f8e252c3b592d1101a27dc4668191064a107c32088cf10fe41c435685a923d927de96888150486095c7a8855106c627dc0fc494b9ea215444de876712953d5e12b8291052615441b183211e9e0bb27a8c22b043e248a7a7c76b0ece26f24e8c93713a2095c4dc88f113ea039c9da49d184820304147864113a2032447848cd8486090494688cd1332064449548cd848609049468f470ed607d44669301258203242198f3a9e8f26540c88922919b23340c888da919b090c120928d11c51dee11f8fbf0486406411a8241083e1904147902d0182182c2d481bf119a18c40848043112a1dea79dc22b04ae3c7449d4f35924614b44d34f1d8c963a524f0c25701ce0d8c121823f1e263c7417587b891df192cb99432b9e6a0cac4dc893704ae23c44fa924d24665c92195cf3504ae090419588e5124626f4073821b0ece49343f392310f42227408089e1276d0cae12b824104560cac46d893b01ce192c92687e724621e8444e810113c2573a195c257048608fc120833f0322405c82792d1101a48c4400832b0e761bdc14d80e711de09d482888e905be19042a088e126920c0279ac24304824a3412b8921133a265410f88e301ce2684325924d0fce27ec43b87a125a24abc0de81009dff0b4c94381408f0b192c3b3924d0f0a197a6a8c81506d52c5e32589fb9026227c40a87a104ae0904ae789e1264527de172906493e70bc40fc45c986120c2c48b4549845e15248b243298652172419549ef848608fc4b349ed962e26e4112890093cf01049f249e58c4a0a3a4f0c62501820a3a2e4c2710b9127760a582fe8b27090c11f952b0b2e16142c9858d250e) (ReplayFast.packedGroup 6 0x257a27fc3c528fd12e64f988a6896f1bf4a7b446f880a150422643f98ed200b419e825701924c121fbc6b70dd50eb609392e325590bc63b38660846b039c4a041b3805a0cf412b83631312192c49185510ece26440738229046a06ccb1d93b525824b441498433102a203440987a12462227c430924d0c4e00d402e860b0b3a171c1ee86311122225c44991c7233e1e443cb877927c239f404493e50bda064417687b4846b08a407387670aa2192c422883f0fd21e8c438889d249a0a7408181010ac64edc330805d006a10cc305859d07ba18c44488897238e467c3c8879727c239f404493e503225c720d9c989132226ac491822904ae1d9c2a8864b259a45b40d9933f046a4afc27f85010cbd08d612b878507ee0fe41bc80e7046a0bc49578941232e38ac438803500be16742e2885d0c6247b444886f5032a11bc28142f184ae1e1429084ff0a0212e4114825701ce0e943b3855104ae192c1b18243047e0eb433091d51146227435484b7286a48c40a582f105390eb62ce85c507a220e444888971126209c3cb877927ca17b400084d307591e161fc822901ce1d9c325924d2ede1f9c91888770f4222742b1973502064edc33080350b3a51f232fc3a504ae192c1b18243047e51b432f935311461aa425b943502960bc61788307098a263225cc22904ae039c3b385510c960d8c35887b90f364d5c25c923110fe0a7417885f0836726444c489ab259a248c12b87670c9606cc3f388a3249a4edc330859d125e109c21591968a7314b44dd41b384ae26ac11480e70f420404081876710ee158c2a88363259a45b4052842907a620d425c84c903f206cc29c886323a21004a058784906b039c325898b113a48c4926829d281620d48fe498b8c964edc3308401106a4f52497d40b23a246c2491c98f005a262c4918359125d262e0168359126d248e12b899101ce26244c7864b005a0cf44c589230ed258ec9da96370c4a030440a8843259a0fcc215892b0a8e11324c7c98f132300b446fc35511bd263e12b89890c9600b419e823f131e00b41aa8964931f472c3b496370bc220543d0948b10c1262e1ac802c931300b41aa897a930f05540c144818e021204a604985982630542648c108bf301cca4345f38bf217cc2cc49778ece4b724b7c0c9243906a60d487090692554a4b4c22d24aa078a4a6c0f300610d361a6891704f6389c2cc494b81b603543e649478e4e19eca85926c928308a4928493d897e4d9435d82c4927716b4a0f948c82570004006812a92731bf4396464f870e2eea14fc64f053d24ce3a987450dd124c695d94f8924f0d640f547d180a64f122f8c7d10a9517be2f8856f0bdd248601b8bda923f1754b21401f803e4e2a48dc01f2e9518e600f8638922f007cad441f1803e07c248ac01f2e0d244600f96929203007cb2d48ff803e5b6247ec01f2d6d23ee00f96ae91ef007cb6248f5803e4d62478c01f2ca123be00f965291db007cb3048eb803e4c4a474c01f20b9239600f95de91c7007c9c348e1803e4dc215cc01f0571237600f958691b7007cab548d9803e498246bc01f2881235600f938c919f007c98d48cd803e2fea038c01f00e1229600f923e8317007c0c541ed803e07b244cc01f24511fd600f918e82ab007c0aa47cd803e4642018c01f0061166600f85988f6738642824795887a3dea3bdc42b086240c239cc243047e4a1a357c20913111ab611383708c4f192c47645c980ea5b2215ec5970579164e1688f8c88271bf4a9a434b8b5e57ba195c5a329b50ca611596f2864b02ccb5041a382ba5bf2046c1a301190c8e359964c85eb0d3445242ef8ca2104a175c5d51b910b8610f87b2857b1af415e42958b524712148c3610fe909be29795fc84a703ccacb40ed8d665532030d269231900b6076826f005a2394474825311e223ac960402d80c200b4148826f13aa4c3c07689f5258214a44ef4291844e03b414a406184de26f40308229052109be3e6802c80c3095c3258241134e0184147862504a626e44a092be80c3269c12b80e701820a34080879b100209bc31482e100c215442a989b9054626d2170c2e101da00b41219205136a1514151906d128226e2030c2570c9648c4337924d1002235407382e101da0d8c19083230f060184194887f04a61d9c4dc426f84ae192c07381010f3648c4337924d05c203b41b182431c2e41c490c83210ec21e0c4e082eb04dd0b861208243251a0b84060825711c6039c07689a1276a2652170c24304824a3447180ed04ae0a3c31289a10c9658ec4ca42a5a46219ba076c02d261e0a94076825712ee237c4bd822b0c9627ecaeb859312be0c241a588fd0a0a0b844b484dd12dd0a96016930f13720a944d684df09ba27044d282e18136189a152c94d13710a464dc8253a61e00b2076c0ed005a4c3c12b82530c960a444f682e105de0a9447b891713f227ec90385932b290a961708291005a4c3c1218241251a0c942e495d710221fcc17a82a504ad0c96148802d261e0bd42c9898e85eb0bd427688d885eb095c32589fb0dbe481a177c2e1052226e448084ed13810b8612186a105a90a964ce88f112224dbc18c884084a700b49878291054903b6016930f04a6090c120928d05220bbc4d089bd01da0b82177c02d261e094c17789b9120213b44a389c10d6e529a177c25713da)) (q (ReplayFast.packedGroup 6 0x28dc50081231431362644c872a9af705548f24a43948629941858a549ae30c2c2824d65aece14126a7c8f70a29347605f80308a2323f42884cb18b0e0a02637d41504892b1e6378ac72cfd3196658830918c9345e3bb83050b9e1802688c7510a2d13f625a84fd1a1f47444238401001e11ca66fd39d289d316e650830b18b52f8e6028aaf06122f8a61ac7cd098130ceb4684f0906320c42824c29817602dc41c432d865a0cbc1474c278eba0b1211cc23704723f02609c61d0839303630591aa932b02944ca4831906213a426b8c32834b06940d0803097f71bac35982c497b713446024a39809e05f40bf893d147203840e586e696bf02ec20d4b1786120c3c6314af786ce056410a4aed8bfe5d72575cef7262d11a620887052d7a11a230bd27d0c2e112a51cc14b127a013c46780e093fb1dbc29e856a93f708c44fcc15b030927de2d7951293eb0f6c9ad49f38b3e466a4f8d28713df4dcc24349ed804e05124f4c1cb0429057e261925902be05124f1c5ff1d21278605c821493bf0b2c7c649dd8832105c30e851493ab1adc37749d193a205e40b98f7e93a33aa40ba8e988bf316a41234015802a17e248fc015123d270e00a966c8c230054308468d802a1a324e0c01526f526f600a976893730054a8849b5802a5c7a4d8c0152d2126b600a96f4934b0054b35490f802a243a4cec0152c8124f600a95728cff005433f48cd802a5992452c0152af9222600a905890bf0054a664839802a476a3bac015298d1d7600a93388eab00549ba474f802a23323a3c01518191b9e00a922e8baf00542eb4071802a01c22afc0151149157600a91b28ab300543ba44b9802a1d7210ac0150429067e1ac819f0a8a217a1b6c21d067e0db4948448b95be132456e445591da1baa1bbc0150bf20f0a101c00f000a03320f2c7712d3d005610181e5096a398c10181e5002a0f2c7e79139091639ec6f88d930cda267426d920c8407080c737801507ae1d3c6dc935b0029080e101855f29c639020f2c5590aba07944f581e5002a0f2c2ac855d19aa026c10141e584061d1c3aa86ef04ce00541e5837708aa07947348e4f1b9e52b44d691fd1cea35c4413881b1c650dde2ae855f184e0ddc2ae855f0ab2343c68884df1a0911562ac855d08aa12e44f580150796080c2ac855d0dce026c66f46e78ab215743a786e7230d1d3e00a8385134a123c49e46e78452080c03c81e50aba34743b19236897315642ae8377186628e425c8c348c5b1384619455ba3de0e221bbc7552d85005610181e51cd2389402688891c4a0794734855b086e005473d8e751c9e1694304862d06ee398a316c0151c4a39ec101949d1c8212d424896ed002a39ec3a3855d0eaa178436986e71a390dde101949d1c820ddc89c848b1b2620e46f893bb047a39bc316920b1d49156e712820327f21d1c00a87550dce39bc73d86d30a0a079473485590ab6153c1ab874e932b4ab401f93ec906330542698c128973080c03c81e501d22502224c4d11a39018e2e587bc802b38947e78e6304065274720820303ca39a49dd9403009a16ec1d191b51ae21124085837b007a345c11c83c91246018c41880150f5202946cf8dfa8407080c6a742118cd612e2101ce0302f2084410181890ab215743aa89eb2d8626524d6c1e51cd2156c2af94aa9357137c2668c32934f30b42698c28934b37944d28e391b3a123c89c8e80934b379425384911b2a36224d1caed134313242708aea933b16ac94149998bee16624cac5590aba2ab44c9cab309922aba3a7c74f0e8e1cb24c8c5890d4d263e21895d4931b123c4c5c3d926b5262601c948e92f7012c0a3497585be59d24b5c5d1078d259625a892328724f1a4a4c9490f7d257e025813e924712d48fe48bdad3620c2105c6950af249120f2c95f03ca082c4b285590aba27ac04d88bc83cb257c0f286a11245259610885590aba080c0c489ea8417257c10585591b1925865b78b6b09a62dca4afc48d03ca24f67e78e6283cb1d1c3a7851b0e5619040f24923841615642ad891d985a30ac2908b2e91bf010c99a48bd8ab2157466a84e910c7135c68c48398cca19ac33692751be5082e1ac81e50a36080c105972083cb146c3a787470ab6157c45e87310e5e3dec41c8fcf03ca218a45ec3591071225eb888bfe83cb080c105940129120792449d23915ee138467748639c9e398c4e18e249073218c2ad88391123224429595c891232d7c28e8b5a90c7218c72784211c4a22444318e4f085250046b848639f5a218a280c05f0a0122464318e75084e393a431c55b0abe48d4a1288631c6a10cc6b24863885a10bc6bd48398ab2156c41c8b6f16c2148c5bc48398ab2156c6cb826f19e520d61ce839b002e15f41e147b581d24cda3c2c7530e8a194c32886a30dd51bd631a863b11d91a8e351869b0b31197e32f8a9b09da2f2a32fc4df09c22a82281cd870226460c16797290289140625a8173021613cc4298827108e50ea25cc5af008e126c953446f8b5612b4216877d11790fe616482c5059a3bda183c93d02be13020a5c02d0296237a0d9c7bf21a1052e016835504ae039c0d9802d067a0d641a78965123a2584113897b0c961da496d83f9102a203440b896b246219043378289029611bc4ba414b8dee095c1b18243047e154c0cb887f03f212e4354814b060e) (q (ReplayFast.packedGroup 6 0x45c8ed50358eae1d24377418b8e16175c0c54f258ee25c5a2c8d17f0b2240d42108f24961f2c3ca8a537ba9a6163caae53758c3a106a9b8cfef27be3c3a96ed2dd27614d86aab88cc8c3b186430e4e599cb22ba29accc13296e22229a9c437234d4d068a184251ed5271e3e08779138d4cfe7a2842922014cee3878e028e27157c389802c92bf04544af462d899e18b23acc46308c207fc1068758934b0d9c35c86108cc7198c4d24e0d9ac210c47065035a2fe3c8a374c63d0dd140c6818903508523c5299cc76d0dd14cde3b6872e9e830d9c7a050e391ea34727d8d0e31eca06dc7d8532baa4227aa8a2c63d22894c9e59f8b47150e2dc44d88b20a6371d84b9353138a8a07aa986c32f260351d416452f986aa3902697c6b911a9185e2c3857f0b1e185a587cd2f161e2c52697c4cf1a5d4b8e1cb96d5289d1a263a9874d0d12236296ed1ef29513ae62258eb908a1033e2d180cea28b1db48a252d1848204749fd82790061400610081e29fe723642334fed8e961d342ef4f0d9e1a3fb47f984291e153fb621084251e213c367868fed085e4002963c1fd03c54aee1e9972c935f12744d749b1844626c211dc0ad047547162d4949287f319f41fc48ef91e223ba437c4b110dd238636188e08e071c0c8e244698ca211a2953c15d25f14a8e023938ea54310fc4e7408d8e020232941c507086e15fc20d802724eb160424452678132024c7fec14b0061175e12785d6937f086c4df46f186ba3ff21bcc3790de126c63259722847700844d8419584760652468c64911a14986116963e8573090c15c48d5aaa2235246fc5c711bd494615982d29c9f107c727523faeb242d215fc1a1057d48ee31090dd003d48e611692811af548deba18caea467424c7ca84b1216d268626e89a0a45f0c0caa887f4a033406411f82fea27b44f47b28425221d48a67e9935b2125487617f830504863a62475d55111d548365ef8d7117fd482e1e9908e9cf742d4849842d21612b165628e7aa3db3024559830917cd478e1aa8e24a153108c85442bf805a0afc19c51db82360852835d06b2095471615b8334a367134c679486390c6349a8d8d0930796427a8d5c42b21512fde604932717ed468615a8332a3375dac65284df19350afe13d82bf066d464689e9005221e3d942129406a31f163c30f905509714626a2794e124f945963e684c2932b10ac4ca4cd381720a02580c56119aa112626e84e908912b9e5808ae709c2334a8b1c6b72eb932ee65d84b8a28b23b4374870b097144e605d8416a25723344be511d8e9a1cc288dc135027a00c288bd0e71e7210c48654f718e963dc2885c13b026600c2883cec707a6435a87fd0d70796432a87cd3ef0491175e6e585d6a1ef0f547584e81876e0ee474050f391ee144a688c2091a2143c610280bf0fe926e647a89b8984f0ce40d08c270669437647b8b5ea1ab0abc9854b6d912233fc679852516c122465b688908a4f149c2908ccca19b0f5c73549a5934a59bc2cc50c98d7e177a863d2671e1d42568c490b0a11b00b448d872ca0e3013c42f407380e6056c1e34399873233da836cffb07a63ac2835d03308464102834c155006215640c25065a9de3fba82fc66d201541668048f0f08563ffa79bd0591e6d41762dd839ea0b310ac86449399272153a82bcccd2582326282ac5cf0d89414e03b88f4810302042a5504fa09e2bc455e830b15a9414634282d4a09f51dc184830f18bd40b6b378260a04f1414bb28c10a047510c58b95d115ad2c5e58b943ea0333a641814e879d324c2a626ce871899405e029963c9f9f06441704ce389da30b223fd4b508fe338a7e1ca9f179a2f527d6c8cd0d4d3e862d9870f13392e4e1858b929f2f05c40974f938ea61d143754f7f8d8623727bec7030e0e24527b8c62311f53dbe77583d922253d861ec90929eaf1d2c7ab4f5da1261b5488a4f5b8eae083cae94f578c463a62384c70929e13d5635a82609ea310242324f4f802a0f12745d45d05891c5638a8e8a9e8f168c3d24f419d3212e2747c89319e53a367468e8f07b63d5279dc58924d13cd63b688889d1b3d047a583d51d190c1e90083068c27184c381859899774d0435f8598945b28c450083091459122e2458adb1966135465a448b891613842678cba9e270f6c1ea90f721fe125c87c4eff94b229cc1858a449cf7314c73d8cc09dbf312c652938515a908961128a069d7f1b7c7b94e879eba05d47434ebb9e5e3c942138f2a9d73141ca2c4e8b8e4212e2626cf5d1d152c5e58b830d18993ade65b8b09061231a274ec91f07853a6636086bd0b313a0647e88f70a2d187630e84b88e3f1d843b18ce482cf08549a081668523064c14847138e261c7c25c4e7b861a2b7a71cc1791c71398e73186df0dae43c273ac22d03c539be5cc8309154139a686590e5079a435a069d50301a63b5c1e68ede92073adc73489031d7139a61e683cf1d751ba647686e89cc7423436990889c9f18cc90b4e419c4a1d2ca534e3982ea3a7271ad5c51d7d38ceb5d854e9c4b1a8470cc76d0e59385e10381ff03cd380e3a587410dd137ee0ec81d1042937ce15a8030857f0afc2cc4df1a1ae3b1c1e790ca9bcb23b42af4dcf856e0b526e4c717119936e67f383db1d553676aab88d68ebb1d742cc4d978bae09826cac8f50429364e08980309b1b) (ReplayFast.packedGroup 6 0x334e0f4926319a558ee742954aac431b4c34755ffab8a4f7a8d9ccf7236633baafec0d501b600c2aefc0d501b6577aaf7c70b0e2e1a743084071849e372c03855df845a233c4c34bef8e2e22469b086a68a472fbc5fe833f165509be448852304dd574610381ff03c5572eae583d707ba3b3aae5d11107b23ba2ae4c64b110956e6adc84b8929b03c44a653c1a7821a42adfc06d08cd1e5622d87949e67236468e4f099e124d6c799458b8e86162a2bdc57b1ef534c627184cb1a6134761dd90c88c23175c48b445faad6130a046c611051600b4143828d0c7a19044de95bf0a9e117c22d88d9076a023447b8d1cab8b075c0e78214ab7f1c444de891f0ca956f6acb91bc93db00644f655bba22a402c9a095d4ab73175c32a4a598b9e26f2527c8c92335287e52c8a1f067e293aad4ce2126b636d2148cb5b1772299c6788c6119de599c0738290ab332d6c67a8ca719ee32143b0836cab2b02fc3e6516b8b5a2e441244c95992a330419f8b7aa2c30dd41bd910ca2b328dc6018b8b185e089cadc4ce399c62ab2892c4a722b1434e2828b2f146e2e2c617931b18352abe26684e7155d1a0e8698682a23356547f14ef1805a18f444c872e892f0d2c2d685a32249125624a849692ab2554ad64497a232125c8924c37a2d6447c24d9160983b3bc476884971db1147e615851f18352db66168b2f0a5a190460d451d986e307428e8c1e84df22441378b6ca1a7128425190d2aa1708b4acc50ed82b6130c867c7432b513f968de89ea9d933b247f2898b219d0cce77b931706651a0e87684a7219d0cd619a85290a5619045964335966614bc3208c1e86670cd419986832a1556e63259444a28f447c7b98425228d148e5b685230a5e2de2ad6d14d22b2126c88755a98e961d4c65d4c378a52148c61b5597ab2e4c5aaccc1eb24c63602431c86319a9565e77b91f0ab2b5754865558786c65ba2ac2c0c901fd55f63ee80c925a92dae5b58b72a67f4cfc7f747efa0b641cc88087ef221955ee00796f6aae70104787556b8e961d4c3ab8cba96bf18545af48638892218a575caeb27f53e067f28f8103723c22ab4c41f2e12153c89e4a53817a0cc41404a2394a60cfc5115567855e43543a58334990f32ac6438b60aa2b54544b4451991fa1462a5cc1df2509316e62d8ce696772cec1858b56996b32d4633830b1a4d414e82981e88a87150ca5c8598aabb1414604830b17cd4fbe2828c0306162f823a3c74724164fbaa9fd53f2a55555e11887d2aaa722643964377802a08541bb80f10061553600a8215016a00c2aa3cc5719320c2c668552b86a654aaaa1c15500ed54fe09c9514aa6b3a6497a552b827225a2a8ac0db01aa055493949e1816a27825eec50517ba0c2c5fe53ef8e8e4fbaa89c62f23ea17e2a88cf9b1fc6432c09790e098831824972490f8226243a186c30d1881259e33e89669da7034c746843308623b4aa84ceed09363b92a81d151093a3ed2a7cc4e509c62bfaa78cc6b061232e2829d17520a553be16f8f1e877b058c1de5051a196436c21190e6969741447614b3997fa55ec28243bd81e60ef253eca7d167229fc1868b4aa9c7112c81149b5936a0b4a878c20d21e1534e05b8214a95752aca66d4cd085e10c485f54cd9e5e10b479550a98a0a30241878ab2a1235334848842d2151533684d90bf084242aa754c03b008e3aa2a63d093298757547e954bda12e57547eb43998732561427084df15fd37ceaf28df3066952d616493fb2e9123ae06d80d511d5424684b8427212152b649e80e0a957426c84b84331e4552760709178a3132d6c653833f1909461e8e7801b0d1919fe33f848294eb461c8c48a75099a29e2a37c27b2b59482e13d85989d870b54a3782da9cb33b0c9058ec080e304d403849a393463962a47d6212dc952365918ba1067e2eaa8c4c4df099229da4d5c2832311269e28289ab134d522e2198f26a90f141426f84e7156548fe91f9092a8fb10ac85354779d8a1fe60b98f94862b0c543fc824896d7136c5b554159d665052331c15b1976198c3a996e32a7d51d629592c0a8bb14ac967544380a62392a20c019028d50fe100820f0311495e0ff9256a8770ee403b543989721dd432a49a7934e1412a12c7750b31507674c8304a82b4dcc1df94bd0bb20c129f7d32d0b314fb626189ea8d8b12e448f86c4a7bf005cb4e53d99d320c029e3d37313d5187e30d861f0ab94ed64f793fa9c4b38943a596c2865f45fc16441ab865e06aa9d4c0532c8d1a5e2658b068d231a5c2b98690a74f07f493f539d955e132455653918dc6157a761c3d907963b0a84ad0952125118646c8460991b2dbc65a833f19194e2e65f8d369827380c8f14af395e60324542450d88a2112c2868c128e131c2414196d4a67f0f5c80344b5896a17c2536ca6d141e136c539513da27a45169c5933ea0533f8c46f9028997b443caea90049967323497d8d1e84df09bc5b74add95ba32cc26684db15b532ce57184cf19712b7665e8add09ce32ca82fc4ab22a53a3e82f8fc89127224c7474fa38c6e451257dcff909223fc2449c89319f2133c57d4efd9f463d240dd8efc9f4706f40db8fa2a71f4d6c787842f20094e3638b870b1e814e2e21795fea70f0ecc2038598a58f0814963538591ee1462955c02d03b65ac27abc7531ead476e02292aaa2ff)))) (q (q (ReplayFast.packedGroup 6 0x524b844d33a61e460493f89ea8b073c342c8935b0b0640c436f89c697df190481a8c650b6e0a340a587230c6e1c2c38b8bef04ca09a47a8867d27b234cc8789263287e198c4d34d338e2e1c2c2db86250296438c9f78aa32b3e498ca1f86632aba372429482290c864afc26f84c91a65438e391909497df319481a87170e46438c135809b17de43c62b2839897df052c632903521c609ac04c809b0c6e1c8c2db828d050e2fbc8788aa30b212fbe632903521c609ac04d86370b6e45643ad8bef08b60f9a8acc5b702964e3455187230b6e189435391590cf637248c28e06a06b052c2ff90352bc63e8a447c5a3111e17b24e3c9c72e1d4c363fd8312a61717fc37652fd84ca438e13183f08bbf07ac8ba813521c515ee2db90f10d3a16dc9b981a30bbe51ec2bd52bd82864784985956ca53f408ca63529b85b6014caf64c6598ca44242ff8e03266d31963918c650bfe052c374c6370e3a1ba2632c72322112d065a08c648a03124c28051ff847e57ba68ec0b92619194e3298d1c94a7188452947078e0e51ba6c9c2431b250bb61af82ec9dbf413c76f447f8b0211fa8c7c21b25f90eb62d483ac803f090400f4f718ea63dc27d0c61b231d276e38d8fa0869b276c1a64901805a2402846c76d211946363cf89768c8f191432387bca2f709aca1783ee9ea316c44cc43b5876a3d428a2c89b0d2143c6878941ca2131904030508781be552a5a0c30f168139be7378bac876b0ed4b294fb1840a0834aca4efb9e4206f40dd8efa9f233d441e34c6f807e31ba4a7c94f1f613c867c8908703723c82806c0dd00a93dee87883029e93129c80649c182ea05e4750494982e23b1a471c2c50586046c93247738ede14f43b9451f96be534cb84451d8a3a147c616408d9b0253940ac89c080c33d24046959b011a4c3c03048e18a9643d20b3c949048d01867a482d5011a0a1c9a8828d23fe522409e83c90c4a052c03092ef2e06059c33282b32b7623848118ac514062b1c8639145257a16b436a8b9082cf18f431b89171d861b0487888e280c302347a482d5050e4d44146863d0c6e47fc09a814b00c21a04343918d1ef6059c8c089b9ab6a27aa0b3cf4905aa052c04691ff026a18dc31e828726a201841598687231a5c240108f7b0d021be40eb871d0296059c107845f13d5059e0a5813d026a25348bd8167221226e2470c9792451018676185df11c201847bd51ff85b63d22548ca910a09434e04b8f77812200c27b6c7432ad53d26046930f011a377c116809b1e4748b44d34ddf8a0a521c6714d3fa4e22dcc65c8d2704ea33da60eca6f2b5d2cfe2968dde94df1b5c36f915c8bbf3a642cc88d90bee09741d985de8c2708a4a9b42918c260ce2046c291011a1894282931b09be434a502cf5d2221206659f8b7306162d1a3e7cc1d0f9d14461328211a53e0982046c2db29120a34143808d05220b6c16a8113023e0f24af6966f00964a6c5758d3f12f208441f88aeb0c7a18940a585e10bee245c15b86811032146c13785110a2a15ec10291ff13d52066acc8819140a032453742119e0e3cc479182111e5134fe14882d5050e59bc575828d079234fc38e8ac5204629f4557852d1e223d247bb82111ed9023631e863705b60b54089814b013604ec046928b82b23b2674c88e2811b0a44927828724ca50fc16a83c90c4a3b0c94d8aeb0d02496404689550a2a09bc76492712516425c9ad8fd6a51732d477f84d30dbe4af468d408d8e3a02341f44d97858a0afc1614aaf9406032453e475d84ca4dca148c99f155e4a2c16a82a105b6044c14682870c7a18dc3b783c9029659bcaf694892ac24f7c94d8aeb00961cbc4bc853d2e120a44ad48d9704d617dc6ce875c8523543c1f483b105214a2e557876f1a7f0b5416d8113023e1894b3795ed29124f7c8118a0314fa2b1c94d804b043603243978d3f0a36365c13585e10cba228c3d887a1251556c60648b2e955f1dbc96186250c6e18f4b3585050ede18940a59159155e55ac3b785650ada1c440fe82012b6212e2aded5bd23b959be0a582db2bda564c02589172cdb17dc12e826aacd7225cad18505156a1d84b33972715232e0c1878a90accf2ca41878a7a956b302c1878ab4accb0facb30d42f04d5442688484be818b03147724b8795562f7c5ff8b8713623082aacc21b0192486267cc4df099a33e29bcd3792ab1596e23284630ca60f12aa1c7671985541646c846497eb3e6c24990e0932f265c25f403d807a010c787494faa86253a598cbf5166230127fcc6bb02bd288e5118a5c9feb045461a4497803654121a5c49706963fe42cf8ff49b6716846d95653929a119ab28caaf0a09593647b8518ac8f5584ac691649ea300c44a68f509f8709e415a9266966b3f0c59a56438cda2e465c88246ac8307fc2b64fc396362ca453d89b1164d38f67108e3d1a952f3e7cf8fb307b63a825e6c76f13fa1bf4100877491f723ec9b14b6b96d62a1a508c4cd14212a767e18bcd153a2a825e6cfc3179a2f3a3acd44f0eb1550e0dd81bd1e015476385871713392dbe74c82bb2a3a49b25b6d543006129be5b984ed16dd281658392bd1611206640c8a6f09da29ca40cca1513fe2814503833f10310cd619a8b6cac7f192c5c649b9827a26e254ec4d309da2a7298dc505171a2ccc61d8c1f263628ea931c7230ad1) (ReplayFast.packedGroup 6 0x404175d20f0c4d065e1cf94f305d633dc6488d2314e62f2c0cb8d290f0e349a175c30f05d50e7e5848a0f1536465c58342eb997e1b8445c881729e608e6194837083d34c3c0f4876d00aa0d642d9802d0bea2264398854d047207640ee80c127fe441437186a10d3209a40b5855d11d20baca90899b130908e60f4876d00aa0d642d9802d0bea2264398854d27fe018c301828f0c3e4c1c6b68e711b6a485c97241e99ef216cc1ac81e90472460449386010ba2173c98781392ba508e62d986010ba255fcb7f802d261e50947bc820902723d6a0f4d57f2dfe16cc1ac802d0182037c3ea81e903ba05aca1241e981be1f542d986010ba2174c2e7805506b209a447581e911b63de20f4c99b209e39eca63405586b200b431e863700aa1c8c38b870b0af6018cb319577133a173c3578201051a07a2031c699122901561ac857b04e2018c06d826900aa04f411c42718c824bca11cc06301b64c3c1ac857b0c7a08e4493813704e235c430042718bea359211cc26900c6036c32083590af618dc31e802d0e221c749ff8055026e08e42e685f50eea3d04a3242398af61c7431b863d005a115430040639c320d6431e85f51ae200b431b88ed0c8215ec1cf828d0d8e24543328e2b137a1db494a81ad1cee3674229826904ca0a1c11c8063222a4c9c7f7406386ea22bc7768f6b2016418c826805d145e16bc47380a30f7e1f14637880926820d143ca827100c644ca457c5ab17221a3c7e08f0f1f8a22a445780410146209c3cb80d1218e1e54a7594a91ff539de8748fe3219616ac5c84e2b9c4235b473b804122d636d270cc3590af64c3c70c82db027220ba70cc3590c8215ec1cf96630b9e527cabb828d0c6e18f40168e190a8a1c4438e89bd1e8238841048dff24ee52449f74e198c820d642bd839f2cc617442e986370c7a18940169181283a09a4829822d170e2a8c84a41c58e860712610c02d1c31306660484c9180928d66108c1f183238ac51a420984124002a12c7190e1a2334a12548981be036c8e754878eca1b8207dc22701f551be7e884231fb5334e0f5828f19a60a0411689eca1f316a487c541795ea331c2778cf69b13161c2bf8a3f1b114f9601f941723d50a5614a91c4a74f4f949a39492a02719249d34ff1809606127c1d73f0dbe1b5c8094a8f9f0612a45474f839fe2124c7c153c1ada20e6a913d2272781511646789ea87eb0fd43cd883f2599510e1fa92cca87b146cb2454398d7223ca9e0c3b12caa590423353a781d20884187955f2743511440a87a1108653b4080522787621d143a995008a1b1434225922709714e36aa883010cfa166272bc61d287138664788e189bab01046ea93309ad356ac3134d559cae35546b453278b5a2e4298dd3c1115949fe7eb9407212d06ce8cf81b29ac335842178e0697bf0c245ef5263a2264404213910ea41310b4bc25185884644a285cd185212e123c85c511d8e8a447277ed3c91df934c60c38231288533562d88de52cc5218e16591a28893218c66a84491a6145fe01c93a0a2d3077ca5f49ef93de2baa8acc54d03d53c4ea1795bf04c11f3e7cf952f22190eee1dd84c486c30d841ae8c4a892b1f3c7898494a28f086c06481c0a277109481b511f8a9a1cca878d3112c2e4baa871ccf709de2bd21cfc5b5073d437e8a884232275111622284430e653a2e2be85811d1517562ea95e0a1bb1adc74b50578b8e096281ac27d051d40c62718504a02b1d143a6872ca0231bfc7a4c76f0e592bee7a48afa9f63247c1e24f8789223b427bcd49f12f932c6016926d1962554a7b9d5e71fdd3d462a79569118d1ba639186e89e7b5e1c65e4c9b98c233dc1858ca698b3326c62c830b19b93cde11f807500611c4e2dd96b2852300b414846558caa1c4a4c8c57d13213c4637e92089ae300b444c933698731d2461c4ccbab964f244cd4be99ae22fa2293d057169a149c6654f0d9e6e437a3bec5ab0ef93c267848f4b1ef210b47b94f099e12448c21791689e1310cc218911e81730d9c57b917f01713bf6771826a9d7f06ac80885a5202506ae2d1859f0b3a405205cc0b903552f6e5ed8bfc9d0f1d4439642258652089256cc32915b2088452d4ad98652089456f4307a6ca0c1a230c3b108c10896114822494ff50cc53f4ac195822b62108d43d042137ce145857a8c231c5c38586370b6e3a1ca9a867d0c2137262eb8260857f009c15f82809b571b7c6d54a8f891e3e1a544ca8b15122a3a699cc1d0a093196b338504986f5cec8f94495892a30da5c0c6371bc90ece1d98ff28933042c24c8b8097df3ec426046dd89be13345ba457b8c8215ea2dcd4d90b231b7c447457b8af616e42c883e104d25b422c8c57b029616442ef806120720b4c33e863723fe3d4413545df8d424c2a2c8c57b0b720a1c81a80610e4618dc38b9039030e052c35381ed239e162433d867d002e1644130826b07be12fc2b289ea8b2356f480c81fd0b0715ac4f5457b8c822fbc81a8c65051a0a1c0a587230c6e1c2c38b91ff0d3a245c7a8826b0126026c04c8df30af6160c1cc9701274e15aa2c1c5bf0792052c36e85df1e1a16442c18a7d155e14bc8a38ebf111d1b760a590dd212a18941e48a03158e37246999327155e3c2493895fb0dba5c9a6e4c3c91a6629f4557852f1e223cf46e48efd2ea23c0a6e4d5612b1a)) (q (ReplayFast.packedGroup 6 0x1cc987925d0731189e175813d00aa0d6498781c51d2e377a2bdc0a512c64d1c998429fadb627aa0f6c2eb027a01541ac829f15461db41b9829f05d62a8c3b6813d06b207b437d87310a9a1474175829f06b22a8c34c869f03da161c37d8d9719b21db409e87310a3644149878073005a47b41129753249621d48c9887110ba28b42bd83f3242e030414291970d62188c46c8b888af715ec5f692fb180d15ee2bd92fb0b9b2f641848aa48af72f941848ab08a3b2ffc5ef8aaa83db0bac14f8aa300aa0d6434f802d03da5d7214fc0552ebe0bac1ac930f21520e7c41789eb09be138494b95bd26e64d945818aa104da093c1d2829f2c2e4c421cfcaad0a0a0c3c60142eb873e15141758055027a4be40398359261e0b4c98b851d105e3fdc0d683c91fde400c7c2810b093a476a28ec35900aa04f41cf854505d60b4c0398ff7035a147498b87cf221a124c7cf451d80aa04f497c930f105e0d641cf854505d60b4c98b83c926b65d442478fae873f0bac1ac82d3124e036c01680d5027a4d2446e805525f24c3c1428aeb22ca27aa175c055027a0d64016813505d630e41cf80d500e2074c0e5874f04d50e7e09e82eb1fd60b3c66c835900aa4be4039930f051e513c22788c307310bae0ee813d06b20bac09e81dd261e015403992f90a9a0e7a175d307051d0b661e494c68413253496f418b87e220ba09ec05506b200b4146818b027a07ac39186e91a6504f60c5813d1be6075e24b8c3083174c3c6f980550c6e18f41ac802d03161a84417418ba67220ba0b2d5c303d504f61ac802d00aa18f431b826b027a4c3c6f9882e827b1db40c5933880e701cc087cdf304e101ce039810f0b765222087c07306b2043c10481eb0e32456414785bb239e00640b2802d2ba25b34983813d2626006cba6804d002e1c3496381d7123e0f1c2cc91bd2e6e09ec164857a83af01541f741658cfa233466c9582827b16ec23288d92b0619f466c410f80e60d6481c805301be15348ba807719b21134a27828e80ef19f4167808d273d01ce1ac87332c3e04f4958857f00a6073c0eb8077051e01540168073042602d48c58cd90226364c3a7806d80da09aa039c3590e66587c09e92b10afa587403b828f260e405402a846505b2043c0be807307dd043e09e835905b2043cb0f8077051e0154958858100a60714016930f028a529c16a89eb0f9a059413c94b485b31cccae291771d0d07a650a8adf153e4dbc58a413d827a015460e413d86b2405403b95d10e66587c147930708ca4b1c0e2921300aa4c3c0f4813d106a0f8474b927327d907a698b82d91d2e141209ec359038a484c09e41d9835616a48ad413dac3e01549878e970a0a04f42c093c0827b566c995407780ee0d6439981dd038a484c02a802d261e3a5c4f5894b09864c5c16c8dde80ef0d6439981dd2c3e4c6401680db01aa076404d898680ab0d6402a80770e6604f40ec81dd01aa036c01682eb03d20d6402a8077032e4c3c6ef41e986b2015403b8733027a077416d413d86b2015403b81970e66587c987828f260e04f4acd82db28320e7a0cbc02d0eda17d42fd9552827b01541ac8077027a1ccc1479307258e587c9878197242e4fe49398dde832f01541ac8077202a04f4ae88733051e4c1c232961f261e146c0cb413d86b2015403b8733051e4c1cb0f802d261e506409e80b503d203cc467839fa42e0e620f4c7332832146c90b81978bc228d209ec35900aa01dc399961f28320a3c983851b202a17849878465242e28d203bc35903d2015409e81972302249c9a480770bfe0994182918319b228fc669413d86b201540cb828f00ee07a42ff85b30d4e28fc33e8cd9280a07a42d980770e32065c1ac802d0bee226402a930f0bfe16cc51f85f7051e09a415f813d03ae3c8c0a2413d8d4e19dc33d92c7041225a44dc889080ef065c2d98359005a07a42fb85ff00aa4c3c34e828f0b3209a4132927d2a7e4bbc03b854d0e324f1c016953f051e186c13d827d073e3e8428e801b027a26d228ec02d234e1f3428e95d107924b7c727929e8a3b075c93b81cf026a5534260439f805a54fc1e48209283238846aa929e80ef065c02a8359005a09a4a9f81e90bee16cc34e828f0b3209f413285ff261e249c8ba9181026a04f40188077077227aa0cbc35900aa065c9a4826511d60e7c2d981e901be17fc987851d0b1e5b5c34e9489242a2a8c84883988a3b0d642d9802d03d217dc2cc851d261e0d64016805503d2065c9a4839f0b9a17fc4f545cd81aa036c2ff894b147e04d4a6780308a3b0d6428e81e90bfe15ee1698a3e8a3b09941cf805506b2065c88e934901aa037c2d9802d03d217dc44c85ff261e19f42cc828526a2188c47594af05924fecbb98199137227721cfc5b306b207a402a81970bfe4c3c46d94890d4e28fcb6b80df242a236c1e4851d1e79065e06a80db06b200b40ee81d9032e0bae0aa962c832f0a149a882650a8a146c06f80c103d217fc34585e1261e065c354873d11d6173419482eb0af60e7c69491df14e50bae2e6873d0d564dfc31382eb18cd189e8ef84df1489173639e85cd0d56290462991df18a9173652e8cc323be33020cbd30f032e53cc987857b09be0bae2738a15153e2c5417593228af74c3c194839f09c22b4c57f8b131632285c9a58aa0873f34dca098a7917aa) (q (ReplayFast.packedGroup 6 0x475c3ad8fb30956010c8ae824d0f8a226c60e86908eb745740ee875b229e12446b28ee9147258ea6b2d15d229e19ac01c8c1d27851d6e8ae953d0eb649dc0b48a390a1247cc7748c1d216657941aa87db1d861f1416e930c89f315840ba84f88bcb16a42f24d55a27e109c8aa45458a8a4c5a69bc4912855349e1e58e42936f056c49e89b6935f0f640b989ae9a4705c40924477aac203821ffc47707fe2142427c7c511361f1c021866b109e196a5f8cbf11ecd11fe2c7847e93bb1a844ee4989805a262211ec37b0479347630d960a8e7b00ec39e4ae58e724a2a046c139011928e61098a388a030f4c280423b842608ea3eac76f15c9059632081648d7f01343ea43bb8d7e0eea56cc1a12341089656c85610449046e08d8d1c93d3074c10989e88c2708ac30942ed86420bb2688c5b32721334e120923a96df55447bd45978b2e2dba662d6b12c8d330e21895028e8f00b43a34c2786ca309a660c5bb1f5911fe2cb847e996716b4b21459f8b3e588262bcef10e652ebe2e8948e96bf00b4aa94ae58dfa56924eec35513b9297e3b886ef1e4a3d524d8c0e7019206448c7499980a64662468c5fd1331086610c821b043a281a45ad00721ee3fea381cefb1e423cac0db8f9882cb37cc607828d0c7a0e6c0b28c99199e297c3b4862519661c0cb1b8813113e4edc5d7416586aa074409c81648e072ebc1438355005a18f43128b4d116a06f438195071dee0bd41038b5f2a0a315c64c8ccf198a531c46889b12a8e3334afc8ae4996732646678a5f044e1da43129329175d18ee31d88991975324626184c10bb20f0a644c103241e0bc2643c03900863a8238fc71f19ce1dac6524c839906401c2d08fee9907168c2d7911098fb3f4ca03909298e70b6c633d10b26d1315692d95e30c45100627d840098a7182421592e498630f546184c4587ba5cbc8e9941a98731b7c0bc91c09863017c01c917f04924ccc3df84db2cf92fee0bc917e8db71b6c90c4bf1885644fa52cc5b12aee29643004bed9e4e06e47ca423d847a51ca1edd14f07b63b925f2d42f20592f66a17947e84270a24109475b822a4f6a109c2131aed160e107875713d620bc1f084c48427160c3898e211b6a28bc3e087790b5e084c3898e211b964334735972f1bfd084e134943f0b061c4c7108db5145e1f1c4118dcb049e1d6c109973b17b207749ef8be504d64a848f9841f276238f42328e9097cb013c5efc49702812f66144828d1871160e3a482010eae013c5ec94030b7640e48b8856b01b234440a593b917be2f948b2858297cb083c3ab85ff27d92f7e6e5824f01364ef41354bd9879238846da95d50b5e372c5ef8bd902d238746a54bd9883e5cec5ec4bdf81362f7a2c1c74904021d5ca0186ef0b052f7e1e4973b1c4236d4aea841f17b307449814b9da8a60a025c8c3dd0aee15cca424535894a14d25c4c76906851cd639a8e7c96330d541ac8b2896271664569c25d2a691e060208780956316dca8e4aa189f64c5a53cc14b2bbd079e116814b1cea45248699254833308b40a581e703d64954057819900923dda539c269030d29360a5874f11c928d68c18bfa93eb4554773900513ea443a4dcc03f28ad26d616d8504931306949324987a16a51f479346e19c4e3a6232dc66b1b35132e4da86e1067e196c56b899f136a1b8419f84cb2e8649aa45ac9b50dc20cfc265926b1be6326427191888dc3261c19e86e124d6389419e89870dc228d493546e198e629346448769067a1b1c5398c7d1be6262462286ab06161f7440888b514f2479c3708c830d1626e43999657190d29e66398c890cb62b345268989188a0c2c3ee880d246229cc63e85e1013609ac127965d173926265398c7d0cb62b349e88989190d29ce2718c8494bb37cc979465b8cb649ac2739188948b3084720465b936a132c19f8a450cb62e72522c9870d420cf44ee4a418ed20d7418586ab27661f724dac987067a290493589b516c246243b792c309ce2a0a520c6a113ba28d6016863d0c6e23b4b6149dd832e390232dc223130e1a8419e802d0c4a18f431b8c892672192c2f0865b06123114ac9891493731dbc96192272e0126d6935898989be46224c3cbff165a0cfc5f844cb97fe1a8419e84cb032e2ffc19e8e4089972ffc350833d005a18f431b88ed1d2e1db45ff86a109960fdc65444cb867a2ffc35089871932132c8c449879be630824c0c9151c05252e060898091cf433c25f48b983fe08340c2407b801a01ec3d248af8b763842448d145104120d62e48ee2825312940dd8128901700fc8b5857925c91f6e2d692468fab01ac1f0809c8f9f5d8c18047958b6a0f7cb594787abe2262239ec3d928351ac62d183d500be45fa2f5c3d50bd51abe35c8e968cef01c4aa5443988720e6a313c89529250bae2d9942484731f6c404834483a301540e891630cee037c31381ed05d604f4039930f0472122e73d839884734c3c2a28399147e485491f41d18cee037c31381ed027a01cc1ac802d261e1abc3a187532692441428d81d103ba58ac4f588930916276434f86b506521d1c91f8b0f07e61da411c881510ee202c9258cb28d5f0154987975d13d51aa696a87dc8cef07b409e807300aa0d64987867726925d74a558451073119de0f6813d00e60154987854d0cee5d7435b925d112519de2a681ed027a) (ReplayFast.packedGroup 6 0x559c1a690d49bc32ec45e584ef09d22a6c6ecc99f178d375e98795fa9b9700c423e8d4e9b7f2ab41848be09a7716a469d4dbd8c8258626dac26325ea02726d7c607100526de78c84312095042e08589b68c77042c31d432f82160cba526c10b14992ac60858ab094b3042c52c4c29821630a24f0c10b13c11436085850c85d7042c17548e78216239a6d3c10b1cad33560858cd49b33042c8c34d9582163ec26c7c10b20e1195608586549703042c5c0451f8216147a6c5c10b295935fe08595fe9aeb042cadc4d6d821643b26b0c10b1f45243e085890e8cff042c33f4d57821637ea1bbc10b06ed33060858cc08cc7042c33146c582161b12688c10b1a21187e085861e9aa7042c9ba461d821618726a5c10b26c135260858fa09977042c65d471582161c524edc10b13b535160858f4e9a87042c74e4b0d8216379248fc10b123d270e08589c28d1b042c34649bd821626f24d6c10b13592676085899c927b042c49e48cd82162332452c10b1149217e085885e9073042c8e14775821620e23aac10b0ee91d3e08587548dcf042c3a7469782161b9a2afc10b0abd1576085855c8ab3042c2ac44b9821612e210ac10b042913664d1869709ca136468c46978d2e2c326a0c3dd1cb5005608581cb2236074c00a4d2387de3842481c2cf23450d9e7578e8d12060d9c0694c5184424b62471c8e3251930fe13297289683089c32480e927421f7259ac6ff23c52c0e150884095871a7435285989583042c4f0906894ff042c1168d949437042c0c3809520d1279e2658f9a932b2aac0918c1a8fb3041c3ec498ba70e5412459c14b2471201625384a91f6d1f660d687d88ae3201440491c70f8a091c1228571000609da403c043100d1d6ea1791bd253913fe1e484fe884348248a0842122ad1d5e8d1950b273d1d4674193e88e934c54080473d821644aa39ac5b5239d11ae9ea944709b622ca1d6c8d712650de61a7901086cb0d8cae442558b8e1cd2107c08f012a06920c0c18118a22b0c1858ada830353c4585416b9c5e152a085cdcb049e042c135816b041e11ac5f5841f088610dc0b5846b041e4f5c0c0420f841e1d243a8816b08d60954026963d0e5509560859496841f042c235816b1b96093c9e9826a84031f1444d865a830335b46da8e711882392a085cdb50eb616a43ab846b02d6083c100810b131600fc95687bf0f8e1f0c8e887a70f2e225412a818127fe107c1b28995075a06e41bc8e06875b314c6c5437988d605ac9ff841f0b521d5c39e8dcb037206dc6a98e53075a01740b8946106f204b48f4812125d22b6a4cac03f01a24f940078df91b16348c6a44365883e0d94a278e651bc1262e39e8d6c82171cf46b68255021637fa12ac46b275205aa085cdb50eb6083c3ab820103021784235816b1a96363c0858e4b086e4ffa085c5a91b960174a3092ad0f8e1e5c3df87eb233e029421583792dee09540858ded27fa397a3adc46b02d609c47384757a77605aa39ec16b0b6a11ac708459596822b0458145838b523872235c58300f211ac0b5820f0eae16541ef85ff098a50fc4f5464d8b522fea2cac58300f2525a2c1cd4b02d60f9423587490eae026c377858288d71d24100856c8433086450d8a7e875b394c6de89951ae90dd621b875a8427023c04a803082d705ac73582131bfd0d9e30592e48557168461f42139c42084c6e585c700821b7c1eb93351b69084e1098d6c82d736d471e8d6d04d2352c1ba8e711c4216bc6e580471c7a09243e3879102d61cf4a2a87231ac105ae710898b1c4205aca2a83751b9638842d78367070e38746d781690192015459a416b82d60aac71043759c4210c4a2a42ab85aa4ff4a48416b9c4236d42d7804702d609a412487c3112a11ac1ba833d1c7a1784141943f1ada0eb415585951a850aae71085af008e09243e3898f08621f0c44a87970f7e1fac8cf82550b2a376212acdcb00ba0d9c16f936d04aa15d42bb864d289a0aac007820318de020c8e58aba8b2b10c4a4943ad875a375a235c28b1ce10dd61b2836705964d9a0b5c37502d609a47108dcb1afe35046d3805d02e20a2c6df85a708620f642ca4375851638842d7816b23d61f1c3c887a71c7a09a46a2846b06ea0a0c6f04375a80e16bc8f587c3112a1f1c3cb87bf06ea279c8e28e431b9511ae2d78dcb1c1a10c46ab8d9900ba05c4a309499070e11aa721cd571b32017409096ee9c7b0304109c21302d538ae38687190bad38667b691649b37366c7ce8f05037a3ef26efc3dd1241367628383969b37366c0dd81b71ee9366e79f81b921d5365e7a281b7219535de10e8df4841716941054c879e7210ac86d490da286457c2158f6a8efb1df44864c0d8632303201bcc871f0a00dc7584d658c960a726aac355051d2fc690182da8bcb17141e885ec893f09347b3841f093e40e47d9843322aa469c00d804d2e563ba4803914f02e616a40858493279d127e7b38433049a107c8ae849f1f6645549589283200e453c33584910bca1f1444d8eee8bcb16948f5449f8866093420f849f17e217948034bf1a2aa453c77492832d55127e24f84ab02e610cc1269155229e141c803931711020424093449f893e042c0b98881200d1d6e94191cf0032006c9bd44d7816e253420c43ab8756135c1d7424d97e244fc21191111aaa500c8ae841f200e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c00e804d1a9a05ccb478e610cf60dd4a3d8461030e2bcc5064545986639ca27bcd911ade08242a9855109ee399c2a28d4d2d1e39841ba87231c9a39cc977854d261e10ac67f4545841201342a691a689ef364427b8d4d277639b46db85450f7e0caa2a2c209104e50440828e3e89ef146ca5f8d91094a154403c817324c22c1a1adcd6f04120d6c711871329920f7c6a68e6d006a36dc2aa8551049638043e386df02f2216427b4537a89636da1adce3f0412154c2a88e232072107c1ad8e6d282220b4415884d10d220dcb448e4d086e399c2a28e1505a220940d68536904b014c10485530aaa266448181471cc237bc083967686b7082481c841f00a6154c9dd8d4d07fe20b4415884d10d220dcb448e4d086e399c2a28e1505a220940d68999120639846f7848d06b520962a985510a6d15162a98551037a14da298cbb907fe2ea223cc673021a11e223ec3d70b420e3a21ec83707f50ffe2ab85552cf50e46033806513d102ae05980b10155082673c8391164239e44128d6f0a620e442558d9103ba20946b783910a6247342da858500a2110c1ce8e79092239841ba91d70aae1544a9e811524de042c10482310dda307468a43918a6220946b78e790722388c1ff8e612d32212441488510f92110c02891cd073a16d41e48db71cda504471f83e1289635321ffc531104a35bc1c88e23088601442ab85530aaa15441ba91cf073a16141ff8d091a3e346423e820887ff0e447118531104a35bc2218051239e16d47368e790aae15541ff8d0503ca5aa21ffd1d7088601441ce9227144d0e462988e79087a39cc2d288251ade154c6db804707fe39842a283911036474453c8e4d087e2f1a2a2c3ff1cc215142118e4d1c0a163c20f8d7c87ff011c2a99699251e529420f83ff1c9a273c6c84545835a07746c8886f0a8a37ba298c43d1ce6399c53f88ab1c4610b429889f790d220844fb8db69157399c53f843d1ce639e44128d6f00a233c48e7839d0b6a39b45d888ab1c7e0f846a64cf1883e10ecb408e4c91571b4c2aa855107ba13c442b8855111622ac8df4a7f894639e2436c6091a75209621e8e791ce620947338db7094621b453f48259cf210f47398db719e2388c25380410b4a10c41c8969b104933c66788e6106ea2f265e48e4c99e31244b4c88510f9230ce9568db69793155c0968db6978f141c6784bc387a65a547184bb98aae1554a86480b8daa202a5c5c0a50aae154c214968317152ec62aa855107a21b4c619941094ff10cc29844ad895a29fa055cddd0156386a5d4cdc504ce351a5cfce6d04d235325cac3f724dd2e2e2a9855108525a1a419c82103725ab2212c4252d1220cca41484f9ade399c2178e22895b47bca08443d851a35bc73c828d087a12b46f992f31b6e213c590c4a71c45213eb5287c710b237cc2aa85511c464d6c42783d709ea1b1c36b8a591c15213eb5287c511364d6c27786908f0316b442744ad85160a1c6f9828d1cf24bcc6b78de31b6e38547338e23014616b4256443d883e0a1c1458d6f1bc636dc70a803f2d4a1efc3e391d10f2e5a246dd8e4d087a399a256c42f095a06f43c04b058ee20fda54dc3cd282129fe2d38e2c879f155c2aa805f079e0ea253cc42307f504b6096969b1075274e16f89d2944f120c934853f1d0926de6f9827b051d22ce4db903281b728e406d88b2928b13ac2688b0491df1ba4350858b294d1eb67e684311fb5121624284828f5709348ad46b1a8fe01fca38839c80ff51fc03f912c8d533bcc80786b1226911b6236842b0862124488145f3844e58ba0f3c14b11c9066e73a819b03cd0dfe134960c86db052c09b817d14fd0dae0a58095011e29fa0f1d03d0111055e09c927302ae4954116835314f2078a0bdcb9f15360db40bd8ba906122e2c5ca82578d725b0a0bdc17b175108863ce87ad228d05ee1b68257144e2e7c54d822102f60dac40a943d261e2c84513896f2e7a2ee212bcbc704ae0dfc5e1425797162e7c54d8a27178e13ac5d8822106da095c35b8bc90eda23bca5384b90bc225121bfcb9f09aa2a6a0bdcb8b06fe20543d088110f56289c5cf8a9b04422f246ec8bc71bae17cc5d8808302061aa40fb80c102f6047c0db8b21045e4df22f9cdd9178e37cc1b68dd70ee20cf412b856d03f6538461185f31c8137665e4837f102a21dc5138b9f15360db427592af1762146c6f9961a86ff2e7c54d837f17912f2e48a925a973f37645cf8b8a978b056c1168a7f1fe248b25cfc36d173e2ec42688bc3177f1adcb6148db86a6236a5cfc36d0bfe0db404d96fb26160fbc1f89039072a59848be890325310de604d83ee86db0db41bc8a9b1bc2026c12b953f17150de60b4865f178e4c3c1b6c36d02d20de432f8bc686f337b41b68bc91752289c6f08bcb2e7a2ee45a08bbf244e136c5e1436d95362f246f68de117961d845d48b2106da026c6f9834f173e2f1c9e896fb06f2493c8c1926c973f289c3ee8815108621dc95797350a3614b45e2924f25c22ee45c78df886db026c5d48a270fba2054421887716422e7cafd836d178e4abcb9a82750a362f145dc924f171e4b146fcd309177d0db6b7d8569023e146c1b64ded9bc237cc5d48bcb144e0c3c1858a9b17162e5404d93d12cda2f1c1aa8de52bf64b3c269851b2df62f0c39991dd0d4a361a6f2c3552726) (ReplayFast.packedGroup 6 0x11f2055c1751c0100160028e3f1c4601bc1ad82090aaa1544a0185bb00a2399c25283af07920f846a6817309e6214c8e7940122e2474420f8e7307f63932037cd9100de02ac0568e2306b6082406c9038815b0d6c0e9838d009e08242a98555015a56347119403299252843899039087635347338e4d1ce639841ef841f091a343c73687bf0a6d02b61ad81d303f60e34027820902fe08c40a580ad02aa00c408a8e230e260c941d3415586b6082402b8e2329421c4c6a68e731b6e38041e4864c815701bc1e6814b06b6013c0558155071a388c10494c9031102b61ad82092806388a055c35b041202b405980af15ee20e48c19355079e500c0558e29071637a21e7c5530aaa154428985671a550f361ad8209079a558406b90391c450f361c6835b009e08241e6958d1c46500c2dd871322e2159c68992ab27be43ca1e6c38d06b6013c0ed81cb03ba00b400a93c51c460d6c10485bb0e2645c42b383a78a26344a1c6c0051c7d01be1c68d9106b6082433d926f029604549dc804f00de01dc1d381fb03a656348b9817f05a20f3401880b301620f3c41d87df0f9228bc6d28da91b6252c46d043cf86b602cc04f814b0412155c2a986a5258a1bf438c86630c06100c72643cd86b6509c20f8db728aa3532037c35b029604540278005015a00c40378e3e874f0d6c104867b24de052c9dc804f000a0e9c05781cb11ee142c070958d083e48b40358dad1c8a1284a0343a786b6082433d926f0296013c10a88392e761f321c6c38d074e05e4700438d871a2e7a1d3c38d08720e9a1c8c39126d10e9e6db8047074e39821e5c5550aa2497c95143a78aaa154424784f30aa615544298857108e20842388573071d0e366db83d70aaa1544730848f2546208442b84f10dbe3802002c0051cda0e342e28a9b104e221c7538e00871b0e9c711400584120e34002867b1ce637cc1d4c725075200b446b43a995621c2c2ae4005800a39821c6c26907520e9c00282091c4639846a685a7071a19ec1e78e4d104e206c45d94d7085a36446af8e6687530e9c1e583d31a8d0e362ab85550b4e108c53c838d23a20ea440d94fe874f0e9c1d7c2090b7638441ad43a786b6014410485bb07920ebc1f28e6d074e50421d7c35b00a208242dd8d4d07fe0e9ea0091a722e220ac739841f087a3932002c005091a124c6c883af08f21092002c0051c460e9c425883704120d6ca018e670b76155ca009171079a39ca1d7c84b106e2124414800506b608242ab83af2942500c2dd8e731cce45c41e6d4a31c990ebe5dc8dc5075e50442988e30875f0f4c1e88d4704ce38c21d3c0050412155c2a985552d0a11e42398471001a041c2bb83af105a215c1d383c91b221c4c23043a78aaa1544279816906b608246c8804f028a0b3c6f740058aae154c2aa848f07960e9c2398471000a0f321d3c5570aaa2124426882910420e9c1d4856f1bed10961ad82091bde399c167955a879b00342b988c507510e2e8db847886a352bc167867d12060d443ab407780ee240a1adc35b1ade08241c58d91079a109473984af09ea12746f7824323061ae41eb8bc91cda1b9430e86e50e1a1d5448d44f5884a39cc6b7835b086257546db44af9ade0d6c2128e73086208241c58d91093a37bc33e82cf1b6e25f473684ad87ae575224ecd6f084a39cc1e68209093a041c0868e612e562f2224ecd6f084a39cc1e68209071636441ad85a71b6e47ac3df8bc9108e12746bc8e60893b154c2aa967688730f645cf4425893a0f3610483cd1ce610943928e14884b1094733835b070a213c6b785530aa206f44fb8532884b399c250835a879b399c1ad84a106b60e14733884f1ade154c2a8960111810e2e6b7835b0082154c2a8838b1ce610c41e68e67095e20cc6b943cd86b60e2c73985a7041210e4730867b1ade155c2a984f51cda0f3471f84a907ae1094726972b28d2141c68383b119ad0f366b7835b00820f3425644f5841210e47308d6f06b60e2c73984310b4e19ec02085b30e1a1c643938755005a38542cc81b7274e15ec6f186211c990e2e104872309ee39b41048d6f06b601041c285530aa2213c73384af037213d4299886910420e2c1e48ab089ef0d6c1c28d6f0aa615442d0849d109e399c25781b9103e4f3224ec723041110e66b7835b04121274b42884d10422304739872306b61274b42884b10ce0e146b785530aa2213cb438e6686b708241ad83c91c4610e49e98d4d07ba39b221cc2091c4616ec1ad83c91ade13dc1cd93bb041210e42dd8713083e10dc6c88e671ce635340dc84f50aae155413286011b9a16fc2e8805d1c7e36dc45e83ae89eb154c2aa85510d8e380425281750a6613d442a8864887316ec21c44f786b60f247118d6f09ee08243898d911c9a39cc9eb8e67094a2e2a27bcbc91add11861e88bc286b70d6c6b782091c46364427b84611cce06e42a296cd1ade399c0dc85450aae154c41288512dc22d9a428cd6f1cce06e42aa922716ba10cc6f98e72904b06e410485bb0aae15542a88b6116d224dc5ba84290866393473986151eda4b9c54591cf009a05cc6a64545841216ec2ab85530aaa15442a283952e7a2da449b8b7916ea10147408d348a8b155c2a98551169e2d4c9208b5088c3118420f84371c9a5a2441d87c908821512230c2090b7636442ab91a72d9a)) (q (ReplayFast.packedGroup 6 0xccc640482d8e5237cc414802d0dd2207c391851b133e30745278ce69057184c49f8b48905337cc412c71d0e221d542d886010e5200b43918f931701207e38e87110792207c41285b1133920961e493d72bd5207e1e4881f104a1c8c7c9482587924f5c38e87110eaa16c4394802d137a2c3435b8615175e46c240fc7231d2e4f5ca98863f2bb90ea61d48699293d0d967ca89d102e64d6c76041d586aa0d920e6c1cd03aa0852202c4052d8d099e6948cb729f60c3c5848c2f0e6e099c69293d12cc618041328269250e4bd4aab82cb1c4d099ea7d8d29196e0c3c5848159185e29c41138765103e346ca9686c326e6323c0bd824f04ce039cace8b71067e0644b1b8293101a1cec21e481f89a634a23efc8792272105cb0a95e904291f369078c508f73089c6b441b9837202921eac3d51f651ede3b787230ac91b9e04d924e861b0c3437346b1851216d422293f080ff1ac4a3f807f073a0e6c941850b00361604a9947a9845232223c9cf011f3e10c47da47838896485c052477787a6248a3abc7e907f51cfe38b84b88e6f052c2be858715a515ceaa290188adf1b8c30e806e8083010401d80471d110cbe2b78573150109fe2c78205041a1f34197827f06710c3655c830f06191b9e6248c7a834f4ac4b1389ea82171c3438c84b881e339bc5498a94817f1db40e783f6814b069c0528b5d099a2d6a052c1a7014a2d340858b45034e02fc54180a509de2d32052c1a7014a2d8407884ed150502965a280f12866069c3b28a83061e0dc4409889f102a210c50e922716b203a42598929125a2d8c37386492cb24bb48f3916d0be618242f185e7074a4f540529365105620a459e883710fa539c25746f19efa496a0d3c1a72a922d945b181a70ac21bc45ae84c916b51b9e50e8b630ed2250c5ac41a796c22d945b18a1d034e2d342ff95f90ee227545ae8a83099e2d6a0d3cb1f2bf22a0c0418b450ed2039cb2f93970bc20c247928b3c821713a45b040f181e21cdc5b240f1968a02fcac88b60817f08c4085815b125627eca6e804b0dce0c2c59e8b2d23ba4dcc8de825d1efe4d9404d931729be30a407881a713c202fa373d4dd00f228743738b59244e2d342718b5a8e6f2d8cafc86f182b628744ad83a516c21cdc5ac96d30de22d3239bc0e9245617848b146f189ba2d6a373c22701d2250c8fd89d70e6e1e6c5b2883f269a256a326c1fb122518b68d98cf919fa1324680457ba7be4da22b9c1231551155e2ab849309523b422b7c1231655155e74f848f1d4515566f9828e8aa71b4c02188ad266a1f142bb889b1d49154681c80530a9a240a033c06500ce35fa2a2c54507b20f5c77a4545a2460f7476b4537a7a61bb2299c467041a1312298d5d9078753e487140ab878655c40b180aa8a3f40c48134513a8de3f321c8ca39072250a227bc42d20091086210926285fb08c457b42cd9ac617e20f7d317128d057635386b906ca5d72036c72502ba19f4166834f058e045c161806d03de1d4c182826306ca0fc20f7c2890cfa0b341a782c7004e0b0c8f891bd0e4e5144a57806d0e361c94387824311123624959844f11865becb80406d80da144c33e82cd0d720d3c16381170eee0994bae406d859a13dc33e82cd0a3e13d42d9806d07960bec17e834f295e0b1c0f78185046211220f7c49704d501b6392815d05121d4c28f867d059a07bc393871b0e1e13d42d9848702920d3c163801b004e008c0368d95089e230c6078db528fd147e36183cb26ca0b348de91f10e4e19f408e848925c2116c387871b1a860084aba87250d4e16ec9654513859a13de1a793e689eb19f416686a682bb0a2416687270cfa090c2dd834f058e0b0ca28801b004e1a9c8d3815d089913c65f690b086cb17fc4be415d8e361c3c44488e926b1036e1ac8024816b454480490b51f6a444c7cb8eea80db19f412194d1296e16ec46c402583a219f401286a500da0b0c163815d295e4792046d297105d01b60ce9351004a16cc0e8867d048608b406d8113011a04dc05a8d930dce01b206dc2851ce900960e780250a9a361c1b281d101b65744963836a804b073c0128d8703d500960e7867d0d4e19f401281d0833f1c9439181cf261e0a340398641027a58d40cf9181045a147c89e8165183e13a428241cf839e1c94016870b0d421db4278838b1ac113c60e78725005a1a643a988d72eb9073e1ac81ce875f469c00d947a86af18b44c941cf86ae073c1d781d12ba20dac4b441cf86ae00b434f81d1051e08b4098813709e223b49a4827d039e29321abc35703ba4d24278c0552eb90d5e1ab8365805a54540e8435783a2037c06d4025827208b41ab93492ee6385c0129279127a0cbc02488d500d20c12002c00506c912be0028a40893b0014ac342ed800a0bb223cc005244111ce00291d488e300143784461800a1ee221ec00525a510e6002888283f300140fc4425800a1e0a201c0050f6d0ffe002873e87f7001445343cf800a22121e6c00510fd0f2e38d870f09710ebe963872729750e9e34e86a511b10e3602691a68717157439e435b9b2648ba104d4b903890556033936882571bb441740ada4ce5032055cd57284d01be2d988cd0b3101163d4879302562482002cdb7008a3534037800509520f640b983ca808b01bc1348e6d015601bc00284a9008a15542a883d724be) (q (ReplayFast.packedGroup 6 0x30b2194c11f0a520ca42ed88150f622ccc0e39291019229422edc36f25ae4e2a294cc7716922eac4d88a5a85c312542ed852905c24b0459442e184ea14a4354819109be550c17046a994922e6c4dd8c788bb7125469f8cbf0bb61aa413a8fcf18e91aa69608b468bb7146c36f8f08892b029460f84950bb614ac60d45dba582307a24acca709be32ba0d2c04b04d611d4029804f002e0984ab6942f0bb6125443293ef15462644aae8169026e069419e828b0e2a1aa4052947517fd1aa62948f0928c61aa20d2c475092a2194029804b002e09ac130804f0ee60692432c01d0032005c885911b10b3280c0789023158e29f429c8ac48ee71624a7288e30e124b8c66c82870a9e230c90641a5809609ac00b82610bb616242c3942f2ada11d4029804f00322e749a28555034a3b0ca3f8bdc892b012c135801704c2176c2c48587285e55b4127847500a6013c00d801910b22e7443293450aaa06944de876f0ee63b0c34693ef092a2f72432c5870096014c0278019067a0a2c432899107da1f5438a8bdd0836230c1b34865803a006400b910b2236280c078818120462b1c53e864b01ce0a74297896f0fcd21663b786ff1b91215600b804b04d6098435a85872ada013c00c876d1d2e06941e58dc90dfe4d12425c5f513ba0d5442548518c3a246a194c21d0456089c19481371441149e31b863d11d911d642885270d42014c025804f003a006400b88530eda073c0a195f91ea21bf442a85f51a221b8c1d488e908e9215613587452bc62152293c8510096005c293826b0e8a578c92d88559e6a0982293c0530096214c35081cf028657e434c804f003a005c2fa8d110752245430d88e90c320a3c4f1833d0e4e266c4ad8f110a4d214e2ff83f090a31bb42fd85f51f264c2c0258053003a005c3b68b8113ba01541fb8143199657e44c2484fabf2050a426d593122d212e01b8d7090932124023803f1e892126ab98fee908f53049ef8d4e808301046f38ead006a3c2a41dcc2922151bd63b686f5097120e6307859124b505560be8154906f073c0a147b384d224ca3a2c6b52eb916462fa8d1081774e9405d82148aff02940a189951f3515ee4a780a48aa35b0c3b686a106aa1d2c2e7890088eb485c46384751b4d135627d940a813b2abc58b4025804a37cc04e43518aa20d4220ac48d12c909fe7ab8b6e834f05d4255819d81362c2a0b3c5bb2a724c5c16940d7a9b2223a012c09d07c24eec02680930136098c01291a7239e4c2c731857f0b0214140ce930b013600b416a95ed0226035cbad8ab725e25c0c3a289972ca65c0420a8c8721cd035e16a930b0136024c01689eb2bfa0a3c9b28fc31d850096012858901025cf406b8753223a150499540d7a19227aa040d5e31389009601280d701023f9c84490ef2056436483785a905be059a040c3c9034e3fa47e58fbf1fc23f1c2ce972f05be02020d3c3c9034e409480e85c50b21069e1e485c70dd2223a06bc3930a06364cae6930b01ae0e4c01681a70a860a3c98b827d11cd00961c9802d1f36067426a82d30cfa16642bd86fb004a5cf44f59365046609fc26092d115d515ee1e486c72052439226ac19d1f360e4c1e4857b0d8e458c41b973d09aa1eca41bc96702b91ece7e5908911be407226ad1ed17c613549ce457b805a54e451f973d11ce1eca0ced30b1cc626d204ed3d327760274701804d236a15fc2be963d2119027604e93d305b64eec7318504813b0134b1e93d3277602740ce8bdf1cc61bb42bd814702fa05fc016808f18ce20ce4f0828e8af704cc282419d809a0e749e98444813b01341ce80df27a64eec2bd8155009a027403293d32776067410a822f025506769dd93d30af6452c0ce804d236a15fcb1e93448af704e4731857a84030804456482d927615dc44748258fd6467c16f8dc3001a415a3c4c64b01ce1e2498a829a8e7f061c0168919009235ea388d48b21691ba684286df21c9195636f95168b630f744f9459782f21b5c16f83130fee1ff43f58791000e506a2bdc6ed0a09118631891f52e1d0eb602c805b08c109c64e09476834b1c2c39f409787ae5cbc61e847c80cf024404b81a4806f019c31e863706660a3403086410e5200b438e87110e4618942bd838115461b1c37488ed0eaa09a41388cd5122a19545c380370cca20b422d83ac8af7019c19981ed051a01843208729005a526c41286e90af629f48118a03019254921d6d0c722d64d0488a40678c7a18dc19980610e5200b438e872308aa413a030c7290e3a1c4439183ad221229642cb806104d6564c2eb890080c3165c03087290e460eb4884802d229631cc03382da8b2f01843948723075a442419981ed0c82189444b8b392b46165c03c8505156a599c2f4865d241e56122cbc06106661ca439183ad22122ce4ad18a59152209ac073824f0a0a58cc55a43ad866601840f6828d0e5200b438e87110e46189436386af11121ae44d283ad105216c413282690c8605849eb86650b2e564c9b993c90286086477c882d0a462ff474a8c16905b53ac8b595a080c31c8c0308c3f0d5d018631e80610c6e2b92030c06114b21c8c69940618c821ca43918061105317fc357481f82863e54197c32f18210cce41681d11be6207c0b288290e5200b43748723050e146c9eb95af14ca33a46528b5719ba1da40648c4f12f2) (ReplayFast.packedGroup 6 0x50ea2c6c73916250ece2be83b288ff1634308419f8d7611fa08cc1190c19036e0cf80da8d7b16eca9c46af9a961662354c41f1ea119e63a992bc8c771bb469946358c6a18ea32ec02d0dc118e60a58c66876716241d946118afa3cca306c4bd1e76592a1a6cbfd14664b3c60a42f585ea1b0435e834c80cf1d1c033924e8af71b046f243c382f6039c3e693b6805748c401540fb80f203ea128c897014a050c2bd4195920e2aac1aa819504a21a844ee863d109623ba0cacaab1416074457e83c30c1a132c2d08195153118361cc8aab06aa0f0c0b28af503a202941518af90a4a064c5058afd15ae1da496d8d3d101a0304918828f04da493454c45a186aa564cab282f50d820d32128cdf304a22aac1aa8a4484a31a8455541958c96039c56b822706ba2bfc3b289051212408c55f87dd26de4e5c2f984af102a2034051860d006a48c4337825101120e0c3c58151032a07e2286d0a10da64292238c4710bfe143452e8c130d4214322bdc9951f2914362b9850d207216ec23885a10af6061a2d0c50d0ae616848b183ae8b4315cc2d0851d1e4a46f444945a18ae6143481c85bb08e23e54857849315ea09c42bdc3e12da115ce2ff84708a1b143402987350dd914362868aab030e4eec376450d8dda4fe41384471a7fe5b3437643d587aa3ea20f5c1eb0af5071e2548f94812f168404b418991c240ca00ec053034a012c0e3801d031211c41f844759bb641ca238cdf304ca17f497a92871b0e1d0c3a981c5069e243a0c4c159249e0624118844923ba46f49b2868724ee2e3ca0a401d838e1cdc0d28053009e007435c972925320994357867d0c721db4225801d10a1071e025805308e2071cb32885517b9071e23881c70096014c2f08475109e214c2868c111466305c2b98b848a1b11d42fd85f500a6012c42981a5038e213c238804f003a00643728d110c221b8c46b88d90a19184637285fb003a163c33c8663130915ce3258c152c12477a23ac5e108e20694029804f2b3e0d9c5ee85290c9637cc228851b23be11d2238c47120624fba23ad3992ab911c6029804b08ea17840e3884f0ae6184461d8b8d17ce302459987690c9611c49d582e528d5184630884dd185d18460e38053009611d42f081a5109e15cc132841f09ba53d40bd8b2f17c2501c601847105ca40ca2b9ca3709ba28ea23acbd904d50c9e7c38ed8861b039c11387692c6e35a440685e1246222dc13542218c961e6c3d0923111463594330824f12ad06960d281c7826e07b20d2c475023e007400c8017034a071c8858219064e408c50180f1030229f4557830d01ce14bc080819104410c9e193807f04ca071c0d2847500a6013c18086c10c220d5419a82870ae5184613283010d82132c1aa82d52d960f2488c432780fe09949b98017003a00640e3910b034a11d415094af059618441938cfb1a06136c57e4327809e014c23a807f002e007400c81c72216069430884cb0cba0a3c13680a504322b7496b880d10020c9c645830f159919766f98a590d06505a308c6111be62c42308c053009e0a3c2b9d44f242d071e0d2807f04ca050c0e392f5092b4a1c35e8d80838f01fc2f08475023e4fbcacf8367092a0cf40e3852997d2302a0e3c0e70f722ca45ff821b0a5e032495481c6892b11d40d293ef009e006424a8bdd1be615549a2932f147e3d24aae84ff89be141224ac47506ce567c07381a500fe012c029804f00320f24b7f8281268a0cd431285050ba237c42658bf90c961d84aac8b2706162ca20d2c34f03490ca61e48cca834b01fc13285e108ea014c02781a5092a04ec19484ff050e445a27fc555066a527c39b88e2892b050c10c88d3140603c45638aaf01ce04043cd87a12462228c926865d06d309b44f24329834a01fc1328475009e04ec19492f50e6e1d0c3a587530d7a1cf44804335851e1554b3143298bc2567c1b3832904da1554a4f88e286530ca419a821b16510d9e5c18b7f0a090cd6073832916520324605874924990ca61b487e117d1069603f826508ea013c00e83290286069460789b70bfa54d490641a588ea01fc132832902860f2413281a50e864bd49064329803a006400b910b11a6408a0d2d49f1ef21bfc3aa890080ff012c029801704d6069412e8329066a01fc09d93d129ba13fc607407f802e007400c832908ea225c88d807f034a0d9c265804b04d60974029804f0066007400c884d268a368c3018d3b1d563f7c6dc897286cf0ca423a889700fe012c13581a504ba564c17a834d2ac90cd61948475073204ec194804b00a60fc4ae58c0e865311d40d2832906ce04ec029804f066a5c2c36f8504866b056409b813b009609ac12e8053003a18f403086370c2215cc19a95ad13e90d9e0d2832900fe012c135825d00a6013c00e876f06ce0a3c1518397242d0d9e030861118ad0ca603f804b04d6069412e8053009e00740f68143109a4e0414781ed0286564c93e921685c32df41878a8c80ff0a0c145833d034a11d40258053009e006400b834f06aa0d640a182e127a2537477e807f06ce303a03fc33d023e0ca403f947f2ade2cac10e836f102a1ec40e392910192292a03fc3290286537419e807f1da612545a1407fa42e581403f8bfc892b3b4c6388ba513622952194c51b1da630442978b2a85c3014c027811f092a0b841948b330a5e)))) (q (q (ReplayFast.packedGroup 6 0x17fc86e414f829602dc39f808f013622e45e28239160103ee65b817b06c6052c538822701ce03ec58481f71a520c3c6fa881503a22dc40c6814f03f107de3b686a11c4a20a417b80370e5d07ce5c7931681f71cdc65b8a71044e052c2bd884d191e277469482670eca37d440a87b10ce605ec5b880fb031a0cfc132908b1f964bd4a8993490a364eb20c6c18d0322547c647414f9a520c3c11181f703e6053c68d93732a5a1b0c127817b191e0cfcac7880d246210f439d829c8e530884538465d8322064c6478d21069206a4b6a8b0318d116c64fd8d2488d3052c97c835511dd099e2d88b711a52099ca7d830f0eca2c24538817b01f7039c9c98737044e052c1aa857b122e323c19f81912c6e205440687b10f4248c440080fb1a1611a41278297053a09b439d828f087a03049a4851b1ba111a639b92f526e64a1c4f8826b0cba0a8404d940d08d2481469040fb81ce1ed495b826d049e0a3c13580c101f5095e75b8b09061e34a412b8c2e8b630d4c33981ec8b4334942758cda89b7064c8a343cd8fa202dc4cc43c38da616c21b9c06b1b290cee2da83df2c5108e60e7814b04720bdc1ac933685ef1bec37c8980847308e43948037051a0bb605b8918832f1db40cb83728473073c3b6835900aa0dca05fc76d12b65ce405f83f722c619ec34f859111b2583ca5991e1030d03be11c93e0805705ec65380ef14ce089c67a95d71026227c32587690cc200ac0ca8a670786331c0778cf50c96329c11395d7101a48c4337824f0136255a077c02b032a329c07782ed102a203440987a12462227c65382f719e61dac53380e719ea168432597911aca21849db8661014a031c2ce8c4485ef0f0c66393d10462394464d42ed94ce089c96b8cf481df0f0c663802b032a026c4e6833d0a4e132c60d85df0af6326a015cca7005605a41e18cc711260e6435b8aec8057088c1ae83c3198e33d43b4802b18c20c240a683711022205440687f3246203bc2ff877113aa496c5338cef05ee4d7c150817b0c96039c92682ed03f103be9188843029a0f0c6638cf502d233dcb8084db0d5621049c4922719d619241e686f301de3a6c8b68a6681df0a8407792eb286a0bb613682ed031a0cec642402b844605a41e18cc7287233dcb80830f1bea489c9b9880d19d600ac0bd45a18786130466343c3983605ec43f83c3261e33d467b85e9194e299c113864b1ad224d426585a119350f0e43f95f9032a306c6538a67010633d43b4817b0786597c31285e125f121fe679887f09d233da43fccf310fe1344677487f977e306a437c2691d8921a676383dd21c921966f980d908991fc6a06924f1a891cfe05b81868ce702dc11692810e7d0dee6f983a8821b0dec339810d0fe1170e36785c326690eb64908173075a46ba428cdf314b1049e78f8127210120666f9925c8ec703a432487a88c9b02dc4bd447f843a14846ad422181ce05ea0c0c095196a2194a7d8c9b08fe32e40c08eff012a32d49878819043605ec11080e70c9601e404d893118b111fe04a8cb508fe01e4432887e88ff025465a886529f63bfc04a8cb5261e206410d8c9b2b0a1e6c8c9923110265c9496b864d27de0d54a7d81811dfe052c37f95e502f621fc10980e70c960a6c1368ad8812b02543b194fb10d211fa04ac18129f63bfc04d8c5900f208a40bd80e70c96040c4989193197221d404a47639dfe4fbca7d8cb90ec60d540bd886f0c9603048cd86df0aaa2144330409583023bfc04d8c59012a023c3b582290ac2052c9f78563160213a428d886716e6374c29686fd1b96103464d486f9dfe05ec073886e90ff3bfc0bd80e7193621fc65a888310df53ec3b3886e9107060477f814b27de0324a9f881890ff326ca7d82219dfe4c3c40c80c9043605ec073810104421d843b48cb890fb08849914869830202dc40c93ef1dfe0d5443480c102f621e63b480e710df0884bc848698ed2089c0bd80e7061a125411088752f2206f42b1464da4e20c2c623447fa7de060477f886706aa15843b4814b05b6061c32696fb0d3a1a9403c808f18b211240bd84e902b62f9407388612cbe25049ab85e10a36374c686847f11fd219e0a58157016e0d4c116808f11724a0450d4865a732060242ac815061a1e849924851a63e2272425d23112960a6a3f0cdf3012205fc0be910b127a20ca3e6c3491b9d1ee64f7910c8ee7182c87c4705ae26408a15dc58f05760a0236ec6dd16f613245bb47018e021c145e540bb8176112a3a5c5e1216e3074b78904c8b17171c2e2903e867338e471a42c39d860b0a0cfc395033e56da148c3391fda0a42037c02d0e86173c037858a8e931744b3147478b9e598a39ec98b1fe51ce639683330e5d1b8680495d522250bf6927925705f9149e05b9514898302dcb7d44958c961f9444f924d06d2573a1b6ccdf072d0c9e2ff93a884135424193415f804e3fd209cca3f268904de2518491229904c624a8304816f02dc02a814b039e3a5c2938208816f04c409b8139261e052c370809b011e0554467836d016e253497784c10892057c26292770b12537a260c1550e861d2c3a98d430d1a130422446e18dc24c3c116922d08911b8602a807307e118762c790550c391b06204844a8a53567caae83670a52192c8ef46bb8a92213a308c837147d15ee2bd90d48c1b026c429416382c6) (ReplayFast.packedGroup 6 0x113c28e90b9005506ce0a585f504d217fc06f95fd03ba5d3c24083c51aa6108419481b2837f052c2b740638d42018c07f81bf0bea17fc37185b30bc2052c2af818d0c860bc44518a6115ce210c3b1916d07a62aa20dfc0630bfe03fc57784dd01d90636474855e80c703fc031818d067a09a458a8adf142a0c3454f418d8e4e5922031c5290d4206341bd80ff00c6187cbaa8e512c9207ec28d932d051e03045538a7b0fae2a92031c02d00c5063607f818d04ca17fc2d98e5103fa345c3509752831b17fc07f81bf04721a840c6455181ce1ab42f9884b101906fe2ff80ff0bc2154456a8a09152e089c0df4551805a09a41bd86e50aa20a3c2b7c61f00c515467628f6128061592294c0ff0d422aca28bc64b01ce1ea226dc65108c9134e4d084d8892b2acc0918b3288c74fcc14742bf87a6427a0a4cf27036e421207fca7304d203fc0a486e5029617d415f84630aba15bc38093b92e72588a231c2bf01fe05240a592570dca1d342ea8463017e2292231c74d0dca02dc0a585b30ca21e1433191e12cb50afe0a480ff12b61c4cafc899b0d4226120a4c0ff0b66052cb7f86012a9e173c2e882eb26c615a422440ff829616ccb7d85ff01fe0f7c1f2903900a6493c92b8d8702920a141bd85f704ca4a1c23182be881700e43c3420da34a08343c5878d104e1f0412290030eee3fea15fc5b31132102c15f4463a4ae052c2d988fb02be09f45b642bfa6aa5d5c15f440b9e86118a15fcd1d28b2113438c8d4905d5058e8538f27216a314c7e9414981fe0f7cb7d903907ca493c0a481632ef615a42ff826524ae014c0a582bf01b22db409989a6857f0dec14782d1134d058e0a5867b277223442058412829303fc39394030aa903feb7d82bf027604cc34e82cf029217fc05b83c906f609a437382651dba125414280ff02c64c0c20f911882c702cc828911881ff052c468837b133e0304301928724ae02dc08f83c90296134c20f80d911ca00c410b81632d824d5426d80ff2542120c6968525197903fe20f84470a3603fc24144db830248a207fca751a5a064c0e087af23261b843f7897301fd134e4e584cb247e3dcc90f8039048a1f1c3c8941b20d5125615f96fb059e1b9c76e814b0b6617dc44c869d11a2052405b849504d2495c373837b051e3d0c30d84651c9e185c2654495829616cc2fb889904d2495c15f869d11a20994373837b2df604ec09982cf029217fc147827d1e8623940188f0d0462058c30b862c857f05242ff96fb016e052c2d993dd092a0dec13485f71132361c51f926d1ada134c14782bf28824d12269d257016e363c268c231134d1256b7d80b709290526b7d80b705a2052424ad24f022225ea0a4c5ff0b6613d413292872df61c9c38d927b05a24f7439285e10512052429494ab217249fa0a4c5ff2df60b4405b82890e4e4f740a4871b24f61c94228826e88f71aac23d44838dba258223fc96f1aa111eea438e091be911a64f582a30905095e3248256887b49f4147420dabb6022202ac20d03fe01544638265051258b473d9349060a2162202d22508410e2e7cd89492a210b86170833f192e0c3c56842f785f63b2a111d051246a445a0b8cecf02e23e7a0d9c45304ca0bdc0d982232262402496e904a836706cc88942f7a126427c7e992dd203d099e32582578ec21982111c5a72baa3ac47fd8fc11f9222ec2e582df2ce6206a0d9cecf1fde40cc839803905be06cc0c4422195b62b3c19f8a86833f0d3c9a1418391d20f2a0a9c0c10929053e7c986eb0c1e1bd494240fd85ee4cda07dc52d232903b665b814b01f6099c07e80ed017e346a07ec25701f503b607d826701da34942688cdb0bbe30ba076c0fb04ce30bc07680fb04ce154423440fb94e203f468d81831a52053c11080fa829f134c69240fb830634a411188110fe6205407e8d1b01f60d74538814f16e2086cafa8cdb27a231a40a9935f03f20a840c88193191e1c24690418381f603f468d8c2f0bbe336c268818281f703ec694814f029606343b683550d420bdc39c40fb86ba088c40888150fe603ea07ec19f1a52088c40887f3102a03f41ae80fb961229c40a78b710436063432e835501f631a40a6872903f1067e07e814f0d6e1db40cf818d294e0d544ee86a10bea00dc62b419f8d6e17fca538c2e81fb052c05f80fc830757e469240bf977e458c2ff80be81fb29c40a78b71043634a43b28223102a21dc42180fd03f608c469281831a42158c274851b0a5a1bf466d8517033e00aa0c1c38b1a4903f66948223102a060c694876510ee3494538814f16e2086c2b184e90a5a336c07e802a871721dc0a7847f16e1060e0c1811f1a52088c40a87b1029e2dc4538856913fa21cc28d8d2109b600aa0c1cd290b62056c0c1809b09d2336a111c14f1aee2dc20a7d30f029e34920cdc0b7033503f665b822316e234a43b28a7102f6039c320822704ce23242f992070a36148426980c1102a348468d87a1108603f40cf844e84471534111419f880a342c1f9933d02f503f653884051a1603a4949815b02960e541c988fd081a372c0cf83b9081603f2133c267185d088e05b81f781be249a07ec5411cfe11ec9498413040a07ec37e84c50e861d4c31a93490e565b9c1c5934f089e0fb4060807901f906360a195291f29053e2b0814f16124dfc58785a1039e)) (q (ReplayFast.packedGroup 6 0x1a5432587610cd2199c7ae8472861b3fbc45687c51136508c88642ff917e196c0b8826914090bbe7f7826d0c16028c92182ef115a1f043bc803f0b52032e06590f901ce432c58c8769044e35a4b1b8815101a1e84918810307863592177c0c10c4a0cf414742eb887e443a170d0f522225834a8b404582e613cc022885a85b349d48da4299a4ba0ccc84a426f856a1bfcaf2821284af1bfc1aa802904d6093c14c826d2be507567ca8493095642f20dfc14b002e0084011808f24ae2db20b3c26902ce0d5431d416782ce09a404781d52c3a16f40df41d582ce1ccc134808f0296151c0ea80d9221618ea0eac04b011e059c0e282690dda05f40bf814b051e278488581f122ca20c20dfc73302fa05fc02580b70296362c14789e11582364c0f8820725c638cc3b78cb082cf09a4145863d0c8218dc14682870c76012c047898904c6052c0be941d27ee02dc41d82d516962bac9c2899f02cd05be52180c916762d0a0b3c54f04de25548c8414f8eda053a07fcdc90062013413540b5a6aa121c16a40b1900a44542558f9e813b2ca453d8309164d02565088a1680df1da4073887c80c71eb4783405589ba0252014c055005209a404e83e9074a0f24b9e841f00c603fc4f582ef298d00a6031833b00de0154b9e837b029600a407f809d072a06fc4f5858f2a7607549a4409d80aa5cf403180ff105d01be02a973d029616cc031870d0a821c644ce806f072a018c19d85b30e1a1c644ce8727005203fc0df89eb0b1e30d493b816680df16cc38680630e32267402a973d083e09a407f83e9074a01bc17789ea80df16cc38680630e320b644ce4055829609a403180ff00aa1c640378ec5013a02c40ca816f00565c041cc84e704ae4bc46818caf14d633b422b80a48163052c13485b300aa1c340318719133a01bc762809d07d20f241bd8265247e206495085d505d648fc3938a3f0c423b2c4f789d9245102762d9870d00c61c644ce872706f600a407f833b280640e47ca8173032a261c04e81bf0c42118a04ec2a30ada106c20b81ff0c32119a037c0550e1a1c643aa85b300c62674393814b04d2099407f81ed013a40e403780b52046065472e80b0816b015438687190eaa16cc07f806304ca267404e833b03da0dec134802928060f243938719067240e413880b526e62abc11040b58d3a40e4138814b075e27ac2b082a30ada07fc7f98417016a0834110842b22a23ed42808eea84433c3c1868e92841b41041068ee0816b3d4c898842b2251027607f81ed0b66015438680630e3226741e487550e4e0dec0a5826904ca0fa41d282ef2e020ce4561869d13d62b74234856d03fa07fc04e8e5d05fe52bc05a82e1071502762f0861d09b6027205ace5d05fe52bc138838b016a08843148a8f0aae3874ba290328673052c037caa302ba28fc28e405581fe09a41bd805500de07b403196a304ca27ac9b9885885df052c134806304ca03fc2f0937304ae0272037c0632d4603fc762848b00c65bfc1e4826501fe40e47ca8173032a4fcc388833880ab03fcb51822506f6052c134806300aa01bc73d833b207206fcac082ee837f018c07f85b311a219ec47389ea80df018c07f839880ab0dec0a582690b66018c13280ff082644740378055112e408c0ca956527b252bc138405586f6052c209911d00de00a403181bf08320154463833b0a660a3c1d7836c80ab00a40df841906f6052c209911d00de03fc0f696a304d216cc031826526060c9412b885900aa3d7c1d9938c837f0dec0a58413223a03fc0f696a30052018c0df930301c2014402a8465080906fe07f81ed06f609a44639039129e06fa209c5b300c6099407f84f513b617dc240440f83f21f9c6b24339a04242fc2c18fd685df018c2d986010ba203fc34585e128ee3b1415f8af115aa11ec55e425780c616cc12b83e92dfe553c7b6853284af17441d88600837f09c403180ff14fa1d7413281bf151102c62658338815f133c2738a76805302c41bd80ff015e00a403185b304ae13d438d870f0eaa0994240858f03a9095e12b801905de09a405883e90e6a036443283d3817a0a3a12bc2ef003209a405883e90e6a532c01485b30882500c38687190e4e1d54147827d0d5d02c603185b32a9e5bfc07f802905d65a8c41740af85de018c07f85b3015e02c4300949f1622173c5e69520816302bc13482ef00320fa4b9e8734815f03fc031825713d602cc05780b101fe09a41778029004e006403185b3105e0fa4a0087351ee2104cba684be84af0bbc01480270032018c07f85b304ae27ac1d4974d11ce103c13e8bee87531bf4b6f425785de00641348ec5057e469c1f483a904ad0bbe031833b0ba20dec177840b0b660f4c30083b101fe5c0406c86c085df018c2d985d107a603fc01482ef04ca166428ec67d09034f645618aa2881748fc059925c87a7018c2e8802112d61d741bd85b30c020f2419d83a501fe178404e8257a12642d47e9898f2baa3c9c059923e813b16545018ac70c9203a48b6922b108a20fc56287a3113a095c330875f0ed215949788ae30432151c04e8100861b102c78c41bf8aca159c3a18aca80c71a8403141b386a60a3a031c06304d209c40a58591037e17d413285ff06f61b8c37280ff0b661c4c0a1945f13da184448a938d0d5e19ec33e81b3051e164cb6b94d11186) (q (ReplayFast.packedGroup 6 0x4444405909280ef003c8898fef0006416c1428f45255a1f1c3c88849005a44447678087010a17a40b48143059e4c9c88a40318006416c142828300624404a2783170146365c7cf92e32126044c001905b0c420a147a2800f222600b488882411fde069440584d700ee4452051c00f22263fbc001905b050a3d1495687c510120a0c1a290ca8063003c8898fef0006416c142884910d900b601491151fde00b4363800320b60a1c14291131e8a21248b585790cd64b94886841f242e3674463402d84d23fbc01491151d9e003c889800320b60a0c92487c511360a1401c90930dae44548898fef0b5a14148b595a705aa15e48868d3b262e485c28388c6801f000c143905a8007000c889800f0516432a009c8a90023209416f93bf0fee1394189400f8006444c1368fef067a00b400791150b5a00448888a052e1e4c9c65987c10aee19ac83987790bda4434b0689ef2b2e2bac2ee884c80233fbc0079115067a09b400880130a0a099416a93270cd61ee2009c00f067a000c889802d002203f488a8fef0e3a09a44288ecf00721f6c8b587c50cca19ac44d910d0d222e5405840118006444c363801110a2443a008cfef001e44542d680032226424c3638265048e1f1440487bf233e37cc14687491e8a06240de830b068d003e0019113001e3d140088fef00524444b8787c510121c8c1a281bd221d00460078f45014621247f780032226424c01491112e1e1f1440487c70f2e1efc8cf833d005a0c5c18c90730cfa52bc7cf8d972dee004489e96a70e2e1c2c48f83470bae0b8418581888023000c3919112801f000c146911280073fbc30580130062003c76780a721960044054911500524444b8785710f7e471c13b8003013e34ec1a2841f035a56ca054c60b0b5202a48e382770006027c12487c50f86202444a8345248a06b406a40a98f7e17e2008c0131fde16a400840a780263fbc2d4828900233d144248e36801f032c7a2823d1fde004c01c85a9212609243df91c724a64404054860b04e6192c13b80a7013e004400587c510121fac8cf88270062032c7a2804f1c3e2e24007907302260474075857704b240ccb18829d1e6e48c43a890f481d73fbc01c85a904921efc8cf804f046e1ef40b89111005203aa0b8d0570b8a40cc79b90f4823b0b748c180ea801f09dc053800f001609cc18d82a713a60b8c3388757053903ae7f780390b5209243e188950f8a202488a9245068a107c0d689ca81ab107c98140cb9fde00e400985a91c6d02a67f780390ee500c6009860b1fde16a47cf804300623b3c849817104921efc3e387c50f86471c3d387910ff622549f0827704e6002c00780eb01525184042812504361274080879b0f4248c4451862b2c723594172831280633fbc7cf80430026182c2d4909304921efc8e393e104ee494c7a2800b001e027c88080310052444411e8f9f019606b40dd82eb2d2d032e7f78f9f008609243e288090f7e467c3d2834103860c2482b90328063052c0248fef1f3e010c12487bf0fd6467c88a81dd29aa44348398687023a00c4035806903120b74a93920080273fbc2d4831701963d14177801301aa077488693f523e107767f791151f3e22b43e2889b05fe424a06ac013222a3fbc84982ef062e182c2d482371c3e044c06a936727f60b2416591610cca432c18f85f9264e1efc3e18895042e59c206ac2ef01963d140278013062e182c0ee8d81057a03548d141dda22a3fbc2fc87c3112a1f143fd889b05ba013c12185a90c4a0b2c922831103ba443c21096b5016644347bf80b48623013c84991150dae34dc189910d02d25632186c6d702f20c4a009d0931fde0bbc18b94af1f3e010c014911101963d1419587c70f4e08f4009833f061a367c886430da95e3e7c01491111fde0cac3e287fb27f60b749da81c30621004e1778317295e00a4888830d005244447f782ef062e52bc7cf860b008643e432b86590b52032c7a2823d063e0cac3e287fb0f7e1a2c1508e1f221a4fec9da82dd03861e9418980130d9e178c21c86751b810c367cf8fef06561f1c3d380431b3d0bbe0658f4520e60c6411ec2892195085e323821681973fbc0659115255a1f0c44a823d018218948e28727118d08f606083688387098c0b840cb819641cc1778f9f1fde00fc06083170c1616a43128e1f2126092492187bf0f8a1f0c8e8889b0ff62254465910f0386432c18f96710c96085cad3830d2219085e36586d10daa11ca0e1c1130596077c16393670d02070c97a814283870b7413290930d162814189816913bd032e0518fef007e182c2d482370cda09243df87c90fd6424c0659161221a1eec11e89752cea16fc02b89252065032e7f793e321960bbc7cf803f0b5209243e188951196443c0ef80cb0f8e1e5c19080c10c4a424c19981c3042e086c4dc841f242e141c2a787210ad90cce01f92430cda182c3d7889f0b5209243e2889b21f21a3c36a826681973fbc01f85a904921f043bc92430146182c065430dae624c5c880921709a90bbe7f785a90c160c3445687c3112a232c887811f0d160c5c1778333067241cc08480b111010ce63458a0504ca4ed2199cfef115a1f1444d80c10b521894972868f242e19b4b98907285df3fbc17788ad0f8a226c091869105de048c7f785a90c1600fc92188ad0f8a226c3458e1f21f2) (ReplayFast.packedGroup 6 0x16743e590f880bf42140128ec707be435c02f83c9005243a49d18fe2810b0f8413580132c89004600180010e260214a4d93a90dda0042051d15f1ed6450c620900a810b405c38987328023014c8da8581073a1c4c0e2973d0a8220bca8d84488003000c008800080ff0b74a17401380d201d41f740118022004c168807e8027014c04280b710c6004436380130676028c60e871b1981028e05b86788027021405b8053028e044400980a30eea50da051c053010a02dc43180110d8e028c38d86791981028e60e93bb24ad004e00886c70e26004c60e408580221b1c11f8053010a0b44393934f028651e49e289ed2d463fe4a224085802201fe1328c1c802716d42e9860080230a2c131801100fe004c4f5916906aa050a009c05300265acca1b83b1010a56343ad4085ad6608fca1b85dd2562589c2a1829f285d004e11f801300a616d404283ef02be0e740959627028102162da801300a6021405183530289028e09a863a80ff098c14580110026014c05b886300fe16042da80a30b92014cbbd83ef26c649dc1ce8743096d028e131828b002201fc2da857d047e028c1f784491a620bf4a1640a38b0249bc2be8053016e218c03a83c507260a24a1782dd27a229d4241862d0192049c7878f69059a3d8a03fc50500a602dc43180132d6601fc051926f2726029ea179436814702dcb59943700a6021643185c880ff5acc03f977b237a0edc1dc826080ff4ac4b59813300a650dc2ee823f00ea4a743448f908027014c2dd82d10e4e1a9c1e696a31ff2269a008c23f002216ec38982d120720f3401483ef24b6004c16883cd2072014c0a185930c22203c42389ed03b611343a7845d0839004e11f92572e724a74191873c80230c9c3764007892204dca4d91508003000c0008007209a01fc37690490da63f0480f85050596406c336826b0022014c00984910946411482381df2b1a026c1448b5714ca02140638f18802701fc49d90488023001c03f904907ba3ad41e8903b00d60f24000904d0da63f04029901f0dda14141658011022a5acc16c81190afa161447b837702fe1afa008d01b0cda4114248893a800f000403f8007051606ac05182cb0dda3074135801122be402c85b908305be029c3a583c907a244cc3e78013059a454a009c3c900a6045400982d8814f42dc84182df0cca26cc08a926924ee12cc9b9801318be17c41f09132802731ac1e484e509ba2fac5648c6d0a7615a2008cc1d059606ac029801300221994335866d20f604549349277138e0f241e883a120ee15f42c2806b29be12f425d88f7129a07343ba8cc4802330742e3941f111e0f441e486930922128c1d08beb0afa16040538011210241ec83b907d1abe537c221907908a604b478f40a7874216042be8beb215e42d484f90b11abe537c22190a708a604b479340139fa63a3c7e4882500265bc2051c00100fe18ea003c00100fe401c8ae85ad0146526c8598c1d0c76455416584a320fe4efc16f88a911621fac3e480071141028e03f915b200e0a0c14490611ece182c01f849f1a750006389805300fe0b442dd8503079a00047e983c91f823f2480182df096a02a47fd40878b3a4022000c2d1079a1c4c1e485bb00a6140c03f80a7010e09aca6480a30b461b7cb978887233e0a24ae08001007e53bc82b40a3814644ba043c71300fe02a416883cd0e260f242dd80530a061c9c04340a987c209aa053c07f203e014c82482d1079a40e436f850524b61aec05380b7028e04443939045208e1454246891c814f0b4441b40a3a29e1fb483f40858cda1b548b5407f80fe0b4416586b1277602143ca80a31d8a3ad475e8edb1d623a4c16f803f0a96360c45040a3814646940538fd31f823f248368596814f16b412487c70f22029c80f92bb2075029e2d682490f8a1fec44d87c70f221efc41380a702f24aec69c9076814f16b483382bf213e4efc70e84cf23f9028e36b901f1d8a0afc84f8fd3234a22842d687bf1c3a209ca744085a77616d485b8eed209a420c8d282df010a1b1c19d913302d64aea042c1791a721ff43c896b30792506a03fc08500fd021e80f90af2162419c20a909e810b02dc1e68053064e4eec0a3833b24ae5dec268855880ff3e341e6833d05165a8c11283270052178419d807f250a12fa03fd4fd2b8e35a454e4077a832447c0a14031816a0f32016c2bb24160b1a00ed3490605000e8498031003a107c001905b050a003c90b88c71b3a4434a27831705064b8c8898fef1e8a4ab43e288091136432c0168345035a01dc03f890280ef00b46419115140a569a018c01d0006416c142800f242e513c18b82831fde432c0168c831f3e365c403401d8006416c142800f0062112ca2791131fde3d1495687c3112a18bc97285790c0e114418b80770506028c6cb8f9f010e06b4042911512060b3c0a1801d2125021e0079113005a444432b83171fde000c82d82851e8a4ab43e288090f7e1fac42482832196320c83987091bb60aa41a1910d095e4ee4659911480ef003c8898fef0006416c1428f4525ca15e495687c3112a18bc3e387970f7e1fac4248283005a44440678203019a06b46cb800b1f3e021c03b82ad20e5021e001905b050a0a0c6cb8f9f035a21240168c831fde012c04291151af2240c23a910c810b003c8898fef0006416c1428f45005a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae0a180ea829f095c577814f03ba03b460b86a1160a133c670425783ba57e40a7c1dd029e328a0eec0ed19d209640ee825684b3548c57741dd84b22d5465181dd2732333a12ccce901da4c3c12bc4df19c9090e0b2863d0c8237cc651828b051a098c8ff8bf1048654ac0ee8b54848700dcac49094848300a4135423faac20a0211ecdbf180508de457800284434f4c22541f78a9a07da02ac0552ab9084626c84d3128a268a04bc4a9012d08367dd849b09623eba043c5a3010d08062e381b584c63f02083c1b500f63c3c0838f6b1c923d9a0dac1b504d23a4a0dac07b1e1e16bc1c28849020e3dac12487c7104651220d7c04b1205041e03d8f0f0b5e0e14424810704d23c9c12487c10ef206bc7b3948100f5041e03d8e9307b23c3c083935b09421c8c7b241af84c63c62083c07b07b23c3c1c2935b2baa263425384a92446231c7b18f6b1af23c0203dc2171e02084410b8f01007a3dac78788ad0f023d8c3e387a7095635740848f1f0d0e041c3e287fb1e4e1b5c18982dd2a4e0b1201ec0291e1e085c7808f6700f608840d78f691e8a085c780803d049608343df87c7092612948e8879127a64c74b668f631eca3a4c00d841f086e0f74490974d1eb2002c20041af842e3c047a293d71eca1294110820c80f737cc1e48f0f00f6085c780806d1e3e042410684a50e4e3d9203dcf691e1e3d9c2d18f45042e3c0401e8d6b1e72091c11087c70f8608343c88895092612947b18f6506ea3d643048631083e0e34749820102e655e403d81b5035e0eb210bcf45002237cc1e48f69046e40e420f8f0f0b52091c3e188950c6215d40148f67042e223a11bcf6b1e4e1b5c7a280111be63da42d283c900a63c3c12393270f8615e42bb8895248a223c20f87351ecd088601e800d044208067498201049647dc6ef42219e8a04149e993bb1ea60f247b39517042f1b7c793420d841a08460ba8f26841b4f3c2d1820180523d9a0a7cc1702960804667823916aa053c19f8c7f02ca2cd20a7cce52582146c350814e84033394100823916a908063b58a63019214b4100919483bb55bc53180c903ba0cfc60b8c7f0af601bc2f9820181ce2ed20eed56f14c603249828bb4833f1dbc39c416f8192260a099c22701ce04ca00ec2cf0039054e5db813789be05ea037c1dd209e2f740378867167501be100904f148607741138bdd042201bc38f8c5b2582158c19f8875026e31740ef820d02a621e2037c211035a067c10081dd209e290c5ee85472a8e05bc62e956f189e04dc0ef806f041908461aa8bdc833f08040ee904f033e0cf4960856918b5067e0ee904f17ba236c59d820114860844aa3819f18ba316c29c820c833f413c5ee88db2a8e05bc0ee8b3b14863174ab78c4f026e08340fc819e8423413c9cc81dd209e2f7446d8b3b0402290c113871f18b64b042b1833f10e236f409b923118ba077c106864b04ad08060ee8bdd209e146c10088db1675080610882012a8d08462978180840308441008c5a84234e64827420d97262eda0eec1dd17490806295818083bb328c5ee904f10ce413c5ee81dd18e20d2410041dd948632943b08b4317ba0d540fc81811486192c652876118961aac1b081dd1686064410186f7193e0a8c26f8c5a8407039c1fd84790fd20b943374201994a2f740ef818109be3284a6e8c9c83f31894b93816483bf052c107826f24d9077610d82271685076e0648c64839b350476d83d11dd1070e1e4928900220f54750403f945e0914b87803f1e9505ae6f9960282c70b5438982d282672154b1b4085810a1c4c9d486ec810b02140bf822d03fe4c2c09983cd2e7200a48f090390b76052c1f78745078e1a6439e4133810a07fc0a5930b0b7640e434d873d02fe04cc029805f064e0de4135925b1e6e4a7420692772e7102160b196fb02c617fc0b186ed0982014c0e1885f05a205ac94c81cd010a0fba0e6c14b0fc1070e0b1809b24ad03fe0a580fe82d7058c0b58053016e240c98541ab8b5a08020c4c187009a5bec98e405f80be17fc0b1405f82c61bb4af194030b7605ac029805f0746026c1bc925708ca026c13581718b924a720b5d6fb02c7058c37687130b760e840c341638b6a5acc0c393bb0a6d05761c28010828f0d4c1764145832207e209bcc7119020c2c621412d892612447db412b900a3b642558e9e823b20147d24119a35a46ea088cf0f201210cc80240fd80064974a6140eb865e3e6a070d0c5213a108c85640d58c7a4e02067c4e1005503360ae821081973c9435c8029273502d61be846d22cd028eaf58f6110dd017e0298350800f000c00080111be60714399800700be01cc74b851b202a014c03b80a301820a14222942701c2262460e899f2d163254511893917821d7c8ca40a3800e18ec6f9800700be1554029807300ee026c1358169079204cc60e83ef0dce50bc79b82dd2726547c13e80bd0b1a058c2cd83930626132c3fd87ff0f56243444588b1235101deaf68142800f37cc39980530e6a150488f841f0b6a5be41d18c2107be0f940e283c90146099400395ed00ed001e0b1816926c64bd41108d670302001c248820d18a6400a02fcdf300bd02a605b81ec80bf00947638fe30072017c87290e70792512c3e08779015202d43749334816b009476380390aea15dc2f18d3b22d6107c81c90e88153) (ReplayFast.packedGroup 6 0x372205fc8c703d502be014809d0d420184bae934905120274350869f22c6060c05783a1013659241ab40af8d420274030916324b6060cb2488c708a202fc057960d1992132466640bf80c2114446396490136224a057c76d123e537c31f818c813b0274391872703061a7c35081cf015e02fc0a18f9b21ce2fd42548003239a0dd408390db0c1210ac9728fe2817f017c30640af813a1c34393851b0d321a840e7876d015e12e42ae86b7017e017c06691e124de365400190d703da4382066d5f9030e18fc734834c817f03ac434863f04ed02be04e87230e4e1a6434f86a1039e0aec057814301d63e6c05f85470a7a15fc1cd8222817f060c0e786a109ba1252057c6990d3e0aec04e870d0e4e146c350876d00be57e405f88a521fe0d3204ec09d0052578a04ec69f0e1a1db439386a1043a1c343b684b90d6e060c35081cf16620bc416286a10e1a1db425c86b7039e081434f86b50aba22240c186990a8e0274057826b0a2250bca3f8522815f0e6c0668240813b151c265853d0e46146c03c838d17f202bc04e8a2d2b0a1e6c8c9885d1026562cb9285cc858b57e4350870d0eda12e435b81cf16620bc40c142058d421c343b684b90d6e073c44482c50e4e050c10283371662060c16682f189922fda166c6a1039e213a102c1fb040a081c0c289ad249d06463cf856283070c1434c869f0d42073c3b68b2f146e300c0c1833d067e2fcc10e82bb00c2309407687310a3606449bb82a3005630ac1fa816e843b222425c8c2704f60b320c8cc2d12e225b451b817b231a03b20c1c6a11806073c597821d146e0c1434c869f0eda064409e8c2d01da09d496792db0056146c2908815101a204c3988c2b108648c444f83070972060c3218c251d2a0bc40bd92cd0b3a24bc92643078d6e5c6416641918d420644615853d2c91064635081cf165e064c6018a3701da4b6c40a87b1287a4eb4015937703222fca182c6a10e1a0c14b248c2c83230cfc0c893ad2e7a00aa182c6a11806073c59786ff17e60cfc37e8c2b146e1484967430186920e8a0b7c21b02dd063634f818c85ff012c9ae4199816e06620a5c3590295057e00d815e85d302dc73a42e7a4364c3c09e42e58c2a1f7a162c11314690b065a08456852304f472742438e9a0da2007c00f22a102ae05583be841f0f2428f408d811a27aa0fcc37f133507b62478d2680f701ec98c8002833f0d8c17382e9081d059e49f861306fa20aa030c13d048601849cd86b30d6a0b92030c1671be6099403087490e8e0c040cf864114ba21448d885691545067e6f98505029e2e14519876103f24c3c5954167848618ea08bc02907e10186030811727d6059c132863a82cf04f40b38061022e0b14340868527d64e6c551828b033d059e0308117058a1a042c0858f0b124fac1609201063604f46f9939b0462598c3f8826b041e1604143828b0521045e32081ed04ca0bfc00781ed0046018452f8df300464804a298113022e059c0c3802700360ccc58842ff83da018474541ed803637cc182841f2cd2003c089811702ce061c0309201060e27640f6801b083e59a408b811302ce008c8d882ff04d50c1e0308aa30482183c7c98771050e0a2c61389c2860b37cc00d963d0226045c6f98167030e008c030920104d600a417f8fa7060e00ac1828e59103e08442a48b10860b01849008113022e37cc0b3826b00523e9c0c3823c83db044c0c381ec85ff1d24b9b93c883db0d945744167827a5bac24b40619be604f40b38f2500c208c4143828b2b2e07b2030c13d0ede01842b542438f6e04f20f6d1bd1621059e06596630e8e174c18281fd10a2159a0b2c06b26d104f6320800e814725a40f6400f85fe18dc31e800f0eda0d7a007c28d1be6041c52e800f05fe028c13488510e92266c0b2842f224a4e3a051cdf314ba0bfc312863b183a028c13595cb049e090c532871f28da2eda051c28d1be618f417f828b0c760b6c31b8a5d04c605540b3921d027a00dc42c80a3212a531a17fcdf30e2e1c2c18b85b70c6e20bc17f8448862f00a4af1831683eb45bc0fa9194874f08ccb088214872b0e5480643a3a9c21c1c14e43998d16047c1cc82690dda4fd4282439984d230721c5c36301ce100a1bec22714410dee325855083bb0aa414e911d0c45052e0a581dc8307052c0c1402d829600b20c6c14b0319084e0a58212817f052c05f415f8296057a1bcc14b158509fe0a5827e86ef052c37a436d829620ea1b4c14b1071019e0a5806686c3052c378435f829611521a8c14b2bf90d1e0a58526868b052c1d3434382961cf21a0c14b223500560a58014841f052c107433982962342199c14b1c310cae0a5910a864f052c1da432382963b22190c14b2c990c6e0a58d6c8633052c22f431782963582188c14b270d0c0e0a5851885ff052c33142ef829632ea176c14b1ead0bae0a586a285cb052c48b41f1829607c2171c14b12210b860a588f485b3052c47842cd829623b2163c14b11d10afe0a588dc8577052c46c42a982962262153c14b0fe90a760a5859880ef013c03b414586be0512057cf9513b212940e3947b2c5619ec84b801b004e14fca34949c812b29b4057809485033aec21991aa812b0254507403d885600f213bc0251cd109ce8d180b7273d09be3438d5e84b3294c97142578dbe17920eec52703a1)) (q (ReplayFast.packedGroup 6 0x41c001800f2c1a11247099183181e4dc4661935a801f015414080ad013a0aa4055850f0e4e03cc936867d0d4e16ec2cd87230a0e00a42ea810b001e1b0c224400f8006460cae5800f005657545474055850202b404e82a90156143c39380f324da19f435385bb0e461c64386850700520b141b991bd02720154af542c58cfa1a9c2dd960d058e04e603780fc815b027415480ab0a1e1c9c079926d0cfa1a9c2dd87230e321c3401483d30272098c1f3867d147e10644c885d507621b1495380ac827319f435385bb07e103ce04e87230e4e02ac1e98138815700a438c872705520b9c07992a11d963a142838281013a0b14055828507f20b1e7098448815703cc154870d0e32247c055841106f10b1638c872705520b9c079969728060fc2079c69d0d4a0a0438687190e4e1c8c04e828f005218cc93e83451c56194c48f846701e6334c120809908910aa616382a905890b1e14082c50a9e036c9508eca858b027451f82c4801f000c08391170f2610c490881b7135e003a162c72722424854140854f05d20742140c7270e4614f42a3839705020a3a154c3970e463552140c5470a7a0e5c98787190e4e1c8c04e92a10166509c90a8d530b0e28fc140828f2d2e0902140c2f704c109de15486230539068e0d181408497010c36f933484871dec89d90428333066414090be83b73c5c78d84231e29071e0e38104837710fcb4b41998a360a0475d8429215502a604e8198814702a405141ab83b6568a0b5d0991fb2430c4c78f2c82cf0fb4a3f814e824b06dc3d387972af60492094c1670e7e0892082c00301433b140b593bb21663f4c05090a70c12041400883c907c2427c2e2888f1fa642cc2ce8c1d2072107c2304105a14e18247e993bb009a3e540218105183a469c20f8d3a820b4eec8598fd31f2a010c12587c10ef2167408285e5213e0f849e98128820b010c9dd90b3009a12ac85b931d020a0f24a8b909e8253090c85b40a1a77642cc2ce8fd3009a06ac85b9353216202847ca81bb29b604a43e08779277642cc2f28105213d04a67ca8fd30d8e129402185bb277642cc125945b0f8e419c09484f5004906ee0d6832509e104a643587a7094a06ec094849928b613b48579067154214d2050c04d277606ac85b935321620fcc7e98dfd2166000438994c9207242141e4909f083e10ec2e282172e1e223c97281bd0f7e1b3436c86050c0e31bc41383cf001602846e383aa835742cc2ce8fd30da606ac85884a32c0d090e7e9931b1f2906ae3458375215e06ac0038f9482d73b140b590b4847b06b46ea42398ca2188a111c769137d078604e86ec803b0074b0c40cf8056078465484cf019e0652108c5f50d6a1bba0f0c02b03c232bc067820d89ce06520f0c08914ae1adc02f88f31931033e4cf8089995602240678194811308340f04035806a0224313878e83c3078464c92372df6021442941e183c232aa106ccad1956295c03c809b19322e9c28b85e9195e0f5c238800283c3137401541999be6065cb2782d9267505be0cc816f181106666018a3103322ca410d8c0b03c21924074876709be14ac22c84e1099214141d28aa712b630120b7d73d0ede300c518819916520784229806117fe05bc064852f0a7a0a8c93d943102860a24781419998060664553930f09c230220f0cc0103c2084410692272bf2301455384cf18050836108820d18050846518805f17f9078660081e10a0a084460484df180508469138c05099a300a0f0c50517fa13bc553850517fa08440f0939917fd078620f819903c108462748c0883334c3c0cc41e196522ff45ff8a310192300c0cdc38700f505be5188c0718162ffc6009443107e21c472a8c09108a1e8c987816f165106661088bfd03360784144819883c3066c60481e1032e13fc601419b84222ff41ac819a842330241e480b7045a27e45ed420d813a17fc86e8c1883cb017c28240c5813a1db4a7b4083adf6225a02fc19706aa031402f809d0eda1bac35c86ed00c2183c3958f9307ee0f240f283c90472050c10c851b0106065c19e819527fe08345438adb047a11fa106c09d0161017e03c809d0eda0184307872b07ee0f2411c805f0419031604e80610eda183c39580c500be1bb41fb83c9047209a4106c18723c20ca2062c09d0eda1bac35c86ed0c1e3e4c1fb8083079208e406281e584460842062c1430792065413493ff02562a1c56d823d2afa03b2041c3c90472065c04e8083018a079410282890dda09a40b4814327fe313409580c9005507960b483c92e7a02743b683f70421031627583c904720814062973d166503161e48239014a08142758b330792065c14480610106027406281e504d24ffc90840c5832e0d54144828b01060f2411c809d0eda1f54106848517d603141ce420d820e05a40a18083000608340648387165d0836052802b0246083475087b30cfd088e04e876d0a8e0ddc395421d813a1db425b802a840b0d540cb41eb86b2065e04e876d032e183c09e8df30e5e57e401b409d805202720e7c76906f50636b9e839a81d7265405240af8a5e25ba04ec0eb015e02748b1929d0481027604e80af0d420fbc0e68183830e09c455440eb858e02bc3b6925b0e8a22247898240819b006401391a7064e4c7204ec243015e1a840e7814304820274bbc813d23c21db4398806d2532) (q (ReplayFast.packedGroup 6 0x111c1718450822b03847c186ed01223e140d3900a81c30244537811501c21bb428282d705b60d240968263276a3eba08ac0e11f6e02441e4882d1f66038604883c900860454070811d2b82098c7c440e189560f241f080e122b9045604881750dda0672070c24b0aa6098c2c54063870a018c289842d25423f5a048cfd3012201e408283c926b5024603c8105070a37cc1e481c7094e12840a490c512f23f74860811502b602443268079020a0e141b680e12ba9056e03c81052a7a263c798414980f2041424784a1038e0e146f983c90136024c0a48fdb217e42ecaea953d1af245e20a4c079020a0e140a4815b297a5754a9e8fd482b7107c61b90b0829301e408285a7070a0524aea898f22f253346bc8f288293012c03c8105070a3f540318f0703e2563404f823c827f113c46184cb0d0600aa05dc0d901750436aea8002812f49747ca802b014a0524393923280d35c2c9b895c11165007e12c801e806f37cc09e96a3133e00da012c02504d23e1480381650dbe3f4a012c0971be640241e48069004a40e4134800307ce06d40dd4025883e025c6f9900900d2037c086800300024eec21d8025200e06bc7ff808702b504367e980971be60f24086813f200e1b7c0d0413f805201a2086c069021a00a4803410d870a025c6f983c90bc2079c1f3409780d204fc1c2802904c63f4c8038fc10b8e025c1c8841f267e36ac0dd810c812f098c7e080690052401c7e9813f1f0a57dc04b413f846e01a2086c385006657dc01d8eb11ff63f042e5806904760e4406f8285051200a41468fc51fc6320c804860b037e125cac6813f20060b3c0868fc8837f3fec01d8eb12bee06fc10981f102be07b480141e7a01257dc0da803b1d6206ee03581bb04764da40f8832b2006123c60841bb87c6026c8038fd30dbe07bc250848f200a54f480141a1840206820dac385041906861c28087201217b4155888d1ee613dc41192a1071e06162548f8482cb047c0b280032bee1784254933f08fa208440e88570ef206840c293cb1ff5068609e84f91fa506160c281751fa506160358185200a059400184a90bc24cfc64181a11ee607ba0d0c1bb0fb20b8a0c2c165000612a42f0933f0a360614804842d03dd061609e8df30ad2291a0b2c0692802500c8048087200a12940b293d3200a3ffc1e483e11ff617944438827030a400c33d81a109663c44b1541a1a3fa06d20c2c42709f90596b67806980d2402c1cc8f8480d3402c0c283850342081c0b2806926d237cc80481e707c6401c36981ef041b3dcc95084f683df08046d941e7870a09a41f34069830a0e14103816503de400c0d0900b0b56008c034806b03ce3f047fd94271246107c2ad416587920594832420783de400c0d08185070a28e420f820704d24cfa103d00b1fa61b5c33585ab254a0e220f7c11503de05fc0be893d042507be08a81e712be54f47e981a1030a402c36b81ef1b7a0e420f7c3c91be6402427b88912e81079e0e981cb0d2e0d420d0c185094e402a0c2d00b0092000c000801128024eec1f08ebf200e3fec36985e51116226c2cf86912b4e199474784a3200649bc98b8273200a4d94284844323e6579416141839aca19bcaa0415b9f9230348dc4007870a001a075c54701d504e61b095e48233005c010808f03cd03ce06495850be6038c0728009070500d640a87a110c24c8c01a92fe817b08b405b8184815b1c64386800f0e4602b429e8547261e5b3405e80f3242e3a14ba6899f261e5b3490b942702325904b2d4119a42e0a1411c809d098e48fc48f8379167103ce2a3809d005633444cf820c817b02b42a396cd00061c8c007809d0e321c3407983d7017a401a056c09d0e321c340798139200e003c39180ad280604e47b9845300060f5c7ff90090c12258c08c91c88273027405694030e321c34079800f0e4604e4a01800307ae027441787270892056c1dd9403001e1c34391828504720de4aea841f20a24de433985228273000c05ed13f0f5602f48ad40f38b66267205ec04710d902b6083872308a6003c04e882f005202b405b871300221e0c22592171906153c53484fb018602f470783fd22b6474440d8e3a817b44fc2568ffe815b1c8c014810708a6003c05680bd2d9a485c0018c83005612a47d58e0f1f6902f633d800f0e46150422584890b76391a056c09d105e112400787270e4649643a98465040e574497b82211c65003e3868719013a0a0400780550d4a02b405e8407068a0bbc22440bd8e461c9c007843f0a82516414740ad80aa1a74352800f087e1c9c391843d0e321c340078029086e247c1f340558052003c04e8a3f132210fc21b854105021c8c02a80ab015a042c05e83c50d86083c04e8138817b1c64386800f0a82027451f8055015602f4140806b00ea0ef422440bd883a00846a140ad88b6503ca5940ab801e10dc1f8805500d6003c04e843f0a821c3438c87270e461754466828f017a5164a2783b10d8a02ac7a181a124cd02aea2780990571015602a800f086e0a0428d80ab00f258341f3814f146608d45c240abac1a0f9c60a4055801e10dc21f854105021c9c391828f28b21d640f783eb013a2cdc224400f80521c6439382a905ce003ca0180ab2d2e4a84ae583f10305003e04e87230e4e0a041548507015600a428780f324da19f435385bb015a) (ReplayFast.packedGroup 6 0x1404b850519c6017c0bd8067045213a4608809b12da25c40b78767015200d419f8bf300ba06f40c8405d813621e201ac5390c9608a427484ed01ce4b5c7638d690526017436f85e7006a4dba054c00502f6017c03385390452025c28284e902de13b4073833d069e4b5c6b48bf3102a1b7c2f3814526de275c02d8034812f05bc0028067032e07ac19e8b2f259e0014033813d0a5a148410e8c2a800b019c27f81eb012e2c6c002806709be141426e851b012e07ac0548b2a800b017c04b806702de08ac46492c1067a001450c819700ce1414ad184e9068e026c5194005a49621c4918887710f6192c95f91d90ece465c11a924d0cde03bc18e831f071600140c2816d0d9e0c4c8ce8e7c815701549604097812e1414033821f00be14ac925887b102e065c47c816e812f137c033400983ea038c072800902420e0c1e4819a80bf017c0b74095819203ea02fc05f00ce141426f80ec80bf28f403380552582146c02f80a9029d019e0558c3b147605bc0338ab32152025c04a830f06120f245c680550c96089c3b4836f1e3a35a4406859d04aa0a92058c1c525e9019e51d8c3b015602c4aae8b8d01ce192c0ac850502de089c05e8067182a58e42f48931113a35a403c9231067a2fdc927932080cf02ac058955d18762e343258505147605bc1138067049e19bc918889d0dbe099a033d6fb0136056439b813125ea1d0c3a9826b0bc217f46b4833d00cd02c651d8c3b00aa05bc3b48133171902ae61d8a3b01562e34325816f044e1f7449a880d0bc248c4a4a866e815730b40588079020a0e1404880b51f2a02ac0eb40b580f2047c0e340b18122305461d85050bd209a485940ab815605bc05895eb182902c651d8c3b0bc202dc599821b2c7e24d2055c5ff01220fc204bca3b182a13bc0f2409582d2018485485ff03c101860488ec480ab0cf40cb4045a2f202d40c0403d82320caa00dd73d007a1dbc98796e12d46267c2b6851b03f607f402a801b013a28fc6f585bb0d7a1c9c35383190cfa49b405c80952ca2033a00dc03d261e267c0a196a32dc2006c01580eb032a139c7db812d1f5e3e1498b8cb31f1d006e00d80ed015601543b7856d03fe07f401e930f133e5a8c28d8061008a071480a901118061da404b84c3146e2dac0648c4f17e5025e076837508ca14145568a3720263092022c03d00364c3c1448108803702ac02a876f0ada07f401e930f133e5a8cb70806100361d4c80a8097067a146c24284c506760864282816f09ce280453d8a6f08fd006e05580550ede00f4987899f2d465b8402280b1090a1a346cc801b0b6a0e741f784bb09721c5437f850502de139c7318a7b067e2a92058c0ab007a4c3c4cf8143016246f455181d4816300f44cf9651015701542b981e0812f050c096905f1f5d015601e930f133e0114030805501fe02ac04b930f007a0184022899f00aa03fc05580c102860454058839f103e3b141ec807a822b4c3c3b7803d00c201144cf805501fe02ac1f883e90ba20a242fe8b5e8157050c05880ab073e4972055c853015503fe02a803d261e267c0a180b10055015601e930f133e5a8c030809d00aa03fc90b825081ff5a8c04e876f0ada07f4987899f2dc20114a138e852e9a045c07f4109820e56c451b40cfab62041a055c1430156017c6c687928157050c1978792812f0a240cb4083931e000a022c99f04d2018401e930f012e0f240a196e101563a14b4b81e1022a0244041838d2e9a01147b940ab812e00f4987814304d202ac1c681148157025cb51803d261e050c030826903c2045404880830156485a04bc26900c200f4987942905fe5a8c5f581e1020e025c0d5889680c3018401ec037007902e60158109032900f64cf96a301721c34b9e803d00564c3c052820506aa146c0ce81950212139c06782f52ac5033e0678d0314d606548118c63029a0b04b808531244e33b2084c0a50246033c26584e71a0629ac649822281731dbc961930f2d460d54b9e876f0e5a1bcc808803d00560294102819501720a3c13680cf09ce340c4018c8a817302940158195024630dc4f3403d86aa5a8cb9e803d021200f40b98127261e0d543b7872d0df21bec808819d051e462c94d8ec305aa08c405c417386aa1dbc39686fb2e7a06741cb9215051d049e1aa803d2d465cf490b810985b6267c61b403d840a5a8cb9e819d0ede4c3c34e82a9007a485ca138e8509123dcc4cf856d186e07f407f83c9008b000c022938281ff02b46488b10808b584c86f403d8d3a0674b51973d234e006c24483550052006400b86a527e20a3c3b7818d07920e3481c83850e1a0aa42b0819f0ea603fc2b696d103fe247c23283c709661b0c98090590f56041c093804502123ed401e8faa8213168c0db81091e8e516c0b984931dc901167cd8ec717ea011207fc029234e006c00c801705ea03fa0cfc0290972186c15d8d7504d5067601b83550545061632580e706c6067c10140f1a61e4ddc0784101806e0a3a078ca7d043201bc5518349158e03c43258a0301ce408c55781010f361e74918883d053609b40c2828f0c4a10d40c04185940603c40738ac70432408c55781010f3648c46b2824f15460d24a148241051a40420b2d2b90b290526001935b029200aa0add5f702b60614ae082632ea23e2a0adc4a91f6505260129370823b)))) (q (q (ReplayFast.packedGroup 6 0x3c9b4839102aa0194035960d002257546bf88c68083006c03e841f00820f24aea8093001e012c00186bf00f605040af89ea80fb177c020407b835a0d0406f809f18de085a020c269001e4da4035841f00220e1402040438dbe448a007c01b001e026c134800f01c2010c04c91a7001e09a41f383a500f601e40308263044a27ac9b983b114060594563407b84d2003c6f980430d8e0f24001815b0291010e007809b001e01ec1f0807900c20f241318009008601f45018ac5158e16e428b407d8086003c03d83e126ca27aa021c263001e01ec1f0841f1be601e4030826901c20f24363808105d6180c06b915b1f6644bc82485a90bf2508402181750f7e0c5401a8827256a52a203dc00f009b0f2420f810c809301bc05a4041ac1a5752019c2ed02c1003e00d800f0066013482e83808067003c09e826906aa035416d805f01b600cc0248263050a50a4742967903be02ac17692f48067000c09e828f017e02b438c870d05225754b06891f29bd007617682be8033501c0c08104801f003c9e98380801f00641c0813d092e09a420f80032baa5834035811d148e003c225401984c6107c134808f00065754b0689c907020064a6f83c12c1e16242ec83cb00be077ca5a4019883e000ca03838104c60d54056805f03be4ed47dc4009803601045d580550036001400480e5026e01ec591895112a628a407180a70ed205ec00e948d0af62e5c18587dd102a1ec43d084e300322eec29780f3031e04848a340198036001402a800901ca04dc053817b00f60074a46857b172e28a418587dd09c62ecc40a87b1101a0d540ef8ec500322c8c113895112a6038c1ae807d023e04ec195805700662f44b6a8541120636f2019c1930a4a070406180c701ee0e0c0a88424803b05ec002801b00aa0024072813706aa01ec5918a29044e029c2ed8815101a1ec440080af177600745e885251352047c16d805f054200a490290e5012a17a403e8bb2803b001402a801b0012039409b80a7145201ec591817b044e176c40a80af17760d5409e80eb012a15041d480fd1b7a4d2418586a5172e056415f8ae5003a00cc06e86031b3634ec7c040fd9f96422c2fc85a90f86225414a8daf0c6103ae00d800500aa002407281371452089c2ed88110fe60d5409e80e30af6077cb6a8b971d8e0a8418582f31f96422c271858280f7006c00280550012039409b8157028e026c06080df176601ec327817a81cb006c07180550cbe2a7a071c01b00aa0024273817a801300245ea40c9806e4542053c01b17a601060028355026e010204ac0951746006c09b8ba0812b02540f58b1c812b2e6c512801b01c62e82020c1970011006600c802104f22622004c65f02d203ac5eb895912ba1d9c5d6817b01ca2c9429592cf067a0cfc0028ba30af6077c0048bbd0082054c03e811f03ea03044db80a7048209ac3e6833880fb1bfcaf281df05b60e5402f92550d4a090415a830104be3ff2020cbad01ca2c945eb80eb02f614ac96780050cbe0cfc5d1857b17320cf40ef897710ea464c43d835d0ece2574114809503ea030c06381b10082040c201807d02a253140158f8480832eb40728b2517ae03ac0bd852b259e001419f8ba30cbe0cf40ef816912b225740048bbd178200ac02f925503e6010204ac33d03be047c0c340098a561d9c20f80c9167e002404a40e582f62eb432f80b710ce07dc5de890b01ca0d9a07dc9e11aa903be97a826514dd039645c80e481d704dc51540e5816e08b40ac836b0fa5038e0cb833d28ba05ea067c32b000902f605480bc818b09c401a40bd8052001c02e40a58152017204bc1790ff1021e1958186810b0214043402d816e074200bc28f002e0064016826081133fdc0b595d51862423a020c169010e025c0019519179e04bc1ed402b810e0f24008802b01120994014806700361124002875d027602f44f780a500824b42052c3d91d8d022604395ca80570f2400880870056107ca03951929d600a406293c90eba038a015c02b010e572c01b80b7010e00a400280890082509c88b408987920cac20581810e6e1d741e281f880830f24b7f8265000a006c09e80b7010e00840629303008200ac14c86a9268a06a40c0404180424c0c083804107925bfc2f08011027a0e1c04480a508920d740de83bd08323dbca7a95131a761da432286070c124b2423991430d923402062c3c904ca0044043801b027a019c20f8449077a031406740e3830231f2067d4f5017a501a062c9ef050a3ae205ec3d90411021e05e80b9012e043c06783c9010e4c7401980c5083e22bc0b481071f66038c803408787924c7401980c5083e22bc2dd8169000a058c135867d020e021c0728249116a177475996bf015a1132072c7c70f86049444a81c31f6a18c42ee86030539038e09287c7275d033e05c805c818b5b3402e40bda20e0cec43440b9870a0f2400840ab8156017205ac03701f902aeb12805e81530d54002409780520172033c2d50009017e169800480bb0b6c0024055840a001201ac01b142a015450380350155015650b801b142a137c5074035806a284c0e889ff0a42006c50a40358036285402e8195141e07444ff8a07006a015413a405d8036285409e86fd018a283c01ac4df142d001600d8005146e001403380970a0a338c2748c11013600d40a58b2e806b) (q (ReplayFast.packedGroup 6 0xb4401c800f017a09ac12287bf0fd6006400a80350b9250bc01882dd210259d4064403da57644da016c039048a1f043bc87c70f221efc41380192186168c0164035801e0fba016d0c308d6428a011c01500ce0e1400080208033008c01c800521a2008400a800f005a019c1208019009e01c401a841f2cf200a412692fd106a00444bf9184806b008c0168035001e005403382410042099400783f12baa004201ac00f002a019c1208265008100660078015005a019c1208023007243443e287fb0b520a3c01480410032107c9719179049a1b7c0bc8bfb266a0c4c02b85bf12490066011802d002a019c007824125fa008c016801500ce00a402095d500120d8c0078241049e00e486887c70f22053c41a864b003202243f28035007a4aec87d403d8cb2170c1ff40358c0e34ea016c02d00460a240418106805b008c1ec8002804f01fc18940238042003c05e826b070a00441f785dd0072001400a800100ce40e420f8d3b0c060de2010c0150152017a00bd4492e1900560028015021e005400b82cf000d005e0118015070a028405e800f04d60d5416d8187012e16ec00b8021285e009c691828e804f002401a80e7049e0a84136811b052e01ac3f192310b0e097c3f9880d005a0cc46e4875f0d5a2b8c1798aba8043005416d80bd001e09ac0108051007a03648d34021804e0a3a00bc01506aa0b6c2dd83850046028404b8f95001e061c05e826b049e0124a1780211a460ad409c828f002e09b412f821114be1d7c09480448093005405e925b2bc60d5416d85bb070a008c05080971f2a003c0c3826b049e0be40658889064604a43af804504da0a3c8b88c54808b002401a80e7052e07a43f3923110ee20341b88adb15c21294957402d9ab202aa013c01505b616ec1c280a1007209143e38797017a003c13582af05f60be4191944f0c06186c0858703033234ec79794092155008e00a8355040a008c01380bd001e02e48bd806e804f005405e8355040a008c167811300a6003c135825b05f60be41ad802705fa19dc00782fd051e2784117929a804f014c05e800f04d6096c1ad82dd03b2091c3e287fb005a01c4013893c805b014c05e800f04d6096c1ad828f13c201cc05e82dd03b2091c3e287fb004f08cc0b480ef0625008e00a80bd001e09ac16d81870b76008ca1780271a460ad400a82db0b7602f4007826b051e0cb413c806b04be3ff400d80a3001e21641ca882e804f005416d85bb0041008e00d8015017a003c13582f905b616ec19182fb04b60abc1588187004601441a880650079008e16d85bb001e002405e828f04da513c30d80a30216008c007818707de0e94138894f21e202345424023889a0e6a010c0bd001e02aca1780270046348c5ce828e8033192c0c14015800a00540168068802f046c1809300802b001400d806d002e020403d8015001e493c010828515d64e548c1813d247a012c00a800f249e0b0ca4f83c90032272c7198732803305a4007841f01b2021c02b917f0031008609e806d002e020403d804b23060054007924f04ca044c1478021056e308c0244021801e379c09e923d048e1f1c3c8924f02d2005416193fb2602513c2c485810d02527c92c80210606011409f83c90a9e5754360896b00fa0066104801880fb519c70e902e80f701b400b9183002a01dc03e807b010201b400b9183002a027c15b8101050e09ec19c80f1012a0a642984095801e3b1420f809528aa25e484e9703094614ec84b409fa306005416185890b1e08fc19a407d80da005c8c1801500ee04f403d808100da005c00a828f00fa0adc13d8339105d02560078ec5247a091c3e188950f8a226ca2a909b04164272024c339001e00ac024407b806e005c00a806d230601dc04085fb0bea01b400b8113002a0a3c08d830100f50206007826b00da005c8c1834b048e1f1c3c8942f049e0024376947f07da059c037864b1d8a00e40c187e324621fcc406808102d246bca3387dd0a1a3292040c06f0432575c76f407d822601eeab09300802f001400b8015003600a4132813d01621d7410289ea802f005c03682cf0009005e00d813d002e00142de800f04d60be412d825d002a0acc191808704fa0a3c059901504ed005e09e85bd001e09ac12e806d0226005403d9555002e1e6203dc233027a16f4376800f04d60be412d806d002a5dfc191807b1b26013c147944f027e01f404680f480fb08cc10a83a70a163f9203dc93d206901b6034800480d709841808023015501a600a805d001e00a40c3801b040a062a032c2331279012e0cb8015802a0b2c002401580da0052020c00f2b9500561448014807b0bec15f40158516000c00a83d9100a4d6a00ac00f02564844a03400f800a005404d800f02ba003c00a8041133e04f451c817f02fa03ec01e4041806e003c00a817f02fa02ec01e401f847620ca00ac01b027a098c0208269001e012c03c8015070a40e405086ed0022024c8e7804700d616041a0813506a606cc033827905924ed47f24015827a098c0208269001e012c03c8ff7048e1f043bc80650792024c0308047002a01a4035835305c206cc00f87ab2e5e090c0ed406b83462162034c7052e010056007804b0082019413482630d8e0052023c4772e760d0200ac3c9027a0f9c00180472baa01a423b973b0029019609e804104d2) (ReplayFast.packedGroup 5 0x186c007401387e2052c054855500a209ac003832507de45ec00985dd002a01dc6f585bb0039005619282db24a2500c2dd81dc801f042c0074007adba001404d96fb04d6005400396fa802b0b3c2dd903907de45ec0118170802300047e9400f889a000480281071f0a04440dc400d807610b4237857912e5002e000905880073f8c000c003051a0002001c00d0022002c00781170005002e00780030482005441a800f001a000c1208001000a005400c805f009e002c038967880170034005800f000600a4008921f0041004600b8002801b00440268011083e0054007800d04d620d4010c00f00163b147fb947f048e57543e08ed51d9a1de412b40118002001400a800f017a014421d826b002201d42ee88350726012200cc2890001004600780bd0002001400a83ef0512058a000c001001b00a4001c0150efe0012000c037001a0f240078001007e1f1c411800b24224ec4001400d801e09ac00680108003008400c9039002a019c1c28000803300840298011001e09ac2ee8075000a005413088350b9205c41c9801904fe0a0c03380310642008c013801b053d009eaf180cd1a5d008e92b939306850066188840905790046007800b0022379c01f947f0f8e208c00c921127610066007947f00163b1476686551da9004600c800f070a0fbc0084019802a017c0078019001200141a98187043209ac127800b07de03140a780e71aca5e0c3f34019801e073200bd0390041002e01b8023001e002c120802725fa003600a88348017005403382890072008c91e82490f8e208c0058017004600640168039247a09243e287fb002a0994006402d80460054013800f04d64bf441a4027804e00a40138019001e008c0e48039247a09243e38791104600b4132817903c500b684d94492189009e00c802300723fdc01682490f8e1e4401e8c392261002e00a800b004e00a401a40278016010400c8039001e09ac7fb82490f8a1fec02285452baa426c0218179004d011601c800b00823fdc12487c10ef21f1c3c887bf104e030400c800f01a6575484d912321fa47e42f594671d06545c0bb864901d21b6a020c021009e001400780bd04d6011403a85dd008240e42dd843b00930a1400ec26101b20072022c0bd001e3614020c015006b0a24033400b803200e400a802300160994014923d04921f1c3e288230ff600349d88019001e3dba006d09b20ea40dc89382df0619002e00c8039002a003c7fb8545049257543df87c70f82426c83a8f4d224605e45fd86df0fd61e443cb87790116002c006805900b617bc99a8315172203e406882ad028a170445195ce804700840118713000a))) (q (ReplayFast.packedGroup 4 0x2c0334015800217fc0548007005237cc05e800f0bfa17dc033828f023600fc90b94e280270994000400f8792018401680059d520012006c00100520292003c001005217dc2fe82650152019c00380010bfe02f46f9924f00a24ed402180b10301002e0c08aeb0085001e00080bd1be60f24030802d1d5200a4002c01d0032019c02e800d00ae472401385790c121df400b849b04de0082000c0551be6003c0008005002237cc00782630012001c0548079051e09b49e38225002500166f9800f000237cc007800525e21d04b13801104c60264049800701520a3c01d801526e6002cb8040158016408a002cdf3002a0012007c00f0009009602380048003000401240578002018a029c0011ee501461808004809b077c002404b93ba0012024cd550009011631c80048087000457d40418646001201fc9ab000900f60008a8e8077334c0024039aa3e001201ad381000900c615f8004805f0acc002402d80023f32013c0011fad008e0008fca804300047ea401d80023f6a00cc0011fb9005e0008fd0802b003c13180a9000e0024048801526e6006c4f540158002086403c8025002609b42aa4013958e1e24501400f8296004c00380a907e245ec0078053003656347f2400f84d60fbc2ee917b050a0b6c02f802f24a216ec17d944f053a) (q (ReplayFast.packedGroup 3 0x6c09e800b000e056401c825b019e057401a804104fa0034024400b8e3e439401186df029e32940998a64800702a402e809d0152017402f80090016061c03c82630036036c026805f276a04f40008003007a49c450f80ed191a145c8cd86df039d003606c80b300a6132a005c0a903120172003c06f0021000600382690001001e009800d000200a400380a900ce044c005802f0672003c142804f000217f42fb8df300ee421cb9d8c37004a072c0e988eb054e4dac12982e50065003e00080a9005237cc05e800f00ce002c0178339001a0a3c13e8617034a0714018400b802a0a1400085ff015200a46f980bd001e) (ReplayFast.packedGroup 2 0xd8001000620bc09e804a8007015400180a9000e0014134802a800b001c132800104d200a405e80a9003604f40e292f500de00b40028ec4800f02a40018001000e023c022815502fe00dc00f40078152000c00380852b95001e927826b0152002400180b70002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34494 : (runProg 6 (evenMask 217) (s34494,get4 s34494 0) p34494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h44 h82 h84 h86 h88 h92 h104 h106 h108 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34494 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R Z7268 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z745 79),(R (R Z4737 u26 26) u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1896,(R (R Z5534 u26 26) u96 96),Z1896,Z1896⟩,⟨(R Z2694 u120 120),(R (R (R Z6467 u40 40) u92 92) u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z154,Z3769,(R (R Z7616 u40 40) u104 104),Z154⟩,⟨(R Z1075 u87 87),Z4911,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2128,Z5670,Z2128,Z2128⟩,⟨(R u113 Z2953 113),Z6672,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4078 u96 96),(R (R Z7741 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1389 u92 92),(R Z5029 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2304,Z5812,Z2304,Z2304⟩,⟨(R u127 Z3162 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4415 u26 26),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5419 u26 26) u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6104 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,(R Z7042 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3637,(R Z7339 u92 92),(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R Z4764 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1929,(R (R Z5556 u26 26) u120 120),Z1929,Z1929⟩,⟨(R u113 Z2745 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R Z7657 u92 92),(R u1 Z195 1)⟩,⟨Z1235,(R Z4964 u87 87),Z1235,Z1235⟩,⟨(R u44 Z2147 44),(R Z5713 u96 96),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u126 Z3004 126),(R (R Z6741 u40 40) u104 104),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨Z466,Z4142,Z7764,Z466⟩,⟨Z1464,(R (R Z5095 u87 87) u106 106),Z1464,Z1464⟩,⟨Z2352,(R (R Z5844 u106 106) u120 120),Z2352,Z2352⟩,⟨(R u126 Z3219 126),(R Z6971 u92 92),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4502 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1762 u106 106),(R Z5450 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2544 49),(R Z6175 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3397,Z7131,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3684,(R (R Z7370 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4827 u72 72) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1967,(R Z5587 u96 96),Z1967,Z1967⟩,⟨(R u126 (R u86 Z2799 86) 126),(R (R Z6576 u40 40) u104 104),(R u126 (R u86 Z2799 86) 126),(R u126 (R u86 Z2799 86) 126)⟩⟩,⟨⟨Z247,Z3880,(R Z7684 u92 92),Z247⟩,⟨Z1282,Z4983,Z1282,Z1282⟩,⟨(R Z2237 u108 108),(R Z5748 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6819 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4314 u26 26) u87 87),(R (R Z7801 u40 40) u104 104),(R Z507 u106 106)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5125,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u126 Z2382 126),(R Z5962 u82 82),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3248 127),Z6992,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z693,(R Z4546 u96 96),Z693,Z693⟩,⟨Z1813,(R Z5486 u87 87),Z1813,Z1813⟩,⟨(R u49 Z2595 49),(R Z6232 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3489,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3739,(R (R Z7471 u40 40) u104 104),(R u1 Z102 1)⟩,⟨(R Z969 u87 87),(R (R Z4861 u72 72) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2024 u104 104),(R Z5618 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6631 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z295 u72 72),(R Z3998 u72 72),(R (R Z7712 u40 40) u104 104),(R Z295 u72 72)⟩,⟨Z1344,(R (R Z5009 u96 96) u120 120),Z1344,Z1344⟩,⟨(R u44 Z2255 44),(R Z5776 u120 120),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3093,(R (R Z6856 u40 40) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),(R Z4374 u26 26),Z7837,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5161,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2454,(R Z6054 u92 92),Z2454,Z2454⟩,⟨(R u63 Z3269 63),Z7015,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z717,(R (R Z4664 u106 106) u120 120),Z717,Z717⟩,⟨Z1848,(R (R Z5514 u26 26) u106 106),Z1848,Z1848⟩,⟨Z2647,(R (R Z6322 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3536,(R Z7239 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3602,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z749 79),(R Z4741 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1901,(R (R Z5538 u26 26) u96 96),Z1901,Z1901⟩,⟨(R u49 Z2706 49),(R Z6482 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3794,(R Z7640 u92 92),(R Z165 u20 20)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4915,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R Z2134 u106 106),(R Z5677 u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2961,(R Z6714 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),Z4087,Z7746,(R u1 Z414 1)⟩,⟨Z1400,(R (R Z5039 u106 106) u120 120),Z1400,Z1400⟩,⟨Z2327,(R Z5819 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3166 127),(R Z6906 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4428 u96 96),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1733,(R (R Z5423 u26 26) u87 87),Z1733,Z1733⟩,⟨(R u113 Z2531 113),Z6132,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3341,Z7058,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3644,(R (R Z7346 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z767 15),(R (R Z4809 u72 72) u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1933,(R (R Z5566 u26 26) u106 106),Z1933,Z1933⟩,⟨Z2765,Z6547,Z2765,Z2765⟩⟩,⟨⟨(R u1 Z211 1),Z3842,(R Z7663 u92 92),(R u1 Z211 1)⟩,⟨(R Z1257 u26 26),(R Z4969 u26 26),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 Z2151 44),(R Z5719 u96 96),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3018,(R (R Z6752 u82 82) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z482 u26 26),Z4153,(R (R Z7769 u40 40) u104 104),(R Z482 u26 26)⟩,⟨Z1470,(R (R Z5104 u26 26) u96 96),Z1470,Z1470⟩,⟨Z2359,(R (R Z5850 u106 106) u120 120),Z2359,Z2359⟩,⟨(R u126 Z3223 126),(R Z6976 u92 92),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4520 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1787,(R (R (R Z5457 u87 87) u96 96) u106 106),Z1787,Z1787⟩,⟨(R u49 Z2548 49),(R Z6191 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R (R Z7138 u40 40) u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3699,(R (R Z7380 u40 40) u104 104),(R u65 Z62 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4838 u72 72) u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1972 u104 104),Z5596,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2814 63),Z6600,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z262,Z3885,Z7689,Z262⟩,⟨Z1287,Z4989,Z1287,Z1287⟩,⟨(R u44 Z2243 44),Z5755,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3074 44),Z6835,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4328 u87 87) u96 96),Z7813,(R Z511 u106 106)⟩,⟨(R u86 Z1531 86),(R Z5144 u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2389,Z5998,Z2389,Z2389⟩,⟨(R u127 Z3252 127),Z6997,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z697,Z4576,Z697,Z697⟩,⟨Z1818,(R (R (R Z5491 u87 87) u106 106) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2609 49),Z6264,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3496,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3746,(R Z7575 u92 92),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4872 u72 72),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2029,(R (R Z5635 u106 106) u120 120),Z2029,Z2029⟩,⟨(R u49 Z2917 49),(R (R Z6640 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4014 u72 72),(R (R Z7717 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1351,(R Z5014 u106 106),Z1351,Z1351⟩,⟨(R u44 Z2259 44),(R Z5786 u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R Z3119 u92 92),(R (R Z6866 u40 40) u104 104),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z565,(R Z4382 u26 26),Z7849,Z565⟩,⟨Z1619,Z5168,Z1619,Z1619⟩,⟨(R Z2503 u108 108),Z6070,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3273 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z721,(R Z4682 u120 120),Z721,Z721⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5518 u26 26) u120 120),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2664,Z6411,Z2664,Z2664⟩,⟨Z3543,(R Z7246 u82 82),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3616,(R Z7290 u82 82),(R u1 Z14 1)⟩,⟨(R u79 Z753 79),(R Z4745 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,(R (R Z5544 u26 26) u106 106),Z1911,Z1911⟩,⟨(R u113 Z2727 113),Z6496,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z176,Z3810,(R Z7644 u92 92),Z176⟩,⟨Z1141,(R (R Z4952 u26 26) u87 87),Z1141,Z1141⟩,⟨(R u44 Z2139 44),(R Z5691 u106 106),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R Z2988 u26 26) u62 62),Z6723,(R (R Z2988 u26 26) u62 62),(R (R Z2988 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z437 65),Z4106,(R (R Z7751 u40 40) u104 104),(R u65 Z437 65)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5045,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2342,Z5826,Z2342,Z2342⟩,⟨(R u126 Z3211 126),(R Z6913 u82 82),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4458 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1737,(R (R Z5432 u87 87) u96 96),Z1737,Z1737⟩,⟨(R u113 Z2535 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,(R Z7107 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,Z7354,(R u65 Z34 65)⟩,⟨(R u79 Z791 79),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1943,(R (R Z5570 u26 26) u106 106),Z1943,Z1943⟩,⟨(R (R Z2778 u22 22) u62 62),Z6559,(R (R Z2778 u22 22) u62 62),(R (R Z2778 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z226 65),Z3849,(R (R (R Z7669 u40 40) u92 92) u104 104),(R u65 Z226 65)⟩,⟨Z1264,(R Z4974 u26 26),Z1264,Z1264⟩,⟨Z2156,(R Z5730 u96 96),Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z486,(R Z4162 u106 106),(R (R Z7780 u40 40) u104 104),Z486⟩,⟨Z1491,(R Z5109 u26 26),Z1491,Z1491⟩,⟨(R Z2369 u62 62),Z5858,(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u126 Z3227 126),(R Z6981 u92 92),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨Z679,(R Z4530 u96 96),Z679,Z679⟩,⟨Z1796,(R (R Z5466 u87 87) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2568 113),(R Z6203 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3456,(R (R Z7154 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3706,(R Z7423 u92 92),(R u65 Z68 65)⟩,⟨Z934,(R Z4845 u72 72),Z934,Z934⟩,⟨(R Z1976 u104 104),(R (R Z5601 u96 96) u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2846 127),Z6608,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z3915 u87 87),Z7695,(R Z272 u22 22)⟩,⟨Z1333,(R Z4999 u120 120),Z1333,Z1333⟩,⟨(R u44 Z2247 44),Z5759,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3084,Z6842,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z524 15),(R Z4353 u87 87),(R (R Z7821 u40 40) u104 104),(R u15 Z524 15)⟩,⟨(R u126 Z1536 126),Z5152,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6006,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z7001,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z706,Z4606,Z706,Z706⟩,⟨(R u44 Z1826 44),(R Z5499 u87 87),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2623 113),Z6272,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,(R (R Z7230 u82 82) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,Z7586,(R u65 Z128 65)⟩,⟨Z1038,(R (R (R Z4886 u72 72) u106 106) u120 120),Z1038,Z1038⟩,⟨Z2104,(R Z5653 u96 96),Z2104,Z2104⟩,⟨(R u49 Z2930 49),(R (R Z6646 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4034 u72 72),Z7731,(R u79 Z341 79)⟩,⟨Z1361,Z5019,Z1361,Z1361⟩,⟨(R u44 Z2263 44),(R Z5797 u106 106),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R (R Z3123 u92 92) u108 108),Z6873,(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨Z579,(R (R Z4395 u26 26) u106 106),Z579,Z579⟩,⟨(R Z1631 u24 24),(R (R Z5175 u106 106) u120 120),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2510 49),(R (R Z6076 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3296 127),Z7026,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4698 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5523 u26 26),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z2673 u20 20),(R (R Z6424 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3561,(R Z7251 u82 82),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7321,(R u65 Z20 65)⟩,⟨(R u15 Z759 15),(R (R Z4754 u26 26) u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1920,(R Z5551 u26 26),Z1920,Z1920⟩,⟨(R u113 Z2738 113),Z6536,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3817,(R Z7649 u92 92),(R u84 Z183 84)⟩,⟨(R Z1151 u24 24),(R Z4957 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2143,(R Z5708 u96 96),Z2143,Z2143⟩,⟨(R u126 Z2992 126),(R Z6731 u82 82),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4116,Z7756,(R u65 Z447 65)⟩,⟨Z1452,(R Z5054 u120 120),Z1452,Z1452⟩,⟨Z2347,(R Z5839 u106 106),Z2347,Z2347⟩,⟨(R u126 Z3215 126),(R (R Z6925 u40 40) u104 104),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4478,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1757,(R Z5441 u87 87),Z1757,Z1757⟩,⟨(R u113 Z2540 113),Z6162,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R Z7114 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,Z7361,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4820 u26 26) u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1956,(R Z5579 u26 26),Z1956,Z1956⟩,⟨(R u86 Z2789 86),Z6568,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3864,(R Z7674 u92 92),(R u65 Z237 65)⟩,⟨Z1273,Z4979,Z1273,Z1273⟩,⟨(R u44 Z2198 44),(R (R Z5736 u96 96) u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3051 127),Z6784,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z497,Z4176,Z7795,Z497⟩,⟨Z1497,(R Z5116 u96 96),Z1497,Z1497⟩,⟨(R Z2373 u62 62),Z5883,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u63 Z3235 63),(R (R Z6985 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z689,(R Z4538 u96 96),Z689,Z689⟩,⟨Z1800,(R (R Z5474 u87 87) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2573 113),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3464,Z7159,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3730,Z7444,(R u1 Z89 1)⟩,⟨(R Z941 u20 20),(R (R (R Z4852 u72 72) u96 96) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2002 u40 40),(R Z5610 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2870,Z6624,Z2870,Z2870⟩⟩,⟨⟨(R u86 Z283 86),(R Z3974 u72 72),Z7702,(R u86 Z283 86)⟩,⟨(R Z1339 u82 82),(R Z5004 u96 96),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u44 Z2251 44),(R Z5770 u106 106),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u44 Z3088 44),Z6847,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4361 u87 87),(R (R Z7829 u40 40) u104 104),(R u79 Z544 79)⟩,⟨(R u126 (R u86 Z1546 86) 126),Z5157,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6026,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z712,Z4644,Z712,Z712⟩,⟨(R u44 Z1833 44),(R Z5509 u26 26),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2634 113),(R Z6302 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3521,(R (R Z7235 u82 82) u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3763,(R (R Z7605 u40 40) u104 104),Z141⟩,⟨(R u86 Z1057 86),(R Z4899 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2109,(R (R Z5660 u96 96) u120 120),Z2109,Z2109⟩,⟨(R u113 Z2943 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z364,(R Z4044 u72 72),Z7737,Z364⟩,⟨Z1381,Z5024,Z1381,Z1381⟩,⟨(R u44 Z2268 44),Z5803,(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6884 u82 82),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4408 u26 26),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5183,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2518 49),Z6094,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,Z7034,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),Z4714,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1886,(R (R Z5529 u26 26) u120 120),Z1886,Z1886⟩,⟨Z2687,(R Z6462 u92 92),Z2687,Z2687⟩,⟨Z3582,(R Z7256 u82 82),Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z746 79),(R Z4738 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1897,(R (R (R Z5535 u26 26) u96 96) u106 106),Z1897,Z1897⟩,⟨Z2700,(R (R (R Z6468 u40 40) u92 92) u104 104),Z2700,Z2700⟩⟩,⟨⟨Z159,Z3771,(R (R Z7617 u40 40) u104 104),Z159⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4912,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2130 u106 106),Z5672,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2955 113),Z6706,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4084,Z7742,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1390 u92 92),Z5034,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2318,(R Z5814 u120 120),Z2318,Z2318⟩,⟨(R u127 Z3163 127),Z6897,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4416 u26 26),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5420 u26 26) u87 87) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2528 113),Z6110,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R Z7043 u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3639,Z7343,(R u65 Z25 65)⟩,⟨(R u15 Z764 15),(R Z4766 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1930,(R Z5557 u26 26),Z1930,Z1930⟩,⟨Z2750,(R (R Z6543 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3831,(R Z7658 u92 92),(R u1 Z200 1)⟩,⟨Z1247,(R Z4966 u26 26),Z1247,Z1247⟩,⟨(R u44 Z2148 44),(R (R Z5714 u96 96) u120 120),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3006,Z6742,Z3006,Z3006⟩⟩,⟨⟨Z472,(R Z4146 u96 96),Z7766,Z472⟩,⟨Z1465,(R Z5098 u87 87),Z1465,Z1465⟩,⟨Z2353,(R Z5845 u106 106),Z2353,Z2353⟩,⟨(R u126 Z3220 126),(R Z6972 u92 92),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u79 Z657 79),Z4506,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1763 u106 106),(R Z5452 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2545 49),(R Z6176 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3399,Z7133,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3686,Z7375,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4828 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1968,Z5588,Z1968,Z1968⟩,⟨Z2806,Z6580,Z2806,Z2806⟩⟩,⟨⟨Z249,Z3881,(R Z7685 u92 92),Z249⟩,⟨Z1283,(R Z4984 u106 106),Z1283,Z1283⟩,⟨(R Z2238 u108 108),(R (R Z5750 u96 96) u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6820 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z508 u106 106),(R Z4318 u87 87),(R (R Z7802 u40 40) u104 104),(R Z508 u106 106)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u62 62),(R Z5138 u96 96),(R (R (R Z1522 u22 22) u26 26) u62 62),(R (R (R Z1522 u22 22) u26 26) u62 62)⟩,⟨Z2383,Z5970,Z2383,Z2383⟩,⟨(R u127 Z3249 127),Z6993,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z694,(R Z4561 u106 106),Z694,Z694⟩,⟨Z1814,(R (R Z5488 u87 87) u106 106),Z1814,Z1814⟩,⟨(R u49 Z2596 49),(R Z6248 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3491,(R Z7191 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3742,(R (R Z7473 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4865 u72 72) u120 120),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2025 u104 104),Z5623,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6632 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4002 u72 72),(R (R Z7714 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1345,(R Z5010 u96 96),Z1345,Z1345⟩,⟨(R u44 Z2256 44),Z5777,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3099,Z6860,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z556 79),(R Z4375 u26 26),Z7839,(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5162 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2478 u40 40),Z6062,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3270 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z718,(R Z4668 u106 106),Z718,Z718⟩,⟨Z1854,(R Z5515 u26 26),Z1854,Z1854⟩,⟨Z2652,(R (R Z6323 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3539,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z750 79),(R Z4742 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1905,(R (R (R Z5539 u26 26) u96 96) u120 120),Z1905,Z1905⟩,⟨(R u49 Z2707 49),(R Z6483 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3797,(R Z7641 u92 92),(R Z166 u20 20)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4917,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2135,Z5678,Z2135,Z2135⟩,⟨Z2965,(R Z6719 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),(R Z4096 u106 106),Z7747,(R u1 Z415 1)⟩,⟨Z1401,(R Z5040 u106 106),Z1401,Z1401⟩,⟨Z2328,(R (R Z5820 u106 106) u120 120),Z2328,Z2328⟩,⟨(R u126 Z3208 126),(R Z6907 u82 82),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4434,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1734,(R (R (R Z5424 u26 26) u87 87) u106 106),Z1734,Z1734⟩,⟨(R u113 Z2532 113),Z6138,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R (R Z7061 u40 40) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3645,Z7350,(R u65 Z30 65)⟩,⟨(R u15 Z768 15),(R (R Z4811 u72 72) u87 87),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1934,(R (R Z5567 u26 26) u106 106),Z1934,Z1934⟩,⟨(R (R Z2775 u22 22) u62 62),Z6548,(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩⟩,⟨⟨(R u1 Z213 1),Z3843,(R Z7665 u92 92),(R u1 Z213 1)⟩,⟨(R Z1259 u26 26),(R Z4970 u26 26),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2152 44),(R Z5721 u96 96),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3025 63),(R Z6753 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4154,Z7774,(R Z483 u26 26)⟩,⟨Z1471,(R Z5105 u26 26),Z1471,Z1471⟩,⟨Z2361,Z5853,Z2361,Z2361⟩,⟨(R u126 Z3224 126),(R Z6978 u92 92),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z669,(R Z4522 u96 96),Z669,Z669⟩,⟨Z1788,(R (R Z5460 u87 87) u96 96),Z1788,Z1788⟩,⟨(R u49 Z2549 49),(R Z6196 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R (R Z7145 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R (R Z7381 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4839 u72 72),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1973 u104 104),(R Z5598 u96 96),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2815 63),(R (R Z6602 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3886,(R (R Z7690 u40 40) u104 104),(R Z268 u22 22)⟩,⟨Z1320,(R Z4991 u96 96),Z1320,Z1320⟩,⟨(R u44 Z2244 44),Z5756,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3075,Z6837,Z3075,Z3075⟩⟩,⟨⟨Z512,(R Z4334 u87 87),Z7817,Z512⟩,⟨Z1532,(R Z5146 u96 96),Z1532,Z1532⟩,⟨(R u126 Z2390 126),(R (R Z6002 u40 40) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3253 127),Z6998,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z702,Z4584,Z702,Z702⟩,⟨(R u44 Z1820 44),(R (R Z5492 u87 87) u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2610 49),(R (R Z6266 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R (R Z7227 u82 82) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3747,(R (R Z7581 u40 40) u104 104),(R u65 Z118 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z4874 u72 72),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2083,(R Z5636 u106 106),Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R (R Z6642 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4022 u72 72) u106 106),Z7728,(R u15 Z314 15)⟩,⟨Z1355,Z5015,Z1355,Z1355⟩,⟨(R u44 Z2260 44),(R Z5789 u106 106),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z6867 u40 40) u104 104),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4386 u26 26),Z7850,(R u44 Z569 44)⟩,⟨(R Z1627 u24 24),(R Z5172 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2504 u104 104),(R (R Z6073 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3274 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z722,Z4686,Z722,Z722⟩,⟨(R Z1867 u104 104),(R Z5519 u26 26),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2670 u20 20),Z6412,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3553,(R Z7248 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3617,(R Z7291 u82 82),(R u1 Z16 1)⟩,⟨(R u79 Z754 79),(R Z4746 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1913,(R Z5545 u26 26),Z1913,Z1913⟩,⟨(R u113 Z2731 113),(R (R Z6506 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3811,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u84 Z177 84)⟩,⟨Z1142,(R Z4953 u87 87),Z1142,Z1142⟩,⟨(R u44 Z2140 44),Z5700,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2989 u26 26),(R (R Z6724 u40 40) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),Z4108,(R (R Z7752 u40 40) u104 104),(R u65 Z440 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5049,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2343,Z5828,Z2343,Z2343⟩,⟨(R u126 Z3212 126),Z6921,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u15 Z622 15),Z4462,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1750,(R Z5433 u87 87),Z1750,Z1750⟩,⟨(R u113 Z2536 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3359,(R Z7108 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3661,(R (R Z7355 u40 40) u104 104),Z35⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4816 u26 26) u72 72),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1944,(R Z5573 u26 26),Z1944,Z1944⟩,⟨(R (R Z2779 u22 22) u62 62),Z6562,(R (R Z2779 u22 22) u62 62),(R (R Z2779 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R (R (R Z7670 u40 40) u92 92) u104 104),(R u65 Z227 65)⟩,⟨Z1265,(R Z4975 u26 26),Z1265,Z1265⟩,⟨Z2189,(R (R Z5732 u96 96) u106 106),Z2189,Z2189⟩,⟨(R u127 Z3045 127),(R Z6761 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z488,Z4166,(R (R Z7781 u40 40) u104 104),Z488⟩,⟨Z1494,(R Z5111 u26 26),Z1494,Z1494⟩,⟨Z2370,(R Z5860 u120 120),Z2370,Z2370⟩,⟨(R u126 Z3228 126),Z6982,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨Z680,(R Z4532 u96 96),Z680,Z680⟩,⟨Z1797,(R Z5469 u87 87),Z1797,Z1797⟩,⟨(R u113 Z2569 113),(R Z6204 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3458,(R (R Z7155 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R Z7431 u92 92),(R u65 Z70 65)⟩,⟨Z935,(R Z4847 u72 72),Z935,Z935⟩,⟨Z1977,(R Z5604 u96 96),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6614,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z273 u22 22),(R Z3930 u96 96),Z7696,(R Z273 u22 22)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5000,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u44 Z2248 44),(R Z5761 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u44 Z3085 44),Z6844,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4355 u87 87),(R (R Z7822 u40 40) u104 104),(R u15 Z531 15)⟩,⟨(R u86 Z1543 86),Z5153,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6014,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,Z4608,Z708,Z708⟩,⟨(R u44 Z1827 44),(R (R Z5503 u87 87) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2624 113),Z6280,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R (R Z7590 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R Z1045 u22 22),(R (R Z4887 u72 72) u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2105,(R Z5654 u96 96),Z2105,Z2105⟩,⟨(R u49 Z2932 49),(R (R Z6647 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4036 u72 72),Z7733,(R u79 Z344 79)⟩,⟨Z1363,Z5021,Z1363,Z1363⟩,⟨(R u44 Z2264 44),(R Z5798 u106 106),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3124,Z6880,Z3124,Z3124⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4396 u26 26) u106 106),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1659,(R Z5176 u106 106),Z1659,Z1659⟩,⟨(R u49 Z2511 49),Z6078,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,Z7031,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),Z4704,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,(R (R Z5525 u26 26) u106 106),Z1871,Z1871⟩,⟨Z2681,Z6428,Z2681,Z2681⟩,⟨Z3575,(R Z7253 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R (R Z7325 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),(R (R Z4757 u72 72) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1922,(R (R Z5552 u26 26) u106 106),Z1922,Z1922⟩,⟨(R u113 Z2739 113),Z6539,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3823,(R Z7650 u92 92),(R u84 Z187 84)⟩,⟨(R Z1153 u24 24),(R (R Z4959 u87 87) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2144,(R (R Z5710 u96 96) u106 106),Z2144,Z2144⟩,⟨Z2995,(R Z6736 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z449 65),(R Z4130 u87 87),Z7757,(R u65 Z449 65)⟩,⟨Z1453,(R (R Z5088 u26 26) u87 87),Z1453,Z1453⟩,⟨Z2348,(R (R Z5840 u106 106) u120 120),Z2348,Z2348⟩,⟨(R u126 Z3216 126),Z6930,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4488 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1759 u106 106),(R (R Z5443 u87 87) u96 96),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2541,Z6164,Z2541,Z2541⟩,⟨Z3392,(R (R Z7121 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R (R Z7363 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4822 u26 26) u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1957,(R (R Z5581 u26 26) u120 120),Z1957,Z1957⟩,⟨(R u126 Z2796 126),Z6572,(R u126 Z2796 126),(R u126 Z2796 126)⟩⟩,⟨⟨(R u65 Z238 65),Z3866,(R Z7676 u92 92),(R u65 Z238 65)⟩,⟨Z1274,(R Z4980 u96 96),Z1274,Z1274⟩,⟨Z2229,(R Z5739 u96 96),Z2229,Z2229⟩,⟨(R u127 Z3056 127),Z6790,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z499,(R Z4178 u120 120),(R (R Z7797 u40 40) u104 104),Z499⟩,⟨Z1499,Z5117,Z1499,Z1499⟩,⟨Z2376,(R Z5907 u92 92),Z2376,Z2376⟩,⟨(R u63 Z3238 63),Z6986,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z690,(R Z4540 u96 96),Z690,Z690⟩,⟨Z1808,(R Z5477 u87 87),Z1808,Z1808⟩,⟨(R u113 Z2575 113),(R Z6212 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3465,Z7162,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3732,(R (R Z7446 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R u84 Z951 84),(R (R Z4855 u72 72) u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2015,Z5613,Z2015,Z2015⟩,⟨(R Z2881 u24 24),Z6626,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u86 Z290 86),(R Z3978 u72 72),(R (R Z7705 u40 40) u104 104),(R u86 Z290 86)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5005 u96 96) u106 106),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R u44 Z2252 44),(R (R Z5771 u106 106) u120 120),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3089,(R (R Z6849 u40 40) u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z545 79),(R Z4362 u87 87),(R (R Z7830 u40 40) u104 104),(R u79 Z545 79)⟩,⟨Z1553,(R Z5158 u106 106),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6030,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z7010,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z714,(R Z4652 u106 106),Z714,Z714⟩,⟨Z1834,(R (R Z5510 u26 26) u96 96),Z1834,Z1834⟩,⟨(R u113 Z2635 113),Z6310,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3522,(R (R Z7236 u82 82) u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z146,Z3764,(R (R Z7612 u40 40) u104 104),Z146⟩,⟨(R u86 Z1058 86),(R Z4907 u26 26),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2121,(R Z5661 u96 96),Z2121,Z2121⟩,⟨(R u113 Z2946 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4062 u87 87),Z7738,(R Z374 u24 24)⟩,⟨Z1382,Z5025,Z1382,Z1382⟩,⟨Z2295,(R Z5804 u120 120),Z2295,Z2295⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6889 u92 92),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z586,(R (R Z4410 u26 26) u120 120),Z586,Z586⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5188,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6096,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,Z7035,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z742 79),Z4716,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1892,(R Z5530 u26 26),Z1892,Z1892⟩,⟨(R u84 Z2688 84),(R Z6464 u92 92),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3585,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3598,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z747 79),(R Z4739 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1899,(R (R Z5536 u26 26) u96 96),Z1899,Z1899⟩,⟨(R u49 Z2701 49),(R Z6470 u92 92),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3774,(R (R (R Z7636 u40 40) u92 92) u104 104),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4913,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2131 u106 106),(R Z5673 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2956 113),Z6710,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4085,Z7744,(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1392 u92 92),(R Z5036 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2319,(R Z5817 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z6899,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4422,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1712,(R (R Z5421 u26 26) u87 87),Z1712,Z1712⟩,⟨(R u113 Z2529 113),Z6128,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3641,Z7344,(R u65 Z27 65)⟩,⟨(R u15 Z765 15),(R (R Z4801 u72 72) u87 87),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1931,(R (R Z5559 u26 26) u106 106),Z1931,Z1931⟩,⟨Z2753,(R (R Z6544 u40 40) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3832,(R Z7659 u92 92),(R u1 Z201 1)⟩,⟨Z1248,(R Z4967 u26 26),Z1248,Z1248⟩,⟨(R u44 Z2149 44),(R Z5715 u96 96),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u126 Z3009 126),Z6746,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4148 u96 96),Z7767,(R Z480 u26 26)⟩,⟨Z1467,(R Z5100 u87 87),Z1467,Z1467⟩,⟨Z2355,(R (R Z5847 u106 106) u120 120),Z2355,Z2355⟩,⟨(R u126 Z3221 126),(R Z6974 u92 92),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4514 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R (R Z5454 u87 87) u96 96),Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R Z6183 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,Z7134,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3688,(R (R Z7377 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4831 u72 72) u106 106),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1969,Z5589,Z1969,Z1969⟩,⟨(R u63 Z2808 63),Z6587,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z256,Z3883,(R Z7687 u92 92),Z256⟩,⟨Z1285,Z4987,Z1285,Z1285⟩,⟨(R Z2240 u108 108),Z5753,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3068,(R (R (R Z6822 u40 40) u92 92) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R Z509 u106 106),(R Z4322 u87 87),Z7806,(R Z509 u106 106)⟩,⟨(R (R (R Z1525 u22 22) u26 26) u62 62),(R Z5139 u96 96),(R (R (R Z1525 u22 22) u26 26) u62 62),(R (R (R Z1525 u22 22) u26 26) u62 62)⟩,⟨(R u126 Z2384 126),Z5990,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3250 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z695,(R Z4564 u106 106),Z695,Z695⟩,⟨Z1815,(R (R Z5489 u87 87) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2597 49),Z6255,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3493,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3743,(R Z7567 u92 92),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4866 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2027 u104 104),Z5630,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2912,(R (R Z6638 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4006 u72 72) u96 96),(R (R Z7715 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1349,Z5012,Z1349,Z1349⟩,⟨(R u44 Z2257 44),(R Z5783 u120 120),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3108,(R (R Z6863 u40 40) u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4378 u26 26) u96 96),Z7841,(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5163,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6064,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3271 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z719,Z4678,Z719,Z719⟩,⟨Z1860,(R Z5516 u26 26),Z1860,Z1860⟩,⟨Z2653,(R (R Z6324 u40 40) u104 104),Z2653,Z2653⟩,⟨Z3540,(R Z7244 u82 82),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R Z7282 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R Z4743 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1906,(R (R Z5540 u26 26) u96 96),Z1906,Z1906⟩,⟨(R u49 Z2718 49),(R Z6486 u92 92),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3799,(R Z7642 u92 92),(R Z167 u20 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4918 u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u44 Z2137 44),(R Z5689 u106 106),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R Z2986 u62 62),Z6721,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u1 Z426 1),Z4098,(R (R Z7748 u40 40) u104 104),(R u1 Z426 1)⟩,⟨Z1404,Z5043,Z1404,Z1404⟩,⟨Z2329,(R Z5821 u106 106),Z2329,Z2329⟩,⟨(R u126 Z3209 126),(R Z6909 u82 82),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z618,Z4446,Z618,Z618⟩,⟨Z1735,(R (R Z5427 u26 26) u87 87),Z1735,Z1735⟩,⟨(R u113 Z2533 113),Z6140,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,Z7067,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,Z7351,(R u65 Z31 65)⟩,⟨(R u79 Z785 79),(R (R Z4813 u26 26) u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1941,(R (R Z5568 u26 26) u106 106),Z1941,Z1941⟩,⟨(R Z2776 u22 22),Z6554,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,(R Z7666 u92 92),(R u65 Z221 65)⟩,⟨(R Z1260 u26 26),(R (R Z4972 u26 26) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2153,(R (R Z5722 u96 96) u120 120),Z2153,Z2153⟩,⟨(R u63 Z3031 63),(R Z6754 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4155,(R (R Z7776 u40 40) u104 104),(R Z484 u26 26)⟩,⟨Z1479,(R Z5106 u26 26),Z1479,Z1479⟩,⟨Z2363,Z5855,Z2363,Z2363⟩,⟨(R u126 Z3225 126),(R Z6979 u92 92),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨Z671,(R (R Z4526 u96 96) u106 106),Z671,Z671⟩,⟨Z1789,(R (R Z5462 u87 87) u96 96),Z1789,Z1789⟩,⟨(R u49 Z2550 49),(R Z6199 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,Z7149,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R (R Z7382 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4840 u72 72),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1974 u104 104),(R Z5599 u96 96),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2824 63),(R (R Z6603 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z3895 u72 72),Z7691,(R Z270 u22 22)⟩,⟨Z1321,Z4993,Z1321,Z1321⟩,⟨(R u44 Z2245 44),Z5757,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3079 44),Z6839,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4342 u87 87) u106 106),(R (R Z7819 u40 40) u104 104),(R u15 Z518 15)⟩,⟨(R u126 Z1533 126),Z5148,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2394 126),(R (R Z6003 u40 40) u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u127 Z3254 127),Z6999,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z703,(R Z4594 u106 106),Z703,Z703⟩,⟨Z1821,(R Z5495 u87 87),Z1821,Z1821⟩,⟨(R u113 Z2621 113),(R (R Z6267 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,(R (R Z7228 u82 82) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3749,Z7584,(R u65 Z126 65)⟩,⟨Z1023,(R (R Z4883 u72 72) u106 106),Z1023,Z1023⟩,⟨Z2084,Z5648,Z2084,Z2084⟩,⟨(R u49 Z2921 49),(R (R Z6643 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4024 u72 72) u106 106),Z7729,(R u15 Z317 15)⟩,⟨Z1356,Z5017,Z1356,Z1356⟩,⟨(R u44 Z2261 44),Z5794,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R (R Z3121 u92 92) u108 108),(R (R Z6868 u40 40) u104 104),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z573,(R (R Z4393 u26 26) u106 106),Z7852,Z573⟩,⟨Z1629,(R Z5173 u106 106),Z1629,Z1629⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6074 u40 40) u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7023,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z723,Z4688,Z723,Z723⟩,⟨(R Z1868 u108 108),(R (R Z5521 u26 26) u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2671 u20 20),(R (R Z6422 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3555,(R Z7249 u82 82),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R Z7292 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z757 79),(R Z4747 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1918,(R Z5547 u26 26),Z1918,Z1918⟩,⟨(R u113 Z2732 113),(R (R Z6507 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3813,(R Z7646 u92 92),(R u84 Z181 84)⟩,⟨Z1145,(R (R Z4955 u87 87) u96 96),Z1145,Z1145⟩,⟨Z2141,Z5703,Z2141,Z2141⟩,⟨(R (R Z2990 u26 26) u62 62),Z6728,(R (R Z2990 u26 26) u62 62),(R (R Z2990 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4110 u120 120),(R (R Z7753 u40 40) u104 104),(R u65 Z441 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5051 u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2344,Z5833,Z2344,Z2344⟩,⟨(R u126 Z3213 126),Z6922,(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4470 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1751,(R (R Z5436 u87 87) u106 106),Z1751,Z1751⟩,⟨(R u113 Z2537 113),Z6148,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,Z7358,(R u1 Z36 1)⟩,⟨Z811,(R (R Z4817 u26 26) u72 72),Z811,Z811⟩,⟨(R Z1950 u40 40),(R (R Z5574 u26 26) u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z2787 126),Z6564,(R u126 Z2787 126),(R u126 Z2787 126)⟩⟩,⟨⟨(R u65 Z232 65),Z3860,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u65 Z232 65)⟩,⟨Z1267,(R (R Z4976 u26 26) u120 120),Z1267,Z1267⟩,⟨(R u44 Z2191 44),(R (R Z5734 u96 96) u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3049 127),(R (R Z6772 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z491,Z4168,Z7793,Z491⟩,⟨Z1495,(R (R Z5112 u26 26) u120 120),Z1495,Z1495⟩,⟨(R Z2371 u62 62),Z5864,(R Z2371 u62 62),(R Z2371 u62 62)⟩,⟨(R u126 Z3229 126),Z6983,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨Z683,(R Z4534 u96 96),Z683,Z683⟩,⟨Z1798,(R (R Z5470 u87 87) u120 120),Z1798,Z1798⟩,⟨(R u113 Z2570 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3460,(R (R Z7156 u40 40) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3726,(R (R Z7437 u40 40) u104 104),(R Z87 u82 82)⟩,⟨(R Z938 u20 20),(R (R Z4849 u72 72) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1990,(R (R Z5605 u96 96) u120 120),Z1990,Z1990⟩,⟨(R (R Z2855 u87 87) u120 120),Z6616,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u86 Z281 86),(R Z3931 u96 96),Z7697,(R u86 Z281 86)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z5002 u96 96),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R u44 Z2249 44),(R Z5768 u106 106),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3086,Z6845,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z539 79),(R Z4356 u87 87),(R (R Z7827 u40 40) u104 104),(R u79 Z539 79)⟩,⟨(R u126 (R u86 Z1544 86) 126),(R Z5154 u120 120),(R u126 (R u86 Z1544 86) 126),(R u126 (R u86 Z1544 86) 126)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6018,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),Z7006,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z709,(R Z4610 u120 120),Z709,Z709⟩,⟨Z1828,(R Z5504 u87 87),Z1828,Z1828⟩,⟨(R u113 Z2632 113),Z6292,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R (R Z7232 u82 82) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,Z7595,(R u65 Z130 65)⟩,⟨(R Z1046 u22 22),(R Z4890 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2107,(R (R Z5656 u96 96) u106 106),Z2107,Z2107⟩,⟨Z2935,(R (R Z6648 u40 40) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4038 u72 72) u120 120),(R (R Z7734 u40 40) u104 104),(R (R Z349 u72 72) u87 87)⟩,⟨Z1364,(R Z5022 u106 106),Z1364,Z1364⟩,⟨(R u44 Z2265 44),(R (R Z5799 u106 106) u120 120),(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨(R u63 Z3136 63),Z6881,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4402 u26 26),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5179,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2514 49),Z6086,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7032,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),(R Z4710 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1873,(R Z5526 u26 26),Z1873,Z1873⟩,⟨(R u84 Z2682 84),(R Z6454 u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3578,(R Z7254 u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z7332 u92 92),(R u65 Z22 65)⟩,⟨(R u15 Z761 15),(R Z4759 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1923,(R Z5554 u26 26),Z1923,Z1923⟩,⟨(R u113 Z2743 113),Z6540,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3826,(R Z7651 u92 92),(R Z189 u72 72)⟩,⟨(R Z1154 u24 24),(R Z4960 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2145,(R Z5711 u96 96),Z2145,Z2145⟩,⟨(R u126 Z2998 126),Z6737,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4134 u26 26),Z7758,(R u65 Z452 65)⟩,⟨Z1455,(R Z5090 u87 87),Z1455,Z1455⟩,⟨Z2349,(R Z5841 u106 106),Z2349,Z2349⟩,⟨(R u126 Z3217 126),Z6960,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u79 Z647 79),Z4498,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1760 u106 106),(R Z5445 u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2542 49),Z6168,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3393,Z7126,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,Z7368,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1958,(R Z5582 u26 26),Z1958,Z1958⟩,⟨(R u126 (R u86 Z2797 86) 126),(R (R Z6574 u40 40) u104 104),(R u126 (R u86 Z2797 86) 126),(R u126 (R u86 Z2797 86) 126)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R Z7677 u92 92),(R u65 Z239 65)⟩,⟨Z1277,Z4981,Z1277,Z1277⟩,⟨Z2230,(R Z5741 u96 96),Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R (R Z6811 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z502,Z4182,(R (R Z7799 u40 40) u104 104),Z502⟩,⟨Z1500,Z5118,Z1500,Z1500⟩,⟨(R u126 Z2377 126),Z5915,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u63 Z3241 63),Z6988,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z691,(R (R Z4542 u96 96) u120 120),Z691,Z691⟩,⟨Z1809,(R Z5479 u87 87),Z1809,Z1809⟩,⟨(R Z2593 u82 82),(R Z6218 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3467,Z7168,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,Z7450,(R u1 Z91 1)⟩,⟨(R u84 Z952 84),(R (R Z4857 u72 72) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2016,(R Z5614 u120 120),Z2016,Z2016⟩,⟨(R (R Z2882 u24 24) u40 40),Z6628,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z3990 u72 72) u87 87),Z7706,(R u86 Z292 86)⟩,⟨Z1341,(R Z5006 u96 96),Z1341,Z1341⟩,⟨(R u44 Z2253 44),(R Z5772 u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u44 Z3090 44),Z6853,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4363 u87 87),(R (R Z7831 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5159,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6040,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),Z7012,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z715,(R Z4660 u106 106),Z715,Z715⟩,⟨(R u44 Z1838 44),(R Z5511 u26 26),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2636 113),Z6311,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R (R Z7237 u82 82) u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z148,Z3765,(R (R Z7614 u40 40) u104 104),Z148⟩,⟨(R u86 Z1059 86),Z4908,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2122,Z5663,Z2122,Z2122⟩,⟨(R u113 Z2947 113),Z6662,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4066 u26 26),Z7739,(R Z375 u40 40)⟩,⟨Z1383,(R Z5026 u120 120),Z1383,Z1383⟩,⟨Z2300,Z5805,Z2300,Z2300⟩,⟨(R u127 (R u126 Z3153 126) 127),Z6891,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z593,(R Z4413 u26 26),Z593,Z593⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5190 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2525 113),Z6098,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,Z7036,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),(R Z4722 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1893,(R (R Z5532 u26 26) u96 96),Z1893,Z1893⟩,⟨(R u84 Z2689 84),(R (R (R Z6465 u40 40) u92 92) u104 104),(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3586,(R Z7262 u82 82),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3601,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z748 79),(R (R Z4740 u72 72) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1900,(R (R Z5537 u26 26) u96 96),Z1900,Z1900⟩,⟨(R u49 Z2705 49),(R Z6478 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3793,(R Z7639 u92 92),(R Z164 u20 20)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4914 u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2133 u106 106),Z5676,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2958 113),Z6713,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z4086,Z7745,Z406⟩,⟨Z1393,(R Z5038 u106 106),Z1393,Z1393⟩,⟨Z2326,(R Z5818 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4426 u96 96),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1723,(R (R Z5422 u26 26) u87 87),Z1723,Z1723⟩,⟨(R u113 Z2530 113),Z6130,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3335,(R Z7047 u82 82),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3642,Z7345,(R u65 Z28 65)⟩,⟨(R u15 Z766 15),(R (R (R Z4806 u72 72) u87 87) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1932,(R Z5560 u26 26),Z1932,Z1932⟩,⟨Z2756,Z6546,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z206 1),Z3837,(R (R (R Z7660 u40 40) u92 92) u104 104),(R u1 Z206 1)⟩,⟨(R Z1256 u26 26),(R (R Z4968 u26 26) u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2150 44),(R (R Z5718 u96 96) u106 106),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z3015 u106 106),Z6747,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z481,Z4150,Z7768,Z481⟩,⟨Z1468,(R Z5102 u26 26),Z1468,Z1468⟩,⟨Z2357,(R Z5848 u106 106),Z2357,Z2357⟩,⟨(R u126 Z3222 126),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4518 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1786,(R (R Z5455 u87 87) u96 96),Z1786,Z1786⟩,⟨(R u49 Z2547 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,Z7136,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3697,(R (R Z7379 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4836 u72 72),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z1971 u104 104),(R Z5591 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2811 63),Z6588,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z258,Z3884,Z7688,Z258⟩,⟨Z1286,(R Z4988 u120 120),Z1286,Z1286⟩,⟨Z2241,(R Z5754 u106 106),Z2241,Z2241⟩,⟨Z3071,(R (R Z6832 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4326 u87 87) u96 96),Z7812,(R Z510 u106 106)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u62 62),(R (R Z5141 u96 96) u106 106),(R (R (R Z1526 u22 22) u26 26) u62 62),(R (R (R Z1526 u22 22) u26 26) u62 62)⟩,⟨(R u126 Z2388 126),Z5991,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u127 Z3251 127),Z6995,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z696,Z4568,Z696,Z696⟩,⟨Z1817,(R (R Z5490 u87 87) u106 106),Z1817,Z1817⟩,⟨(R u49 Z2598 49),Z6256,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3495,(R Z7216 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3745,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u65 Z116 65)⟩,⟨(R u84 Z1006 84),(R (R Z4869 u72 72) u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2028 u104 104),(R Z5634 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2914 49),(R (R Z6639 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4008 u72 72) u96 96),(R (R Z7716 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1350,Z5013,Z1350,Z1350⟩,⟨(R u44 Z2258 44),Z5784,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3118 u108 108),(R (R Z6865 u40 40) u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z562,(R (R Z4380 u26 26) u96 96),Z7842,Z562⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5167,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6068,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3272 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z720,Z4680,Z720,Z720⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5517 u26 26),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2658,Z6410,Z2658,Z2658⟩,⟨Z3542,(R Z7245 u82 82),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R Z7289 u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z752 79),(R (R Z4744 u72 72) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1907,(R Z5542 u26 26),Z1907,Z1907⟩,⟨(R u49 Z2719 49),(R Z6490 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3800,(R Z7643 u92 92),(R u84 Z175 84)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4919,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u44 Z2138 44),(R (R Z5690 u106 106) u120 120),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z2987 u26 26) u62 62),Z6722,(R (R Z2987 u26 26) u62 62),(R (R Z2987 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4100,(R (R Z7750 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1413,(R Z5044 u120 120),Z1413,Z1413⟩,⟨Z2330,Z5824,Z2330,Z2330⟩,⟨(R u126 Z3210 126),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u15 Z619 15),Z4454,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1736,(R (R Z5429 u26 26) u87 87),Z1736,Z1736⟩,⟨(R u113 Z2534 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,(R (R Z7100 u40 40) u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,Z7353,(R u65 Z32 65)⟩,⟨(R u79 Z788 79),(R (R Z4814 u26 26) u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1942,(R (R (R Z5569 u26 26) u106 106) u120 120),Z1942,Z1942⟩,⟨(R (R Z2777 u22 22) u62 62),Z6556,(R (R Z2777 u22 22) u62 62),(R (R Z2777 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u65 Z225 65)⟩,⟨Z1262,(R Z4973 u26 26),Z1262,Z1262⟩,⟨Z2154,(R Z5723 u96 96),Z2154,Z2154⟩,⟨(R u63 Z3036 63),(R Z6755 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4158,(R (R Z7779 u40 40) u104 104),(R Z485 u26 26)⟩,⟨Z1490,(R (R Z5108 u26 26) u106 106),Z1490,Z1490⟩,⟨Z2366,(R Z5857 u120 120),Z2366,Z2366⟩,⟨(R u126 Z3226 126),(R Z6980 u92 92),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z677,(R (R Z4528 u96 96) u106 106),Z677,Z677⟩,⟨Z1791,(R Z5464 u87 87),Z1791,Z1791⟩,⟨(R u49 Z2551 49),(R Z6200 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3455,(R (R Z7152 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3704,Z7412,(R u65 Z66 65)⟩,⟨Z917,(R (R Z4842 u72 72) u106 106),Z917,Z917⟩,⟨Z1975,(R Z5600 u96 96),Z1975,Z1975⟩,⟨(R u63 Z2826 63),(R (R Z6604 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z271 u22 22),Z3903,Z7693,(R Z271 u22 22)⟩,⟨Z1324,(R Z4995 u106 106),Z1324,Z1324⟩,⟨(R u44 Z2246 44),(R Z5758 u120 120),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3080,(R (R Z6841 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4344 u87 87) u106 106),(R (R Z7820 u40 40) u104 104),(R u15 Z519 15)⟩,⟨(R u126 (R u86 Z1535 86) 126),Z5149,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R Z2396 u106 106),(R (R Z6004 u40 40) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3255 127),Z7000,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z704,(R Z4596 u106 106),Z704,Z704⟩,⟨Z1822,(R Z5497 u87 87),Z1822,Z1822⟩,⟨(R u113 Z2622 113),(R (R Z6268 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,(R (R Z7229 u82 82) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,Z7585,(R u65 Z127 65)⟩,⟨Z1037,(R (R Z4885 u72 72) u106 106),Z1037,Z1037⟩,⟨Z2099,(R Z5650 u120 120),Z2099,Z2099⟩,⟨(R u49 Z2927 49),(R (R Z6644 u40 40) u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4030 u72 72),Z7730,(R u15 Z320 15)⟩,⟨Z1357,(R Z5018 u120 120),Z1357,Z1357⟩,⟨(R u44 Z2262 44),(R Z5796 u106 106),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R (R Z3122 u92 92) u108 108),Z6870,(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4394 u26 26) u106 106),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1630 u24 24),(R Z5174 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2509 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7025,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4696,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5522 u26 26),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z2672 u20 20),(R (R Z6423 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3557,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,Z7296,(R u65 Z19 65)⟩,⟨Z758,(R Z4749 u72 72),Z758,Z758⟩,⟨Z1919,(R (R Z5548 u26 26) u120 120),Z1919,Z1919⟩,⟨(R u113 Z2733 113),Z6527,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z182,Z3816,(R Z7648 u92 92),Z182⟩,⟨(R Z1150 u24 24),(R Z4956 u87 87),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2142,(R Z5705 u120 120),Z2142,Z2142⟩,⟨(R (R Z2991 u26 26) u62 62),Z6729,(R (R Z2991 u26 26) u62 62),(R (R Z2991 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z446 65),Z4114,Z7755,(R u65 Z446 65)⟩,⟨Z1447,Z5052,Z1447,Z1447⟩,⟨Z2345,(R Z5838 u106 106),Z2345,Z2345⟩,⟨(R u126 Z3214 126),Z6924,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4472 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1754,(R Z5439 u87 87),Z1754,Z1754⟩,⟨(R u113 Z2538 113),Z6156,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R Z7112 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,Z7360,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4819 u26 26) u72 72) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1955,(R Z5577 u26 26),Z1955,Z1955⟩,⟨(R u126 (R u86 Z2788 86) 126),Z6566,(R u126 (R u86 Z2788 86) 126),(R u126 (R u86 Z2788 86) 126)⟩⟩,⟨⟨(R u65 Z233 65),Z3861,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u65 Z233 65)⟩,⟨Z1268,(R Z4977 u26 26),Z1268,Z1268⟩,⟨(R u44 Z2197 44),(R (R (R Z5735 u96 96) u106 106) u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3050 127),Z6783,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z496,Z4174,Z7794,Z496⟩,⟨Z1496,(R Z5113 u26 26),Z1496,Z1496⟩,⟨(R Z2372 u62 62),(R Z5869 u120 120),(R Z2372 u62 62),(R Z2372 u62 62)⟩,⟨(R u63 Z3234 63),Z6984,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z688,(R Z4536 u96 96),Z688,Z688⟩,⟨Z1799,(R Z5471 u87 87),Z1799,Z1799⟩,⟨(R u113 Z2572 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3463,(R (R Z7157 u40 40) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3729,Z7442,Z88⟩,⟨(R Z940 u20 20),(R (R Z4850 u72 72) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2001 u40 40),Z5608,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2860,Z6622,Z2860,Z2860⟩⟩,⟨⟨Z282,Z3939,(R (R Z7698 u40 40) u104 104),Z282⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5003 u96 96),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u44 Z2250 44),(R Z5769 u106 106),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u44 Z3087 44),Z6846,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4358 u87 87) u120 120),(R (R Z7828 u40 40) u104 104),(R u79 Z543 79)⟩,⟨(R u126 Z1545 126),Z5155,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6022,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z7007,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z710,Z4616,Z710,Z710⟩,⟨(R u44 Z1832 44),(R (R Z5506 u87 87) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2633 113),Z6298,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3519,(R (R Z7234 u82 82) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3762,(R (R Z7598 u40 40) u104 104),Z139⟩,⟨(R Z1048 u22 22),(R Z4892 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2108,(R Z5659 u96 96),Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z354,(R Z4042 u72 72),Z7735,Z354⟩,⟨Z1366,Z5023,Z1366,Z1366⟩,⟨(R u44 Z2267 44),(R Z5800 u106 106),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u63 Z3140 63),Z6882,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z582,(R Z4406 u26 26),Z582,Z582⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5181,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2515 49),Z6090,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3319,Z7033,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z735 15),(R Z4712 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,(R Z5528 u26 26),Z1885,Z1885⟩,⟨(R u84 Z2683 84),(R Z6460 u92 92),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3581,(R Z7255 u82 82),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R (R (R Z7336 u40 40) u92 92) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z762 15),(R (R Z4761 u72 72) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1924,(R Z5555 u26 26),Z1924,Z1924⟩,⟨(R u113 Z2744 113),(R (R Z6541 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3829,(R (R (R Z7653 u40 40) u92 92) u104 104),Z194⟩,⟨Z1155,(R Z4962 u87 87),Z1155,Z1155⟩,⟨Z2146,(R Z5712 u96 96),Z2146,Z2146⟩,⟨(R u126 Z3002 126),Z6738,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z459,Z4138,Z7763,Z459⟩,⟨Z1456,(R Z5093 u87 87),Z1456,Z1456⟩,⟨Z2350,(R Z5843 u106 106),Z2350,Z2350⟩,⟨(R u126 Z3218 126),(R (R Z6964 u40 40) u104 104),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u79 Z648 79),Z4500,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1761,(R (R Z5447 u87 87) u106 106),Z1761,Z1761⟩,⟨(R u49 Z2543 49),(R Z6172 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3395,(R (R Z7130 u40 40) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,Z7369,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4824 u26 26) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1959,(R (R Z5584 u26 26) u120 120),Z1959,Z1959⟩,⟨(R u86 Z2798 86),(R (R Z6575 u40 40) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨Z244,Z3875,(R Z7683 u92 92),Z244⟩,⟨Z1280,Z4982,Z1280,Z1280⟩,⟨(R Z2236 u108 108),(R (R Z5747 u96 96) u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),(R Z6818 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z506,Z4184,(R (R Z7800 u40 40) u104 104),Z506⟩,⟨Z1503,(R Z5120 u106 106),Z1503,Z1503⟩,⟨Z2378,Z5954,Z2378,Z2378⟩,⟨(R u63 Z3247 63),Z6990,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z692,(R (R Z4544 u96 96) u120 120),Z692,Z692⟩,⟨Z1812,(R (R Z5481 u87 87) u106 106),Z1812,Z1812⟩,⟨Z2594,(R Z6226 u82 82),Z2594,Z2594⟩,⟨Z3488,(R Z7177 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,Z7458,(R u1 Z92 1)⟩,⟨(R u84 Z953 84),(R Z4859 u72 72),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2022,Z5615,Z2022,Z2022⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6630 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z3994 u26 26) u72 72),Z7710,(R u86 Z293 86)⟩,⟨Z1343,(R Z5008 u96 96),Z1343,Z1343⟩,⟨(R u44 Z2254 44),Z5775,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u44 Z3091 44),Z6854,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4370 u26 26),(R (R Z7832 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5160,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6050,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,Z7014,Z3264,Z3264⟩⟩,⟨⟨Z716,(R (R Z4662 u106 106) u120 120),Z716,Z716⟩,⟨Z1847,(R Z5512 u26 26),Z1847,Z1847⟩,⟨Z2645,Z6312,Z2645,Z2645⟩,⟨Z3525,(R Z7238 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z150,Z3767,(R (R Z7615 u40 40) u104 104),Z150⟩,⟨Z1069,(R Z4910 u96 96),Z1069,Z1069⟩,⟨Z2125,(R Z5669 u120 120),Z2125,Z2125⟩,⟨(R u113 Z2952 113),Z6670,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4070,Z7740,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1388 u92 92),Z5027,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2303,Z5807,Z2303,Z2303⟩,⟨(R u127 (R u126 Z3154 126) 127),Z6893,(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z602,(R Z4414 u26 26),Z602,Z602⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5418 u26 26) u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6102 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R (R Z7041 u82 82) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),(R Z4733 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1894,(R (R Z5533 u26 26) u96 96),Z1894,Z1894⟩,⟨(R u84 Z2693 84),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3587,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3587,Z3587⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34494 ok34494)
