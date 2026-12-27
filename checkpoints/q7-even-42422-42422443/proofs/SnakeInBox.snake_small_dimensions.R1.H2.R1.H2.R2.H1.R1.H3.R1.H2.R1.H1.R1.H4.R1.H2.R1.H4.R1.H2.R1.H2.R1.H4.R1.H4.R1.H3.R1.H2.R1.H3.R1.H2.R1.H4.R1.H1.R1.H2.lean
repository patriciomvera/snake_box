import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s16142 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 8855446067257749012544) (lf 155659) (lf 155659)) (node (lf 516143) (lf 101162854842388) (lf 516143) (lf 516143)) (lf 8389615707) (lf 113259361976336)) (node (node (lf 31337759285257) (lf 14966128652) (lf 31337759285257) (lf 31337759285257)) (node (lf 8781650092016033906830) (lf 990893080071340088) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3326221) (lf 8043744270026546003992)) (node (node (lf 15100813469) (lf 1004423676470984774) (lf 15100813469) (lf 15100813469)) (lf 68725718605901) (lf 3293509) (lf 864791188308672552)) (node (node (lf 64325255864341) (lf 118754504278024) (lf 64325255864341) (lf 64325255864341)) (lf 13429788191944845393964) (lf 3391869) (lf 105564793733166))) (node (node (node (lf 5033271307) (lf 119860592590926) (lf 5033271307) (lf 5033271307)) (node (lf 680003) (lf 828753595465138214) (lf 680003) (lf 680003)) (lf 1056887) (lf 927825091356852248)) (node (node (lf 118759605141657) (lf 91265841004582) (lf 118759605141657) (lf 118759605141657)) (node (lf 50033618214931) (lf 990902975944425546) (lf 50033618214931) (lf 50033618214931)) (lf 3490077) (lf 918820090991247388)) (node (node (lf 1425575) (lf 115455969452114) (lf 1425575) (lf 1425575)) (lf 139103053652125) (lf 3178841) (lf 1117004865827602472)) (node (node (lf 1515577) (lf 828760191729549324) (lf 1515577) (lf 1515577)) (lf 1657386792662171752) (lf 138546787024931) (lf 927853678659469364))) (node (node (node (lf 5301723143) (lf 136355548954736) (lf 5301723143) (lf 5301723143)) (node (lf 50033081294923) (lf 828755797709619242) (lf 50033081294923) (lf 50033081294923)) (lf 8658067577) (lf 819738698689445912)) (node (node (lf 14832378013) (lf 1004411580500721714) (lf 14832378013) (lf 14832378013)) (lf 9076798001593970114710) (lf 3457325) (lf 123155772080156)) (node (node (lf 164929764409356) (lf 4563501064) (lf 164929764409356) (lf 164929764409356)) (lf 12987084341976450695256) (lf 3195235) (lf 100059182432300)) (node (node (lf 66524279119897) (lf 7248314380) (lf 66524279119897) (lf 66524279119897)) (lf 2023543) (lf 85771570872336) (lf 1008923970718318644))) (node (node (node (lf 29138736029715) (lf 122609640030216) (lf 29138736029715) (lf 29138736029715)) (node (lf 59929625469003) (lf 97864320385074) (lf 59929625469003) (lf 59929625469003)) (lf 17249018049) (lf 7896071238244798824472)) (node (node (lf 1826967) (lf 122608834625604) (lf 1826967) (lf 1826967)) (lf 51133398278219) (lf 3391803) (lf 131948911886376)) (node (node (lf 16174817455) (lf 972870983906312200) (lf 16174817455) (lf 16174817455)) (lf 66527500754985) (lf 3506545) (lf 927853678659469356)) (node (node (lf 11585104751532957843482) (lf 91267250044948) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 66528306077785) (lf 1008885487811002384) (lf 123157516910646)))) (node (node (node (node (lf 4764803079) (lf 9150512914241415659596) (lf 4764803079) (lf 4764803079)) (node (lf 1564847) (lf 108859436351508) (lf 1564847) (lf 1564847)) (lf 16980598971) (lf 131951059927056)) (node (node (lf 84626873552489231146975240) (lf 122607894986772) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1843407) (lf 101162855268408) (lf 1843407) (lf 1843407)) (lf 3457297) (lf 9150593950447406153752)) (node (node (lf 15101075617) (lf 108859436556358) (lf 15101075617) (lf 15101075617)) (lf 53332555702301) (lf 3260743) (lf 1008906378532012072)) (node (node (lf 93694038668630720082395158) (lf 101158828015628) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 7584211023) (lf 3506557) (lf 136351119769646))) (node (node (node (lf 24740152582155) (lf 138552290541646) (lf 24740152582155) (lf 24740152582155)) (node (lf 178125984538690) (lf 828753598149492774) (lf 178125984538690) (lf 178125984538690)) (lf 974959) (lf 1116976278524985368)) (node (node (lf 3959644179) (lf 1004418176765280294) (lf 3959644179) (lf 3959644179)) (node (lf 14631485651) (lf 118755041312856) (lf 14631485651) (lf 14631485651)) (lf 3440927) (lf 1008892084880834588)) (node (node (lf 57727112241161) (lf 118754504335448) (lf 57727112241161) (lf 57727112241161)) (lf 9298167940976811278492) (lf 3490139) (lf 14362001448)) (node (node (lf 66524279136309) (lf 101159633616908) (lf 66524279136309) (lf 66524279136309)) (lf 1974511) (lf 1008918473160097827) (lf 1080976068271767604))) (node (node (node (lf 1187857) (lf 14965792788) (lf 1187857) (lf 1187857)) (node (lf 99740291179273090748661770) (lf 7969822200036403380274) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8658034801) (lf 963853888912785432)) (node (node (lf 221207) (lf 101161445654584) (lf 221207) (lf 221207)) (lf 66526426882073) (lf 3408175) (lf 9150593952646429409308)) (node (node (lf 1433647) (lf 7247855624) (lf 1433647) (lf 1433647)) (lf 12987084341976450662432) (lf 3178857) (lf 123151745187884)) (node (node (lf 66524279021593) (lf 990902974870536204) (lf 66524279021593) (lf 66524279021593)) (lf 7986798679) (lf 79167790317584) (lf 1080987063388209204))) (node (node (node (lf 1243022086335799314) (lf 7785406472) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 51132458639373) (lf 101162049634360) (lf 51132458639373) (lf 51132458639373)) (lf 3219847) (lf 7896125281440327368728)) (node (node (lf 2214830097) (lf 118753631862852) (lf 2214830097) (lf 2214830097)) (lf 121510733439179) (lf 3350935) (lf 927837185984806952)) (node (node (lf 16107552912) (lf 97864319909896) (lf 16107552912) (lf 16107552912)) (lf 1621361843598311464) (lf 3252619) (lf 1117004865827602476)) (node (node (lf 12550758555) (lf 93465468026900) (lf 12550758555) (lf 12550758555)) (lf 113643749955258445950943288) (lf 9664102416) (lf 9150503897146556252218)))) (node (node (node (node (lf 13745036271623) (lf 131955086458956) (lf 13745036271623) (lf 13745036271623)) (node (lf 11806492703664705568800) (lf 7248609300) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 70926889558125) (lf 702645108243398680)) (node (node (lf 84628054252200188107210760) (lf 122609640030228) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1974477) (lf 111057922768964) (lf 1974477) (lf 1974477)) (lf 3326229) (lf 918820090991149084)) (node (node (lf 417827) (lf 111057654505546) (lf 417827) (lf 417827)) (lf 12839492372788972978204) (lf 3359055) (lf 918839882200645672)) (node (node (lf 101717107957927) (lf 6979485708) (lf 101717107957927) (lf 101717107957927)) (lf 16175194287) (lf 3408255) (lf 1116992771199516724))) (node (node (node (lf 42334217805837) (lf 136353804124246) (lf 42334217805837) (lf 42334217805837)) (node (lf 12027664488512300269574) (lf 972868786225610790) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 2105591) (lf 864774695634173976)) (node (node (lf 1286173) (lf 122606687453222) (lf 1286173) (lf 1286173)) (lf 1761367) (lf 3162407) (lf 105563585773596)) (node (node (lf 1400875) (lf 7248609375) (lf 1400875) (lf 1400875)) (lf 778331) (lf 3375457) (lf 16643981352)) (node (node (lf 31339772715033) (lf 990893079265738764) (lf 31339772715033) (lf 31339772715033)) (lf 7986896979) (lf 5756068777307456864272) (lf 1080977167783411764))) (node (node (node (lf 1224996691971784716) (lf 14966128703) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 119860593524939) (lf 891810587452407858) (lf 119860593524939) (lf 119860593524939)) (lf 8657969217) (lf 1134990677303001112)) (node (node (lf 1319067) (lf 1004418177973239864) (lf 1319067) (lf 1319067)) (lf 15101272279) (lf 3522863) (lf 3490021416)) (node (node (lf 11142328850567594852366) (lf 101158828015624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 942183) (lf 3309933) (lf 12214255660)) (node (node (lf 136902151184537) (lf 118754235842572) (lf 136902151184537) (lf 136902151184537)) (lf 16712130743) (lf 918813493921382416) (lf 8265006136212335362102))) (node (node (node (lf 5838921751) (lf 122607492284428) (lf 5838921751) (lf 5838921751)) (node (lf 14765629642) (lf 7969903268128231079992) (lf 14765629642) (lf 14765629642)) (lf 3424519) (lf 7896134288639582126104)) (node (node (lf 4362346521) (lf 7248535620) (lf 4362346521) (lf 4362346521)) (lf 8191345281055680184474) (lf 3473729) (lf 105557411659816)) (node (node (lf 92487031301390908245950482) (lf 990893079265738760) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 68727060930667) (lf 3424633) (lf 14362001452)) (node (node (lf 16980123805) (lf 97863514603540) (lf 16980123805) (lf 16980123805)) (lf 140754200477912) (lf 1134986279256490000) (lf 9150503900445091135552)))) (node (node (node (node (lf 1188972292932182022) (lf 8855446073854818779212) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 2105537) (lf 765703203097755686) (lf 2105537) (lf 2105537)) (lf 16980599005) (lf 83565836828696)) (node (node (lf 101165808427158) (lf 7785144340) (lf 101165808427158) (lf 101165808427158)) (node (lf 1843345) (lf 120953527566404) (lf 1843345) (lf 1843345)) (lf 3490073) (lf 1116978477548240924)) (node (node (lf 88859811084653856798556166) (lf 972892974609006674) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 121510733389981) (lf 3162451) (lf 927853678659469352)) (node (node (lf 9076653869361651925158) (lf 828753594659684364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 62129856946281) (lf 9663963152) (lf 918839882200645684))) (node (node (node (lf 1171471) (lf 138553095848026) (lf 1171471) (lf 1171471)) (node (lf 14362984647) (lf 801734199945347114) (lf 14362984647) (lf 14362984647)) (lf 2023663) (lf 1116976278525018136)) (node (node (lf 10477894764999764770828) (lf 1004403883382341674) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 135804116164759) (lf 3162411) (lf 8855364982673246896156)) (node (node (lf 12483674283) (lf 14966227052) (lf 12483674283) (lf 12483674283)) (lf 1827035) (lf 3490145) (lf 1117024657037197352)) (node (node (lf 35737953542169) (lf 111055641018380) (lf 35737953542169) (lf 35737953542169)) (lf 68727597867061) (lf 8264825971336519286800) (lf 15033172020))) (node (node (node (lf 1319057) (lf 6375899144) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 97863514751026) (lf 1679437) (lf 1679437)) (lf 17249050849) (lf 9150404799263056248856)) (node (node (lf 1269911) (lf 101162318028856) (lf 1269911) (lf 1269911)) (lf 15101272217) (lf 3424567) (lf 112155286667304)) (node (node (lf 11745419407) (lf 972868784883023880) (lf 11745419407) (lf 11745419407)) (lf 7047274567) (lf 3408241) (lf 918839882200645676)) (node (node (lf 136352328261784) (lf 7785480204) (lf 136352328261784) (lf 136352328261784)) (lf 66528440393833) (lf 1134986279256391696) (lf 8265060179407863906358))) (node (node (node (lf 117659959230615) (lf 122608834625548) (lf 117659959230615) (lf 117659959230615)) (node (lf 12322920488879339945998) (lf 8117540271112959230008) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3293449) (lf 123155503644696)) (node (node (lf 6510092321) (lf 945864779774967878) (lf 6510092321) (lf 6510092321)) (lf 1810525) (lf 3178821) (lf 119852807651368)) (node (node (lf 1523891) (lf 111055641018376) (lf 1523891) (lf 1523891)) (lf 62129722466349) (lf 3539321) (lf 16643981356)) (node (node (lf 16913006748) (lf 972878680487821332) (lf 16913006748) (lf 16913006748)) (lf 1153058410315055288) (lf 105562780467216) (lf 123158187999296))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113263388508236) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1581247) (lf 111055641018388) (lf 1581247) (lf 1581247)) (lf 8389615675) (lf 117657408552976)) (node (node (lf 48929945329673) (lf 7785406476) (lf 48929945329673) (lf 48929945329673)) (node (lf 1695949) (lf 990893080339775544) (lf 1695949) (lf 1695949)) (lf 3375377) (lf 8265105198911463276568)) (node (node (lf 10805780625) (lf 122608834904134) (lf 10805780625) (lf 10805780625)) (lf 51133398229021) (lf 3342661) (lf 918834384642424872)) (node (node (lf 1387172460663054386) (lf 120953259130888) (lf 1387172460663054386) (lf 1387172460663054386)) (lf 1957999) (lf 3416479) (lf 112161863598126))) (node (node (node (lf 2885804043) (lf 123159127523406) (lf 2885804043) (lf 2885804043)) (node (lf 178125984538690) (lf 7453313359374526644262) (lf 178125984538690) (lf 178125984538690)) (lf 1056879) (lf 10200875032)) (node (node (lf 1269787) (lf 122606687125542) (lf 1269787) (lf 1269787)) (node (lf 12470512453668972421186) (lf 111057923014730) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3522845) (lf 927827290380206108)) (node (node (lf 1491111) (lf 122609640308818) (lf 1491111) (lf 1491111)) (lf 1135030266232520908) (lf 3277145) (lf 1135019264605519912)) (node (node (lf 35737953558581) (lf 97861098684428) (lf 35737953558581) (lf 35737953558581)) (lf 1657395039200723052) (lf 138546787147828) (lf 13690830900))) (node (node (node (lf 5301985295) (lf 138554572243056) (lf 5301985295) (lf 5301985295)) (node (lf 58829979639883) (lf 93465468239914) (lf 58829979639883) (lf 58829979639883)) (lf 8658067569) (lf 864774695634239512)) (node (node (lf 120957017759898) (lf 1004418177570586674) (lf 120957017759898) (lf 120957017759898)) (lf 1777753) (lf 3506477) (lf 131951865233436)) (node (node (lf 164933992292394) (lf 111055640559624) (lf 164933992292394) (lf 164933992292394)) (lf 12986944728738600517664) (lf 3260771) (lf 105557411659820)) (node (node (lf 35737953443865) (lf 7785185292) (lf 35737953443865) (lf 35737953443865)) (lf 8121147479) (lf 8264843985735028801552) (lf 1008926169741606964))) (node (node (node (lf 29139004497941) (lf 122610311200776) (lf 29139004497941) (lf 29139004497941)) (node (lf 51132458688525) (lf 909828284765208632) (lf 51132458688525) (lf 51132458688525)) (lf 17248821441) (lf 8265006119719660945432)) (node (node (lf 1826959) (lf 111057050353732) (lf 1826959) (lf 1826959)) (lf 67626072694859) (lf 3440955) (lf 136347495268392)) (node (node (lf 16174817425) (lf 93465468026888) (lf 16174817425) (lf 16174817425)) (lf 66528037642281) (lf 3539313) (lf 13690830892)) (node (node (lf 12550824107) (lf 801734195516096532) (lf 12550824107) (lf 12550824107)) (lf 66528306077753) (lf 1134986279256424464) (lf 131953610063926)))) (node (node (node (node (lf 4764917767) (lf 117661435084876) (lf 4764917767) (lf 4764917767)) (node (lf 1581121) (lf 111057922768916) (lf 1581121) (lf 1581121)) (lf 16846119099) (lf 136349106503696)) (node (node (lf 84628054144109948558278664) (lf 14965833748) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1974479) (lf 972888576092618820) (lf 1974479) (lf 1974479)) (lf 3490065) (lf 9150666008041444212760)) (node (node (lf 8265006124671490523280) (lf 122608835002438) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68725987057693) (lf 3293511) (lf 1116992771199516712)) (node (node (lf 93696104730989123407855654) (lf 4563566604) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7584210991) (lf 3539325) (lf 864791188308672564))) (node (node (node (lf 24740957921293) (lf 119861129461846) (lf 24740957921293) (lf 24740957921293)) (node (lf 1630279) (lf 828753598686363686) (lf 1630279) (lf 1630279)) (lf 909375) (lf 1134990677302902808)) (node (node (lf 6107389979) (lf 1004421475300212774) (lf 6107389979) (lf 6107389979)) (node (lf 1753299) (lf 7785513064) (lf 1753299) (lf 1753299)) (lf 3473695) (lf 1080949679992504348)) (node (node (lf 57728185999369) (lf 122610042962008) (lf 57728185999369) (lf 57728185999369)) (lf 1135030266232406172) (lf 3244381) (lf 14630469672)) (node (node (lf 35737953558569) (lf 891813885987192844) (lf 35737953558569) (lf 35737953558569)) (lf 2105585) (lf 1117004865827602467) (lf 1135019264605519924))) (node (node (node (lf 9346855575561) (lf 122606687084582) (lf 9346855575561) (lf 9346855575561)) (node (lf 99740291233316286277107722) (lf 828760194950823986) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 8658034785) (lf 1008889885857579032)) (node (node (lf 221199) (lf 122607895085112) (lf 221199) (lf 221199)) (lf 66526963769369) (lf 3440943) (lf 9150666010240467468316)) (node (node (lf 61026049777679) (lf 7784726536) (lf 61026049777679) (lf 61026049777679)) (lf 15101305049) (lf 3211625) (lf 138546787024940)) (node (node (lf 106115288719513) (lf 111057654333452) (lf 106115288719513) (lf 106115288719513)) (lf 7986667575) (lf 79168327188496) (lf 1135030259721961524))) (node (node (node (lf 1237015) (lf 14966226952) (lf 1237015) (lf 1237015)) (node (lf 59928551661581) (lf 101162318069816) (lf 59928551661581) (lf 59928551661581)) (lf 3252619) (lf 8265060162915189489688)) (node (node (lf 4362346525) (lf 122610311200836) (lf 4362346525) (lf 4362346525)) (lf 121510733373595) (lf 3375425) (lf 11677319208)) (node (node (lf 16107700368) (lf 101159633616904) (lf 16107700368) (lf 16107700368)) (lf 7449976939) (lf 3277175) (lf 13825065004)) (node (node (lf 9224227823600260169882) (lf 93466273333268) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 113643749955258445950812216) (lf 981863889644191760) (lf 131953878499386)))) (node (node (node (node (lf 22541666164743) (lf 136353133035596) (lf 22541666164743) (lf 22541666164743)) (node (lf 1441222253865320480) (lf 7785480212) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 68727329366109) (lf 85772107743256)) (node (node (lf 84628054252200188107194376) (lf 122610311200788) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1679505) (lf 111058459639876) (lf 1679505) (lf 1679505)) (lf 3408153) (lf 927827290380107804)) (node (node (lf 1368103) (lf 122609103339594) (lf 1368103) (lf 1368103)) (lf 139103322218715) (lf 3457359) (lf 927847081589604392)) (node (node (lf 100617327796375) (lf 7247921164) (lf 100617327796375) (lf 100617327796375)) (lf 16040714415) (lf 3441023) (lf 1135007169977434164))) (node (node (node (lf 9887797112474236461066) (lf 138552827412566) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12027736546106338197510) (lf 990883184466690086) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2105567) (lf 918817891967926296)) (node (node (lf 15944730714125) (lf 122606687518758) (lf 15944730714125) (lf 15944730714125)) (lf 48934106587207) (lf 3309863) (lf 112160655638556)) (node (node (lf 32438747504683) (lf 14966161512) (lf 32438747504683) (lf 32438747504683)) (lf 778327) (lf 3408225) (lf 16912449576)) (node (node (lf 66524279136297) (lf 101162049536012) (lf 66524279136297) (lf 66524279136297)) (lf 7986896947) (lf 684626310882066448) (lf 1135020364117164084))) (node (node (node (lf 1224996691971784712) (lf 14965440520) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 13826097355) (lf 909824986230325298) (lf 13826097355) (lf 13826097355)) (lf 8657838145) (lf 7084369463003828371480)) (node (node (lf 1319063) (lf 972882535221231672) (lf 1319063) (lf 1319063)) (lf 16711885015) (lf 3162419) (lf 100059182366760)) (node (node (lf 11142328850567594819598) (lf 7247921160) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 13060808272824844697634) (lf 3211631) (lf 1116992771199516716)) (node (node (lf 105565532897432) (lf 118754504278028) (lf 105565532897432) (lf 105565532897432)) (lf 16577650871) (lf 9664004112) (lf 9150449851752004452406))) (node (node (node (lf 12282175639) (lf 122607894986764) (lf 12282175639) (lf 12282175639)) (node (lf 1695823) (lf 909828286778523704) (lf 1695823) (lf 1695823)) (lf 3178761) (lf 8265069170114444247064)) (node (node (lf 6509830169) (lf 7785406532) (lf 6509830169) (lf 6509830169)) (lf 9224371956933029675162) (lf 3506497) (lf 112155286732840)) (node (node (lf 92487031319405306755432466) (lf 101162049536008) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 62129722712109) (lf 3449251) (lf 14630469676)) (node (node (lf 12886425756) (lf 97863783038996) (lf 12886425756) (lf 12886425756)) (lf 140754200477880) (lf 100065222246416) (lf 113262583201856)))) (node (node (node (node (lf 1188972293469052934) (lf 9150593979034708475980) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 565315) (lf 6789203551122010554406) (lf 565315) (lf 565315)) (lf 17249050845) (lf 83566373699608)) (node (node (lf 118757994471574) (lf 7785406484) (lf 118757994471574) (lf 118757994471574)) (node (lf 1974417) (lf 7248609348) (lf 1974417) (lf 1974417)) (lf 3375389) (lf 1134992876326158364)) (node (node (lf 88859811120682653817520134) (lf 1004423677276291154) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 139103053766813) (lf 3277139) (lf 13690830888)) (node (node (lf 9076653869361651925142) (lf 91264028819468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 70926084186217) (lf 918820090991108124) (lf 12885426228))) (node (node (node (lf 3154255887) (lf 131956428636256) (lf 3154255887) (lf 3154255887)) (node (lf 1777863) (lf 828755794488393770) (lf 1777863) (lf 1777863)) (lf 2023647) (lf 783709901536215064)) (node (node (lf 10478164982626875818004) (lf 93464864260138) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 8191327264458147414166) (lf 3326251) (lf 9150512887853136592924)) (node (node (lf 1425579) (lf 1342275592) (lf 1425579) (lf 1425579)) (lf 1827031) (lf 3514795) (lf 1135039055815114792)) (node (node (lf 66524816023605) (lf 118753161936908) (lf 66524816023605) (lf 66524816023605)) (lf 1675407239156768882) (lf 702640709391581200) (lf 16107044916))) (node (node (node (lf 3422724115) (lf 14965833736) (lf 3422724115) (lf 3422724115)) (node (lf 51132458688581) (lf 97864320057394) (lf 51132458688581) (lf 51132458688581)) (lf 17249050817) (lf 102264782405656)) (node (node (lf 1564827) (lf 122607895412792) (lf 1564827) (lf 1564827)) (lf 16711884953) (lf 3473719) (lf 113254932512808)) (node (node (lf 16040452263) (lf 990883183660941320) (lf 16040452263) (lf 16040452263)) (lf 7047274535) (lf 3441009) (lf 12885426220)) (node (node (lf 11584834533905444192282) (lf 7785512972) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 66528440295513) (lf 79168327221264) (lf 8855355989767643299894))) (node (node (node (lf 1253401) (lf 118753631862796) (lf 1253401) (lf 1253401)) (node (lf 12322920488879339913230) (lf 972878681561825336) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 3326217) (lf 131951596797976)) (node (node (lf 10805813401) (lf 1004418178912763974) (lf 10805813401) (lf 10805813401)) (lf 53332555817037) (lf 3195205) (lf 123151745187880)) (node (node (lf 31339638579221) (lf 7248314376) (lf 31339638579221) (lf 31339638579221)) (lf 68726792233005) (lf 3187075) (lf 16912449580)) (node (node (lf 532543) (lf 990893079265738772) (lf 532543) (lf 532543)) (lf 140754200232120) (lf 112159850332176) (lf 131954281152576))))) (node (node (node (node (node (lf 1006706695) (lf 8043708269816829296716) (lf 1006706695) (lf 1006706695)) (node (lf 1564859) (lf 7248314388) (lf 1564859) (lf 1564859)) (lf 8255135803) (lf 119856431841296)) (node (node (lf 48932092846101) (lf 14966226956) (lf 48932092846101) (lf 48932092846101)) (node (lf 15101190349) (lf 101162318364728) (lf 15101190349) (lf 15101190349)) (lf 3408145) (lf 8855401009271242670104)) (node (node (lf 12953329817) (lf 108858899685446) (lf 12953329817) (lf 12953329817)) (lf 68725718605853) (lf 3162439) (lf 927841584031383592)) (node (node (lf 1499191) (lf 7248609288) (lf 1499191) (lf 1499191)) (lf 7584211051) (lf 3441021) (lf 8265060175009817395246))) (node (node (node (lf 5033287691) (lf 131955220676686) (lf 5033287691) (lf 5033287691)) (node (lf 178125984538690) (lf 7969822193439333613606) (lf 178125984538690) (lf 178125984538690)) (lf 1007735) (lf 1008889885857480728)) (node (node (lf 3959660571) (lf 1004411579695415334) (lf 3959660571) (lf 3959660571)) (node (lf 12470512451469747699730) (lf 111058459918410) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3359007) (lf 10469408796)) (node (node (lf 31338833174537) (lf 990910671653404760) (lf 31338833174537) (lf 31338833174537)) (lf 1008927827197264028) (lf 3359067) (lf 13825065000)) (node (node (lf 31339772813353) (lf 97863514603532) (lf 31339772813353) (lf 31339772813353)) (lf 1657395039200723048) (lf 927853678659469347) (lf 981896874993221684))) (node (node (node (lf 11745239183) (lf 138555109113976) (lf 11745239183) (lf 11745239183)) (node (lf 50033081278475) (lf 972870984980430890) (lf 50033081278475) (lf 50033081278475)) (lf 8658067553) (lf 918817891967991832)) (node (node (lf 270359) (lf 122607492759602) (lf 270359) (lf 270359)) (lf 66526963769431) (lf 3522861) (lf 136349911810076)) (node (node (lf 1351139264859291660) (lf 118753161478152) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 106390194929471084095537184) (lf 3309923) (lf 112155286732844)) (node (node (lf 66524816023593) (lf 108858899480588) (lf 66524816023593) (lf 66524816023593)) (lf 8121147447) (lf 8855139796094808195088) (lf 1080983764853276724))) (node (node (node (lf 1243008891927830546) (lf 14966128648) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 59928551710733) (lf 972878680487919672) (lf 59928551710733) (lf 59928551710733)) (lf 3162371) (lf 9150449835259330035736)) (node (node (lf 8191210140627507527822) (lf 122609103093828) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 50033349713947) (lf 3473723) (lf 138546786959400)) (node (node (lf 12886327440) (lf 828760191729549320) (lf 12886327440) (lf 12886327440)) (lf 1621361844068098150) (lf 3277173) (lf 1008918473160097836)) (node (node (lf 12550824091) (lf 828755793682972692) (lf 12550824091) (lf 12550824091)) (lf 66528305946681) (lf 837748699420852240) (lf 136351656640566)))) (node (node (node (node (lf 4765048839) (lf 119860458373196) (lf 4765048839) (lf 4765048839)) (node (lf 1441187619047669792) (lf 118754504278036) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 2072701) (lf 138548129792016)) (node (node (lf 84628054252200188107210772) (lf 122608834625556) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1695889) (lf 990902974870536260) (lf 1695889) (lf 1695889)) (lf 3522833) (lf 85764860084252)) (node (node (lf 319523) (lf 972888576562495562) (lf 319523) (lf 319523)) (lf 68725718491165) (lf 3342663) (lf 918836583665713192)) (node (node (lf 93696104730989123407855638) (lf 111055640625164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7449731119) (lf 3359103) (lf 918834384642424884))) (node (node (node (lf 42333143965709) (lf 123159664394326) (lf 42333143965709) (lf 42333143965709)) (node (lf 47834057990151) (lf 990883183661187110) (lf 47834057990151) (lf 47834057990151)) (lf 115457138689183988937637950) (lf 83566373732376)) (node (node (lf 14698127515) (lf 1004423674323501094) (lf 14698127515) (lf 14698127515)) (lf 1786067) (lf 3490079) (lf 1134992876326256668)) (node (node (lf 1333096278779019272) (lf 120953259155548) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 1826911) (lf 3277149) (lf 15033172008)) (node (node (lf 35737953558553) (lf 909828284765110284) (lf 35737953558553) (lf 35737953558553)) (lf 7852679251) (lf 1117004865827602499) (lf 13825065012))) (node (node (node (lf 10035172900632860393480) (lf 122607895044152) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 120410416455883) (lf 828760195219259442) (lf 120410416455883) (lf 120410416455883)) (lf 8658034753) (lf 1080947480969248792)) (node (node (lf 188431) (lf 1004411580903374904) (lf 188431) (lf 188431)) (lf 1549304248956297302) (lf 3457327) (lf 9298275991627431346204)) (node (node (lf 11142112669538808283150) (lf 93461307097096) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 123709890961569) (lf 3309929) (lf 864791188308672556)) (node (node (lf 136902151184567) (lf 111057922768908) (lf 136902151184567) (lf 136902151184567)) (lf 113038991888536552793096246) (lf 819734300642836496) (lf 1135039055815114804))) (node (node (node (lf 3691192343) (lf 14965440524) (lf 3691192343) (lf 3691192343)) (node (lf 59929625468941) (lf 101162854940728) (lf 59929625468941) (lf 59929625468941)) (lf 3285391) (lf 9150503878454858579992)) (node (node (lf 6509830173) (lf 6980100164) (lf 6509830173) (lf 6509830173)) (lf 120410684874907) (lf 3408193) (lf 1135002771930857512)) (node (node (lf 1466419) (lf 909828284765110280) (lf 1466419) (lf 1466419)) (lf 7315742795) (lf 3375481) (lf 1008919572671741996)) (node (node (lf 12953542813) (lf 97861098684436) (lf 12953542813) (lf 12953542813)) (lf 113643749955258445145505848) (lf 1008885487811067920) (lf 136351925076026)))) (node (node (node (node (lf 22541666230281) (lf 138552156323916) (lf 22541666230281) (lf 22541666230281)) (node (lf 1581241) (lf 7785512980) (lf 1581241) (lf 1581241)) (lf 14020102025499227619436) (lf 8264843990133075312664)) (node (node (lf 119309428007063) (lf 14966128660) (lf 119309428007063) (lf 119309428007063)) (node (lf 15101173905) (lf 118754504278084) (lf 15101173905) (lf 15101173905)) (lf 3424537) (lf 10469310492)) (node (node (lf 30239724216359) (lf 111058459811914) (lf 30239724216359) (lf 30239724216359)) (lf 123709890977949) (lf 3490127) (lf 12885426216)) (node (node (lf 135801968418983) (lf 7784792076) (lf 135801968418983) (lf 135801968418983)) (lf 131957436039342) (lf 3506559) (lf 1080966172666970164))) (node (node (node (lf 9887797121270329483274) (lf 123159932829786) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12027736550504384708614) (lf 91266713714726) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2056439) (lf 10200907800)) (node (node (lf 18143888187405) (lf 1004400584847409194) (lf 18143888187405) (lf 18143888187405)) (lf 65426915254343) (lf 3326247) (lf 8265060165114212745244)) (node (node (lf 90068884478223274941366282) (lf 14966227048) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 778319) (lf 3440993) (lf 1117015860944044072)) (node (node (lf 66524279136281) (lf 101162317971468) (lf 66524279136281) (lf 66524279136281)) (lf 7718199347) (lf 684626311687372816) (lf 14362001460))) (node (node (node (lf 1224996691971768328) (lf 122606686879752) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 14631403723) (lf 945853783786160178) (lf 14631403723) (lf 14631403723)) (lf 17249050873) (lf 100065759117336)) (node (node (lf 1319055) (lf 1004421476508172344) (lf 1319055) (lf 1319055)) (lf 14564384921) (lf 3375413) (lf 102258474057768)) (node (node (lf 11745452199) (lf 7784792072) (lf 11745452199) (lf 11745452199)) (lf 7449944167) (lf 3285391) (lf 1135007169977434156)) (node (node (lf 136352328261814) (lf 120953527566348) (lf 136352328261814) (lf 136352328261814)) (lf 136356019486902) (lf 1008885487810969616) (lf 7600977392753112088630))) (node (node (node (lf 14429659287) (lf 6375899148) (lf 14429659287) (lf 14429659287)) (node (lf 61028197556295) (lf 909828287046959160) (lf 61028197556295) (lf 61028197556295)) (lf 3211529) (lf 117657945423896)) (node (node (lf 4362346513) (lf 14966227012) (lf 4362346513) (lf 4362346513)) (lf 9224371956933029609626) (lf 3522881) (lf 113254932578344)) (node (node (lf 12483739827) (lf 101162317971464) (lf 12483739827) (lf 12483739827)) (lf 68727060930637) (lf 3473785) (lf 15033172012)) (node (node (lf 16913006778) (lf 97864319909908) (lf 16913006778) (lf 16913006778)) (lf 1153058410315055288) (lf 102264245534736) (lf 117660629778496)))) (node (node (node (node (lf 1006739467) (lf 9150666036628746534988) (lf 1006739467) (lf 1006739467)) (node (lf 581699) (lf 801732000385220646) (lf 581699) (lf 581699)) (lf 140754468946140) (lf 819738698689347608)) (node (node (lf 118759605084310) (lf 14966226964) (lf 118759605084310) (lf 118759605084310)) (node (lf 1080987069697327248) (lf 7785513028) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3391773) (lf 10469343260)) (node (node (lf 12215238823) (lf 115455701016658) (lf 12215238823) (lf 12215238823)) (lf 139103322218701) (lf 3359063) (lf 1008918473160097832)) (node (node (lf 9076653869361651826838) (lf 91266444738572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13577380161132323242088) (lf 112155286732835) (lf 1008911876090232884))) (node (node (node (lf 5301739535) (lf 136354475212896) (lf 5301739535) (lf 5301739535)) (node (lf 1769670) (lf 7969822195638356869162) (lf 1769670) (lf 1769670)) (lf 1958111) (lf 95667712540696)) (node (node (lf 10478164982626875817996) (lf 1004411579963850794) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 9076798002144061571222) (lf 3375405) (lf 117658213859356)) (node (node (lf 1523883) (lf 91262015340552) (lf 1523883) (lf 1523883)) (lf 1827023) (lf 3539297) (lf 1135043453861691432)) (node (node (lf 31339638497305) (lf 120952453627916) (lf 31339638497305) (lf 31339638497305)) (lf 1675405039932162100) (lf 702640710196887568) (lf 16643981364))) (node (node (node (lf 5570207763) (lf 122608834625544) (lf 5570207763) (lf 5570207763)) (node (lf 59928551710789) (lf 891810590539431986) (lf 59928551710789) (lf 59928551710789)) (lf 17249018097) (lf 7527136356769936703512)) (node (node (lf 1826971) (lf 122607895478328) (lf 1826971) (lf 1826971)) (lf 1117015867454570648) (lf 3506487) (lf 360488)) (node (node (lf 8781505959233624260750) (lf 91266713174024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6912794663) (lf 3457393) (lf 1116998268757737516)) (node (node (lf 11585104751532957909034) (lf 801731996492808212) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 70926621122665) (lf 918813493921415184) (lf 9150503894947532996662))) (node (node (node (lf 13745439023113) (lf 122610311200780) (lf 13745439023113) (lf 13745439023113)) (node (lf 13893198023) (lf 972878681830260792) (lf 13893198023) (lf 13893198023)) (lf 3178765) (lf 136349643374616)) (node (node (lf 10805813393) (lf 972886377539240006) (lf 10805813393) (lf 10805813393)) (lf 68725987057755) (lf 3227973) (lf 131948911951912)) (node (node (lf 64325255864371) (lf 111057922768904) (lf 64325255864371) (lf 64325255864371)) (lf 13429788193594314408012) (lf 3219847) (lf 1135043453861691436)) (node (node (lf 516155) (lf 101162049536020) (lf 516155) (lf 516155)) (lf 2056315) (lf 8265060158517142978576) (lf 136352327729216))))) (node (node (node (node (node (lf 2617319431) (lf 8265069198701746569292) (lf 2617319431) (lf 2617319431)) (node (lf 1564855) (lf 7785185300) (lf 1564855) (lf 1564855)) (lf 16980599003) (lf 123154966773776)) (node (node (lf 48932092846089) (lf 101159298072596) (lf 48932092846089) (lf 48932092846089)) (node (lf 16174932173) (lf 101162855235640) (lf 16174932173) (lf 16174932173)) (lf 3440913) (lf 8855446045267516456984)) (node (node (lf 15100813465) (lf 122608834936902) (lf 15100813465) (lf 15100813465)) (lf 68725987057741) (lf 3211591) (lf 12214255656)) (node (node (lf 65424633258007) (lf 97859890479116) (lf 65424633258007) (lf 65424633258007)) (lf 7584211047) (lf 3473789) (lf 9150503890549486485550))) (node (node (node (lf 2885902347) (lf 136353267253326) (lf 2885902347) (lf 2885902347)) (node (lf 21743837250) (lf 8117396146029278461990) (lf 21743837250) (lf 21743837250)) (lf 1007727) (lf 1080947480969150488)) (node (node (lf 6107144219) (lf 1004413778718703654) (lf 6107144219) (lf 6107144219)) (node (lf 12470512453668770955282) (lf 118754504409176) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3408159) (lf 981870486713958428)) (node (node (lf 57728185999399) (lf 122610042863704) (lf 57728185999399) (lf 57728185999399)) (lf 1135030266232520860) (lf 3391835) (lf 1117005965339246632)) (node (node (lf 31339772813337) (lf 97864319909900) (lf 31339772813337) (lf 31339772813337)) (lf 1657395039200706664) (lf 13690830883) (lf 1008918473160097844))) (node (node (node (lf 13892968591) (lf 9150666047623862812768) (lf 13892968591) (lf 13892968591)) (node (lf 99739700883462732043010058) (lf 828760192534904882) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8658067521) (lf 10200973336)) (node (node (lf 270351) (lf 122607492825138) (lf 270351) (lf 270351)) (lf 53332287348761) (lf 3359023) (lf 138548935098396)) (node (node (lf 164933992292364) (lf 6979420168) (lf 164933992292364) (lf 164933992292364)) (lf 12987084341976450695200) (lf 3342691) (lf 426028)) (node (node (lf 66524816023577) (lf 972888576092618764) (lf 66524816023577) (lf 66524816023577)) (lf 7986896983) (lf 9150287701274697891856) (lf 1135026961187029044))) (node (node (node (lf 1243022086067363858) (lf 14966161416) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 59929625468997) (lf 990893079265837112) (lf 59929625468997) (lf 59929625468997)) (lf 3187075) (lf 112160387203096)) (node (node (lf 2214830105) (lf 122609640030276) (lf 2214830105) (lf 2214830105)) (lf 104576584825608357357895706) (lf 3506491) (lf 918829986595848232)) (node (node (lf 16107700398) (lf 97861098684424) (lf 16107700398) (lf 16107700398)) (lf 1621357445551800360) (lf 3309941) (lf 1080976068271767596)) (node (node (lf 16845856947) (lf 972870983906312212) (lf 16845856947) (lf 16845856947)) (lf 66527500640313) (lf 918813493921480720) (lf 9150593966940080570422)))) (node (node (node (node (lf 79187223900077411688054791) (lf 123158993305676) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1441222253865320504) (lf 118755041148948) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 68727732084845) (lf 9298239956233342550032)) (node (node (lf 84628054252196339615170568) (lf 122609103093780) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1843405) (lf 111057654333508) (lf 1843405) (lf 1843405)) (lf 3293461) (lf 85765396955164)) (node (node (lf 352291) (lf 1004423676739420234) (lf 352291) (lf 352291)) (lf 12839492374438441861196) (lf 3162443) (lf 12482723880)) (node (node (lf 93696104730989123407757334) (lf 118753161543692) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 110620845065368920025317422) (lf 3383707) (lf 12214255668))) (node (node (node (lf 42334217707533) (lf 131955757547606) (lf 42334217707533) (lf 42334217707533)) (node (lf 12027736550504854511682) (lf 972868785957175334) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2105595) (lf 819738698689380376)) (node (node (lf 14698373275) (lf 122606687420454) (lf 14698373275) (lf 14698373275)) (lf 14631485651) (lf 3522847) (lf 7527136358968959959068)) (node (node (lf 1333122668064743462) (lf 122610311299164) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 794719) (lf 3318163) (lf 16107044904)) (node (node (lf 66524816023607) (lf 972878680487821324) (lf 66524816023607) (lf 66524816023607)) (lf 7852679219) (lf 15033172003) (lf 981897974504865844))) (node (node (node (lf 1224988445433233416) (lf 122608834625599) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 119860593524939) (lf 828760195756130354) (lf 119860593524939) (lf 119860593524939)) (lf 8657969249) (lf 1116976278525083672)) (node (node (lf 86441664369572614215221262) (lf 1004413779926663224) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 1549304248486510616) (lf 3506479) (lf 95660598984744)) (node (node (lf 11142328850567594852390) (lf 97859890479112) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 9445746397716005191840) (lf 3244397) (lf 918834384642424876)) (node (node (lf 136901614297241) (lf 111058459639820) (lf 136901614297241) (lf 136901614297241)) (lf 16712130775) (lf 864770297587630096) (lf 105565330604086))) (node (node (node (lf 5838675991) (lf 122606686879756) (lf 5838675991) (lf 5838675991)) (node (lf 14832738507) (lf 7969885253729721565240) (lf 14832738507) (lf 14832738507)) (lf 3350935) (lf 113259898847256)) (node (node (lf 2214797329) (lf 14966128708) (lf 2214797329) (lf 2214797329)) (lf 138003407855771) (lf 3440961) (lf 100059182432296)) (node (node (lf 32439284441139) (lf 972878680487821320) (lf 32439284441139) (lf 32439284441139)) (lf 7315742763) (lf 3408249) (lf 1135020364117164076)) (node (node (lf 16980123835) (lf 990889780730806292) (lf 16980123835) (lf 16980123835)) (lf 136905775325369) (lf 1080943082922737680) (lf 112163071557696)))) (node (node (node (node (lf 1188963496839159814) (lf 8265123241897275113548) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1581217) (lf 6789167522324991524902) (lf 1581217) (lf 1581217)) (lf 14020102025499227553884) (lf 9297861658262689251352)) (node (node (lf 119309428072601) (lf 14966161428) (lf 119309428072601) (lf 119309428072601)) (node (lf 1974497) (lf 120953259130948) (lf 1974497) (lf 1974497)) (lf 3473689) (lf 1008892084880736284)) (node (node (lf 56628540137479) (lf 122609103437898) (lf 56628540137479) (lf 56628540137479)) (lf 139103053766861) (lf 3539279) (lf 1116998268757737512)) (node (node (lf 7010591510958326464662) (lf 801731996492808204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1974385) (lf 3539327) (lf 1135009369000722484))) (node (node (node (lf 9887797121271134789642) (lf 131956025983066) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 14430101703) (lf 6789203553321033809962) (lf 14430101703) (lf 14430101703)) (lf 2056415) (lf 1008889885857513496)) (node (node (lf 51129237020685) (lf 828755794152849450) (lf 51129237020685) (lf 51129237020685)) (lf 103367511432038939215052822) (lf 3424553) (lf 113260167282716)) (node (node (lf 90068884532266470469812234) (lf 7785513055) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1843423) (lf 3473761) (lf 1135030259721961512)) (node (node (lf 35737953542185) (lf 101162854842380) (lf 35737953542185) (lf 35737953542185)) (lf 68727597867123) (lf 83572547584016) (lf 14630469684))) (node (node (node (lf 1187983) (lf 101159298072584) (lf 1187983) (lf 1187983)) (node (lf 14631420107) (lf 990889780730953778) (lf 14631420107) (lf 14631420107)) (lf 17249050865) (lf 8264961083723387158552)) (node (node (lf 1826977) (lf 122607895380024) (lf 1826977) (lf 1826977)) (lf 16711950553) (lf 3359031) (lf 105557411594280)) (node (node (lf 11745452175) (lf 765703198936973320) (lf 11745452175) (lf 11745452175)) (lf 7986815079) (lf 3375473) (lf 12482723884)) (node (node (lf 136351858475160) (lf 7248609292) (lf 136351858475160) (lf 136351858475160)) (lf 2039929) (lf 1116971880478474256) (lf 112162400469046))) (node (node (node (lf 14429905047) (lf 108858027065356) (lf 14429905047) (lf 14429905047)) (node (lf 43435743043599) (lf 7969939296925250109496) (lf 43435743043599) (lf 43435743043599)) (lf 3227913) (lf 119856968712216)) (node (node (lf 6509830161) (lf 909835982755938374) (lf 6509830161) (lf 6509830161)) (lf 9224371956382669815962) (lf 3547567) (lf 426024)) (node (node (lf 1491123) (lf 101162854842376) (lf 1491123) (lf 1491123)) (lf 68727060930605) (lf 3506553) (lf 16107044908)) (node (node (lf 16912957596) (lf 101159633616916) (lf 16912957596) (lf 16912957596)) (lf 136905708208312) (lf 7527136352371890192400) (lf 119859653066816)))) (node (node (node (node (lf 2885787659) (lf 117661569302606) (lf 2885787659) (lf 2885787659)) (node (lf 614467) (lf 801732000922091558) (lf 614467) (lf 614467)) (lf 1056891) (lf 918817891967893528)) (node (node (lf 972878685320454294) (lf 1004403883113906214) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1728595) (lf 972888577434910794) (lf 1728595) (lf 1728595)) (lf 3473693) (lf 837755296490618908)) (node (node (lf 12215238823) (lf 122609640210514) (lf 12215238823) (lf 12215238823)) (lf 139103322218653) (lf 3424599) (lf 1080976068271767592)) (node (node (lf 9076653868811560468630) (lf 91266713174028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 13577380161132323242088) (lf 112155286855732) (lf 1116998268757737524))) (node (node (node (lf 5301723147) (lf 138553498501216) (lf 5301723147) (lf 5301723147)) (node (lf 1663051) (lf 828755796904312874) (lf 1663051) (lf 1663051)) (lf 9445859000902036996286) (lf 8264925054926368129048)) (node (node (lf 14832345243) (lf 1004403883919212594) (lf 14832345243) (lf 14832345243)) (lf 9076798002144061472918) (lf 3391789) (lf 119857237147676)) (node (node (lf 59926403964941) (lf 101158827950088) (lf 59926403964941) (lf 59926403964941)) (lf 1843297) (lf 3162467) (lf 1008901980485435436)) (node (node (lf 66524279119913) (lf 6979878924) (lf 66524279119913) (lf 66524279119913)) (lf 1675407238955417652) (lf 7600761199080276983824) (lf 16912449588))) (node (node (node (lf 5570453523) (lf 122609103093768) (lf 5570453523) (lf 5570453523)) (node (lf 42336231399437) (lf 97864320352306) (lf 42336231399437) (lf 42336231399437)) (lf 17249018081) (lf 105563317338136)) (node (node (lf 1237135) (lf 108858027065412) (lf 1237135) (lf 1237135)) (lf 1794139) (lf 3359035) (lf 123151745122344)) (node (node (lf 12953444497) (lf 828755793682972680) (lf 12953444497) (lf 12953444497)) (lf 62129454243881) (lf 3482023) (lf 1135012667535654956)) (node (node (lf 11585104751532957909018) (lf 828753594659684372) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 70926621122617) (lf 9664036880) (lf 117659958689846))) (node (node (node (lf 48929945346069) (lf 6980100108) (lf 48929945346069) (lf 48929945346069)) (node (lf 13893197967) (lf 972878682367131704) (lf 13893197967) (lf 13893197967)) (lf 3244301) (lf 138548666662936)) (node (node (lf 12953329821) (lf 990900776048754758) (lf 12953329821) (lf 12953329821)) (lf 53332555816989) (lf 3260741) (lf 138546787024936)) (node (node (lf 64324987412501) (lf 118754235842568) (lf 64324987412501) (lf 64324987412501)) (lf 13429734148749316948012) (lf 3375485) (lf 918829986595897390)) (node (node (lf 516151) (lf 101162317971476) (lf 516151) (lf 516151)) (lf 8389615731) (lf 9150503874056812068880) (lf 138551351017536))))))
set_option maxRecDepth 524288 in
private def p16142 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15961648ac08abf110c567453983f614e229dc265153108a613582288a5301cc09144f783f62ab20a8c20102a104de0878136826b043c09a4347865e0d1a117c21d045d08d610e8234831f07fc0c7411b821a046a08cc10d0231054e1008152829b08040a64249843e09220c5c1ff031506260ff818883bb07f40ee414f8402053a0b9c11102e508460fd8210841f07ec107420d83f60832152c221054908c610e82308467087411942a384420a8a173c33105cd09e619a8278894b13dc25244f589ee13d2268c4f709a1131627b84c4891b13dc24640cf8a76033a250c53b0941145629d851489d314ec294448b8a76122a24cc53b09311206274848088f713a423d455d8abe1572289c55f0a2513362af84cc8983157c260400f8ae6003a28fc5730a3d15562c185808a4f160c29344e18b06138225fc583097d14fe2c7853e88cb163c23245258b1e149228ec58f0a3914462c7851089bf163c26f44d78b1e135a1e6c5550799154e2aa85648a5b155429645238aaa148a23fc56908fd0e3e2be838e895b15ec25640038af6000a28cc57b0a3110b62cb842c8a8b164421645438b2a10b22a0c593085914fe2c6842c879b15ac1e6438f8aa60e3a1a9c54306a512be2a08352895b14fc1a944ab8a8a0d4a067c4ad019d12a625580ce894b12bc06744718952033a232c4a5019d003e238800e8007119400141db83fa076a0efc1fd03bd07860fe81e0856f0ccc15b427b866a09ea123c21f048d092e10f824a854f08841534345865e0d121a0c32f06810d0e197834295d303e45744a7181ee29fa3e9c45314e112c60fe84b088d30874234431b86361f4a0aec20902b906661038198833b081c0ce419f840e067a0f5c20503d50b0619d82c0857f0cec15f42bb86760aea1a7c337069d0bde19c82f685e70ce417942f186720bc217ac33905e90af619d82bc8337081c0cd4af38a6a12562b98494809b03a4015804d019602e20b2c1650536059a578c999145204fc50b44a7894e033a25bc573096d13662b984d895df0ef457585678a02159a576c05b1381123e247856695d7086c1134ae9865e114c1a24ac9814a02ea4e7c0ed0a7a02ec251c4f709450d261978348832f081c0398196939b14d42b8c5730ae1272612e826b139d270610d806715be089a4dec7310cfa005430549b9866e0b640838459069d034606880d90131151e1b7801f06a604d42a384bb89d212ea4c7c0d701c202623cfc33b066e0b72154c33906760aa20b8c11102e114be00d84798a9a14bc23c44c79592131a3c8c791010e020c4c44791935e02044c742618f2209844de825d13a909863c8826104b62702130c2610f2327344e482671371194e4af89e5010628f2327c6530c9e1e7c3c581c70f211e7e0d681b50f3d193e329864f0c8206bc3214a9984c6097c54c4ae781a2036404d45018a5e1402247c52f091d2b9610d8269016e08a42358adf8a061246274849095ab0e2c100803b02a12b4e2c085830ab1084e22281fb01f2084a567c38b06ee0e8a556c447042129fe197844f068d29e619e833b0471134e0418066814315ec269409d813a034c050418d83fe0632112c225002e119e23384fa94ef0b1c3334a7183f62ab2537c191024509460568250897307ec22784b90a9613ac524c58f098d27e6299849d8b0612722a7c0cb00a1152e1c5811502a514e619780f9155a0d1c295c4f30a0b14ec29c44b983fe06ac55644b1880a02ac0ef447586720814205843e88d705fc02d806888d30d74006823488cf15f423a443194f625bc532850514e2087c53e825d044a13f4235854f09f611a423a84f908ce12e4258836d0a560df41cb8431144a04341ad8129000e046400c8149009205a2295ca7f12de14145388a7d14ca087c12e822509f2119c29f84fb08d2152c2958a25097210c2295c10d06b604a456f83b706d110c653e836d024205240aa8a49135e28f40108acf02690fee204843e87ef0fec21883f68a0b141410d8a648a0b29944b7822709f2119c282852b14de095a295ca77044e13f4235852b15a627e412c82df14f229fc53e8413062202dc4d74ad392de089c27c84670a0a2b5253bca7f044e13e4233851915a629dc4fc4ae3882609b41c04ae1958a13e2524c10f0222292451e4adf843e0db41a94add86de04fc1bf4a4995a2292256dc22507022b6627e8ad78ad2153a56ac25314df09cc13e8a6f06b200241194ad384de0952236c46d0aca0efa0cdc3d300ee066a568c1e302f12b3e09f8a7c8a1f143c2bd84f8857b0f4c03b82bc94ef0b7c1748a7704420eb402e82a6958301bc1e1809107da15de24c853b0aed12d656084b085030cf41c9828088df11bc25a4acd8966142e297850a959710b41d2858d1593163c2ab4ac78af6143a562c4670a092b0e2828ac18af6152255fc57b09712af610a81d8957701d4072451b88da146a55cc4690a95141e2348506956f15ec2584ab586b60da2559c0f3065e00541a38ab180aa2abe29b84898abe12223e9c407015a0bca2bfc4df0b1e15fa38bc1fb04250136015804c8e031c040dd81a3036e1c2a380c7010fa6069438b4701835206fc3804653955e2ac40e081a90ca52ac655787d3034e1992557c1bb034606e432c4a7580e6027a531caaf14ea09ac5314aaf84ca097c53542238436088a556c0f90421) (q (ReplayFast.packedGroup 6 0xbd449a83ad054e000412583df8a1e088a17ac25d0a3613fc1114041866e0ce417a8327016223bc440893306762254481804085eb23bc5ed888117a2244c010893304ba0db423f8851065a103449a822309f213fc27e8ac70aa62b5c1258bbf06fa0e5c1c482f511ae0aa448f83ad05c60eec1e183df15952f6e19c8337064a0c8c17c893311de2f44489825d03e22f6640785970fdd11b623684fe97af1e9c35082ff0f492f5612f822297a708540fc4ae3827e2b8a033c0670a05154619b83390d8e20e417f883e84531544280822897a30ce419e825692070174110890304512f3e206832680830abc48f403f807e01040014bcd84d2088a493c79f124d2d160218b4488ff11fc19d898f0ce92f2e154891e960b035c06e80c290cb03b4338834688ff11fc148886492072b7c03248658cc20cec405466191de2204135893288ff0cdc19e82f5053a012433080e101ae219404d823b11de240c004801708f6140c575447788fe11da342c451071203d4341cb0504211a062278a710ce32b6c1d24669842a05aa17ac21505e919860d0833706760cf433886830cd21a141c4844f0cc119a6148833d067619c419c86810cd2090412989128cc30e942b184f50fa608543304b05960a13c25a4c19103a51f0616487c090f308e443c4b2f861a00b40748443165e2d225e4c2fd0d7d0fee22b83fa978f2d3c1b34bc585c2203204bc097012a03925dfc02106da2efa5e1c359001208ca5e0c35b16b92efe132824880cf124403342c187a60b025dec25d06da0e025ddc08300352ee622683eb0af213d41084ad9889a0842237c46f0a050dfe1118ad906fd2b8e1b78ae28a170d641b344b9808612e2255c50b09552ede095850309f611ec55c801b036a0da22bbc06f16d615dc0464bb58aa60ef25d9c00900352ea60048081003500d600f803496a72d4c1b44b3f86de12b226ecb3f09b9123e02d817f1752123c2694ba982fe0ebc5d44bb1810e006a5d7c27d04a508be1ac822e975b008401b4bab86960caa5d4c3e1077913461358222885b13442164ba7803e00da5d2c359001208d25d1c35906d10ed61da805f05492e86104820302c92e7e1d783bc973b1bdc0d5879a97371144591c0f516452e661e2816f0352062a5cbc403082d2e5601680e901792d1e0218b46972701d404d4b5781ee00f45ab83489723001c233c01b08ce088a5c7c0f3171b023424a853506910bce057840b05e52e2e22f83f49707117c5c14b89961a08425c3c0a50806077a5c2c44505fa0d1a5c1c101069d2e0607b8b4296ff03dc1a44b7d879601c40c74b7b89b2138a5bcc38907452dde4ba808313fd2dd6213839c954306d45504b73836a01b41e2818e95570d8c54243e596e62a141f28aaa96e70f841f38a8896e30b244164af786c62bda160c07705812cce0798b3296df10045564b6d81e602425b5c3c307d52a860368b66951b098429d8a8d04d62a8254fca9f13a6097c54a4b69860e0c243634b67889603cc1658b32961703e45854b6589be07822a7c0e9091612842a74b61805a2d825b1c03d16c303a459dcb3b155f2abc02844a9895201425afc0f7065e014c241848908ca14dc03f834896bb001c08d4b5b81da2cea5acc401082d2d565aa80ba96af09e4289c5130a6d0afe03b82be955b11145564517894a145a598cb310111128e25180bc96ab1284273458b814a100c2c580bc95f30ddc57c4b53957212ba5a8c4810a052d3e55c84fa849b101c1264b4d955e2cf2293c5270a652d2e077801500a52d2638b80bd094213ca5a1c03d00a1131e1c5854b098e0e8a0c9c0e503260572254c4890951155e288855707452bce1a48af301252b561c5803b0a6214dc52484890aba2b545a18050968f0e3413c4b45871a05425a1c13f07452d062798b3f8a0a0d2259ec03b00a12cee1858445068d2ce6052840303c12aee19d8aba89db111c38b84170aaa13b259bc0f5005e2c8a28fc51f056d165e07c8596966b2bec1d14b3386922bcc0484b31892a121a597c0cb16452cb655783489657292424140df81be0262594c04304f52c9e1858b08964b102c17b4b0981da00ac5388b090a6e032c2448050960f0e245834b238e2e2c340284b2195fe0e8a253c49d094d162e20b84a38946162a58fc0ab080a078224fc0bd093e014258ec445060e0dec556caad068d2c6e20383d3087d2c662238716962f0e2413c4b0f88020b9a17ac29302d5093612682f4961303b45844af988862c3c538455f8806157c1c581330aae292426f8af902a12c5612683a7815e102c17a43a1874e108c1d04b0f8a6614dc2aa855d161d2c4e14c816a9623114438b4b0f882e109c1d14b0d891613ca585c4530e2d2c2653889f90179165e2298596960f00f413c4b058aba0e92581c0a501792c0605e89f9068d2bfe27a856295fb00c41bc814695f72b6c1a44499893213ca57cc0cb03c12bde1c483a495eb0d1c56dc5050ac12b4e2888482959f014c24683a4893f122424f4ac18a3613fa558cad3082d2ab620b85550a652a665388aaf00a5165e38b84f30b2b14141a345938a0212aa2c8c015005601522c7c0f7005e2ac41a3458d898a162a2a7c54f0179160e5588a708b03033c2a1457d80a215ee1d1848d891a158a2b9c237057d15ae01e80528a8f043c2a3456984362b6a112c21b0449) (ReplayFast.packedGroup 6 0x13765b982cb09b92246163882e911f0f140da83ec911b0b2c3bc488b94c626d44d4825d13592226207853e833b01dc0ce44a39546275c12f8a9a818b029c2518b588127018c044408f8126031404740bb819202ea440c179033d21e640883771029158e18b841c898b13142b1485190a22102437c0af03d521561bb83790e4512d61ad8119096a0d9a428c67b059620ea427c3b91085212e05780ad03ed07960f2817887d703cc16583c500da112c1a48535092a13642b880d9011a05fc1f5482b878a01b42c0479f889603cc16583488f1f06e436b474b83821b4239dc26504f1159607c856483d307a409e456d81e215b2340c74b06ea1d122c8c063171915de4ec899102fe26922b6c2cb0acb114c5a087d28a970f8c55445478e8e1dec1dc87788a8315941a4439d873a0fb42b8855a8a7315741ce451f8a02088a28eca9d154a097c4ed4473800e0464239801888ff1b8438f837b0e7511c60a4811882e70ebc02d817288df2f1c1114465844611bc08c440180b601a21fdc2c90aed0ef60798af2877703a42c843b1827e151a1b2c2fd16dd089e17f8226840b08141fd43618402152a09ac13f02690c6e0948bc081d703ac58c424d862e093215fc3390635002e00588ae826b007c1b78134831b0f4c15f40d9878a0632069c0d901a6030a175c6b10f36018c32f42e588a614e2170c37708860e8a159c03d071209ea152c10908c60d3a13bc2eb04a909d622a83f084c70e243404227814e05c607680bc80d30ebc0b8406595be01a2019c51d0ad9002e424800b1165005e5ce878e801702dc4518aeb09fa2b5c27f85530a0611ec15488a9002e002c455833706760eb40328033081a2f441dd88a707ae0b7403d885511622ecc12e836d06c60df2032c9c1077a01ec2a0403386a20aa445488a3075a089c12c8aeb09f2146400b82a709f62ae428184810922002c45583370672060444f8bd1114e0b84456832701620194437807b004200cc3cf804907ae0d9412dc3970cd1089e19b8339064622b412d8bd1114d06460f181f6802f0cec19c805d0321002e43788a3016e2f44453884b06a20cdc19d832d06720cf400b8bd504be13e456285190016064615788a880170174159882d101620ac40f8235054a0a4c14882e505c609dc13a800b0762180c41780f7089e160208ec433066e0cec21d898f111102de53c847f047a29e4452884908660cdc19d843b016e0b741eb847107e604740bf8361042a2d2208ec51f15dd02de10d82270a06124453c88a51092100403d898f13820194238817f06c206441318879023a02dc480815508ca22f2131c33b067a098a23fc33b067a11fa2a0c3d70f3d100619d833900ba100228fc33b06720eb4200c2af11010d46424835906b611c4428835102fe0d8453c8a6f11490d8619d833d11150d4628f835908e221241ac835b10a20d5c1aa835115de0f741b0840114f22292200caeb09fe154c1df8aef0342213c19d832d067a08e4200854109b21be4460818b03221bba37ccaeb09f2028402d817116e62702200c33908021be2427c33b067a08e4427488b84722302440c33b067a08e447d485186b22204428888b010204ac4c7862291170cec19e823910b922261f982dc91030cec19e8239119921e619d833d10f111ce55b84728f8311ec286425b84b62f12324c6490f82192a324c2c505961922436c36d0959160e07b858290a7043c59f484990da005e5e8801688cb0dbc09f801f04d61192330cb4f06d108a610d822915c5129e182830b1069119619b833908c90bd617a84fa88cb140c27e848115ae00dc1c080b1179d04661ad800702520462131c239120d092e07c8453042214ac574401784c6223c330888b0002097c11184f9158e119444b8bbf04ee00841b6824b09fa2b5c281847b158a214442482f9066e0cb419c88810162029c193840d177a00ac4298009002e08d4073806f094e02ea440c88b044613ec55c8503090200cc02482910cd208ac000823d10a60cdc19d8889131e04ac16e83d717451196445825f044613f456b85030902008419b8339067a0c9419180b1081a225c019836d08ca0df2330c33d06761982131c88f1126222c5e684f9158e098c010888104960db444b488186760ce417082af1121214619d833d06b2198611c888c8b5f16bc1f183e111a916be49583e711b9145e28b827885430a8411680028a4b00f407b8b2d00a5147e19d833d06b211fe11c88e088e30cec19e823912151196024839705390f2611c89008487090c01b42f595720d92121cb510445024638a81ad0e0d0096006835d0465000633088ef126a000421983370876088c27c84ff0a32154c17a8bcb075a225402e82a508fe0eec1de818100c60244121802505860b1c1f8883c848710444994091926a24bc2098932804b1004000822309f21464152806f0a06120410d8851066e0cb419e82f901222f444898881004a008441185af0066090c01f8003095a03bc238822d0792147a048c2e517a2244a012c0f3068a14d429884950a4a119404882e7004a012c019447f800224d45e583ad044613e428c889500ba0a9403d847e8acb27341f6450f85962dc217ac2f5179511fe1eb82c9124d0bd649a822309f214641d682a700ba2252020c1c90ac900065e8891312660db4477825d008224bc154891f05c2))) (q (q (ReplayFast.packedGroup 6 0x57c31e814f073e105c5ac83fd0cee212c0bb81ea873f0e2c2c3855d05c1053e23082948287053c0a181db88c20e7a0a1c1db0cfe19f4220863502be18f40b1867b0c460e2c1bb83630285076e0af814f08b6076c1cfc1cd052b0f441f941db8c4619f40ed836302dd076e0b7814f0c6a076c33e8383087211240a183790cce0a5433c81130c2603b43118647037e0b1433a81ef1539076e33e86230c7a044c30981630cf60e2c1b181db06720cdc33b867905fe21920edc67d02c619ec0a7845b0c460d8c224863d071618d408986130406191c0df814306f2199c14a867901da219416282ff0cea2c6c33b4143828613141cf414f829e05be0b1867a829f12f433f845b0caa076c0b7814f07820f2c33a82d307e105be323816f031707bc32d414f8c46195432381a5029e057c31e414f871604540c5814e83b719f408986130992196c05286350caa057c31e862303b6191a264c4bd03de19fa25ec4bd0c69077608981dd0c2512f60b1867b06ee1954311815f0c7a04541c5814f099212fc0a141dd861a0c2c33382950cf1044e0ee867b02c2044c148866683bb07c433f81ed0c6a196c0ee855f0c7907760f8867f01fe18d41bb844302be16dc0ee8679051e199c0178147097e15645bc8423851219ba0eecaf905fa0be445e867683330a0c3374151920e29c20a6c13f1481044e31a863d03e219fc1bd81ed042a196c32384030266050c25e84c11492137c2c381e103ba032c0b6816f029a054432a81130846066420a83d1123e19f2266c44f0b29062e266818a8a1f143c1658b5b0cfe07bc05d865b0c8e02940b0821510c618f431181db0ca92b560e287d2923707341e883f8921f06f400a80ef00c62cc41dd4671889e19c455448eb889e2b5455448af915e1bfa390c7210f7a07243794721837a0704390488d86f20dec421487d8cce202c1648812857b0af409148638242067226bc34b04c1076e0b781150266076c5cc438186de0e0226ac6b3102a0c2c407422591d6089426a825f10f90896431822509ab2f4448743c9821e007c0014225844a08fc19c833d04e22232112cbd1121e0f24475884909aa21f411f822309f2086c06b80dd004209c406180030b3a166c031802b04490f2619d833d00120f2226ac05d0552246a0c1c3ad054d03660d4816f08060ee406c84d50305036626b84df01b12c465ba84148a572aa429589269583018c3dc4573879e0b4c2b943df815e2c92054c3df066a0cc4054430f86620cbc18742a395d62b041988333075a0a8a187c413061d091e2918508845f0cd4199822e815300841234027957e009c09b80a900052c0e1ad800709f22edc55b8b5c82a7010c0a94207840e0f4421f404181de00540204b01879e0fca57fc6e50dc60ee43684af5814e2e52579c81515d31e8c1dc8812817b03a401580bc91ab10240f548d391aa234c07244998386126256dc0f515b52b9e1e182c907d92b8e07a801515b72e240294499802a2db424c87d2856f01bc16482b6959710d416982749553113c5bf4a8d88aa1072459c8b30e611c5e57380c2885b03d438b4153871a2d1c546815284030cd4100838d085a054a039c07301312a961c48932841f0e2410740c581d200ac0624a9d80ee04844404a9187ae075a546c515099d083e2288b21041d2196227886484f3032c13c4a3580ba016c52a444d889211324edc38d165106761e9819c8a2f0cd428b42a1843a0a82263c201098d064e10481929383270444947f193b62a3451a87f0951b07140e4865c946b070c336453b8a1e14ec41e49858c6a1dd416387709123224441d49638ff21ac417f87f6906b0c0c18488349123224433d43a3889e2bd41d149578c461cc4165872c928f258c0938956927b251c093893c92bb28d44c2812712b928d60958125146928164ba8a2908e62a12499c933162127e6106893395fe24ca4edc61f0e42071c3884473825211ca0b8c0ed02e1273e5128a7b025225ba4e0c44f0ce124be076892e8a27144c5a3480d85fe20324d6c3791265263e07881c7124d24d60998b44926711441d1490795b60e82480c44f166920c63fe89010cbd15fe07c8453069214ac585453b90620b1c33e450f8a1e241c33c41df860e0d1a06cc0d90192077a08dc0f7023509861308a8d0a7609b41348a90823700b41848b00801b003408d454186ea2e5a26dc57f1671133626684da858b112c1e182c50a8124be052817092572a144d9826b14d1249e2288210831301b40c4480184be2812226c44b089a200248fc8b10cfd244e184871a920f0b1433a490185961fe22bfc57f172d076e5bd81da8f4b0c1c17e87a491df0ddc1bc87aa911b1dac3b182410ee50d160dc87bc817722343ba408d81ce0d1429a8533092a127405d808c91af2e1c0528b54919b29f4532826b135d164603680f3034e1642446c88d0c6923064538634868311141a048bd815a030a1a0c307068122ce1dc873282e305c41a148b18772191a457c3b90ded15b60e3856c837722bc0e381bb0c5922be31881c10e8522b61a583f09157112c1a448a98d86018c3dd48a78d3a018c3a348a5939e0d1a2eac0f301de17520b8c9f902e11f063e08018914707bc0bc489f80c61b121cec4490739225e0368b32912b00c418480ed1605137622584dc856f0f0c15b44dd81e61372449c44f0691) (ReplayFast.packedGroup 6 0x230a006c129001a2ecc5d18185016d037619d8339055e2182012cac5021a009412282a0816f01ec548405f887610cc1f980b711ba008445f805f11b61034000835106720cec15788d1075a088442488cb01ba05b412c822309f2214c56888b882db01741a883ad0442213419b832d06720cf412788cf06da097411184f909fa14642568ad7030616942cd85ab0b520df417183d90f15037621b822511b60ce419e832110e6093c13584d1119e169c43684f880bf10ec21983f3000202dc19c833b055e234407180e1066e035c06e884911b6232c02f80b110e6240c03d853b05ba234a02fc351016e0ce419d8021117e0abc46888dd075a088421b8225066e0ca412c822309f2214c0c888b8804321240bf816d02220cec19c833d11ea2214462821b04d6095c1578239122e248c485802106da017a05bc0011092060447a8aeb0a0611ec0d0889d016e21aa528c17f15d902de095801b175202da44ec8dd14a222723e8c22309f2028402d87d094a3020443547d1875e1004111806709fe06d45da4551834e1f42295c1f102d5019e0338222894f14ac1114437886610dc17c841d14a2154452883370672129c5e486c0894f0cdc19c84a68aaf0e242278557160d294e01e838906ee15f205bc007016d294617c8b04946b29dc405493980de2e3a462c8c502fe24e2473c7a50f55203640686b285530aa447349c9860e0b92451cba50256228a3d2c7a50f4e0c043e149c780562cea2b1c4070ac50fd61e783f4817b127405e430580561652062c3050189270e016854e93770c1c53f496787120de4499494b81ee2a62255c4ab046509e6180838904f111de221837516b1105e0768416806f0b8402980510012008400d8477006d247e18a82a48c9319243de400f801e13e21dac21503a5036e06d83b48153097c054452b824a2c0a173c0f90a55072e0e582e6905707fc41543eb83820faa48dc02f06f215f246ac8d503e5241e01e8ada91d703d44934683838a0d8c34148b185ae2e0a33ac0f5154913960e18ae289830e2407c8932811f018c00a808e811303bc00a8088856f110c33a4145815610140f0814509821392019cae700660ada178c2f705e2101c195468388a21a0a455c48909e2083228ec51d13922a4c13289c2914b03dc1e5802f1699228e5618ba28b272bac1ac859290cb03dc47544e9837a07243de42798a2a13a41208279161d212e0db82e4899b13342b0478b889e0e242a185050845150605385408e730f445c543b581ba10fa124c617155108b654f8739151609944dd405f80be088c27c8ac70a32000c124822d07691ce612e826b138d1bf609f837e86bb03c40e18926801b0d7400646cd81ee014235fc0f7155e0d1a33fc449007a0e241b18ace8cef01bc1638b328ceb0ddc5cb466185ae0a9232fc02b16c5010622483630081196e24284bf028d18f61c489008c4f03dc1a186178a6e12245c042bb80ea0b5415d459597022cac5a24281808e0a022bbc1cf14e9156607d88bc8a971b340e486168a8303b417f88a48a4f0bec18486be8a370c2c0768aac8a1f0c1c39943f988aa0fe2262c4c50c4d14262a58aa68993118448d44c58e72070437e44bd86b611ba252c1090cbd003e007800280cb01941114439858e0d22211c0ed05fe0d1a20bc37906120e8a1fec1b30f150f2e07b88aa873f198411142e7820a01ca0a6ca89029a26da15ec00705cd0666135896704d609b452b826514a606640ac8a54833309ac0cc8a5a854f055409d419984d60994529825903322ebc528429f857a08e20ccc19904ca09ac529825905be09520ccc26b14b20994529825903320eb414f85090a360a9c51a89ec85cf04945d842638516094a0f5cbc3159a04620cccbc304e6094a0b1c1490269056617482ac822f2c3402740c782f2066a034c0a1021a0ebc02d84ad0006045c034405582b20482027c04f018e01520a7c1ff00da12920a1c03d1735044e1a3852705cd04260b181430b6e18d408986130056053c33c81090cf619fc5b1866f02c218f401d8b61050e199a0b1c1430b6e188c31a81130c2600ac084867b0c8e058c4518577025604a40b08215024226620b1c6350c8e044c0a185b70c2600ac49d82151296060449f414f82120a5c33d41098c6a050c2db81130c2600ac084867f08860ddc593867902c6153c144856116f219ba084c1eb0cf2053c08481430b6e044c309802b033219f42308afd05ae130c1a782f90a9d07ae0cc867d08c2044c30983fd028616dc0898b090c2506660a185b703d619ec1cf86790796199c3118363082e098c0cc441783d619ec0a185b70c6a044c309839f0cf22c9c33f845b07fb0be417f8677080e10721e5c1430b6e07ac33d86350226184c1cf867906f20c240a883630c450e7e0f5867b028616dc31a81130c2600ac074828f0cce0de43118363074215842458051007a108a0f5c297028616dc08986130c6a00ac074867903d614dc2448b3d02c218f20f5c44b07ae143c1a4418b824a04a41f641638226184c186814f851e199a0a1c63502be050c31e81330cb6053c33e81ef0cfe191c45882150cfe053c33e81630cf6188c1bb81bf1511053e0af814f0cfe18d40a1863d0266062a0a7c14f0c6905be2218540829f053c0b741dd80620dec0a3414f842a0ddc221811303ba10340a1813103ee)) (q (ReplayFast.packedGroup 6 0xa600783e505220a2c129888b0ccd003e1f2829b07ee003c01484e90baa0a44145872100a6070437d85cb0dea1e7c030c02f0c2d014e21987350bae1c9c0178b81091214dc1a18341061218b41fc40298862003e1fb863107ca003c16582910516094c445880e801f0f9414d839707ee1ef4317823d040e08ac148828b04a6222c40d85ff101216b42d580f3002a00a401e897300a625ac4a8848705ea2bac03f806106b6003a318c4e912ad0f961fb83e50c33169405d843087cb0f9432383f707ca1ef431884e90c321f2416584308c3318c41fb84e907ca1ef41b1861908610f9631883f707ca194c27481bf0d15194e1f283f710a210c21f2c6310cca18c421886530cfa0d8c1f28a6913662a1c4fe8a51027e292c5688a3e8cfb0fdc33e46538c621b1434c83f7040e194c0b58293051a094c53188128ca7081c1fb870502be0a4c146813b04a607bc3298a630fd204cc3c3470583e20fdc44f89bd12a11bc614682388d3318c434c86c586c6186234cc3f70d3205ac149828d04a6222c40946998d32081c0f6813d0d43194c09f8b768d330fdc422889f06ee27fa318c6f70c460fdc31881c10e6118c6218862f87ee255a316c1f10d311876316862903521872316c1c10d89133626683a08c3325cc04189fc842713d410945a58d4213a431c81bf0c5902de2d28461016e18c430c81bd034a18ba30cc619034e1b4a318c62d0da206c43a045a58de218c42d2447f90aa11fa381c299052e05aa226c9270422113442345b78c0616dc164860a8ddf01b43ef4499906a1b0219dc75b05ca1dd2060c5fb0fae1c6c33387ef101e0cec0368498817f030405f80208dab1b7c49786d48daf1ef410287bd0dde06d430d43f187a20fc2320c7210c3d08160e4864083ab0754102826504d6280a284c5090dad1c0603786651665036e06d82ac8dfb070c32346f18e8618b40e186d08daf19140e187988d8b13a40d3870a891b15ac2468b788c6306f40db86308d5f0e0c4fc46a18dc61d2c30c465d88aa0fca284c1bd036e197222dc45b0a1116963c78618886710cc2d24689865a074a340c0b70245022624a80888ccb06dc0de84a48c8306cc3204663932e066450e44ed884e13b222fc45f115910d60e481b10fc90cde21a83368a271a240d887e6886b144c3a681b10c6110be21a842f07e1195636e83630ef106ae3108705035a1c4a048c09103561f3c0d884a48bf31b0435e82c70c25092e2fc824b0c0d190e409871b06c6204217ac2f515d518ae0bf87d08c0b0b1c49c447784d61812180c8ef0d010826180847681cb0824072460586de1bf2013c10f004d16be2248af68b5303ec38b44b5825212d22a6c7650aca1d6228cc5190a9a1b022d3c6f30c3e069c38145a58e621c540e38622863b0c742d2864b0346195a2d2c1ad0fc1166e38e85650e21024604886228357070c0d586548b2711741f9455192d609ac4ba454d861a20fa293c527128614ee12e89488a4f09ac12f897c8a330cfc5b484d4868b0c1c41441bb837618e41a2875c8a27070c0d5862e8a13101c012450191aa07e219bc6d70c3206b4369425184a20cda235ca21025225aa21bc307086d0806021820088d31fbc2bf880e887f203c21ec527101910ee4898694886f0c3434b443389d210cc0db81bf0cc910ce3de81c9038a190a04bc701012d106e53589a9027e28ea200c8630a750ff651e8a7d027e26ba1fcc6ff0c56070439e4097812e1ef40e283fc87db203c17287ee844b03bc2e14207844a081a1ecc44907d90ec61bb8364875b0cf420e438d881621ba1a8c46116010d3e2e681a70b650d36454867a867b1064203824f04c1088620c8220867728d4407433983de04f219bc0bf04c10cb622a80b6865316cc0d685cc86471fdc3f782fb0ff10c763ce85510cc50bbe18586a085c712943fa82c70ff10abe14582388553181417e860c85430f8c45142478326254c0428980848b0f9428442258f2224ec04289448443106c01242078f2224fa102c801141507564c5899304ba26320e7c0c1069a042a0d7c83d108a0c2c362419f80561aba0c9c087010228320c8c435085e0fca02fc05f08ea0c8a0c1c5b70bd2018c2e0416d871a2d5a0b3c2470599047629182cc81b70bbc06d40df8a262d6a06ac0d501bd04360e783d105b60fe2072c103008a0082071c45906260d3a070c459063a0d3a06ec17f0801035e2358adf15d5025e38086ef0f7a06bc37840018002025a05bc001040d017e000820480bb00040c94025800210fa010c00101c90036311872d058e1ca2005c11502a50006006800b086610ec00083f3023a16bc3de400d801a0b0c0d0800b086e0cdc3dc821504961e6a006c0e101ae026c00683d715790036005843308760fc43de400b94f200041a880b700be2124010833b06720abc006800b14de048446388c510e205240aa83ad076222d2005c00106720cec157800d067a095c005810d01c604a4005884900ba0cf419c8257004a0372071c0b710d62174433885b10be0eb41b6859281bb017c10a800106a210f407180e108760da41b383d7072e07540b38881033e078c0ae40258a92153456285190a022bac47088f511ca11a40128182801b003447d40b784360874470400d8042037402f833b06720aa457584f90a0613ec55b847b157200340058a6f055e) (ReplayFast.packedGroup 6 0x115c14d8297051604cc1d6807909661a3401685c880f30be402982c303de01e436a868c80f307bc0b0829b00f104ce37381930e1a04cc1824091867203040e58090840b26cc49f8999000e0d6c1b3419f833e0a442cd8266833f05b413b827f023a0a6c02982c3052e11ac2a682050aca067a13fc3e508ae10341cb8259053e088c14384fd15ae0df41b684c50b6d09de0b0805303d20a44133824502760d2c0acc05305860562133c29b072e099a136c5d70b9a06a42e5425d939609744df416d852e05b2102c5fd00561ad20b6c1f900a60b0c00781610522081414d832b051609dc0c98261047e05b408e895d04da09ac54b81271459064e0e5819284ef0a6c13484b30b7210dc39e85d90dda229439b42698c5e030212bc0f7138d081614d8397040a0914148825704cf1b64259826884af091457985b0840b014c1488baa83d30e5c31785b30b2905760b283a902b9073e137832a82af0aac1ef40b78c2e02462dd87bd03661d0203cc695086200ac2e9400f852e01e4007845d052901e603c809100f205841d4800f032202dc148829b051604ec12980c1069e169c017851d03aa14ec085c1810c3503064ae811d027e12d203cc00f08ba0a54007845d07fa0a6c1cb80c104b216b4445824502162e84580827704a601e413f80208217085c0e740c18b9e003c22e8b0100f20fdc5d0829b072e0a7c1f2811d0b62088c27f84fd0a5a2b5c56e82050c5e04ec0ab81e9029200840e7810b016203041cb828704e2095c13382df08260c422e7c2910e35067e0cf85f688631bac3878133086112ce2598691005617421a7c34f0b950ca619485ce86ff09ac1bf45ff8aa224fa134c269136517560bf8a468b2b11ac14f83e5040a0dbc1bf44c58ac6095a25ac9470256049450c426993320d6c4d9846f1351099e5408971096a289a122c24504ce09a41358a8284cf26d413389b087cf11ac1f3400f801e131412c83fd0b360a2c12985948b370964131888a886f0dec21b89d4801f13141fe81610c5e0564007852f02a9056614d8397111624ac235828b047e05640b6c6e30d9e1b7c2e4816d0db505660ac841a898b0a4426287f107fa0e5c145829104a613142cd829f07ca088c27e8ad70b6216dc1b68ae906f916de5398a23025225b22d8ca87145604a44bb44c587fa0a6c1cb800f05160a4411d85b10c5e16dc26245b98e32174438e86910cbe1c8a262c41b044613ec55c85b90baa12f6262813f0979175614f813f040916e608e89b30a1626aa2dbc7210c8219140df866c8b670a7c102813f023914ee0ea8081128614ec4a045b18db218cc3b287690ec217742d5c015089614922cac22d0a5e193a182c7190dce174438e83050d2114be0ce82dc897b28fc51d84bd142d13165428a6b097a28a2239ca89148229b423b89b688cb03a42dc43f981ee03b42d8415587f20552218c6eb0e5a174c2ca872482db112c0b643fd8586014a1f3c92b02b226a21b3c52f06cd00ee3668b8100761ba214fc975145204a4542424594d6299c13689a882b32bac27d8ab906ce0d6c122899882ab187436b4053813a0fdc02985a500a617fc14c8621051e0a240aa816b054a08f4445815908d61b720acc159053d09161358a28840f1b8437283750db1064e3b486d903661d3a0aac5dd0c661da436c80878ece03143b0405387ee014a042c085006200bc2e040858d6600ac2fd4053813a17fc38181550bfe014c1fe8431032602143148245052e0a3c262861e810b16ac218405382aa021402982070211014e0298108810b0424350820680a7014c0428087027e25320aac3e708e605940a4815508661192239c3e70bfe0ce4317813b0292055423285b30baa0a3c23f43e78bfe1884589862d0c4217fc1f385ff0c5a188419c813b02be05540a4811d0512094c239863110fa00bc2db4631833a0fe2239c88b10f211ca317c16102750f9e38d82990512094c44585d3005e0f9c262c37909890f9e4eb83e7129118b614785fe8c430a5c2ff4473936a29ac5428a2908e625d215cc2b905550f9e1f380870c511866384873503521bea0d1c7070e2a068c37b413982c207b409c46178dc61b4c0d486d08bff027400745bb837e06943a9446b92560474235855104d6147e0948a2881b7036c01044b3806200bc2dd4473823211cc259802f0a3d17565538981152a274c51884a7005e11ca232c96f14f623345328465144916ae09585ff0b5516ce4e785d50b662562200c393080117fe4e8813f14891756093812512fd16ce0958125145d064e3c88193010204fc4f345ad919a25bc5128a7b14ca04a425e45ab954e04ac4c044319302251409f89608803011c0ae411d823a24f4095812513390abe157823c87f3193c21a810887cb11ac53443418de208f217ac9fd14d22a1c5288a4a848f27fc4f2813f1311081651f895f0252285a08ec9b3127e04a44cc40c5802a03bc33f407f89fe0f8408e40618366195a029c24716ed00a61bb84430189003e1fb861907ca0a6c1fb800f0052014c2188433052201840df81610b6a192c32288a50c750186014805307ee10c433287bc80a700a400783e507ee18a4312844b053616cc07b829105160d2430f80610c4100a61f283f7005210cc029816112ae06fc10288630c91014e1fb800f00521ef431481a50cb20f9421981610801)))) (q (q (q (ReplayFast.packedGroup 6 0x14c0af812105860454149828d0532000414d80f30182042c005852f0fb61f5408187dc80170fac40e878700162022085c1db10221f5c401800b0f05030607987a90f421dfc081800b0f7a076c3c64081822a0a4c14680010102187c07980c08103094c04081d51116042c28e40c180a60b0c08a8293051a057c14d86d90e3e1c6437380c1112614c40f78a49126a1c3208ac293051a0a6410a811d022a1c74040c2530101045608e829b0002057c14c828d05260854097813b0242094c04087a71032201c3c281bd00161f640ed881b06c604541198a3e8103222c04c808103a9047614d800102be0a641468293042a04bc312866b0ce618fc343811d06f204844ae412f8e921cfc3b687650dbe18dc0de811d911624ac11f8153024204a42a8811c822b072455540c181820452096c79f0a6a15c4165844b09ba0f140c58aa0822b0814480400b8362002a021c2e106ee110c558400b80da010c08a800b06c2087c26584cf096e136428a812f025a063c0c48b7d13b60d7c21083b302222e94263850706da12ba11cc215033908ce09f82150239037e20f80de832f03c40cb420181da0e2a047c7d30899009e0de808e8033009c4f08a070032283c4aa8a15132a09ac11184f90a062adc23d82bd14020d6c2388a12804f0a9c4f5801900a628541b78a07132a09ac09f801f0ad2090c20680b117a500665038a15003209ac4ca401992aa281c50a821b0476088c5098a0909f213f41ac8009157e2b1456b82350466006409489e1132a0a9c4f5847710a604d41cd83c7040204fc1ff838080332854503822309fa2b5c281847b09f2086c44d889908de0e7c00c846707360e641e1803d01de01bc1fd84a713c208e4120836d177a009c15389ea804f214c01383ff0b01090650a8a070436226428b82a713d60dbc0134239942a0a9c4f5813f1329088605280b883471a5403186f68333269c0d18a5b0332293c52f89690256088c4fa850308f62ea452e823b00a5068e52d826b14c1066652f8a61134e06644b48a5b06b6088c0a484f9157e2adc09a811914720a9c50f4017802e068a062c1091022200c40985fb018a1c6a103c1f10e0504961c4812484070a543b141c7842a014a0dcc02b028d06a62b582410906144458341a5800205aa0cbc1c3042105ce07882c90786071c5dc415988860dd45bc4125807a03bc0e3898f00a327e4279848b0a2a1cec0284103889e2bec2d740e58a121c4430f81b90de503660de8b6c81a305fc0b940c188fe081a05dc2c30176015c4c2409785fe1eda039c88d10f1015e1e7827480032e84000403b86021eea000c00105b6040c0684001851a0a4c14c8001013a00ec08182c300e60a6c091825300ae07c40f6815f02760364160809701821bdc0d48706812f222c579814c80af11a404b888a8003085402b803b051a0a4c14c810304720b0c000825108d1037e21283e88077040c01d80d1851a08e204cc52706f901d64e683d8802f005c0db81a50f9d00ee16c80e502060a4c1468253013201d4068803b02be0b0c15580de807704ec01d40df85e20c94132403b85b203940818099051a0b6c1498529053604940fc815f0656056406f871b0c862bcc01d8a8681bf0914130803b047e1c9439686eb0d2a037c3994125820604940af824e824b040c04c807500e62e840b2829b07aa094c1ca8221040609840cb86430e362a0401dc03b1306049451941cf8816073a127c07301a205dc28041cf85e6073c17b40e581ca025413340e5842a02540b280e503e602bc12782930649093e161828d0526093c132c26108d1097612e8343060509763d582ef0f4d049e251825d024e0994547435b842a0592181c6ad06121f2a134c26917ae0d6c18187c2873b0e64444438b81ce11921bec97b12f209944a04367839a0ed206cc7510ef21dec3a380d90ead0d3e3dd80c50f5905b61a7816c86b709a4354434f91ce1e9417d87c686870c1c18686a8867b1ee43d183070f7d094612c82508673096419e43218886294a101c20308b50c7e17c826080d305fc034431181d2127a10ec21d0955067e0cf87b8860b19bc411856d104d0b7e3f987fb0c7a1fe2160c7890fda21142af88408553066c16e41b58e6a1c240da8624852b00b42ef423d8ffa159441e4239847a2e4c11c428781e60fe213fc02b0e8909de01785bc84db00f4074802d0af90226228821109ca13bc066808884d32f5c17d83090d4d099e08382d90135097e1e1839c840b0e2c1c486e883d30aa42f6419f8f7e0bf43db4197887a126421f419386c60e820b6c7a50f9505761b182c482b3146426a4139805a013a099c1230801049e12f826b1545036e03b83d301b60b0206ac6c10056181a01dc1270256256a007c03b001e024616d805280f322cc45787bc807700ec03c81f1001e03ec068807301860be418f8321012e003c04e82c305360e5c1f6809107cd00ee007807901f600ec06880c281230cec1f6802f049500ee048803b001e01e407d8073012d0246029803b05f20a441a5859b07d900ee00781cb00a60b0c0b082f90536024405b826904da0a5c14582910c3203dc1a18537091200ec017871a8123003c03c813900a6058403d839703d211cc102834b02b212f457f407980f2067c007809703e6065c0f180d502b901e60cf8291001e05b404881ef02c2) (ReplayFast.packedGroup 6 0x85c02c83ab02d5016e02d824700fb04fc51b817f032d016e52688d912ea091c1d7821b02fe2b9402d80c115d6035c0c48a5109f202d4220807d014204740684197827e22dc0028a3681bf00b406f41918056054a0c7c6b304ee1a7209bc30d03ba270c2614119804a079c0bc410f8e3601fe287872c806b1a240ec401f93ee27fc4c489fd04d6086c0c782f9110e254411184f90a0613f400c8abf156e120456b8119054e2794123810f06de007c23b8137174e00d41c080e900fd063e4a889ff131227dc4fe84d109f22adc4fd801904522794153811993be003c08c818b8292019a0c4c3af02fe2bba06dc237008e0e4c06d404d8926125c24e84890099019622181890ae201941f48587085214e20c4c4430ab61614588416783a20d42041c083003a05fc0c083e10586059c57584ff0a460b3c1588053055e0d0433441679352268c537899a803b04a400e416387e60f4408f412f87520092064c0f70896005416581c913822d9c1de842b019a03245af407f80fe04ba001c07f0005047603f811c800b01fc002415f80fe0e720a9c07f0951033e03f80ce829f01fc2a1414b80fe14fa0a0c1910d010406144880281bf00bc34e40a9862a02b408080c280ff02a40a0887501be21ec03f887e81bf02a411d8877029e21fa054c1410152052c11d88f111be23b442c822f0a1a12ec06f812911420a9c09081631175037e19982a1119208bc5628549066a037c285804904b5052e05488f1015223b40a58141015223a41f0833506660cbc0af82cd0a422b1c5df8baf11c5052e0a080a911be23a41f08333065e054a054c1410312062c054807f125223f40a584d0815306240b381410152053c48240a9815209ac26884f909fe2b14296822f11ee063c18788fe831f0cc419782e9069609bc40b418b82be062c135893083170cbc0c58289101d062e19a88028313059c0a080a9066a0cc411d8aeb031613fc49889110a5a09ac187827d031224b20c5c14101520cd41988aeb00fe13fc494890d0a5a09ac187827d124a0626174826f1009059e0a082a31242134427c8ac502ce23e411d891d00fe24620b3c22f1239057e19a832f051e0a0c411415382ce08ba03fc333065e01fa0a7caeb02972b84117407f80fe2baa0a0c937066a0cbc0a0814b122a09f40a7828f1045053e0a0814b175e24520a5c8f30152220a0a0c90910d2220c19a8333001208c456284f909a223ca09dca43027e2a6a097c39b11ae2b241d7849b095a0d5c1ce40f985b203e410a809c81f30a5c0d240bb82920112047c1d100a5015e33c8ac10d81011602280bb00ae000431180f105361cbc149871b12ce0a34392405781760114000812f053203e402b808f107e0ddc1468aa51045023e02b8045017604bc047828d0b2e13041a282931005023e14d8379052621e202bc08f0002011405d812f053203e4149805706f204ec0a5828d0281052e0db86fc828303e4228892713f213cc1c48505103e208c21c866e8277115416983cf1596014c01281a10d5d015e04780450532000440786670386159416180571469023e0008045017604bc14c80f90536082c219808f09e215740008293051a0c141c485af135a204a097c29905360114000867b038620ec2b282e510a2224417c812f10862b2c546412f85362724149881081f303e407886788177011436e829905361ddc22880010c6a065c279850501e2070c3ba80bb025e1dea05dc0010eea02ec2b2412f93760a4c3b140fd82620502046c0690d650116005804480ef1eec4278840808b1e04022875b00020a6c3fd84a5011a20c43fc80f305261fbc1bc8076811b02343fe800108660a6c3fd879b040e1ffc1dc837700020764544408d800210cc17581f903e60a6400084a50d62039c14d87fb0ffa112441887f9011a0c244b187ef015e09343f981030e2901163cd80010eb6011435882eb03f207cc14c829b0ff61fe4227840908aa000425285410fee03f4012832d079e1f3c171859081fb115414d87fb0706105c2b187ee808b011414c87f8808b1d6c14987ef008a0a6c3fd837900021294079833f05c601de14682de808b0a6c3fd875b008a0a4c3f7837900021294079833f01fa0b4c14680530fe6074c1c4807707460084056832282230ddc1d1410b85121c9206fcbc300121f0206ec7250e5e1c540a185d2810f18cc3b480870bb9036e5d080da817f2e8405f40b397422aea012cba1004900865d08020810b05ec0cc40818f7a1bdc1a785e880a303d41c4803d00a223aa034c66700c61e8a033c165001605a2032c0df082900fe04282030d39008e1f18018803b001c5dd83e108f204a455a4003875e03045758aef0822103c27c850309f61244001400584360ebc02d826b0102134403380650822103c27c84ff01ce02cc050855301ba03445cf806d16720f1427184e709c213640678545031e00741b580688007035c52880e70142034405280dd075e016c088821b09a600fc0f0836f095a000c08583551055000e0028023000500fe1e281ff00da016c088821b09c6139c27084d90ae2033c2a286f9111e00fc1aa839906d6052c1c7411d814a2e5c2c584db0b120f2400280ce822b01bc377410b829e15e444740c188da2baa040c3bf0ace1342005c21505260a3412980810016222c04c812b024d002e00081090102)) (q (ReplayFast.packedGroup 6 0x1eec33d834d001501b600b8077069a0062034c0170d86016c30489b901c6038417c883715ea000200bc05b01a6016c304806d0cf603e441d80f700f20be422283470a6214cc29b84df0aaa122400b87fb00d21ddc18c883703da1fac5cb8b1f027e024e5c082831049005e02d860900da19ec07c883b01ee01e417c8445068e14f427a80fb0416024c42082db0aee005c27b409380b61824036867b01f220ec07b807905f211141a3853d09ea024a036c05b013601b441d828f00d101b605180a5104a0cfc02d860901de01ec39780150ad6122429b879f1082118403682c3112208541fa406d80b6182400a806d0a49026e04d87fa814b016c30480ef0506031429587fb0002210c05280b481a714ac42140c5850601a2053c6650ced028e3fd805b013501e607c883b014e1fec0348079108611140f687eb0806016c30480f701f61564061883701460bf408980b3847e09c2053c07901f220ec0538559106d029e421805b0c1203dc5c280a5842614f204dc04d0e5d024e56a872e80e3016c3048071011f00ac3bb4071820a07bc3f5805b0c120a0c412803d00e2210405281fd051e20ec07481530d9a01ac244853707960b0c04d4071814a07f402d860901d204340b387e3105e1ddc038819080e71ddc0468001051e20ec02d860900560c5c41b8227093a14cc05382f902e201cc161808e811b0be4046883b012602940f787ea8127016c3048777005605c408d82c30896023e0478840811b0be402d8609005a0c4c41b80a700b61824188803d01190226044805b0c1200b41848111034207bc3f5892f05860272034c0690eed02264dc883a80f3016c29540738896016c211852b0d8501b622984450ff607c4421406983e21cbc02d8609000200bc4218073028e130c282806901f220ec07b80b480d3130c245805b0c1201b433d404d8c120134000807900d200bc3bb407980f21b0c30481c301ea081c4218447042213cc2458089011b0a244124079809a0004304802d00f1013612c820b0099022600a80f50ad501e60e1860901ea22ac304806d802a013a034c015038620ec08b87d2809b182400a87fb0386000407a828f10761f4c279848b050618242b58824809301e401a8018808f08041438224808b060c00f400b8382042a000c045042a00043d1871b0cca01140248667001617ec00a8047101e07c440a84450cee202c02982d315e625da005c00b0089012610a8068808b011c38d80010f4619943f78049053601141468811101e1f4c2798515100612e44ed85650fae08ac161818d1469012638d80010f461994023880f0fde1f4c279848b0cce03cc2fd8bd9002a0be40cb804910220b9c0448165146a02340698572809300043338047101e03cc38d87a30cca1fbc3e984f3091617ec00a804c808f1c6c0008667008e1fbc14c85fb00920a5c4084049802a03c4059404780920a5c000866701de1c6c00a87a30cca2044023828910060e242b58487091612542b080c5102a081c35980690126073403687d6818b0b843b140b386ba13cc245856b02010136145819680930a642fd40478092000414480c4800301343f78001102600960e88090800301343f78001008e05a410a8024808f1c6c02687ef0f4606fc1eb80010bf603e440780f7020a0584321829d058a011c40580b3046e0aec14082ed0559013600085fb031e01340d282971022190c3428100834b0004105816b101e063c40980010bf603d40268ad909e6122c10581a5101e063c40980010bf603d40268ad909e6141416183ca834b0a2c0d8418f841600040d2871b031e03e440787d309e6122c16d80010bf6082c0d8c80317020fb417c85a9007d0696145816a832f17ec2b58802831f06dc3d1401b8252006a05ec30b0179013638d81c51025009e00a802700c6013202dc00b00b505963f788130ada203a090c2d50555042e10a801e8063063c01880de81bb01cc3bd83750ec501fe16c8052806b068c08440258242003a010c0dd00fe07c406e807f040e1cb417d872b040e1cb402d85d3057e02b4203871508a605ac0b286dd08ae0e440178025057215fc5858b23058613cc01c848b0042013c07d8623006a1e4203fc1a501ba01fc07c819705f21c542e988b108660a5c39780510215069606e807f01f20be415281ed0e66188c36e870f06f6100c16b86f705861cc403c81c1088210542c2857116d60b44394419784b20a6408740dd81ba1a54186873281bb065c396869505f20a644dc86230216037416b87310ba6039c01e82970e5e11241c4891b0db9037615282970512174c01680dc832f096421d419581f21fe20c4c65b009d057e0018975054e147a044c1c3011103261b180c8815f02bc0e7411d8736057a044c0f1011104660bb81950231044610a89b081bf09fc2f34031831e037c01885da81af13b449940bd84ae2d6c06580bd0a6503460158b0701832b4c5c040bb81ee2c7205ac44503bd0286076830b06ee0444213851a80d31acc034801e80bb0e3412a405b8176059202cc2d505a6076202ac5d514d9000e02c89a900b224fc123814d00b2016c4da8aeb09f22adc00180551341000e0bf800280b726cc02cc14d0836017402d8a8512ea0164575405d80b609ac09f895f147e088c02cc4f9156e01560f28177030a0c6c578812100aa06540ad805d0232) (ReplayFast.packedGroup 6 0x1474247801d00420fc4217868102ee198a010c263024e00e428e83e10f7a020c017808a801f098c010831f001e068414b833a8073098c000805f0072016428e804d0a8d016601c8263000208b4130800f06960c7c0d0833a8073098c000822d04c2003c1a5802100b200e40f98157064900e60008263001e08b4130802100be076404a81270a3a0d2c18f81a1017e00e411e80cd07ba00bc59b86bf0329017e069800f07de0a5c22e800104c609841d480ed00be085420c81f481a70004131822c80430854007c00104c6222c13180e901e204ac02982c3001e0a5c14583ab0a3a0f8c39882db0b26058c1e88161066e0c740d5802101a503c6131812681d3098c04c400592ea25dc00f896b10ae24fc0748131000a2b444b240e9927e257c1b7813f0bfe25ac111837f09f20e5c55f818b026901d63388893085201d2060c0c1056500b6074802c808f01ec02340ed875604ba04dc0ed01d2026a077c0ef0032007c0be89ed13ba2e444a740ef81de06640bd805514562e444bb40ef82fe060402a89651722286a073c21901c7056c08c40e1937e26944d9862b13b1037e17e8af88047008c00f408f811e0104419405b80b607a200bc05b002d011e02d8046804b016c012400d80b6003206ec05b01bd00c602d803081ab016c06a408780b6021a040c05b0101036602d820081a7016c19440cd80b6092a065c05b0cd1031e02d89bc818b016c2cc40bd80b617a205cc05b0bc902d602d85f08167016c2da40a780b6172a052c05b0bbd028e02d85e28137016c2f0409380b61702047c05b0c19023602d85f28117016c305408980b6180a03fc05b0bdd01e602d85bc80ef016c2e2407380b6171a038c05b0b8501be02d860e80db016c2df406980b60a72031c05b0bd5015e02d816a809b0854007804d02c2072c08f404d82c2071c1ad8297009a0b7422b8163001d01360b0835b03de031c08f800e809727a44c8813f142100b60168b42804300840178626808b015c00f404386f2133201fc37501ad00160bf800480530e2422483a4804b05ac006c03f002e082c01284a50052002c0218045001a1a9435e85f900de2aa429a84950d2a005406c400d804a005c014820b094a011c01f8043008a002c00680630f6a0b1c55485370912068c1dd88c0801b002c227820b094a00340d081cd0c0a045439487b5121e1dc2006c20b094a007c02582c7001a19943da404b8416129455485350a6614dc24a849d0912012c5a586cd00561b72025c0cb019a022c02580b8808b082c25286c10f72018c10a801f0cca1cb2021c025009900fe01480250bd200fc0e680450cca174a01fc5e9041612942f981a7076a0112014c0290ba600a42ef85e9004a002c33281f10c1a0ddc10a81690292076c0918a048053082c01284a5002e00a4005803f002a113c0f681f1008601a41838001009a01b41bb8747130a1c043b8406d802a002c22780ef0506123440f80a70f5901a61058025094a0054005844f0f7e199433b8833009b0b4c2308b0109920ed2021c015089e29c44a58533007a15540218af90b1e01a441440438ef61d5c3b5816f00d100fe0f8800b0dba1ccc1bb8af905f2043c14187250166155a014c1f1002e1ee43ba800b04160094252872d0cca005441f836706ee25d200bc20b004a12940058017005200fc30680ef0e66005414782d70512000448f8829035220e201fc28f007e002c2218029002e009400080dd00860b5c144891f0ed61dcc13c856116f1010e000820b094a03bc017832105ae0a2448f8821028e1634104403f805200fc0f685f4807f177c00584030512198430082f90712010a014c01704160094252800b0052060c01f8443009a0a2414786b700020e2401e83750d2a15ec5a5404d8016082c01284a5002e00a401f84430306018c0058289051e1eb4000803b071209b201fc6c700c61efa014c025002e085400f80290f7e19943994029842a009400f80290d4a199434a4029804a082c25280e700521d1c2f4800b00560ddc190803f050a1eb2014c20b004a129410a801f002e19940d38028807f00fc4c940298416009425280e708c2002c2e9870707a21b740fb8169005200ac395832108ea0e4c3924017842a0a3c0008207004a002c01f80170306177c1bc8992802f0a3c000820b094a081c0f7803f002e039c0268139090a127403688a704421d5a036c28f000204e424284bf06f206e2026c2d70f21005e2e0869d06f21a5400a818880170134005801703a201fc00b808900ee210a00bc04d0e5e1eec00b8078801701c4036867b1082002c0264071809a005c361805b0c121ddc0388843026e01cc03b400b8f761cbc00b86c300b618243bb800b10a2009a044c071009901e61a68665021501a61418000809b016c30480170d8603a43fd87bb0e5e06dc10684f30942013433d80791086022408382d900d1022602d8609002e1b0c41d808906120004047805b0c12005c36180e90ff61eec39781b7041a13cc245809281131fec41d872f10961eea03cc72f0ff61eec0db807901120b9441d408980b61cbc3fd80790c12005c36180e90f7606dc10684f30a9e00b40394079802e1b0c185830d107601ce147800080e3005c361807100e602240004077802e1b0c3bb805b0c1202f441d400b802e1b0c147800100160234044400b802e))) (q (q (ReplayFast.packedGroup 6 0xac008802100e21a5c01b802f802a0122010c00b007e00ac04982c3007e0b4c168802b05aa0044010823704e6005c55488650a6e122414186b3005e0de44e2899f13ae07ac0274021808e0084069805f00ce16ac03b402180421a4c35d80c900d9008634a88930a6e1224081802100e500ae16a810905a20b5406c82d3007e0b0c021804b008a002c44985350ae20144015870680a3002c064812d01190116022800a8097005c11c40458e62113c3f280c7086a225a013c0270001010e16882d5008600fc10a804480930854002404385a20b541698017034206740308513036900fe0f6813d000207b410a8179007b000c01d801902fa261c4f1813f13e500ee0c080848063100425f80fc805b005c4ae829e802f00ec01c8463009a0a9c06580e3002e05340cc801902f6000200bc02d0076032c02984d70072118c02680e3054e00f4025803101c2005c03e8a84807b00ec06580530072003c153800307c61cc416c84e9002100ee01c8123038e086410a81cb009a076c07182a8806f18540e486c8806b152c34d402d809a00e410c80e30072003401c802d0196014c091819b03960b72018c13b01c100b6147804d02b600e410a8219028200b40e58122805b00e410c8215009a00b410b8031013a013401c82a701ce01740fb403180a60b7409180db04a500b60658053007203fc02682190246094c0ed81cb01b6095405482dc802f06040004011821200e2004c00f013a0122000c017051200043cd800f010203e43234001802e00241478000801300c42288034800313cc24580bd0012005c04e80010d5a1eac01682890f65000600b84f10aba00c400480010d6605640084001806202f45978000806b10b405e4031802e002405e809d00d202fc14480eb012a13cc245802d0061004614486a28013005c144801701f20274004865100761eca004c7ad00221ef422380b1017a03d40fd803d006a0e2433a8143085a1a0c1bb837509e613ac278848b0a2a15742b58b17056600a40048037175a0d6423e8ac5046a0f0c08e817280630a3c02c4011888e005c07c80bd05ae0a3c5c182f9007e00f401883d7017a03d410580d700220dd4072403f817a03d404a803f0f4100ee01d828f0f5500ee00b809d00d202f409280510f7a06840d682d70e721e4a008c0bd088e23ac0288685120e16742cf8667002a004201ac447017a00f400b80f90063020c27280d2802300f41c4845101ea07ec27984eb09e2122c28a855d0ad609ec5bc801106b20dc45a9836907fe15240a58ac5078e08d200bc0170e8d00761e281b3003900ae1e2818507ae05540eb83d9003e0d8c01a401d86c60f6200bc7b9002e02c400580a1003a02d40fb8b0905f2097417f87c7162a0e9c3d9823f01a1007605e801d0f72005c0058b09080e00e410c82f90839007600e803903de1ee4005844f002e00ac05c8063084614cc24e8227112a0a0c06e402b812e2c2200ec017003a00ac05e401d817a1ee400e853709122e043d6401d8f72002c01c8aa90586071a00bc7b9002e00e405f81f100d201fc0f68099080602ec0358058802f00e402b801700f207c405a401780ae00e401881f10dfe015c01c803103e21ee4227801700760a0c3d5802f003a194419e8ab2803b00e410a81f100ae005c14187ab003a1ee4048805b0f7a0d8c021403b8f7200e402b803103e207b43cb804d089e005c3e382830f5600ec0b6802f028a2acc0988651039604ca018c039042a007404f868f00d61ee401882690d66160c02183790256057a04fc03900ae1ab43dc8219042a101c03580310d660de44da868f083a0be40a8812b0b0501ae141801680af007400b87b9081a0ddc1b280bd15f20be402b86a703ee2c5412e405b85f2156202bc0bd00721ee457c840d042e0be445e819e803b00e410a87b901e603dc059807f00f207c40f680b501720ddc053801d056e161c2ae819301221ef200ec2f90ab2016a00bc0bd002e1a9400e80ad0072085c18c80c2802f1ee407b803901d201ac0f880170132025402b8069080602ac01e8445170a0bf41b285310d7e04fc5b240178f72005c3d980df0f5d005e1c4809f0ac2005c17087c6813f1ee422780f70a0a067c1a34017807a0e243dc844f01ee139c2b082e116f20e942d085a30f2e0dcc0fe80ab080a2c7c258814f027e0ecc1ab80170182054c1a983db056a061c1e6406b8f7200e407b80e9042e08540fb80bf0d461a9c34f844f071202ac20281fd0d1e01ac2b0814f0b5e0f0432e87bc80d700f405f844f01ee141424580cf06922d2c03582c3013e1842074c1ed03de02fc35383b10d59027604e80e90696014a04ec0ed013a2af2076c0e908be0f441da809d81d20d2c065809c81d30a3c22c841d00020a2419c4087810e1b62030c3d7036a07240304075819a18e431b836301ee01d200bc069016a1f2c12487b2801f003c00b400d801e0032005c00f00150096007802481a7003c39740cd801e1dda043c00f010d020600780808077003c01d40cb801e032a05fc00f0d5502660078794812b003c3d8407f801e01fa03bc00f00ed020e007864c80df003c0374069801e1f32033c00f0d71017e00786ca80b3003c3d44057801e1f12026c00f00cd00e60078056804300f45a5401d80d2003e148800100720b0c131812707560ea400781d50132) (ReplayFast.packedGroup 4 0xb640018011019a0a2404e8007001200341ba875b0376083c3b5400d819a028c3af877d024a1dba004c0cd02121de43b880a500821b72003c289051e021a001c0390003004c007807b001a002419f803f042a07bc02480010006078c003825906560912003c01f00aa0bd400b82230a0611ec00c8a2b000e006a00cc01f02fe286c09480ee8027002419f803f001a003c0f78013064e04840574013801a003c0d081ef00020b6c004833f007e072c0bb803b003205f44f889ef004606ba006c00d0026085409e8001039605d401e401380120cfc01082dc801f002419f8021001a0b72004c00f00560024006883c801f002c007802b00120134010803f058600041b18017037e035441683c307b2004c018856e802706fc1b183c307b215d42ae80291045003e015872d0013008401f82c305b2003c013802d001600241bb844106c607240328049076e00540098089018a00cc12f8389070a0e1c10e402d804e003c04e802d01a601bc0e4802e805b009c00782d9013a008401f808f0011009e16c8010801f0b64008800f0116003c39882c3004d00ae01b821500560b6401f80050d2a184c00a809280570b64007809d007e068401a802d0e6200ac02f402d807e00b40044037807e1b02016c1bf000100ae1bb802c804300fc16982d505a2)) (q (ReplayFast.packedGroup 2 0x14c01c8025000a0334161800305aa072c05b8775155214d42b8800b03e2002436e400b819a1df400686e4800b00e42068215004a014c16180030396151c05b800b150d000e00185a5000a005403a400d803a1d52005c65501990026005869d0ef21dc43ba809b02b9000e36e80390006071a003c2d705a2) (ReplayFast.packedGroup 0 0x39042a00e4001800100a5000e01c821500a6001c0528039042a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16142 : (runProg 6 (evenMask 217) (s16142,get4 s16142 0) p16142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h82 h84 h86 h88 h90 h94 h100 h104 h106
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u66 := (R (R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86) u90 90)
  have u114 := (R (R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86) u90 90)
  have u98 := (R u114 (R u100 (R u66 Z1754 66) 100) 114)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have u122 := (R u114 (R u113 (R u82 Z2576 82) 113) 114)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have good : Claims4 f s16142 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5747,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7117 u74 74) u122 122),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z3127 63),(R (R Z4876 u42 42) u106 106)⟩,⟨⟨Z579,(R (R Z6092 u70 70) u116 116),Z579,Z579⟩,⟨Z2029,(R Z7682 u116 116),Z2029,Z2029⟩,Z3380,Z5042⟩,⟨⟨(R u79 Z788 79),Z6588,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2356,Z3639,(R Z5236 u84 84)⟩,⟨⟨Z1304,(R (R Z6876 u68 68) u118 118),Z1304,Z1304⟩,(R Z2778 u50 50),Z3874,(R (R Z5457 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5818 u42 42) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7333 u98 98),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3233 63),(R Z4929 u84 84)⟩,⟨⟨(R (R Z617 u68 68) u74 74),(R Z6255 u98 98),(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z2096,(R Z7813 u118 118),Z2096,Z2096⟩,Z3456,(R Z5106 u90 90)⟩,⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R Z6667 u118 118),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z966 u67 67) u81 81) u84 84) u115 115)⟩,Z2394,Z3725,(R Z5283 u84 84)⟩,⟨⟨Z1394,(R Z6959 u70 70),Z1394,Z1394⟩,(R (R Z2882 u24 24) u40 40),(R Z4417 u90 90),(R Z5551 u90 90)⟩⟩,⟨⟨⟨(R u15 Z318 15),(R (R Z5850 u42 42) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1873,(R Z7433 u122 122),Z1873,Z1873⟩,(R u63 Z3265 63),(R Z4966 u90 90)⟩,⟨⟨(R u94 Z713 94),Z6416,(R u94 Z713 94),(R u94 Z713 94)⟩,Z2241,Z3531,(R (R Z5174 u42 42) u106 106)⟩,⟨⟨(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z6721 u68 68) u70 70) u98 98),(R (R (R Z1097 u18 18) u24 24) u30 30),(R (R (R Z1097 u18 18) u24 24) u30 30)⟩,(R Z2475 u40 40),Z3767,(R (R Z5327 u86 86) u90 90)⟩,⟨⟨Z1410,(R (R (R Z6999 u70 70) u98 98) u118 118),Z1410,Z1410⟩,Z3018,(R (R Z4761 u42 42) u106 106),(R Z5573 u90 90)⟩⟩,⟨⟨⟨Z462,(R Z6008 u68 68),Z462,Z462⟩,⟨Z1932,(R (R Z7632 u118 118) u122 122),Z1932,Z1932⟩,(R u127 Z3297 127),Z5006⟩,⟨⟨(R u79 Z753 79),(R Z6536 u98 98),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2300,Z3591,(R (R Z5205 u84 84) u86 86)⟩,⟨⟨(R u88 Z1217 88),(R Z6788 u68 68),(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2656,Z3831,(R Z5382 u86 86)⟩,⟨⟨(R Z1471 u30 30),(R (R Z7067 u74 74) u122 122),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z3085,(R Z4795 u86 86),(R (R Z5634 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5794,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7144 u74 74) u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3154 127),(R (R Z4886 u42 42) u106 106)⟩,⟨⟨Z586,(R Z6124 u74 74),Z586,Z586⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z7687 u118 118) u122 122),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z3395,Z5052⟩,⟨⟨(R u79 Z794 79),(R Z6599 u122 122),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2363,Z3647,(R Z5243 u84 84)⟩,⟨⟨Z1362,(R (R Z6889 u70 70) u74 74),Z1362,Z1362⟩,(R u63 Z2814 63),Z3878,(R (R Z5492 u42 42) u106 106)⟩⟩,⟨⟨⟨Z250,(R (R Z5822 u42 42) u106 106),Z250,Z250⟩,⟨(R (R (R Z1737 u2 2) u42 42) u50 50),(R Z7341 u118 118),(R (R (R Z1737 u2 2) u42 42) u50 50),(R (R (R Z1737 u2 2) u42 42) u50 50)⟩,(R u63 Z3241 63),(R Z4935 u84 84)⟩,⟨⟨(R u15 Z630 15),Z6272,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R (R Z2130 u97 97) u106 106) u121 121),(R (R Z7848 u118 118) u122 122),(R (R (R Z2130 u97 97) u106 106) u121 121),(R (R (R Z2130 u97 97) u106 106) u121 121)⟩,Z3463,(R Z5111 u90 90)⟩,⟨⟨Z980,(R Z6683 u118 118),Z980,Z980⟩,Z2398,Z3739,(R (R (R Z5292 u42 42) u84 84) u106 106)⟩,⟨⟨Z1398,(R (R Z6972 u70 70) u98 98),Z1398,Z1398⟩,(R u104 (R u88 Z2895 88) 104),Z4605,(R Z5556 u90 90)⟩⟩,⟨⟨⟨Z353,(R Z5882 u74 74),Z353,Z353⟩,⟨Z1894,Z7573,Z1894,Z1894⟩,(R u63 Z3269 63),(R Z4973 u90 90)⟩,⟨⟨(R u15 Z731 15),(R Z6455 u98 98),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2252,Z3538,Z5188⟩,⟨⟨Z1129,(R (R (R Z6729 u68 68) u70 70) u118 118),Z1129,Z1129⟩,(R Z2479 u40 40),Z3793,(R (R Z5336 u86 86) u90 90)⟩,⟨⟨Z1414,(R Z7012 u70 70),Z1414,Z1414⟩,(R u63 Z3035 63),(R (R Z4768 u84 84) u86 86),(R Z5581 u90 90)⟩⟩,⟨⟨⟨(R (R Z484 u2 2) u42 42),(R (R Z6027 u68 68) u122 122),(R (R Z484 u2 2) u42 42),(R (R Z484 u2 2) u42 42)⟩,⟨Z1942,(R (R Z7649 u98 98) u116 116),Z1942,Z1942⟩,Z3320,Z5023⟩,⟨⟨(R u15 Z760 15),(R Z6551 u98 98),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2326,Z3613,(R Z5214 u84 84)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z6817 u68 68) u122 122),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R (R Z2671 u36 36) u50 50),Z3854,(R Z5388 u86 86)⟩,⟨⟨(R u94 Z1481 94),(R (R Z7079 u74 74) u116 116),(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z3093,(R (R (R Z4819 u42 42) u90 90) u106 106),Z5678⟩⟩⟩,⟨⟨⟨⟨Z146,(R (R Z5799 u42 42) u106 106),Z146,Z146⟩,⟨(R Z1629 u30 30),(R (R (R Z7170 u74 74) u116 116) u118 118),(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z3188,(R Z4907 u90 90)⟩,⟨⟨Z590,(R Z6148 u74 74),Z590,Z590⟩,⟨(R u104 (R u100 Z2068 100) 104),(R (R Z7746 u98 98) u118 118),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,Z3420,(R Z5064 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6619 u116 116),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R Z2373 u42 42),Z3680,(R Z5259 u84 84)⟩,⟨⟨Z1369,(R (R (R Z6898 u70 70) u74 74) u116 116),Z1369,Z1369⟩,(R u127 Z2841 127),Z3882,(R Z5519 u90 90)⟩⟩,⟨⟨⟨Z267,(R (R Z5841 u42 42) u106 106),Z267,Z267⟩,⟨(R Z1787 u36 36),(R Z7390 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u127 Z3249 127),(R Z4941 u86 86)⟩,⟨⟨Z671,(R Z6288 u118 118),Z671,Z671⟩,Z2189,Z3498,(R (R Z5141 u42 42) u106 106)⟩,⟨⟨Z1023,(R (R Z6703 u116 116) u118 118),Z1023,Z1023⟩,(R u63 (R u15 Z2417 15) 63),Z3758,(R (R (R Z5296 u42 42) u84 84) u106 106)⟩,⟨⟨Z1402,(R Z6978 u70 70),Z1402,Z1402⟩,(R u49 Z2926 49),Z4733,(R Z5563 u90 90)⟩⟩,⟨⟨⟨(R (R Z377 u24 24) u40 40),(R Z5942 u116 116),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7588 u98 98),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u63 Z3273 63),(R Z4978 u90 90)⟩,⟨⟨(R u79 Z742 79),Z6472,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u100 Z2273 100),Z3543,(R (R (R Z5194 u84 84) u86 86) u90 90)⟩,⟨⟨(R Z1153 u24 24),(R (R Z6736 u68 68) u74 74),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2515 49),Z3816,(R (R (R Z5345 u42 42) u86 86) u106 106)⟩,⟨⟨Z1439,(R (R Z7028 u70 70) u116 116),Z1439,Z1439⟩,(R u127 Z3051 127),(R Z4775 u84 84),Z5604⟩⟩,⟨⟨⟨(R u15 Z531 15),(R Z6052 u70 70),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),Z7662,(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,Z3343,Z5030⟩,⟨⟨(R u15 Z764 15),(R (R Z6563 u98 98) u118 118),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2343,Z3617,(R (R Z5224 u84 84) u90 90)⟩,⟨⟨Z1259,(R Z6825 u68 68),Z1259,Z1259⟩,Z2755,Z3860,(R (R (R Z5397 u42 42) u86 86) u106 106)⟩,⟨⟨(R u94 Z1542 94),(R (R Z7104 u74 74) u116 116),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R (R Z3118 u116 116) u122 122),(R Z4825 u90 90),Z5723⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u36 36),Z5811,(R (R Z164 u2 2) u36 36),(R (R Z164 u2 2) u36 36)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z7304 u116 116),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,(R u94 Z3213 94),(R (R Z4921 u84 84) u86 86)⟩,⟨⟨(R (R Z612 u68 68) u74 74),(R (R Z6165 u74 74) u122 122),(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z7764 u98 98) u118 118),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3437,(R Z5071 u84 84)⟩,⟨⟨Z940,Z6655,Z940,Z940⟩,Z2383,Z3697,(R Z5277 u84 84)⟩,⟨⟨Z1389,(R Z6920 u70 70),Z1389,Z1389⟩,Z2860,(R (R Z4021 u42 42) u106 106),(R Z5533 u90 90)⟩⟩,⟨⟨⟨Z300,(R (R Z5846 u42 42) u106 106),Z300,Z300⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7422 u122 122),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u127 Z3257 127),(R Z4950 u86 86)⟩,⟨⟨(R Z692 u30 30),Z6304,(R Z692 u30 30),(R Z692 u30 30)⟩,Z2231,Z3517,Z5169⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R Z6712 u118 118) u122 122),(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,(R u127 (R u79 Z2443 79) 127),Z3762,(R Z5310 u84 84)⟩,⟨⟨Z1406,(R (R Z6993 u70 70) u98 98),Z1406,Z1406⟩,Z2978,Z4747,(R (R (R Z5568 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z5991 u68 68) u98 98),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1924,(R (R Z7594 u98 98) u116 116),Z1924,Z1924⟩,(R u127 Z3293 127),Z4989⟩,⟨⟨(R u79 Z747 79),(R Z6485 u118 118),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u100 Z2286 100),Z3575,(R (R Z5199 u84 84) u86 86)⟩,⟨⟨(R u88 Z1161 88),(R Z6774 u68 68),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R u49 Z2597 49),Z3827,(R Z5364 u86 86)⟩,⟨⟨(R (R Z1446 u84 84) u90 90),(R (R (R Z7035 u70 70) u116 116) u122 122),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z3073,(R Z4783 u84 84),Z5621⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),(R Z6068 u70 70),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z2001 u40 40),Z7678,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3357,(R (R Z5038 u42 42) u106 106)⟩,⟨⟨(R u15 Z768 15),Z6579,(R u15 Z768 15),(R u15 Z768 15)⟩,Z2348,Z3632,(R (R Z5230 u84 84) u90 90)⟩,⟨⟨(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121),(R (R Z6840 u68 68) u98 98),(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121),(R (R (R (R Z1286 u73 73) u81 81) u90 90) u121 121)⟩,Z2769,Z3864,(R (R (R Z5401 u42 42) u86 86) u106 106)⟩,⟨⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R Z7113 u74 74),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,(R Z3122 u116 116),(R (R Z4852 u42 42) u106 106),(R (R Z5734 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z5789 u42 42) u106 106),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z7129 u74 74) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z3128 63),(R (R Z4883 u42 42) u106 106)⟩,⟨⟨Z580,(R (R Z6099 u70 70) u122 122),Z580,Z580⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z7683 u118 118),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,Z3392,Z5043⟩,⟨⟨(R u79 Z789 79),(R Z6592 u116 116),(R u79 Z789 79),(R u79 Z789 79)⟩,Z2357,Z3641,(R Z5238 u84 84)⟩,⟨⟨(R (R Z1310 u18 18) u30 30),(R (R Z6878 u68 68) u116 116),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,Z2806,Z3875,(R (R Z5474 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5819 u42 42) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u42 42),Z7335,(R (R (R Z1734 u2 2) u36 36) u42 42),(R (R (R Z1734 u2 2) u36 36) u42 42)⟩,(R u63 Z3234 63),(R (R (R Z4930 u42 42) u84 84) u106 106)⟩,⟨⟨Z618,(R Z6256 u98 98),Z618,Z618⟩,⟨(R Z2104 u42 42),(R (R Z7815 u116 116) u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3458,(R Z5107 u90 90)⟩,⟨⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R Z6672 u122 122),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115),(R (R (R (R Z967 u67 67) u81 81) u84 84) u115 115)⟩,(R Z2395 u106 106),Z3729,(R Z5284 u84 84)⟩,⟨⟨Z1395,(R (R Z6961 u70 70) u98 98),Z1395,Z1395⟩,(R (R Z2883 u24 24) u40 40),(R Z4419 u90 90),(R (R (R Z5552 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z5851 u42 42) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1885,(R (R Z7450 u98 98) u116 116),Z1885,Z1885⟩,(R u63 Z3266 63),(R Z4968 u90 90)⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z6428,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,Z2242,Z3533,(R (R Z5175 u42 42) u106 106)⟩,⟨⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R Z6723 u68 68) u70 70),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,(R Z2476 u40 40),Z3771,(R (R Z5329 u86 86) u90 90)⟩,⟨⟨Z1411,(R (R (R Z7000 u70 70) u98 98) u122 122),Z1411,Z1411⟩,(R u63 Z3024 63),Z4764,(R Z5577 u90 90)⟩⟩,⟨⟨⟨Z471,(R Z6016 u68 68),Z471,Z471⟩,⟨Z1933,(R Z7644 u98 98),Z1933,Z1933⟩,(R u127 Z3300 127),Z5008⟩,⟨⟨(R u79 Z755 79),(R Z6539 u98 98),(R u79 Z755 79),(R u79 Z755 79)⟩,Z2312,Z3593,(R (R Z5206 u84 84) u86 86)⟩,⟨⟨(R u88 Z1228 88),(R (R Z6790 u68 68) u116 116),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2665,Z3832,(R (R (R Z5383 u42 42) u86 86) u106 106)⟩,⟨⟨(R u94 Z1478 94),(R Z7069 u74 74),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z3086,(R Z4798 u86 86),(R (R Z5635 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z5796 u42 42) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1606,(R (R Z7150 u74 74) u118 118),Z1606,Z1606⟩,(R u127 Z3166 127),(R (R Z4887 u42 42) u106 106)⟩,⟨⟨Z587,(R (R Z6132 u74 74) u98 98),Z587,Z587⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z7743 u98 98),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z3397,Z5054⟩,⟨⟨Z810,(R Z6600 u122 122),Z810,Z810⟩,Z2364,Z3649,(R Z5245 u84 84)⟩,⟨⟨Z1363,(R (R (R Z6891 u70 70) u74 74) u98 98),Z1363,Z1363⟩,(R u63 Z2815 63),Z3879,(R Z5510 u90 90)⟩⟩,⟨⟨⟨Z261,(R (R Z5838 u42 42) u106 106),Z261,Z261⟩,⟨Z1765,(R Z7342 u122 122),Z1765,Z1765⟩,(R u63 Z3245 63),(R Z4936 u84 84)⟩,⟨⟨(R u15 Z634 15),Z6276,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R (R Z2133 u73 73) u97 97) u106 106) u121 121),(R (R (R Z7852 u116 116) u118 118) u122 122),(R (R (R (R Z2133 u73 73) u97 97) u106 106) u121 121),(R (R (R (R Z2133 u73 73) u97 97) u106 106) u121 121)⟩,Z3464,(R Z5112 u90 90)⟩,⟨⟨Z990,(R Z6688 u122 122),Z990,Z990⟩,(R Z2400 u106 106),Z3745,(R (R (R Z5293 u42 42) u84 84) u106 106)⟩,⟨⟨Z1399,(R Z6973 u70 70),Z1399,Z1399⟩,(R u104 (R u88 Z2905 88) 104),Z4613,(R Z5558 u90 90)⟩⟩,⟨⟨⟨Z354,Z5890,Z354,Z354⟩,⟨Z1896,(R Z7575 u116 116),Z1896,Z1896⟩,(R u63 Z3270 63),(R Z4975 u90 90)⟩,⟨⟨(R u15 Z732 15),(R Z6456 u98 98),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2261,Z3539,Z5190⟩,⟨⟨Z1148,(R (R (R Z6730 u68 68) u70 70) u122 122),Z1148,Z1148⟩,(R u104 Z2491 104),Z3794,(R (R Z5339 u86 86) u90 90)⟩,⟨⟨Z1426,(R (R Z7013 u70 70) u116 116),Z1426,Z1426⟩,(R u63 Z3037 63),(R (R Z4770 u84 84) u90 90),(R Z5583 u90 90)⟩⟩,⟨⟨⟨Z512,(R (R Z6028 u68 68) u122 122),Z512,Z512⟩,⟨Z1943,(R (R Z7650 u98 98) u118 118),Z1943,Z1943⟩,Z3322,Z5025⟩,⟨⟨(R u15 Z761 15),(R Z6556 u98 98),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2330,Z3614,(R (R (R Z5215 u42 42) u84 84) u106 106)⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z6819 u68 68) u98 98),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,(R u49 Z2701 49),Z3855,(R (R (R Z5390 u42 42) u86 86) u106 106)⟩,⟨⟨Z1499,(R (R Z7081 u74 74) u122 122),Z1499,Z1499⟩,Z3094,(R Z4821 u90 90),(R (R Z5690 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z149,(R (R Z5800 u42 42) u106 106),Z149,Z149⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z7171 u74 74) u116 116) u122 122),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,Z3194,(R (R Z4914 u42 42) u106 106)⟩,⟨⟨Z591,(R Z6156 u74 74),Z591,Z591⟩,⟨(R u104 (R u100 Z2069 100) 104),(R (R Z7747 u98 98) u122 122),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3433,(R Z5065 u84 84)⟩,⟨⟨Z917,(R Z6620 u116 116),Z917,Z917⟩,Z2377,Z3684,(R Z5260 u84 84)⟩,⟨⟨Z1381,(R (R (R Z6899 u70 70) u74 74) u118 118),Z1381,Z1381⟩,(R u127 Z2852 127),Z3883,(R Z5520 u90 90)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R (R Z5842 u42 42) u106 106),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R Z1788 u36 36),(R Z7392 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3251 127),(R Z4943 u86 86)⟩,⟨⟨Z676,(R Z6292 u122 122),Z676,Z676⟩,Z2191,Z3505,(R (R Z5158 u42 42) u106 106)⟩,⟨⟨Z1025,(R (R Z6704 u116 116) u118 118),Z1025,Z1025⟩,(R u63 (R u15 Z2420 15) 63),Z3759,(R (R (R Z5297 u42 42) u84 84) u106 106)⟩,⟨⟨Z1403,(R (R Z6979 u70 70) u116 116),Z1403,Z1403⟩,(R u49 Z2927 49),(R Z4734 u84 84),(R Z5565 u90 90)⟩⟩,⟨⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5960 u68 68) u74 74),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z7589 u98 98),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,(R u63 Z3274 63),Z4980⟩,⟨⟨(R u79 Z743 79),Z6474,(R u79 Z743 79),(R u79 Z743 79)⟩,(R u100 Z2276 100),Z3553,(R (R Z5195 u84 84) u86 86)⟩,⟨⟨(R Z1154 u24 24),(R (R (R Z6746 u68 68) u74 74) u118 118),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R (R u49 Z2524 49) u50 50),Z3820,(R Z5350 u86 86)⟩,⟨⟨(R (R Z1441 u84 84) u90 90),(R (R Z7029 u70 70) u118 118),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,(R u127 Z3063 127),(R (R (R Z4777 u42 42) u84 84) u106 106),Z5606⟩⟩,⟨⟨⟨(R u79 Z544 79),(R Z6056 u70 70),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1977,(R Z7664 u116 116),Z1977,Z1977⟩,Z3351,Z5032⟩,⟨⟨(R u15 Z765 15),(R (R Z6567 u98 98) u122 122),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2344,Z3618,(R (R Z5226 u84 84) u90 90)⟩,⟨⟨Z1260,(R (R Z6826 u68 68) u116 116),Z1260,Z1260⟩,Z2757,Z3861,(R (R (R Z5398 u42 42) u86 86) u106 106)⟩,⟨⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R (R Z7105 u74 74) u118 118),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,(R (R Z3119 u116 116) u122 122),(R (R Z4831 u42 42) u106 106),(R (R Z5725 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u36 36),Z5812,(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7320,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u94 Z3219 94),(R (R Z4923 u84 84) u90 90)⟩,⟨⟨(R (R Z613 u68 68) u74 74),(R (R Z6167 u74 74) u122 122),(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R (R Z7766 u98 98) u116 116) u118 118),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3451,(R Z5072 u84 84)⟩,⟨⟨Z941,Z6660,Z941,Z941⟩,Z2384,Z3703,(R (R (R Z5278 u42 42) u84 84) u106 106)⟩,⟨⟨Z1390,(R (R Z6922 u70 70) u98 98),Z1390,Z1390⟩,Z2870,Z4153,(R (R (R Z5535 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5847 u42 42) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z7424 u98 98),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u127 Z3258 127),(R Z4952 u90 90)⟩,⟨⟨(R Z694 u30 30),(R Z6311 u98 98),(R Z694 u30 30),(R Z694 u30 30)⟩,Z2237,Z3525,Z5170⟩,⟨⟨(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R (R (R Z6713 u68 68) u70 70) u74 74),(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117),(R (R (R (R Z1072 u69 69) u81 81) u86 86) u117 117)⟩,(R u127 (R u79 Z2446 79) 127),Z3763,(R Z5311 u84 84)⟩,⟨⟨Z1407,(R (R Z6996 u70 70) u98 98),Z1407,Z1407⟩,(R (R Z2986 u42 42) u50 50),(R Z4751 u84 84),(R (R (R Z5569 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z5992 u68 68) u98 98),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1929,(R (R Z7596 u98 98) u122 122),Z1929,Z1929⟩,(R u127 Z3294 127),(R (R Z4995 u42 42) u106 106)⟩,⟨⟨(R u79 Z749 79),(R Z6488 u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u100 Z2288 100),Z3577,(R (R Z5200 u84 84) u86 86)⟩,⟨⟨(R u88 Z1162 88),(R Z6775 u68 68),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u49 Z2598 49),Z3828,(R (R (R Z5366 u42 42) u86 86) u106 106)⟩,⟨⟨(R Z1468 u30 30),(R (R (R Z7036 u70 70) u118 118) u122 122),(R Z1468 u30 30),(R Z1468 u30 30)⟩,Z3079,(R (R Z4785 u86 86) u90 90),Z5622⟩⟩,⟨⟨⟨Z565,(R Z6083 u70 70),Z565,Z565⟩,⟨(R Z2002 u40 40),(R Z7679 u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3359,(R (R Z5039 u42 42) u106 106)⟩,⟨⟨(R u79 Z785 79),Z6580,(R u79 Z785 79),(R u79 Z785 79)⟩,Z2350,Z3633,(R (R Z5231 u84 84) u90 90)⟩,⟨⟨Z1291,(R (R (R Z6846 u68 68) u98 98) u118 118),Z1291,Z1291⟩,Z2773,Z3866,(R (R (R Z5402 u42 42) u86 86) u106 106)⟩,⟨⟨(R u63 (R u15 Z1563 15) 63),(R Z7114 u74 74),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R (R Z3123 u116 116) u122 122),(R (R Z4869 u42 42) u106 106),(R (R Z5735 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z5791,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z7135 u74 74) u98 98) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z3140 63),(R (R Z4884 u42 42) u106 106)⟩,⟨⟨Z581,(R (R Z6100 u70 70) u122 122),Z581,Z581⟩,⟨(R u104 Z2058 104),(R (R Z7685 u116 116) u118 118),(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3393,Z5044⟩,⟨⟨(R u79 Z790 79),(R Z6595 u118 118),(R u79 Z790 79),(R u79 Z790 79)⟩,Z2358,Z3642,(R Z5239 u84 84)⟩,⟨⟨Z1341,(R (R (R Z6881 u68 68) u116 116) u118 118),Z1341,Z1341⟩,(R u63 Z2808 63),Z3876,Z5477⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5820 u42 42) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u50 50),Z7338,(R (R (R Z1735 u2 2) u36 36) u50 50),(R (R (R Z1735 u2 2) u36 36) u50 50)⟩,(R u63 Z3237 63),(R Z4933 u84 84)⟩,⟨⟨(R u15 Z621 15),Z6260,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2107 u42 42),(R (R Z7817 u118 118) u122 122),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3460,(R (R (R Z5108 u42 42) u90 90) u106 106)⟩,⟨⟨Z978,Z6675,Z978,Z978⟩,(R Z2396 u106 106),Z3733,(R (R (R Z5285 u42 42) u84 84) u106 106)⟩,⟨⟨Z1396,(R (R Z6968 u70 70) u116 116),Z1396,Z1396⟩,(R (R Z2884 u24 24) u40 40),Z4589,(R Z5554 u90 90)⟩⟩,⟨⟨⟨(R u79 Z334 79),(R (R Z5852 u42 42) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1886,(R Z7480 u116 116),Z1886,Z1886⟩,(R u63 Z3267 63),(R Z4970 u90 90)⟩,⟨⟨(R u15 Z727 15),(R Z6444 u118 118),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2248,Z3534,(R (R Z5176 u42 42) u106 106)⟩,⟨⟨(R (R Z1100 u24 24) u30 30),(R (R Z6726 u68 68) u70 70),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,Z2477,Z3773,(R (R Z5331 u86 86) u90 90)⟩,⟨⟨Z1412,(R (R Z7007 u70 70) u118 118),Z1412,Z1412⟩,(R u63 Z3025 63),Z4765,(R Z5578 u90 90)⟩⟩,⟨⟨⟨(R (R Z481 u2 2) u42 42),(R (R Z6020 u68 68) u116 116),(R (R Z481 u2 2) u42 42),(R (R Z481 u2 2) u42 42)⟩,⟨Z1934,(R Z7647 u98 98),Z1934,Z1934⟩,Z3317,Z5010⟩,⟨⟨(R u79 Z757 79),(R Z6540 u98 98),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2313,Z3594,(R (R Z5207 u84 84) u86 86)⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z6806 u68 68),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R (R Z2668 u36 36) u50 50),Z3847,(R Z5386 u86 86)⟩,⟨⟨(R u94 Z1479 94),(R Z7070 u74 74),(R u94 Z1479 94),(R u94 Z1479 94)⟩,Z3087,(R Z4814 u90 90),(R (R Z5636 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z5797 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z7165 u74 74) u118 118),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,Z3177,(R (R Z4888 u42 42) u106 106)⟩,⟨⟨Z588,(R Z6136 u74 74),Z588,Z588⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z7744 u98 98),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,Z3399,(R (R Z5057 u84 84) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6611,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2368,Z3651,(R Z5249 u84 84)⟩,⟨⟨Z1364,(R (R Z6893 u70 70) u74 74),Z1364,Z1364⟩,(R u63 Z2826 63),Z3880,(R Z5512 u90 90)⟩⟩,⟨⟨⟨Z262,(R (R Z5839 u42 42) u106 106),Z262,Z262⟩,⟨Z1783,(R Z7358 u98 98),Z1783,Z1783⟩,(R u63 Z3247 63),(R (R Z4938 u86 86) u90 90)⟩,⟨⟨(R u79 Z648 79),Z6280,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R (R (R Z2134 u73 73) u97 97) u106 106) u121 121),Z3465,(R Z5114 u90 90)⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R Z6691 u116 116),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,Z2401,Z3746,(R (R (R Z5294 u42 42) u84 84) u106 106)⟩,⟨⟨Z1400,(R Z6974 u70 70),Z1400,Z1400⟩,(R u49 Z2920 49),Z4615,(R (R (R Z5559 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R Z374 u24 24),Z5906,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1899,(R Z7576 u118 118),Z1899,Z1899⟩,(R u63 Z3271 63),(R Z4976 u90 90)⟩,⟨⟨(R u15 Z735 15),Z6460,(R u15 Z735 15),(R u15 Z735 15)⟩,(R (R Z2263 u36 36) u42 42),Z3540,Z5192⟩,⟨⟨(R Z1150 u24 24),(R (R Z6733 u68 68) u74 74),(R Z1150 u24 24),(R Z1150 u24 24)⟩,Z2493,Z3799,(R Z5341 u86 86)⟩,⟨⟨Z1427,(R (R Z7014 u70 70) u118 118),Z1427,Z1427⟩,Z3042,(R Z4771 u84 84),(R Z5585 u90 90)⟩⟩,⟨⟨⟨(R u15 Z518 15),(R (R Z6032 u70 70) u74 74),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1944,(R (R Z7651 u98 98) u122 122),Z1944,Z1944⟩,Z3324,Z5027⟩,⟨⟨(R u15 Z762 15),(R (R Z6559 u98 98) u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2339,Z3615,(R Z5221 u84 84)⟩,⟨⟨Z1235,(R Z6821 u68 68),Z1235,Z1235⟩,(R u49 Z2706 49),Z3858,(R Z5393 u86 86)⟩,⟨⟨(R u94 Z1529 94),(R (R Z7097 u74 74) u98 98),(R u94 Z1529 94),(R u94 Z1529 94)⟩,Z3096,(R Z4822 u90 90),(R (R Z5691 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z5801 u42 42) u106 106),Z158,Z158⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R (R Z7172 u74 74) u118 118) u122 122),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,(R Z3199 u30 30),Z4917⟩,⟨⟨Z601,(R (R Z6160 u74 74) u116 116),Z601,Z601⟩,⟨(R u104 Z2071 104),(R (R Z7761 u98 98) u118 118),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3434,(R (R (R Z5066 u42 42) u84 84) u106 106)⟩,⟨⟨Z922,(R Z6627 u122 122),Z922,Z922⟩,Z2378,Z3686,(R (R (R Z5261 u42 42) u84 84) u106 106)⟩,⟨⟨Z1382,(R (R (R Z6900 u70 70) u74 74) u122 122),Z1382,Z1382⟩,(R (R Z2855 u115 115) u117 117),Z3885,(R Z5529 u90 90)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z5843 u42 42) u106 106),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R Z1789 u36 36),(R (R Z7395 u116 116) u118 118),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3253 127),(R (R (R Z4945 u42 42) u86 86) u106 106)⟩,⟨⟨Z682,Z6300,Z682,Z682⟩,Z2197,Z3506,Z5161⟩,⟨⟨Z1046,(R (R Z6708 u116 116) u122 122),Z1046,Z1046⟩,(R u63 (R u15 Z2421 15) 63),Z3760,(R Z5308 u84 84)⟩,⟨⟨Z1404,(R (R Z6980 u70 70) u118 118),Z1404,Z1404⟩,(R u49 Z2932 49),(R Z4737 u90 90),(R (R (R Z5566 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R (R Z379 u24 24) u40 40),(R Z5968 u68 68),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z7591 u98 98),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R u127 Z3291 127),(R (R Z4984 u42 42) u106 106)⟩,⟨⟨(R u79 Z744 79),Z6476,(R u79 Z744 79),(R u79 Z744 79)⟩,(R u100 Z2277 100),Z3563,(R (R Z5196 u84 84) u86 86)⟩,⟨⟨(R u88 Z1156 88),(R (R (R Z6747 u68 68) u74 74) u122 122),(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R u49 Z2595 49),Z3823,(R Z5351 u86 86)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R (R Z7032 u70 70) u118 118),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R (R Z3068 u115 115) u121 121),(R Z4780 u84 84),Z5617⟩⟩,⟨⟨⟨(R u79 Z545 79),(R (R Z6063 u70 70) u98 98),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1989,(R Z7665 u118 118),Z1989,Z1989⟩,Z3352,(R (R Z5036 u42 42) u106 106)⟩,⟨⟨(R u15 Z766 15),(R (R Z6568 u98 98) u122 122),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2345,Z3619,(R (R Z5227 u84 84) u90 90)⟩,⟨⟨(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R Z6827 u68 68) u118 118),(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,Z2767,Z3862,(R (R (R Z5399 u42 42) u86 86) u106 106)⟩,⟨⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R Z7106 u74 74) u122 122),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,(R Z3120 u122 122),(R (R Z4842 u42 42) u106 106),(R (R Z5732 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z5814,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7330 u118 118),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z3224 u118 118) u122 122),(R Z4924 u84 84)⟩,⟨⟨(R (R Z615 u68 68) u74 74),(R (R Z6168 u74 74) u122 122),(R (R Z615 u68 68) u74 74),(R (R Z615 u68 68) u74 74)⟩,⟨(R u104 Z2080 104),(R (R (R Z7768 u98 98) u118 118) u122 122),(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3452,(R (R (R Z5081 u42 42) u86 86) u106 106)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u84 84),(R Z6663 u116 116),(R (R (R Z964 u67 67) u81 81) u84 84),(R (R (R Z964 u67 67) u81 81) u84 84)⟩,Z2388,Z3716,(R Z5281 u84 84)⟩,⟨⟨Z1392,(R (R Z6929 u70 70) u116 116),Z1392,Z1392⟩,(R Z2880 u40 40),(R Z4385 u90 90),(R Z5538 u90 90)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z5848 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u116 116),Z7429,(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u116 116),(R (R u100 (R (R Z1868 u68 68) u98 98) 100) u116 116)⟩,(R u127 Z3260 127),(R (R Z4959 u42 42) u106 106)⟩,⟨⟨(R Z695 u30 30),Z6316,(R Z695 u30 30),(R Z695 u30 30)⟩,Z2238,Z3527,(R (R Z5172 u42 42) u106 106)⟩,⟨⟨(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R (R Z6715 u68 68) u70 70),(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117),(R (R (R (R Z1074 u69 69) u81 81) u86 86) u117 117)⟩,(R u127 (R u79 Z2447 79) 127),Z3764,(R Z5312 u84 84)⟩,⟨⟨Z1408,(R (R Z6997 u70 70) u98 98),Z1408,Z1408⟩,(R (R Z2989 u42 42) u50 50),(R Z4754 u90 90),(R (R (R Z5570 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z5996 u68 68),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1930,(R Z7604 u122 122),Z1930,Z1930⟩,(R u127 Z3295 127),Z5003⟩,⟨⟨(R u79 Z750 79),(R Z6492 u122 122),(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z2291 u106 106),Z3578,(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106)⟩,⟨⟨Z1181,(R (R Z6777 u68 68) u118 118),Z1181,Z1181⟩,(R u49 Z2610 49),Z3829,(R Z5371 u86 86)⟩,⟨⟨(R Z1469 u30 30),(R Z7055 u74 74),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z3082,(R Z4790 u86 86),Z5623⟩⟩,⟨⟨⟨Z567,(R Z6088 u70 70),Z567,Z567⟩,⟨(R u104 Z2004 104),(R Z7680 u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3372,(R (R Z5040 u42 42) u106 106)⟩,⟨⟨(R u79 Z786 79),Z6583,(R u79 Z786 79),(R u79 Z786 79)⟩,Z2351,Z3635,(R (R Z5232 u84 84) u90 90)⟩,⟨⟨Z1292,(R (R Z6861 u68 68) u118 118),Z1292,Z1292⟩,(R Z2774 u50 50),Z3868,(R Z5417 u86 86)⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7115 u74 74) u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z3124,Z4872,(R (R Z5736 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z5792,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7136 u74 74) u98 98) u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3153 127),(R (R Z4885 u42 42) u106 106)⟩,⟨⟨Z585,(R Z6121 u74 74),Z585,Z585⟩,⟨(R u104 Z2059 104),(R (R Z7686 u116 116) u122 122),(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3394,Z5051⟩,⟨⟨(R u79 Z791 79),(R Z6596 u118 118),(R u79 Z791 79),(R u79 Z791 79)⟩,Z2362,Z3644,(R (R (R Z5240 u42 42) u84 84) u106 106)⟩,⟨⟨Z1357,(R (R Z6888 u70 70) u74 74),Z1357,Z1357⟩,(R u63 Z2811 63),Z3877,Z5479⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5821 u42 42) u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R (R Z1736 u2 2) u36 36) u42 42) u50 50),Z7339,(R (R (R (R Z1736 u2 2) u36 36) u42 42) u50 50),(R (R (R (R Z1736 u2 2) u36 36) u42 42) u50 50)⟩,(R u63 Z3238 63),(R Z4934 u84 84)⟩,⟨⟨(R u15 Z622 15),Z6264,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2108 u42 42),(R (R Z7846 u116 116) u118 118),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3462,(R Z5110 u90 90)⟩,⟨⟨Z979,(R Z6680 u116 116),Z979,Z979⟩,(R Z2397 u106 106),Z3735,(R Z5290 u84 84)⟩,⟨⟨Z1397,(R (R Z6970 u70 70) u122 122),Z1397,Z1397⟩,(R (R Z2885 u24 24) u40 40),(R (R Z4593 u42 42) u106 106),(R Z5555 u90 90)⟩⟩,⟨⟨⟨(R u79 Z346 79),Z5869,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1893,(R Z7568 u98 98),Z1893,Z1893⟩,(R u63 Z3268 63),(R (R (R Z4972 u42 42) u90 90) u106 106)⟩,⟨⟨(R u15 Z728 15),(R Z6448 u122 122),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2249,Z3536,(R (R Z5177 u42 42) u106 106)⟩,⟨⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z6728 u68 68) u70 70) u116 116),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,(R Z2478 u40 40),Z3774,(R (R (R (R Z5333 u42 42) u86 86) u90 90) u106 106)⟩,⟨⟨Z1413,(R Z7011 u70 70),Z1413,Z1413⟩,(R u63 Z3030 63),Z4766,(R Z5580 u90 90)⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u42 42),(R (R Z6024 u68 68) u118 118),(R (R Z483 u2 2) u42 42),(R (R Z483 u2 2) u42 42)⟩,⟨Z1941,(R Z7648 u98 98),Z1941,Z1941⟩,Z3318,(R (R Z5022 u42 42) u106 106)⟩,⟨⟨(R u15 Z759 15),(R Z6548 u98 98),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2319,Z3595,(R Z5213 u84 84)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z6808 u68 68) u98 98),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R (R Z2670 u36 36) u50 50),Z3848,(R Z5387 u86 86)⟩,⟨⟨(R u94 Z1480 94),(R Z7077 u74 74),(R u94 Z1480 94),(R u94 Z1480 94)⟩,Z3091,(R Z4817 u90 90),Z5648⟩⟩⟩,⟨⟨⟨⟨Z113,(R (R Z5798 u42 42) u106 106),Z113,Z113⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z7166 u74 74) u122 122),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,Z3182,Z4902⟩,⟨⟨Z589,(R Z6140 u74 74),Z589,Z589⟩,⟨(R u104 (R u100 Z2067 100) 104),(R (R Z7745 u98 98) u116 116),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z3418,(R (R Z5059 u84 84) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6616,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z2369 u42 42),Z3661,(R (R (R Z5251 u42 42) u84 84) u106 106)⟩,⟨⟨Z1366,(R (R Z6896 u70 70) u74 74),Z1366,Z1366⟩,Z2829,Z3881,(R (R (R Z5514 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨Z263,(R (R Z5840 u42 42) u106 106),Z263,Z263⟩,⟨(R Z1786 u36 36),(R Z7389 u116 116),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z3248 127),(R Z4939 u86 86)⟩,⟨⟨(R u79 Z660 79),(R Z6284 u116 116),(R u79 Z660 79),(R u79 Z660 79)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3467,Z5139⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R Z6692 u116 116),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,(R u63 (R u15 Z2411 15) 63),Z3756,(R (R (R Z5295 u42 42) u84 84) u106 106)⟩,⟨⟨Z1401,(R Z6977 u70 70),Z1401,Z1401⟩,(R u49 Z2921 49),(R (R Z4657 u42 42) u106 106),(R Z5561 u90 90)⟩⟩,⟨⟨⟨(R (R Z376 u24 24) u40 40),Z5918,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7577 u122 122),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,(R u63 Z3272 63),(R Z4977 u90 90)⟩,⟨⟨(R u15 Z741 15),Z6464,(R u15 Z741 15),(R u15 Z741 15)⟩,(R (R Z2266 u36 36) u42 42),Z3542,(R (R Z5193 u84 84) u86 86)⟩,⟨⟨(R Z1151 u24 24),(R (R Z6735 u68 68) u74 74),(R Z1151 u24 24),(R Z1151 u24 24)⟩,Z2503,Z3813,(R Z5343 u86 86)⟩,⟨⟨Z1430,(R (R Z7015 u70 70) u122 122),Z1430,Z1430⟩,(R u127 Z3050 127),(R Z4773 u84 84),(R (R Z5601 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u15 Z519 15),(R Z6040 u70 70),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u104 Z1952 104),Z7655,(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3328,(R (R Z5029 u42 42) u106 106)⟩,⟨⟨(R u15 Z763 15),(R (R Z6560 u98 98) u116 116),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2340,Z3616,(R (R Z5222 u84 84) u90 90)⟩,⟨⟨Z1236,(R Z6824 u68 68),Z1236,Z1236⟩,(R u49 Z2707 49),Z3859,(R Z5396 u86 86)⟩,⟨⟨(R u94 Z1530 94),(R Z7103 u74 74),(R u94 Z1530 94),(R u94 Z1530 94)⟩,Z3107,(R Z4823 u90 90),(R (R Z5718 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u36 36),Z5807,(R (R Z163 u2 2) u36 36),(R (R Z163 u2 2) u36 36)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z7295,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,(R Z3201 u30 30),Z4920⟩,⟨⟨Z610,(R (R Z6164 u74 74) u118 118),Z610,Z610⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z7763 u98 98) u116 116),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3436,(R Z5069 u84 84)⟩,⟨⟨Z937,(R Z6628 u122 122),Z937,Z937⟩,Z2382,Z3688,(R Z5266 u84 84)⟩,⟨⟨Z1388,(R Z6919 u70 70),Z1388,Z1388⟩,Z2859,Z3886,(R Z5531 u90 90)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z5844 u42 42) u106 106),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u100 Z1796 100),Z7411,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z3255 127),(R Z4948 u86 86)⟩,⟨⟨Z689,Z6301,Z689,Z689⟩,Z2214,Z3510,(R (R Z5165 u42 42) u106 106)⟩,⟨⟨Z1048,(R (R Z6711 u118 118) u122 122),Z1048,Z1048⟩,(R u127 (R u79 Z2437 79) 127),Z3761,(R Z5309 u84 84)⟩,⟨⟨Z1405,(R (R Z6981 u70 70) u122 122),Z1405,Z1405⟩,Z2966,(R (R Z4744 u42 42) u106 106),(R (R (R Z5567 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5981 u68 68),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z7593 u98 98),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,(R u127 Z3292 127),Z4987⟩,⟨⟨(R u79 Z746 79),(R Z6484 u116 116),(R u79 Z746 79),(R u79 Z746 79)⟩,(R u100 Z2285 100),Z3572,(R (R Z5197 u84 84) u86 86)⟩,⟨⟨(R u88 Z1158 88),(R Z6764 u68 68),(R u88 Z1158 88),(R u88 Z1158 88)⟩,(R u49 Z2596 49),Z3826,(R (R (R Z5356 u42 42) u86 86) u106 106)⟩,⟨⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z7034 u70 70) u116 116) u118 118),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,Z3071,(R Z4782 u84 84),(R (R Z5618 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u79 Z557 79),(R Z6067 u70 70),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1990,Z7673,Z1990,Z1990⟩,Z3353,(R (R Z5037 u42 42) u106 106)⟩,⟨⟨(R u15 Z767 15),Z6571,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2347,Z3620,(R (R (R (R Z5228 u42 42) u84 84) u90 90) u106 106)⟩,⟨⟨(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121),(R (R Z6828 u68 68) u122 122),(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121),(R (R (R (R Z1285 u73 73) u81 81) u90 90) u121 121)⟩,Z2768,Z3863,(R (R (R Z5400 u42 42) u86 86) u106 106)⟩,⟨⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z7108 u74 74) u98 98),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,(R (R Z3121 u116 116) u122 122),Z4850,(R (R Z5733 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z200 1),(R (R Z5817 u42 42) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7331 u122 122),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z3232 63),(R Z4928 u84 84)⟩,⟨⟨(R Z616 u68 68),Z6248,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z2083,(R Z7810 u118 118),Z2083,Z2083⟩,Z3455,(R Z5103 u90 90)⟩,⟨⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R Z6664 u116 116),(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,Z2390,Z3719,(R Z5282 u84 84)⟩,⟨⟨Z1393,(R (R Z6930 u70 70) u118 118),Z1393,Z1393⟩,(R Z2881 u24 24),(R Z4387 u90 90),(R Z5540 u90 90)⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z5849 u42 42) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1871,(R Z7431 u116 116),Z1871,Z1871⟩,(R u127 Z3263 127),Z4962⟩,⟨⟨(R u94 Z707 94),Z6404,(R u94 Z707 94),(R u94 Z707 94)⟩,Z2240,Z3528,(R (R Z5173 u42 42) u106 106)⟩,⟨⟨Z1086,(R (R Z6719 u68 68) u70 70),Z1086,Z1086⟩,Z2454,Z3765,(R Z5323 u86 86)⟩,⟨⟨Z1409,(R (R (R Z6998 u70 70) u98 98) u116 116),Z1409,Z1409⟩,(R (R Z2990 u42 42) u50 50),Z4760,(R (R (R Z5571 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u1 Z426 1),(R Z6000 u68 68),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1931,(R (R Z7631 u116 116) u122 122),Z1931,Z1931⟩,(R u127 Z3296 127),(R (R Z5005 u42 42) u106 106)⟩,⟨⟨(R u79 Z751 79),(R Z6535 u98 98),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2295,Z3589,(R (R Z5204 u84 84) u86 86)⟩,⟨⟨(R u88 Z1216 88),(R Z6781 u68 68),(R u88 Z1216 88),(R u88 Z1216 88)⟩,Z2654,Z3830,(R Z5372 u86 86)⟩,⟨⟨(R Z1470 u30 30),(R Z7056 u74 74),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z3084,(R (R (R Z4792 u42 42) u86 86) u106 106),(R (R Z5632 u42 42) u106 106)⟩⟩,⟨⟨⟨Z569,(R (R Z6091 u70 70) u116 116),Z569,Z569⟩,⟨(R u104 Z2007 104),(R Z7681 u122 122),(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3375,(R (R Z5041 u42 42) u106 106)⟩,⟨⟨(R u79 Z787 79),Z6587,(R u79 Z787 79),(R u79 Z787 79)⟩,Z2352,Z3637,(R (R Z5234 u84 84) u90 90)⟩,⟨⟨Z1298,(R (R Z6875 u68 68) u116 116),Z1298,Z1298⟩,(R Z2776 u50 50),Z3873,(R Z5422 u90 90)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7116 u74 74) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z3125 63),Z4874,(R (R Z5737 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16142 ok16142)
