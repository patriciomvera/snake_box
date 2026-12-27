import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s33649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 12617121852) (lf 57349)) (node (lf 846763051944411276) (lf 100065222246416) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 680003) (lf 7896161339924160348238) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 7453286321284087955464) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9739988966106397196292) (lf 3514795) (lf 9003074058645175894072) (lf 9739988966106397196292)) (node (lf 127554490237064) (lf 9150512885654113337368) (lf 127554490237064) (lf 127554490237064)) (node (lf 130855776895174) (lf 945832893937762316) (lf 130855776895174) (lf 130855776895174)) (node (lf 16846315731) (lf 7231925394598193938444) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222795) (lf 107212584615960) (lf 11745222795) (lf 11745222795)) (node (lf 16443187379) (lf 14630469676) (lf 16443187379) (lf 16443187379)) (node (lf 14430150809) (lf 13154115652) (lf 14430150809) (lf 14430150809)) (node (lf 16980599019) (lf 801722102901522452) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 12483584058) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 963872580610654266) (lf 1531963) (lf 1531963)) (node (lf 15906709733) (lf 1062960569982378058) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 6567806593440074252326) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3375425) (lf 134153707094086) (lf 1597575)) (node (lf 1564823) (lf 1134986279256686608) (lf 1564823) (lf 1564823)) (node (lf 1026937276495052932) (lf 105015977697340) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 138554573168868) (lf 1098953083654373384) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5033271307) (lf 3211631) (lf 8560199085085080240196) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 837755297698627612) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63227757764691) (lf 909832138022010900) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980549875) (lf 8707745985290935238668) (lf 16980549875) (lf 16980549875))) (node (node (lf 79724190736521) (lf 13087506460) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443023509) (lf 9150422825756193669166) (lf 16443023509) (lf 16443023509)) (node (lf 14698504347) (lf 891817741525762098) (lf 14698504347) (lf 14698504347)) (node (lf 14020102025499227619436) (lf 9002920916466635718676) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 31338296188937) (lf 14362894422) (lf 31338296188937) (lf 31338296188937)) (node (lf 9224227824150619963546) (lf 963875879145537600) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449927719) (lf 6272523563778688778248) (lf 7449927719) (lf 7449927719)) (node (lf 3195157) (lf 9002893904764476096550) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 7748479285549995622450) (lf 4630683653)) (node (lf 1466531) (lf 6863008534118911098904) (lf 1466531) (lf 1466531)) (node (lf 58829174300683) (lf 846751503112175624) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040911023) (lf 6125057699778824273932) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 3449251) (lf 1062960569982255178) (lf 1155085)) (node (lf 61026049777679) (lf 954848888547278876) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 882795693293994020) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 9003074034455920082956) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 113260637044780) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 105565330604086) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 882810542942093372) (lf 942181) (lf 942181)) (node (lf 1056891) (lf 108862657576996) (lf 1056891) (lf 1056891))) (node (node (lf 3959644171) (lf 119859854393420) (lf 3959644171) (lf 3959644171)) (node (lf 11658900736126696652828) (lf 131955220676686) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 13282196226605860044900) (lf 7453151213295266594824) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 7231925411090868355114) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 9003074055346641010738) (lf 4764803079)) (node (lf 12282355879) (lf 9298023787849274884120) (lf 12282355879) (lf 12282355879)) (node (lf 59928551710789) (lf 860280996711710732) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175186152) (lf 6567806579146423091212) (lf 16175186152) (lf 16175186152))) (node (node (lf 85771370446980) (lf 1597475) (lf 85771370446980) (lf 85771370446980)) (node (lf 11289920815357227327522) (lf 1135007169977434156) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16443416773) (lf 882810541734133802) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710125199416) (lf 7748398204264028389396) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 86321931657363) (lf 954870335063883822) (lf 86321931657363) (lf 86321931657363)) (node (lf 1405189058732695606) (lf 7896134305132256542774) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1925315) (lf 1062957271447273535) (lf 1925315) (lf 1925315)) (node (lf 137455464202430) (lf 7453367401470543560740) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 33537050976269) (lf 1135043456478969976) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564855) (lf 138554572243056) (lf 1564855) (lf 1564855)) (node (lf 8255266859) (lf 7453250292487068925960) (lf 8255266859) (lf 8255266859)) (node (lf 3244331) (lf 115460666966066) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 90119) (lf 3211577) (lf 134153036005436) (lf 90119)) (node (lf 778273) (lf 864770298393133072) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 9298276019115222040654) (lf 1728707) (lf 1728707)) (node (lf 110016824881924623630630956) (lf 7231970428395444469768) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1188963496839159814) (lf 3309923) (lf 9002893916859104002108) (lf 1188963496839159814)) (node (lf 1400875) (lf 9150666008041444212760) (lf 1400875) (lf 1400875)) (node (lf 1071970524325265550) (lf 1062926485121916940) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007157) (lf 7231952416195958210572) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 89620398833688) (lf 13892968591) (lf 13892968591)) (node (lf 12013838485) (lf 116553870311468) (lf 12013838485) (lf 12013838485)) (node (lf 2040021) (lf 655423) (lf 2040021) (lf 2040021)) (node (lf 16846315707) (lf 7748461254658811691028) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429659287) (lf 12885426211) (lf 14429659287) (lf 14429659287)) (node (lf 32439015923739) (lf 1135009369000869946) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443613413) (lf 134153237332048) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 101166210285606) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3506497) (lf 134153975529546) (lf 1335443)) (node (lf 2214830097) (lf 837753097467297816) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 115461539487826) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211023) (lf 8707908112678497615880) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033385995) (lf 3482023) (lf 1098986069003206724) (lf 5033385995)) (node (lf 33538124898317) (lf 864776895462899740) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438002440724053245970) (lf 1044940126843371540) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712114389) (lf 909804095912099852) (lf 16712114389) (lf 16712114389))) (node (node (lf 9731948680) (lf 963877533110681628) (lf 9731948680) (lf 9731948680)) (node (lf 1098979476094877844) (lf 113261375242286) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1794205) (lf 1044940128856637490) (lf 1794205) (lf 1794205)) (node (lf 14020088513050675347516) (lf 8707908119275567382548) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10330428900450345598984) (lf 16107462768) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 9298086860234290741312) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 7305541231908302716936) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 97867943788586) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074084997) (lf 3244363) (lf 882803388868755506) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 8855256894083166552088) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233316286277107722) (lf 909801897895477256) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129856946281) (lf 6936714439023520940044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42334217707533) (lf 3219847) (lf 1099005860212703312) (lf 42334217707533)) (node (lf 11142328850567594819598) (lf 9150512887853136592924) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135043605) (lf 105014366961700) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 9002749779680795328532) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 117658683621420) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418967) (lf 8855301946572114755638) (lf 135801968418967) (lf 135801968418967)) (node (lf 942187) (lf 1044940129527726140) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 127554355527716) (lf 1007735) (lf 1007735))) (node (node (lf 10537361555) (lf 981897981551394894) (lf 10537361555) (lf 10537361555)) (node (lf 12953559197) (lf 119860995244116) (lf 12953559197) (lf 12953559197)) (node (lf 16175145191) (lf 6272631650169745866760) (lf 16175145191) (lf 16175145191)) (node (lf 3178789) (lf 7453367404769078444074) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3342675) (lf 7748479288848530505784) (lf 9597689991)) (node (lf 12416508069) (lf 117657945423896) (lf 12416508069) (lf 12416508069)) (node (lf 44535388872717) (lf 860285394758287372) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255348851) (lf 765688907835981836) (lf 8255348851) (lf 8255348851))) (node (node (lf 1140973575) (lf 837759150552727568) (lf 1140973575) (lf 1140973575)) (node (lf 12282388627) (lf 1080966172666970156) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 93464864358442) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130745) (lf 101165002326036) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537345173) (lf 878307492667850806) (lf 10537345173) (lf 10537345173)) (node (lf 12416639129) (lf 7600923351756606799930) (lf 12416639129) (lf 12416639129)) (node (lf 8929278100447367282850) (lf 909835982755938374) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 8707755005684329529380) (lf 8658034801) (lf 8658034801))) (node (node (lf 10478020867438799962124) (lf 684626313297985552) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11806208975238779568160) (lf 1080977167783411788) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906726091) (lf 101164197019656) (lf 15906726091) (lf 15906726091)) (node (lf 3391789) (lf 103366441533496) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359035) (lf 115461874925636) (lf 77978150488493595035746308)) (node (lf 188431) (lf 119856431841296) (lf 188431) (lf 188431)) (node (lf 11953940561512599404548) (lf 9298239994716249522262) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110016824881924623227781164) (lf 7453367386077380771848) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9731907717) (lf 3260777) (lf 945859281344397372) (lf 9731907717)) (node (lf 90068884532267570048622626) (lf 1116978477548273692) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62127843418129) (lf 860280997248581652) (lf 62127843418129) (lf 62127843418129)) (node (lf 66528306045013) (lf 9002839847275296391180) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 44531361898509) (lf 1134996726496591896) (lf 44531361898509) (lf 44531361898509)) (node (lf 12685090965) (lf 138546787221548) (lf 12685090965) (lf 12685090965)) (node (lf 136353804877976) (lf 14093639762) (lf 136353804877976) (lf 136353804877976)) (node (lf 9298289549712696230074) (lf 9002857866071852417044) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 1135012670153392192) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 113262583201856) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547813) (lf 1062964968028889170) (lf 16443547813) (lf 16443547813)) (node (lf 3326221) (lf 111061815083046) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3195205) (lf 16375513168) (lf 872488965)) (node (lf 4362346513) (lf 1080947480969183256) (lf 4362346513) (lf 4362346513)) (node (lf 1035941177349128326) (lf 630578720997998600) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110620845065368920025317422) (lf 81373255860236) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11476770955) (lf 3228021) (lf 8707908145663846449220) (lf 11476770955)) (node (lf 59927477723173) (lf 10469605404) (lf 59927477723173) (lf 59927477723173)) (node (lf 120410819158163) (lf 1062930883168428052) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147479) (lf 9002920912068589207564) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 107214061027372) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796967) (lf 1080959575597350958) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745053) (lf 1098983324385181746) (lf 1745053) (lf 1745053)) (node (lf 16980599021) (lf 6789167521225479897124) (lf 16980599021) (lf 16980599021))) (node (node (lf 12416393367) (lf 16644595832) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860061) (lf 14362001484) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911015) (lf 8707493781512778776584) (lf 16040911015) (lf 16040911015)) (node (lf 3277083) (lf 108863060230186) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 7453376416366379712562) (lf 13221601413)) (node (lf 1876133) (lf 9150422813661565763608) (lf 1876133) (lf 1876133)) (node (lf 1053962173398212802) (lf 1044940126038065160) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13577312605488510992464) (lf 7748371178268217606156) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 81000834017446539126980612) (lf 3441021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855780147877691534) (lf 11677319212) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916693) (lf 1062954526426628132) (lf 14295916693) (lf 14295916693)) (node (lf 66528440295481) (lf 8707610881700160389140) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 46730922074131) (lf 136350381572140) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651826838) (lf 113261912113206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 891820491177246788) (lf 1990885) (lf 1990885)) (node (lf 909407) (lf 7453286336677250744356) (lf 909407) (lf 909407))) (node (node (lf 12550627475) (lf 981901280086278228) (lf 12550627475) (lf 12550627475)) (node (lf 1135012671898730652) (lf 119861129461846) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16712081641) (lf 738665111048454152) (lf 16712081641) (lf 16712081641)) (node (lf 3309861) (lf 7748524317148222898218) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3473751) (lf 7748515317645549535288) (lf 11208351879)) (node (lf 15637880999) (lf 138548666662936) (lf 15637880999) (lf 15637880999)) (node (lf 44535523139655) (lf 882782497342480396) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332403) (lf 107761535320076) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723147) (lf 89619861962768) (lf 5301723147) (lf 5301723147)) (node (lf 16308920467) (lf 927847081589604396) (lf 16308920467) (lf 16308920467)) (node (lf 14430134471) (lf 1062954526829281322) (lf 14430134471) (lf 14430134471)) (node (lf 1121531563521933496) (lf 111060607123476) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14295474325) (lf 107214598144054) (lf 14295474325) (lf 14295474325)) (node (lf 136901614297241) (lf 9298023806540972556346) (lf 136901614297241) (lf 136901614297241)) (node (lf 7047258181) (lf 1044943972181205062) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 1044925280483409956) (lf 3187075) (lf 3187075))) (node (node (lf 10537361557) (lf 9150287701274697891856) (lf 10537361557) (lf 10537361557)) (node (lf 11806492703664705568800) (lf 981901273039798348) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846250187) (lf 9127460872) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 12348686392) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 13288210502) (lf 1335429)) (node (lf 1269911) (lf 954842291477512208) (lf 1269911) (lf 1269911)) (node (lf 125358554259650) (lf 105014367084580) (lf 125358554259650) (lf 125358554259650)) (node (lf 1135039063399416036) (lf 9002902895471056437256) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1138699) (lf 3244397) (lf 8707755023276515573828) (lf 1138699)) (node (lf 837765199679471754) (lf 7084369465202851627036) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1513271052884099088) (lf 882810540257738772) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13724936101522781798484) (lf 7453367388276404027404) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10035389073414974177288) (lf 878301993364799516) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16443187349) (lf 1135043453861691436) (lf 16443187349) (lf 16443187349)) (node (lf 14698569931) (lf 15839256684) (lf 14698569931) (lf 14698569931)) (node (lf 70926889558125) (lf 8707754996888236507156) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13745439023113) (lf 13825761358) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001394393259) (lf 131954281152576) (lf 138001394393259) (lf 138001394393259)) (node (lf 7449944167) (lf 1099005865245966440) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 134151559610406) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 129757942218856) (lf 1409392645)) (node (lf 417827) (lf 6862972505321892069400) (lf 417827) (lf 417827)) (node (lf 50033081294923) (lf 738665112055087112) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194287) (lf 666609716033650700) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 3252619) (lf 8707908146763358076998) (lf 11476885643)) (node (lf 11068532865973856010252) (lf 119857237147676) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8043744303020015894674) (lf 12819136548) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130803) (lf 1098955282677628940) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 1335340) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 7822257256844736544822) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 105015709139000) (lf 778331) (lf 778331)) (node (lf 139104664527037) (lf 97867541135396) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 828746454143238280) (lf 116559171977292) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570745373) (lf 16912449612) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870068535266164902) (lf 6567707497755597504520) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490077) (lf 127554758180906) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3211601) (lf 1062947375842721842) (lf 1105927)) (node (lf 56628540137479) (lf 7600923333064909127704) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634058124478159274122) (lf 860268902083624972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107241) (lf 6272640659568023879692) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 702640716170477700) (lf 3383707) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 12214255660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319253) (lf 12819185706) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515496) (lf 6789167512429386874900) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182981046451145187346) (lf 11678277678) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524816023607) (lf 131953610063926) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990887) (lf 945863686705791044) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 7453313358275015016484) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 1080981571400237142) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 131956025983066) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 9002749773083725561864) (lf 7315742795) (lf 7315742795)) (node (lf 3260711) (lf 103366038880306) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 909828285167910968) (lf 13356032135)) (node (lf 15637717129) (lf 1116976278525280280) (lf 15637717129) (lf 15637717129)) (node (lf 131405532717255) (lf 891789698409218060) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 115458116829196) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 981891930814890000) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 622636) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430036119) (lf 12819300408) (lf 14430036119) (lf 14430036119)) (node (lf 8389615707) (lf 129752305074196) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691192343) (lf 981891933365026870) (lf 3691192343) (lf 3691192343)) (node (lf 1515673) (lf 119859250413626) (lf 1515673) (lf 1515673)) (node (lf 7315693605) (lf 111063492853834) (lf 7315693605) (lf 7315693605)) (node (lf 3260675) (lf 8707908128071660404772) (lf 3260675) (lf 3260675))) (node (node (lf 103914386137229) (lf 79169937834000) (lf 103914386137229) (lf 103914386137229)) (node (lf 1597507) (lf 1080981565829988428) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 134149546344456) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 134152767569976) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 115461338054716) (lf 90117)) (node (lf 270363) (lf 102264245534736) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 9298113889528636407886) (lf 1614019) (lf 1614019)) (node (lf 62129722466349) (lf 801715505831755784) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9739988966106397196292) (lf 3162467) (lf 7453367414664683094076) (lf 9739988966106397196292)) (node (lf 1044936279761125512) (lf 9298086838244058185752) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 113813011087502) (lf 1044940126306500620) (lf 113813011087502) (lf 113813011087502)) (node (lf 16846315699) (lf 8707664920497642422284) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706443) (lf 878301993096364056) (lf 13892706443) (lf 13892706443)) (node (lf 12685041829) (lf 16107044908) (lf 12685041829) (lf 12685041829)) (node (lf 2040023) (lf 13289119814) (lf 2040023) (lf 2040023)) (node (lf 16980599003) (lf 8560090972305744085012) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893331) (lf 13087752250) (lf 10268893331) (lf 10268893331)) (node (lf 33539064487979) (lf 981886979388571706) (lf 33539064487979) (lf 33539064487979)) (node (lf 16443580645) (lf 1098989372571549770) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 6789167522324991524902) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1204363) (lf 3408193) (lf 13556645962) (lf 1204363)) (node (lf 1564815) (lf 85772107743256) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854511682) (lf 107764958093380) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 8560235080896750436360) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 3285391) (lf 8707773037675025088580) (lf 2885804043)) (node (lf 33538124898341) (lf 9150422815860589019164) (lf 33538124898341) (lf 33538124898341)) (node (lf 47834460741651) (lf 909808494965243924) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104933028069) (lf 9002893890470824935436) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 79724123619464) (lf 107212853313564) (lf 79724123619464) (lf 79724123619464)) (node (lf 846777896962130068) (lf 105564793733166) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1126020317460381850) (lf 909832140035276850) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852675792889672658419772) (lf 1044916484390387732) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330320810210796666888) (lf 14631067738) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227823600260169882) (lf 1116998268757835840) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798631) (lf 76974940848136) (lf 7986798631) (lf 7986798631)) (node (lf 3277077) (lf 891803991053746214) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 8707709977384637136946) (lf 4630814725)) (node (lf 1351717) (lf 100065759117336) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385855918146) (lf 882810539452432392) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040714415) (lf 6272631652368769122316) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740152582155) (lf 3506553) (lf 1098989367538090058) (lf 24740152582155)) (node (lf 11142112669538808283150) (lf 963856087936237596) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135158341) (lf 891817740586237988) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 90169885884436) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 113262784528428) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 864791189114060854) (lf 101717107859607) (lf 101717107859607)) (node (lf 827427) (lf 891817742196850748) (lf 827427) (lf 827427)) (node (lf 1056887) (lf 111061680865316) (lf 1056887) (lf 1056887))) (node (node (lf 6107127819) (lf 131954482479180) (lf 6107127819) (lf 6107127819)) (node (lf 12953559227) (lf 136353267253326) (lf 12953559227) (lf 12953559227)) (node (lf 1621357445551800420) (lf 7748299118475156291592) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3473695) (lf 801734197529428010) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764852231) (lf 3195219) (lf 7231970454783723536440) (lf 4764852231)) (node (lf 12282290311) (lf 10201169944) (lf 12282290311) (lf 12282290311)) (node (lf 42336231399437) (lf 765688908842614796) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175169768) (lf 6789167508031340363788) (lf 16175169768) (lf 16175169768))) (node (node (lf 85771571798148) (lf 734172510832263184) (lf 85771571798148) (lf 85771571798148)) (node (lf 11289920813158002606098) (lf 864793387331960876) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14295802005) (lf 891817740988891178) (lf 14295802005) (lf 14295802005)) (node (lf 16712130805) (lf 8560054943508725055508) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268876947) (lf 981891932828155950) (lf 10268876947) (lf 10268876947)) (node (lf 1405189058262908952) (lf 9150666024534118629430) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925283) (lf 1062957277017636932) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 8560172045895129923620) (lf 8658067577) (lf 8658067577))) (node (node (lf 85835946946058649289785356) (lf 684626311150501904) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564847) (lf 138555109113976) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 8707628889501600137224) (lf 7181262891) (lf 7181262891)) (node (lf 3260715) (lf 127555295051826) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155655) (lf 3277113) (lf 108864805060676) (lf 155655)) (node (lf 221207) (lf 9664299024) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 8855419056655101018196) (lf 1613893) (lf 1613893)) (node (lf 110016382146554406048989228) (lf 7453331357280361742344) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1188963496839159812) (lf 3342691) (lf 8707755018878469062716) (lf 1188963496839159812)) (node (lf 32438747504683) (lf 9298239960631389061144) (lf 32438747504683) (lf 32438747504683)) (node (lf 62127843434573) (lf 1098983321835044876) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727597867123) (lf 7453313345080875483148) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7600842263877932630150) (lf 107212584878104) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443138213) (lf 117653516156972) (lf 16443138213) (lf 16443138213)) (node (lf 1745049) (lf 1564752) (lf 1745049) (lf 1745049)) (node (lf 16846250203) (lf 8707691946493453205524) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159251) (lf 12885450816) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 9150539925943575281722) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906676933) (lf 1044950575089516626) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 103365233573926) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3522881) (lf 14093533264) (lf 1597587)) (node (lf 4362346525) (lf 864774695634173976) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 127556167467103) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 9003056017858387312648) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033517067) (lf 3506545) (lf 8560235113882099269700) (lf 5033517067)) (node (lf 59927477723179) (lf 7600923335263932383260) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020455122562727954) (lf 1044916484390510612) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549861) (lf 7748542315054057996300) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731932296) (lf 981891931620196380) (lf 9731932296) (lf 9731932296)) (node (lf 1098981675118133396) (lf 116559910174766) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 14698586269) (lf 1044932977064927282) (lf 14698586269) (lf 14698586269)) (node (lf 14020102025498824900668) (lf 9003074038853966594068) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 10330428900450345582600) (lf 16107044931) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723839311931) (lf 9150666030031676768320) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 7453115184498247565320) (lf 15638257863) (lf 15638257863)) (node (lf 3408153) (lf 101166478721066) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221568645) (lf 3342667) (lf 7748515314347014651954) (lf 13221568645)) (node (lf 1315106069256880132) (lf 7084387477402337886232) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291233317385788735498) (lf 105012487913480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926084186217) (lf 7231862344203410636812) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 42334217805837) (lf 3375485) (lf 1099008059235991632) (lf 42334217805837)) (node (lf 96218744414351) (lf 8855401011470265925660) (lf 96218744414351) (lf 96218744414351)) (node (lf 1745107) (lf 945860936114782244) (lf 1745107) (lf 1745107)) (node (lf 9150697582724241866934) (lf 91269397528596) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 119857706909740) (lf 14161436819) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 9150449851752004452406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 106994141370981130044981282) (lf 1044938474623066172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007727) (lf 129753378816036) (lf 1007727) (lf 1007727))) (node (node (lf 10537361547) (lf 1080977173353726030) (lf 10537361547) (lf 10537361547)) (node (lf 16980123837) (lf 131955623329876) (lf 16980123837) (lf 16980123837)) (node (lf 16712016103) (lf 90169080578056) (lf 16712016103) (lf 16712016103)) (node (lf 3195173) (lf 7748515309948968140842) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 9002857885863061717048) (lf 10134560903)) (node (lf 11208532105) (lf 119856968712216) (lf 11208532105) (lf 11208532105)) (node (lf 59928820162573) (lf 860288693293219852) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679251) (lf 9002776796880513089548) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 864780748316999696) (lf 3154255887) (lf 3154255887)) (node (lf 16308953267) (lf 1116994970222805036) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 945860936517435434) (lf 1761367) (lf 1761367)) (node (lf 16712114409) (lf 103364025614356) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268876933) (lf 12214255651) (lf 10268876933) (lf 10268876933)) (node (lf 16711622839) (lf 7822284280641524072506) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 945864786217418822) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 9002902910864219226148) (lf 8658034753) (lf 8658034753))) (node (node (lf 10478020865789331144716) (lf 7600743184681767469072) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11806492703664705601592) (lf 1117005965339246668) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906726059) (lf 103363220307976) (lf 15906726059) (lf 15906726059)) (node (lf 3457325) (lf 107764488110136) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3391803) (lf 127556503011396) (lf 1106053)) (node (lf 778263) (lf 131951059927056) (lf 778263) (lf 778263)) (node (lf 11953940565910645915652) (lf 105012488036360) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091627) (lf 7748515291257270468616) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268778629) (lf 3309929) (lf 9002956967253887303740) (lf 10268778629)) (node (lf 90068884478223274941366282) (lf 7084333436405832597532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513271052884099148) (lf 765693306889125908) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 13724936103172250681444) (lf 7231970430594467725324) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 44531361898505) (lf 89620667007004) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443220153) (lf 1080977167783411756) (lf 16443220153) (lf 16443220153)) (node (lf 1794139) (lf 15570821224) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 7453367392674450538516) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 622627) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 116561118134336) (lf 103916399648939) (lf 103916399648939)) (node (lf 15369543845) (lf 1098993770618060882) (lf 15369543845) (lf 15369543845)) (node (lf 3375377) (lf 11140726822) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 127557442535506) (lf 1409359877)) (node (lf 303139) (lf 1116976278525018136) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 860268901815189512) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194347) (lf 7231790286609372577804) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 3277173) (lf 9003056050843736145988) (lf 13624254603)) (node (lf 59926403915789) (lf 113260167282716) (lf 59926403915789) (lf 59926403915789)) (node (lf 133605361377491) (lf 1098983322371915796) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 945832893065330700) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422740499) (lf 100066497314860) (lf 3422740499) (lf 3422740499)) (node (lf 31339772796951) (lf 1116988373153185838) (lf 31339772796951) (lf 31339772796951)) (node (lf 2072733) (lf 860290895269298232) (lf 2072733) (lf 2072733)) (node (lf 139105067180221) (lf 6936741473815424745508) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10268876937) (lf 16912769148) (lf 10268876937) (lf 10268876937)) (node (lf 35738221912093) (lf 14630469708) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781959) (lf 9002641686692668473352) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 111062083518506) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 8560199075189475590194) (lf 11074183301)) (node (lf 1368103) (lf 9297996766251510611992) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 1062954524547579912) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13577380161132323242064) (lf 8560027917512914272268) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 81000834017453136196747268) (lf 3506557) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1071961176664260774) (lf 1080959575597105196) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14295916741) (lf 1062939679261450276) (lf 14295916741) (lf 14295916741)) (node (lf 70926621122665) (lf 9002758786880050085908) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 46731190509587) (lf 136352529055788) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 116560447045686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876163) (lf 891820484734795844) (lf 1876163) (lf 1876163)) (node (lf 115457138689183988937637950) (lf 8560090981101837107236) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 1080980471888609364) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 131955757547606) (lf 1564735) (lf 1564735)) (node (lf 1117024664621465828) (lf 7748371176069194350600) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326245) (lf 9002902914162754109482) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 8707746009480191049784) (lf 13355835527)) (node (lf 15637733513) (lf 927825091357147160) (lf 15637733513) (lf 15637733513)) (node (lf 61028331806791) (lf 882810539720867852) (lf 61028331806791) (lf 61028331806791)) (node (lf 7718199347) (lf 108861046964236) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154239495) (lf 107212048007184) (lf 3154239495) (lf 3154239495)) (node (lf 102816619585683) (lf 981890277923356716) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577650899) (lf 1062942977796333610) (lf 16577650899) (lf 16577650899)) (node (lf 2056315) (lf 9932767252) (lf 2056315) (lf 2056315))) (node (node (lf 7822122132367603810436) (lf 927848737836482614) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1581241) (lf 12482871354) (lf 1581241) (lf 1581241)) (node (lf 7047258149) (lf 1062958376529264710) (lf 7047258149) (lf 7047258149)) (node (lf 3195139) (lf 1062939679261327396) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 819734300642869264) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115624304824) (lf 1080980466318344268) (lf 106115624304824) (lf 106115624304824)) (node (lf 16846250155) (lf 115457848393736) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 115461069619256) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3178813) (lf 115462009143366) (lf 1597573)) (node (lf 1269903) (lf 981863889644388368) (lf 1269903) (lf 1269903)) (node (lf 116561454579844) (lf 1564767) (lf 116561454579844) (lf 116561454579844)) (node (lf 131957302051044) (lf 8707773004689676255240) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1006739467) (lf 3260781) (lf 9002902928456405270596) (lf 1006739467)) (node (lf 1053944579064422562) (lf 100066027552796) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1513271052884082704) (lf 882786897200971796) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 13724936103172250566740) (lf 882782498147827724) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10035389081661512728588) (lf 837759151358033948) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12684927125) (lf 7084369475098456277038) (lf 12684927125) (lf 12684927125)) (node (lf 16846119123) (lf 15838576735) (lf 16846119123) (lf 16846119123)) (node (lf 70926889558077) (lf 7748542319452104507412) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 31337759301641) (lf 13826023502) (lf 31337759301641) (lf 31337759301641)) (node (lf 7010609527555859234970) (lf 136352327729216) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986815079) (lf 1099008064269221996) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 8707691956389057855526) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3162439) (lf 134155988795496) (lf 2483134469)) (node (lf 1351843) (lf 7084333434206809341976) (lf 1351843) (lf 1351843)) (node (lf 58829174317131) (lf 860280996443275272) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943823) (lf 8559955859918876213260) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 3375481) (lf 9003074066341757288518) (lf 13624369291)) (node (lf 1433647) (lf 131951865233436) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 11006631972) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130791) (lf 8560235083095773691916) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1597484) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 8043618185729653817398) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778327) (lf 101161445752888) (lf 778327) (lf 778327)) (node (lf 16980549821) (lf 101166076067876) (lf 16980549821) (lf 16980549821))) (node (node (lf 3959660571) (lf 116561319460940) (lf 3959660571) (lf 3959660571)) (node (lf 11658630518499585654812) (lf 116562057658446) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1908841) (lf 6789068426640514777096) (lf 1908841) (lf 1908841)) (node (lf 3522845) (lf 129753781469226) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3244369) (lf 1098976173398556722) (lf 1006706695)) (node (lf 10847144912193109418018) (lf 7896071238244798824472) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535388921925) (lf 666609717040283660) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124990184) (lf 747674509326467084) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 702640716170477700) (lf 3408255) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 100060658843692) (lf 1466419) (lf 1466419)) (node (lf 1745093) (lf 860285396771553322) (lf 1745093) (lf 1745093)) (node (lf 13872528070710259515448) (lf 7231889370199221420052) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10182981044251920580612) (lf 13087653934) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279136281) (lf 136351656640566) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892547) (lf 945863680263340100) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 8560118002699601379364) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 1080983770423492698) (lf 15944730714125) (lf 15944730714125)) (node (lf 516143) (lf 136354072559706) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 93467615510536) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 107764085456946) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3490139) (lf 8707773031077955321912) (lf 1122313)) (node (lf 15637880969) (lf 1134990677303197720) (lf 15637880969) (lf 15637880969)) (node (lf 113813078204559) (lf 909832137485139980) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 127552744914956) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 1134996725959720976) (lf 9731956871) (lf 9731956871)) (node (lf 12685090995) (lf 13825065004) (lf 12685090995) (lf 12685090995)) (node (lf 16577650839) (lf 12348809272) (lf 16577650839) (lf 16577650839)) (node (lf 8389615675) (lf 134150351650836) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838675991) (lf 1116999922186387510) (lf 5838675991) (lf 5838675991)) (node (lf 2039993) (lf 131953878499386) (lf 2039993) (lf 2039993)) (node (lf 7852564549) (lf 945866978798223434) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 9003056033251550101540) (lf 3285391) (lf 3285391))) (node (node (lf 10537312397) (lf 954842291477250064) (lf 10537312397) (lf 10537312397)) (node (lf 565315) (lf 1117010363385823308) (lf 565315) (lf 565315)) (node (lf 62129722712141) (lf 6936777487219280986120) (lf 62129722712141) (lf 62129722712141)) (node (lf 3277107) (lf 107764756545596) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155653) (lf 3522871) (lf 127555966140476) (lf 155653)) (node (lf 270359) (lf 837748700628860944) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 9150548944137946316878) (lf 1630403) (lf 1630403)) (node (lf 68726792233005) (lf 7748434226463977652232) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1188959098322862084) (lf 3195235) (lf 882808886426894396) (lf 1188959098322862084)) (node (lf 127555698213000) (lf 8855401009271242670104) (lf 127555698213000) (lf 127555698213000)) (node (lf 130855776895118) (lf 1044912086343999500) (lf 130855776895118) (lf 130855776895118)) (node (lf 16309182643) (lf 9002812825677532119052) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222791) (lf 878307490654584856) (lf 11745222791) (lf 11745222791)) (node (lf 12685041813) (lf 16643981356) (lf 12685041813) (lf 12685041813)) (node (lf 1761433) (lf 13557555274) (lf 1761433) (lf 1761433)) (node (lf 16980598971) (lf 8707664924895688933396) (lf 16980598971) (lf 16980598971))) (node (node (lf 10268893319) (lf 1116994973108994106) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487963) (lf 1080966172667117626) (lf 33539064487963) (lf 33539064487963)) (node (lf 15638241477) (lf 115461539381328) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 8707628905994274553894) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335435) (lf 3440961) (lf 127556905664586) (lf 1335435)) (node (lf 104463940632718) (lf 783709901133545496) (lf 104463940632718) (lf 104463940632718)) (node (lf 12027664488512300269574) (lf 108864469721158) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584211051) (lf 8707809033486695284744) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033287691) (lf 3375473) (lf 9002920942854914785348) (lf 5033287691)) (node (lf 24741897609229) (lf 9297996768450533867548) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020456222141603906) (lf 945860935041040404) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980582645) (lf 8560181039900245147660) (lf 16980582645) (lf 16980582645))) (node (node (lf 79724123619464) (lf 927848736091652124) (lf 79724123619464) (lf 79724123619464)) (node (lf 1098981675520901284) (lf 9298023799943902789678) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1794261) (lf 105015306485810) (lf 1794261) (lf 1794261)) (node (lf 14020102025499227619388) (lf 1062930883168305172) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10330428900450345598996) (lf 14631329882) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548349) (lf 1135012667535753280) (lf 1548349) (lf 1548349)) (node (lf 6912794663) (lf 6936606350433440595976) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 1062940778772955174) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 7305793456577180106802) (lf 9463472261)) (node (lf 1315075282931302404) (lf 819738700165857304) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 99739700883462732043010058) (lf 891817738707189768) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 90169349013516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957921293) (lf 3539321) (lf 9002956974950468698186) (lf 24740957921293)) (node (lf 11142328850567594852390) (lf 1116978477548535836) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 46734814781461) (lf 891802892548751396) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 738671708118220820) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 116559171977260) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 7822284278442500816950) (lf 100617327796375) (lf 100617327796375)) (node (lf 876647) (lf 103360469008444) (lf 876647) (lf 876647)) (node (lf 1056879) (lf 11006509092) (lf 1056879) (lf 1056879))) (node (node (lf 6107389979) (lf 954876383787122766) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 138552290541646) (lf 12685107357) (lf 12685107357)) (node (lf 1621361843598311524) (lf 8707529810309797806088) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490079) (lf 8707691958588081111082) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3227987) (lf 7453331383668640809016) (lf 2617434119)) (node (lf 15503646887) (lf 113259898847256) (lf 15503646887) (lf 15503646887)) (node (lf 59928551710733) (lf 12818939916) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990771) (lf 6936741460621285212172) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 878287698908119056) (lf 1171471) (lf 1171471)) (node (lf 11289920815357025861650) (lf 12482723884) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16443416725) (lf 909832139498405930) (lf 16443416725) (lf 16443416725)) (node (lf 16712130793) (lf 8707628896098669903892) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537312403) (lf 1080971124630487086) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 105565599039546) (lf 12953526455) (lf 12953526455)) (node (lf 1990851) (lf 1062957271447494724) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 8707745998485074772004) (lf 8658067569) (lf 8658067569))) (node (node (lf 10477894764999764770828) (lf 6420151563962208682000) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1581121) (lf 954876376337989708) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 9002776794681489833992) (lf 16040960235) (lf 16040960235)) (node (lf 3326251) (lf 129754318340146) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 155659) (lf 3309881) (lf 111063828348996) (lf 155659)) (node (lf 221199) (lf 113259361976336) (lf 221199) (lf 221199)) (node (lf 11953940565911115702338) (lf 8855419057754612645974) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 110016824881924623630434348) (lf 8707709954294892953608) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 9731907719) (lf 3178857) (lf 7748542341442337062972) (lf 9731907719)) (node (lf 25841543503883) (lf 10469343260) (lf 25841543503883) (lf 25841543503883)) (node (lf 44535523155985) (lf 860277698713649172) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528306159701) (lf 828739302619283468) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1187857) (lf 927848735823216664) (lf 1187857) (lf 1187857)) (node (lf 16443138197) (lf 119852807847980) (lf 16443138197) (lf 16443138197)) (node (lf 16711852185) (lf 778320) (lf 16711852185) (lf 16711852185)) (node (lf 16846250171) (lf 9002839851673342902292) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 13087801408) (lf 14429642899) (lf 14429642899)) (node (lf 94902964506261946789871642) (lf 9150566947541339553850) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15906676901) (lf 1044950569250971730) (lf 15906676901) (lf 15906676901)) (node (lf 3244301) (lf 107763280150566) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 15570108496) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 10200907800) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575865442498) (lf 129755190755423) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449960527) (lf 9003074032256896827400) (lf 7449960527) (lf 7449960527))) (node (node (lf 9597722763) (lf 3539313) (lf 8707809066472044118084) (lf 9597722763)) (node (lf 59926403964941) (lf 9150449837458353291292) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020456222074355730) (lf 1062930883168165908) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549845) (lf 8560199054298754662412) (lf 16980549845) (lf 16980549845))) (node (node (lf 1204243) (lf 1080971123422527516) (lf 1204243) (lf 1204243)) (node (lf 1098981675520786580) (lf 131953073193006) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 16980336797) (lf 1062954527366152242) (lf 16980336797) (lf 16980336797)) (node (lf 139105067245805) (lf 91270471270436) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268893333) (lf 16107724912) (lf 10268893333) (lf 10268893333)) (node (lf 33539064438813) (lf 13825065036) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638257831) (lf 7748263089678137262088) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 103365502009386) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000375941) (lf 3359055) (lf 8560172053591711318066) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 102264782405656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 945860934235734024) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722695761) (lf 7305649320498383061004) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 9003074085033454960744) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 9298122869240100470812) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916741) (lf 945846088077295652) (lf 14295916741) (lf 14295916741)) (node (lf 2039929) (lf 7231871355800711905300) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 119859854393388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 9298023804341949300790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 1062952873400721468) (lf 1892581) (lf 1892581)) (node (lf 1007711) (lf 134151425392676) (lf 1007711) (lf 1007711))) (node (node (lf 12550643867) (lf 1135020368882270286) (lf 12550643867) (lf 12550643867)) (node (lf 139101174472861) (lf 136353669906516) (lf 139101174472861) (lf 139101174472861)) (node (lf 16175145189) (lf 7305649318299359805448) (lf 16175145189) (lf 16175145189)) (node (lf 3227941) (lf 8560172049193664806954) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 7453367412465659838520) (lf 11208302727)) (node (lf 15637733541) (lf 131951596797976) (lf 15637733541) (lf 15637733541)) (node (lf 59928551661581) (lf 860290892316508172) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679219) (lf 101164465455116) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 10939924496) (lf 5301739535) (lf 5301739535)) (node (lf 12550824083) (lf 12885426220) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672278) (lf 1044940128319766570) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114361) (lf 107762072190996) (lf 16712114361) (lf 16712114361))) (node (node (lf 14295441557) (lf 12214362166) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 7896071256936496496698) (lf 12416639129) (lf 12416639129)) (node (lf 7315726437) (lf 945864779774967878) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 9002920925262728740900) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478020867438799912972) (lf 85771570872336) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 96718788228421268288241696) (lf 1135020364117164108) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943819) (lf 107761266884616) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 108863999754296) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 129755526299716) (lf 1138821)) (node (lf 778255) (lf 136349106503696) (lf 778255) (lf 778255)) (node (lf 97926681115943859833552900) (lf 105012756471820) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104396091621) (lf 8707745983091911983112) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268844169) (lf 3342697) (lf 8707908141265799938108) (lf 10268844169)) (node (lf 90068884532266470469812234) (lf 95667980976156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1513254010252525584) (lf 12819005460) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 13724936103172250681428) (lf 9002857861673805905932) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 44531361882121) (lf 107212853051420) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416491669) (lf 1080981565829988396) (lf 12416491669) (lf 12416491669)) (node (lf 12765696389844703002650) (lf 15570108511) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 68727732084845) (lf 8707745989688981749780) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7896026202252887867526) (lf 1335372) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393267) (lf 117660629778496) (lf 138001394393267) (lf 138001394393267)) (node (lf 9003074085041038983332) (lf 1062977068226936936) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408145) (lf 127554489745446) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483101701) (lf 3260741) (lf 129756465823826) (lf 2483101701)) (node (lf 319523) (lf 1134990677302935576) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 666607518017028104) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 7305577262904345001996) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 3309941) (lf 9003074065242245660740) (lf 11476787339)) (node (lf 59927477723149) (lf 116558702215196) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605092909203) (lf 860280998322323492) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986798647) (lf 1044912086343876620) (lf 7986798647) (lf 7986798647))) (node (node (lf 3422773267) (lf 102265520603180) (lf 3422773267) (lf 3422773267)) (node (lf 31339772698647) (lf 7084387493895012302902) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980287645) (lf 891817741928415288) (lf 16980287645) (lf 16980287645)) (node (lf 16980598973) (lf 7231889378995314442276) (lf 16980598973) (lf 16980598973))) (node (node (lf 12416393365) (lf 16913031292) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311917) (lf 16107044940) (lf 68723839311917) (lf 68723839311917)) (node (lf 16577781927) (lf 6051198663690790535176) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 11409162282) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 8707773027779420438578) (lf 13221666949)) (node (lf 30239724199943) (lf 105563317338136) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053955576127045770) (lf 1062924286098661384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323209296) (lf 8707601870102859120652) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 86321394720907) (lf 3539325) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 837769590141796396) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416787) (lf 1098983323445657636) (lf 16443416787) (lf 16443416787)) (node (lf 66528306077753) (lf 93468420816916) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46731190542357) (lf 138549404860460) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515577) (lf 117659958689846) (lf 1515577) (lf 1515577)) (node (lf 1876131) (lf 909834883244310596) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 8707664933691781955620) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 1135023667417153620) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 136353804124246) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 8560027915313891016712) (lf 1925227) (lf 1925227)) (node (lf 3162407) (lf 1062942977796210730) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 9002893914660080746552) (lf 11208417415)) (node (lf 12416491657) (lf 963853888912982040) (lf 12416491657) (lf 12416491657)) (node (lf 44535523106831) (lf 882782499154460684) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577896691) (lf 111060070252556) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723143) (lf 927848735286345744) (lf 5301723143) (lf 5301723143)) (node (lf 133603213631667) (lf 1080969471201902636) (lf 133603213631667) (lf 133603213631667)) (node (lf 14430134423) (lf 1098983323848310826) (lf 14430134423) (lf 14430134423)) (node (lf 8389615731) (lf 115458653700116) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 954870335600754742) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 113262180548666) (lf 12953526425) (lf 12953526425)) (node (lf 7852630117) (lf 1062958370959122502) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 1098968476817162276) (lf 3219847) (lf 3219847))) (node (node (lf 10537361549) (lf 864770297587662864) (lf 10537361549) (lf 10537361549)) (node (lf 12953567420) (lf 1117009263874179148) (lf 12953567420) (lf 12953567420)) (node (lf 15772246187) (lf 127552476479496) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 127555697705016) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3277117) (lf 127556637229126) (lf 1138823)) (node (lf 1564827) (lf 1080943082922934288) (lf 1564827) (lf 1564827)) (node (lf 125357547602052) (lf 105015306608690) (lf 125357547602052) (lf 125357547602052)) (node (lf 138554573168874) (lf 9002920909869565952008) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1812045835) (lf 3309933) (lf 909834882237677636) (lf 1812045835)) (node (lf 1053937981793255562) (lf 7084387479601361141788) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 891817739512496148) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 7748515293456293724172) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035389081661512728584) (lf 864780749122306076) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16443220133) (lf 7822239238048180518958) (lf 16443220133) (lf 16443220133)) (node (lf 14698569883) (lf 16376127604) (lf 14698569883) (lf 14698569883)) (node (lf 70926889492541) (lf 8560199058696801173524) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 18143619751945) (lf 14228414548) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150620029098) (lf 138551351017536) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 5460866824533992112136) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 7748515307749944885286) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3211591) (lf 134156257230956) (lf 4630618117)) (node (lf 1368227) (lf 95667712540696) (lf 1368227) (lf 1368227)) (node (lf 43435877294091) (lf 12818907144) (lf 43435877294091) (lf 43435877294091)) (node (lf 16040943791) (lf 8707529812508821061644) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 3408249) (lf 945866977925791818) (lf 13624500363)) (node (lf 25841409253391) (lf 136349911810076) (lf 25841409253391) (lf 25841409253391)) (node (lf 8929206032956583854226) (lf 860285396368900132) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130775) (lf 8707908114877520871436) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 10939367468) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 9150422830154240180278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778319) (lf 1044940129259290680) (lf 778319) (lf 778319)) (node (lf 16980484285) (lf 103365099356196) (lf 16980484285) (lf 16980484285))) (node (node (lf 6107144219) (lf 117658683621452) (lf 6107144219) (lf 6107144219)) (node (lf 11658900736126696767532) (lf 117661569302606) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 66528037642343) (lf 6936642379230459625480) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359007) (lf 134151828045866) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3293521) (lf 8560235103986494619698) (lf 1543577607)) (node (lf 10847144907794593103878) (lf 8855301930079440338968) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162635) (lf 860277698176778252) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507124990184) (lf 8707610877302113878028) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 79174300680324) (lf 3506559) (lf 79174300680324) (lf 79174300680324)) (node (lf 63225878470707) (lf 954863182198259756) (lf 63225878470707) (lf 63225878470707)) (node (lf 2007253) (lf 860288695306485802) (lf 2007253) (lf 2007253)) (node (lf 13872496543863466164280) (lf 7453250299084138692628) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182981046450943836164) (lf 107214061273134) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023577) (lf 138550679928886) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 1044942878508122180) (lf 1892515) (lf 1892515)) (node (lf 2023615) (lf 8707691955289546227748) (lf 2023615) (lf 2023615))) (node (node (lf 33537051025429) (lf 1135026963804553306) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581247) (lf 138553095848026) (lf 1581247) (lf 1581247)) (node (lf 7449960523) (lf 6936741458422261956616) (lf 7449960523) (lf 7449960523)) (node (lf 3326247) (lf 108863597101106) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13745036271623) (lf 3539291) (lf 1062950674377605176) (lf 13745036271623)) (node (lf 101166211170440) (lf 7822347312344609701912) (lf 101166211170440) (lf 101166211170440)) (node (lf 131405532717199) (lf 909804096918732812) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 129751768203276) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745239183) (lf 1135014318145765392) (lf 11745239183) (lf 11745239183)) (node (lf 12416606373) (lf 14227767340) (lf 12416606373) (lf 12416606373)) (node (lf 1108003719927611542) (lf 12819333180) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8255135803) (lf 7231925398996240449556) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 1135007172595253302) (lf 3691175955) (lf 3691175955)) (node (lf 16711622809) (lf 136351925076026) (lf 16711622809) (lf 16711622809)) (node (lf 7852564517) (lf 1044946171204460618) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 9003074047650059616292) (lf 3293443) (lf 3293443))) (node (node (lf 12684861589) (lf 1116971880478507024) (lf 12684861589) (lf 12684861589)) (node (lf 581699) (lf 1135024762163740748) (lf 581699) (lf 581699)) (node (lf 68726792478797) (lf 7231925392399170682888) (lf 68726792478797) (lf 68726792478797)) (node (lf 3309875) (lf 108864268189756) (lf 3309875) (lf 3309875)))))) (node (node (node (node (node (lf 286725) (lf 3178809) (lf 129754989428796) (lf 286725)) (node (lf 270351) (lf 105562780467216) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 9298122896727891165262) (lf 1663171) (lf 1663171)) (node (lf 110016824881924623630630988) (lf 8560090965708674318344) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1188963496369373188) (lf 3260771) (lf 8707746011679214305340) (lf 1188963496369373188)) (node (lf 127555698196616) (lf 9298122867041077215256) (lf 127555698196616) (lf 127555698196616)) (node (lf 130855776862350) (lf 1062954524816015372) (lf 130855776862350) (lf 130855776862350)) (node (lf 9224480056519836713138) (lf 6936804511016068513804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892706439) (lf 13087473688) (lf 13892706439) (lf 13892706439)) (node (lf 16443220147) (lf 16912449580) (lf 16443220147) (lf 16443220147)) (node (lf 16711868569) (lf 13556768842) (lf 16711868569) (lf 16711868569)) (node (lf 16846315739) (lf 7231952420594004721684) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282175639) (lf 1135009371618508858) (lf 12282175639) (lf 12282175639)) (node (lf 67624059232307) (lf 1116994970222952506) (lf 67624059232307) (lf 67624059232307)) (node (lf 15638241445) (lf 129755190755408) (lf 15638241445) (lf 15638241445)) (node (lf 3260681) (lf 97867675353126) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3473729) (lf 129755928952906) (lf 1597579)) (node (lf 2214830105) (lf 819738698689380376) (lf 2214830105) (lf 2214830105)) (node (lf 12027736546106338197510) (lf 12818571344) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211047) (lf 9002956938666584981512) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885902347) (lf 3457393) (lf 1062957271447371844) (lf 2885902347)) (node (lf 59926403964965) (lf 105563585773596) (lf 59926403964965) (lf 59926403964965)) (node (lf 102157552558725185994768402) (lf 945837291984273428) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712114405) (lf 9002902897670079692812) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731948684) (lf 954870333855924252) (lf 9731948684) (lf 9731948684)) (node (lf 1098981675520901268) (lf 11677564974) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 2072795) (lf 945860937054306354) (lf 2072795) (lf 2072795)) (node (lf 14020102025499227553852) (lf 1098959680724140052) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10330428896601853558792) (lf 16107044899) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026797) (lf 7896134310629814681664) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040927463) (lf 7231754255613330292744) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 9002956955159259398182) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 7453367409167124955186) (lf 10000343173)) (node (lf 1315106069726666786) (lf 7600878297068635340824) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 99740291179273090748661770) (lf 891787499385962504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 6789140486433576091660) (lf 1974385) (lf 1974385))) (node (node (lf 42333143965709) (lf 3187075) (lf 8707908148962381332554) (lf 42333143965709)) (node (lf 11142328850567594852366) (lf 7896134290838605381660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 909817291058266148) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 8707601874500905631764) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 116561319460908) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 8043645207327418089526) (lf 135801968418983) (lf 135801968418983)) (node (lf 942183) (lf 945859282216828988) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 115459727441956) (lf 1056863) (lf 1056863))) (node (node (lf 85232590957988797898440714) (lf 963883583041880142) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16980091067) (lf 117661971955796) (lf 16980091067) (lf 16980091067)) (node (lf 136905372803303) (lf 9002677715489687502856) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 7305793452179133595690) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 846777890384609336) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 116558433779736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162629) (lf 9396019212) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986913395) (lf 7231889365801174908940) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973579) (lf 89619861700624) (lf 1140973579) (lf 1140973579)) (node (lf 12550856883) (lf 102259682132012) (lf 12550856883) (lf 12550856883)) (node (lf 16443416725) (lf 105014769614890) (lf 16443416725) (lf 16443416725)) (node (lf 136905775456441) (lf 97866467393556) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14295408787) (lf 864791194952532022) (lf 14295408787) (lf 14295408787)) (node (lf 1515703) (lf 864793388137316410) (lf 1515703) (lf 1515703)) (node (lf 1990819) (lf 1098986074036666436) (lf 1990819) (lf 1990819)) (node (lf 8658067521) (lf 7453376408669798318116) (lf 8658067521) (lf 8658067521))) (node (node (lf 10478020867438799962132) (lf 83572547584016) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 35738222010401) (lf 963883575726948428) (lf 35738222010401) (lf 35738222010401)) (node (lf 16846266603) (lf 97865662087176) (lf 16846266603) (lf 16846266603)) (node (lf 3375405) (lf 134152364916786) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548875) (lf 3326265) (lf 13153992772) (lf 548875)) (node (lf 778267) (lf 116557896908816) (lf 778267) (lf 778267)) (node (lf 11953868503918561476612) (lf 9298140915524447191126) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 110016824868412175078228012) (lf 9002857859474782650376) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268778631) (lf 3211625) (lf 9002920938456868274236) (lf 10268778631)) (node (lf 58827026571307) (lf 85767007600668) (lf 58827026571307) (lf 58827026571307)) (node (lf 62127843434513) (lf 738671709124853780) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867093) (lf 8707691942095406694412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9346855575561) (lf 1116999920173121560) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685090981) (lf 136347495530540) (lf 12685090981) (lf 12685090981)) (node (lf 2039961) (lf 14094426194) (lf 2039961) (lf 2039961)) (node (lf 16846119099) (lf 8707709960891962720276) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159239) (lf 1116999922857476160) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 12885524544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443547845) (lf 1062964973599031378) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 108862791794726) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3178821) (lf 15838576720) (lf 1089541)) (node (lf 4362346521) (lf 83567984345112) (lf 4362346521) (lf 4362346521)) (node (lf 963883583311200390) (lf 860264503768612872) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 6051198665889813790732) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3178869) (lf 9002956971651933814852) (lf 10403029131)) (node (lf 33538124849165) (lf 9298023790048298139676) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605361361107) (lf 1062954525352886292) (lf 133605361361107) (lf 133605361361107)) (node (lf 9298276040563618513108) (lf 8707773006888699510796) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3422724115) (lf 1134996726765027356) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 136351119769646) (lf 1499191) (lf 1499191)) (node (lf 2072789) (lf 1062947375842844722) (lf 2072789) (lf 2072789)) (node (lf 16980599029) (lf 93469494558756) (lf 16980599029) (lf 16980599029))) (node (node (lf 10268893321) (lf 16644333688) (lf 10268893321) (lf 10268893321)) (node (lf 68723570860077) (lf 14227767372) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040911047) (lf 8559919828922833928200) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 107763548586026) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3408207) (lf 8707746006181656166450) (lf 11074117765)) (node (lf 1351813) (lf 837753098675372056) (lf 1351813) (lf 1351813)) (node (lf 120410416439435) (lf 945830694914506760) (lf 120410416439435) (lf 120410416439435)) (node (lf 13577380161132323242088) (lf 738667310071709708) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000833945388945089052676) (lf 3416479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384971407) (lf 9150566931048665137180) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416787) (lf 1044940127917113380) (lf 16443416787) (lf 16443416787)) (node (lf 66528440393833) (lf 7748380189865518874644) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 131952334995500) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 12214435894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 1062952873400983612) (lf 1925349) (lf 1925349)) (node (lf 974943) (lf 7305712384087305895972) (lf 974943) (lf 974943))) (node (node (lf 14698127515) (lf 963886881576763476) (lf 14698127515) (lf 14698127515)) (node (lf 16980091037) (lf 138552693194836) (lf 16980091037) (lf 16980091037)) (node (lf 16712016101) (lf 7453223270889304653832) (lf 16712016101) (lf 16712016101)) (node (lf 3260709) (lf 8707746001783609655338) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 882806687403638840) (lf 13355786375)) (node (lf 12416508041) (lf 136349643374616) (lf 12416508041) (lf 12416508041)) (node (lf 1695823) (lf 846753702135431180) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 103363488743436) (lf 7986896947) (lf 7986896947))) (node (node (lf 3154239499) (lf 13087408144) (lf 3154239499) (lf 3154239499)) (node (lf 16308986035) (lf 105558217064492) (lf 16308986035) (lf 16308986035)) (node (lf 12618104422856248573974) (lf 1044928579018416170) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712016057) (lf 108861583835156) (lf 16712016057) (lf 16712016057))) (node (node (lf 10537312389) (lf 13087719478) (lf 10537312389) (lf 10537312389)) (node (lf 16711622839) (lf 9150449853951027707962) (lf 16711622839) (lf 16711622839)) (node (lf 7852597349) (lf 1044943978019749958) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 945846087204864036) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 7822122127965194256400) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705601568) (lf 963886874261880908) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943787) (lf 108860778528776) (lf 16040943787) (lf 16040943787)) (node (lf 3408175) (lf 111063023042616) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 134153572876356) (lf 1204357)) (node (lf 86441664369572614215221262) (lf 138548129792016) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125908377182341) (lf 105013293342740) (lf 125908377182341) (lf 125908377182341)) (node (lf 1135039063399416036) (lf 9002893888271801679880) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 684626317392527492) (lf 3178861) (lf 9003074060844199149628) (lf 684626317392527492)) (node (lf 129205167055019) (lf 6863008536317934354460) (lf 129205167055019) (lf 129205167055019)) (node (lf 12396716465226540220432) (lf 860285395295158292) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13724918087124272316500) (lf 7305793435686459179020) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10035172900632860393480) (lf 878297595318222876) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443187365) (lf 1080983764853276716) (lf 16443187365) (lf 16443187365)) (node (lf 12765696389844702937114) (lf 15838576703) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 68727732019261) (lf 891794095449096212) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1253401) (lf 1597516) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 119859653066816) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892455) (lf 1062977062656868447) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 129753513033766) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 134154512400466) (lf 4630585349)) (node (lf 352291) (lf 6715398552731947221016) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 860277697908342792) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 7453151215494289850380) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 3342709) (lf 7748542346939895201862) (lf 13624270987)) (node (lf 11068532865973856059404) (lf 117658213859356) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8929206034056162730178) (lf 11006369828) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 1062926485121794060) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 105564055535660) (lf 5570256915) (lf 5570256915)) (node (lf 30239992635415) (lf 837769591349788726) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553096568988) (lf 909832140437930040) (lf 138553096568988) (lf 138553096568988)) (node (lf 16980549869) (lf 765702101975515172) (lf 16980549869) (lf 16980549869))) (node (node (lf 12416393353) (lf 113262784528460) (lf 12416393353) (lf 12416393353)) (node (lf 68723839311901) (lf 16643981388) (lf 68723839311901) (lf 68723839311901)) (node (lf 15503777959) (lf 81372987424776) (lf 15503777959) (lf 15503777959)) (node (lf 3440925) (lf 115460130095146) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3178833) (lf 945853783786258482) (lf 13221798021)) (node (lf 56628540203047) (lf 864774696439644184) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173196812426) (lf 1098983321566609416) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132188991568) (lf 9002749775282748817420) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 86321394720901) (lf 3359103) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 864791188308672556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916693) (lf 12819152934) (lf 14295916693) (lf 14295916693)) (node (lf 70926621024313) (lf 6567806583544469602324) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10182728842672787832836) (lf 878304193596047406) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558553) (lf 119858981978166) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925351) (lf 107764957970500) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 7305739405685070168100) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 981902379597906006) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 138552827412566) (lf 516155) (lf 516155)) (node (lf 7449976939) (lf 8707601867903835865096) (lf 7449976939) (lf 7449976939)) (node (lf 3211559) (lf 101167015591986) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 8707755016679445807160) (lf 13355901063)) (node (lf 15637880997) (lf 1080947480969445400) (lf 15637880997) (lf 15637880997)) (node (lf 100949364644900102929465358) (lf 891817738975625228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 9395896332) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 954870333050617872) (lf 5301985295) (lf 5301985295)) (node (lf 133603213598867) (lf 1116998268757737516) (lf 133603213598867) (lf 133603213598867)) (node (lf 16577650887) (lf 12819251250) (lf 16577650887) (lf 16577650887)) (node (lf 8389615723) (lf 127553281785876) (lf 8389615723) (lf 8389615723))) (node (node (lf 1677910023) (lf 963877534855512118) (lf 1677910023) (lf 1677910023)) (node (lf 16711688377) (lf 116560715481146) (lf 16711688377) (lf 16711688377)) (node (lf 7315693637) (lf 1098987173548294214) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 8560235096289913225252) (lf 3227907) (lf 3227907))) (node (node (lf 12684861595) (lf 9664036880) (lf 12684861595) (lf 12684861595)) (node (lf 12953567416) (lf 981902372551442508) (lf 12953567416) (lf 12953567416)) (node (lf 9224444023324234301610) (lf 129751499767816) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 129754720993336) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 129755660517446) (lf 1204359)) (node (lf 1237135) (lf 1116971880478769168) (lf 1237135) (lf 1237135)) (node (lf 1026937276495052932) (lf 105015709261880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 138554371817700) (lf 1062924286098538504) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 2885787659) (lf 3342701) (lf 7748542345840383574084) (lf 2885787659)) (node (lf 1053944578863022218) (lf 102265050841116) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 891794096455729172) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114419) (lf 8560172032700990390284) (lf 16712114419) (lf 16712114419))) (node (node (lf 10035389081661512712200) (lf 10940022812) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 16443220117) (lf 102266258800686) (lf 16443220117) (lf 16443220117)) (node (lf 16846119115) (lf 16375513183) (lf 16846119115) (lf 16846119115)) (node (lf 68727329366077) (lf 8707773011286746021908) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31337759285257) (lf 14228676692) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 927847081589702720) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 6051162634893771505672) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 8707745999584586399782) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3227975) (lf 7231970451485188653106) (lf 2483200005)) (node (lf 1400995) (lf 9150368770466037219352) (lf 1400995) (lf 1400995)) (node (lf 50032947060747) (lf 846751500964691976) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040911055) (lf 9002677717688710758412) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 1044946171204337738) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 138548935098396) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 882810541331480612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 9003056020057410568204) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 13086851116) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 9297996782744185028662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876645) (lf 1062954527768805432) (lf 876645) (lf 876645)) (node (lf 1139548161054703804) (lf 107763145932836) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3959644179) (lf 117660831105100) (lf 3959644179) (lf 3959644179)) (node (lf 11658900734477227884572) (lf 119860592590926) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 66528037642341) (lf 7231790284410349322248) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408159) (lf 6789203553321033809962) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3342673) (lf 8707809056576439468082) (lf 2617319431)) (node (lf 10847144912192639614982) (lf 9150449835259330035736) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535388921869) (lf 738667311078342668) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175186156) (lf 93467883945996) (lf 16175186156) (lf 16175186156))) (node (node (lf 85771571798154) (lf 3539327) (lf 85771571798154) (lf 85771571798154)) (node (lf 11289668611578869858322) (lf 1116992771199516716) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1745045) (lf 860290894329774122) (lf 1745045) (lf 1745045)) (node (lf 13872528070710259417144) (lf 765693305882492948) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10182981046451145187332) (lf 927848737299611694) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1405158271937331224) (lf 1116992771199696950) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1990891) (lf 1044942872669577284) (lf 1990891) (lf 1990891)) (node (lf 1958079) (lf 8707709969688055742500) (lf 1958079) (lf 1958079))) (node (node (lf 33537319477269) (lf 1135026965952036954) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564859) (lf 136355548954736) (lf 1564859) (lf 1564859)) (node (lf 8255266891) (lf 7231889363602151653384) (lf 8255266891) (lf 8255266891)) (node (lf 3162411) (lf 11946033202) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271621) (lf 3318163) (lf 9002956965054864048184) (lf 13745036271621)) (node (lf 127555698213028) (lf 7896134288639582126104) (lf 127555698213028) (lf 127555698213028)) (node (lf 131405532684431) (lf 945860934504169484) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 134149814779916) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892722831) (lf 89620398571544) (lf 13892722831) (lf 13892722831)) (node (lf 12416606357) (lf 14362001452) (lf 12416606357) (lf 12416606357)) (node (lf 1761493) (lf 13154902084) (lf 1761493) (lf 1761493)) (node (lf 16980599027) (lf 7453286327881157722132) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659603) (lf 864793393975787578) (lf 5838659603) (lf 5838659603)) (node (lf 12953526425) (lf 138550948364346) (lf 12953526425) (lf 12953526425)) (node (lf 6778560549) (lf 1062960575552520266) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 93469628776486) (lf 3326211) (lf 3326211))) (node (node (lf 12684861581) (lf 95667175669776) (lf 12684861581) (lf 12684861581)) (node (lf 614467) (lf 1080983764853276748) (lf 614467) (lf 614467)) (node (lf 68727060930637) (lf 7305712368694143107080) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326259) (lf 111063291478076) (lf 3326259) (lf 3326259)))))))
set_option maxRecDepth 524288 in
private def p33649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf841a8435387c20d4a25bc409096d0e8e1ef83a2873b0f7c1ce439b87be0e6a133c23d04cd0a7e11f829e897f102425f44b9881212e2219c40508650d2e1f0834a869f0f841a742f984820be2150c23f054110d6202843488631014218442d880a10b2217c405085d1156203845488af101c22b44bd881212f286ec40721b9477620291dca37308fc8dc513587c244d287dc05121f513a602a84e8a3e718e433051f1825e0b8c8c4815c8f5b23043d651ef8a3a08923dfc7bf042d47b60208412a3d705748cf841290e7220443948039182200a8f4c0710449479e34b91e58826478e41b88b49da704bc5564ecd9d9a3b4a8f0c7a51169477e30986150ad1477603c85b708693e7612087050dfe0be2767c105020200b2209c3fb082512ee20484ba9d9b3b3476784c91f393b3626384c31d99476e1f180fd2245476611583a923af06ec0f350ab8992131c85547bb905a1eea8eac1c50dfa127c28a50938e0a0e7220fc04b083d3e9e31a86330ad13e861f08187069522fe46088be955b0fec020815b233e104a25dc68509752a465758aad15460e9c5484ed39da63e9c2628fa09e233c4484984c521112dbe80b8efb098a40da25dc14b0975297e52f8a51074e28ca575cb6f15ee0ea4575439f87be0e7a8e9c21903711f9640f87e4a3a3050425e51cf8b6a16c43b042e384720b8a5b7c3ad07662dba8e6c2b51c89472e204814109754726382839ea38f102425d51c58b3a01842e280872387224c3c4c87f0f11470620285ab086146fe810902908e240c2889cea71d6211c475c509ba136429423890a887e70f741e583f28fdb444c3f651bd81d60b221d0c3df074146ee1ef8705074146e62fa80bd053d0b5e1f182d6a36f397c73782ab1cf946d62b885c4a3670b4c320c6410c7a15a2207c3fb081d46c611b809f052946be5058ab1018a2be28d6c571082546ae6f481151cd946a63b28724a34f00f48d151a5846e02ac14a51a38aee105241bc87f106d4686098803f098e44b4895815a8f4b21fc3d2519f90721e9e40f87a6a33b155c2ac8710a33716042d69176a33303fc242519787ba0fca8cac62b07b603ac163519381fa049a8c8c62b0c02194a8c7c76707d946361fd84670aee10428c5c5750e3e183a8c4c7f70f3d461e8bb87608dcf1b9c3b047f7918e1fda8c2d185214e15ec86551858aea15dc85451838ad21a7430b433d87b20cf28c0c785106145fe01b84109f8708dc11c8fc2a2fb02cc22941cf839e072c229517b832200b40e48224a2f323643f647b5919e1ed28bbc7010dfe15a28bac0fd0251038e2f6864481bf037c00a80e2a2e702cc22a50c1a05e11848114ea99d52429c8b6909c9d533aa423184611d6d3aa6860846d1d5145c62f8845508a20094383856887ef0f741fb516f837a145a8b6c46508c23a6a88dc109223545ae0598456a2d317a430d51678dfa07141c7516587be1c348b1c6330ec145861ef870f0ec1107602a841ca283152c8a0860ea2bf1324097815ca2bb15cc125515b8b4a019c2145159a1b6455e04291558f961e164648784a2a718e432f515183b214da8a7c2330f92092a8a5c46b2295453644c87cca29704548a4c64d092d451e018846b022a03428a2c73d0c39450e2a9854d0861450644b88c711050936119803b0566093289fc1fd0a6d44f62ed82ad0c1544ee1cb8224a27320cc44cc8b9113144de38f86988ef71dec4598698a26b1b240c9834e908b2114463882e849300f411b82a50afe0922899c57b0082132420a51318cb21d82897c4c702620572896c57d049944ae3e787a391461e8a894c17b0d6206a436f91278f5e220446151258c6e197a891c63905ad448640088d91175447e05880d8a23b174c308c6e50ec11836203911c8a7f184429f860ca23b17d405e8454a22f1c341ce510f8a8a170a003c007000a445a880c13d0276089287fc7f7118e22ba87ec5c50fab443c3ea47dd821a00d401991010fba3b0c3ee90fd21fd446e321848485ab0f8c16a51198c86122288bc66d05c5441e0c3836903711f7688b91068f031e043ee51178b26100c017841ca22b1f6c420c87f1081441e01b80331dda00bc0fd80e2a203440488350fd805e44123efd0fd0fbd444e46c88a49077231c42247718ee220ea888c83b221f231c44644e9880613a2886c8c70fbd442e41e884683130624112480f8f02203a884c5db0bb23f22433c77b10cd223e2ce84268eeb1dd444747fb8ef61fea41ec7751079441e01b8035006200cc0178e2f1c96441620184e30835440e20185930839440601b8031006600bc73884030b2638c4271841ea1ff00dc01a8f3ea1fb231c44b47d791921f5a274c58f09d143ee2018585083913a6274841e85a30f8c16850f989c6394e201841e8f331e6472585851ca543de46387d4a1eb100c20e50f38ff21f8645c87e08f33161c2c98e9e8c4322a43cc4191831a0644016461d8c42153c30e50f1831e062c01650ef830a060c01643f587ba0fd2876c0eb023943ae32f85810cc143a640888d911950fbe1ea83eea1cf0234048802ca1cb031408b50e39cbe0acc7dd50e19c8a3d2c1568f2ea1bf0acc73f50dd8396073c22b50db8466092286cc9c1093e26fa86bd0070c9a401286acfe50c9a3f8a869c07100ea0892210c0510841434615a82ab1cbd433e15582b11e5d) (ReplayFast.packedGroup 6 0x1c9a966c61d1cf948ae91581eca5734ae40f352cb808e025a964c18b06954b1e19e92c5900a1d4a961cecf05ad4b0608482d6a57f1adc19e52bda23646e48e648558f7a215295dc07b02394ae63dc8818a45306ec37d922903d1447e026911ea56f235439252b5837a1452959c77511054ac613082d305a21d6c10f8350a39b04248e652af8b8a4ab63ba8830a4fb0f7c93e52ab843604a2954c04b08354a9e3d6882507e14a962fa8484a547088c24252a18f6a07a294fc1d5073d4a76860900ea4cf499c23b529b87de4a660f492978f7220a294ac0ed02354a4e9258412a52340bc1588f44a4db17fc936528f81ae45ea930c1bb24c14a360e481cb005949861d89260a5170e9c92b46218c421f02427c877109d4a264528652a50f1e4444f52858ece0ed492b52838d821d82940c43924ff18bc23b527d8e120e7c93dc67f0ec149e631782c6a4ef171493ac7750f9549ce01e80d2a4e31c341d0526f8ede1f2486d526d81d618ac3ce526b83760ea40f45269876e1d9c1f75267a3ce046a932c0eb0235498e0dd92618df60e4292fc5eb0535495631c80fd0cc24954094525d8ece496e1f7872724b32284411525784620324918525584e6448a929c28b072146560629194a4a3014420d524f85a20b5c31e829ea49b0834918524b8fa620e28cac0eb0516046c8ca9249a2f21e4a923c0952472491610f81b8a4871bf421c8516a4830fb48ff81a8a47f43c41a8523d8e1e148a1bfc37f07ed48ee35b818109dd48e604a8122a46f061c1a7523581d648c2919c04d01b548c61f7920d02350bde38482f6a45f03ec09442f783a20bdc1d1522d8c5648444568652a4571edc3d681a4a4531c9c46ac7bb11a939a61598e68a44f071437e8390a44b071428b5223830e0d42910c58b0831487e90683eea43b05ec0d4521b8b6e10ca90cc21b0249485e37c8516a42b15e4159824d229a183a909c6fb225a18ac14591fd914a45e440891fd058d195e0aa81e68ca3195c3a28650a42308ac907c76d07dd48363cd8828a41703f416a51d581fa4752904c8a30ca9481e022920581660382901c4671ce148063a083ee915b20ac45651ff8f5e20a28fec20d072147ee24f8514a3cf21343c951d58c720b528e6c64305a946f631782c8a367187c32e51ad8b0a10628d3c8671069468e4508726a34320dc3e147e58fca1f128cdc06900d608928c8c217110d1e7608d86530f3a22b28c7c637090d460e2bd91e6a2ff18dc32d48b38df222ca8b8c6370cc145be79f857b1e9945b62618eec9bb336d42638dd8a2c718e4169514f8af6453a8afc589230545761f191b2a25b1d948c850e58afa44da46fc22921c9237629c91d491b711b48d348d9806e46b2380c70122c5235e15891cc919f0f6c8de48cd847a466a464c3d5231d231e11991a091830fec8d148b987f645fa459c53922dd223e1fe888e915300fc89648a784664572440c45d22d921fe203917090f701048af42df84720b7a122c23304890fc61ea83f0858f0f6c1634291846e0a4214ac23705290a4e11b829288970ffc225482d846243b2211c3fd084510a61fe8428867f0f6419f425f846a097a12dc23504b5097611a825c85930f6c16442c387b60b0a223c3ff088d0cee1ec833a858b0f6c162424b8466092a123c233048d0b9611c82e485c308e417043ed87aa0fb21f5c3d507d50fa61ea83e888230fec208440d87f6103220ac3fb082912a620084a8884b0ff4212442787fa109a252c401094912b620084ac894f100425345178a72145a23bc53d08ed1ef641687bc905720b44154805905a20123fac82d0fe91e76416879c842f220410b47b991021ee2429c88110a5207e440887a8f3722043cd47af91021eba008c81f00211f4e40f87d28f23207c3c8478b903e1e2a3ffc81f0ffd1df643f877c90bb21fc42e478f90fe1e3a451c8a9114d214645488508fe322a43f847eb91521faa437c8c110dd228646788cc90ef233c43b4813919e204a3f4c8cf0fd1221646c88848eff23643bf487591b221d2435c8d910d5213646c884c90232364408480191b220020e3c8a3038d222e45188b2903b228c40e480b9146202a42dc8b910b5212645c88488f1b22e43c64631919218c242cc8c910b1202646488088f8f231c3e3476f918e1dba430c8c710c11d4e46f87529113236c3a9488791ba1d4a442c8d70ea518c645086308a97221c2a54883910a152a3e3c8830a951f16445854a8f8722242a542178f8a085a3e0c7c3042d1ef63e382168f631f0410b477f8f7a085a0e3c7b1038d00463bf80108efb1df400847798ef200423bbc77700211dce3b980108edf1dbc008438d87ae0e321c7c3d7071d0e461eb83908a2b14e428a44ed8a7613b2277c53b09dd11161ff844488930ffc224444387fe110a255c4010955424e1ef9092883f100c20f4421880610828e4c3df2391474620491d0a3f30dd41f951a58bc646920e7c407039d45f6203917ca2d7101c8b5513387f644ca126c5790499459e1eb9166a2e7101c8b9515b87fa456a20ec4030839448e1f19122a3ef014487a50f98b0a43e288bc3df222d441602a910485a70f8c16942d987c60b6214cc23f05310a7611f829c853708fc14d51f5880e108220dc40308351066201841888b3101c22c4453880e114a228c40708a10d361f0834c86a3)) (q (ReplayFast.packedGroup 6 0x104c2088427098611bc21d8d8f1afe14649cf45fb9a2617ec65c4d878daa2f7a65ac4a1196a333c694804326e6361c6c54cb587f64e8c65a8cc31a4235cc119804326e635ac33584c304961f243e887cf106e222c46c88c10d324f642fe87c6996b33dc9b98cb519a2363c0218d8789863326949824a996b4dcc2ce83fb07be0f841f185fb199619ac2618cc904ce155c2ac82f9004604fc1508c8d196a010411b85db2342104a664c3fb07be0f841f18059003a007c03682f9186e157c46c82a1105e32d411b93b88bf7010c119859d07f6092c8a787d10f9620dc3ba841308224d0c2e1868d0bf61f1a250d3a307be0f84664938b19ee128400f806d05f219ec6b38d7718ae33546cd80371b0e092a250ccf7094233fa933c061033e021a250c3df07c20f8c133855905f204fc9b993a3279e12846618d6b24ce32729e7ccd11b1e32bc933c043114e131494944a187be0f841f182670ab20be401185970aae32e41fd82330086229c3e487d10f96361c3b888370eea4f3c9ea84130822170c68285fb08aa499c3e3846f0942108a9c5cd5d199e36646ca8d2900864dcc1868d8b060e32a46a484c505624e2a664ccc91a254f5e05882a09993332465c8cff1a324f5c68293c927b6176c66c53dba7ae34149ed86650ce6499e9e4804307c20f8c9ee8c3b189a0a9c86d87d1106e1044209846d0982499c61753dd80860f841f1806d04ce155c9e790db0fa220dc687841108da4e1c63253db80860fec9ec823927861f129ebc43727ae4f529ecd3a307c20f8c2cb859d04ce01b462253d78eb20f7c3af83e107c64f3c2ab85f704ce007414c53d588c24f4e02190db27a31f4441b8410a79f0f7c1f182a705363362664ccc91aaf4e8c6814cc98ebe355c65f8cd10cb6332432684671769499e28c80b3097a115c00f855704cd361e01b87d1106e22e48c6846d08c2499a6abc59d00c200d46c388a70f921f443e587710f121dd444780850b86123c6ab4d87a79a361c45c53cd806a4f126c3c0351b0e119c2368461114e499e2ce80610f921f443e587710f121dd44478087010a170c11680ed0c92499a6c3c03500c24f2c3b8888f114e1f443c48085091a361a9e5c0350f92229a9e4c3df07c64f1e2fa80bd05414f1641c93c38fa6229a9e0c035114d4ee62ce83fd27714efe22e860aa77b335c9d383e307c2153413380132777136c20d53b98ee21f1c44785e30bb611bc22a8d7ea76f49d42e153b58bc6111a9d9ca7917472e8c5af53b186461cec3574ba386ae0d6c5d153af822a342a9d6c57324ee229a8aad155010d4eae29e80f7042d4ea641e8772a74f136c20c53a58efa1f429d1c3e107c64e862db807904cd4d3601f819f26994e7e1f083e3273b1144229939b8aae007413353998bd245aa9cbc097272b007406d5393a52e079a9c8c1fb01c14e3e05087d10f1e034a9c6c37b04fd4e2e94990daa713167421153878a3245aa9c2c11501094e0e278938180de10ca9bfc58f08314df639e937b83fe0f429b5c1ff07be0f7439d83d0963707649b54ae387622b8a51dc3e107c60f7458d835b14754de60cf9364a6ef1bac9bac6790d5d4dce1ef83e126e3052c34282f8a6df17a430b536d8b0a4cf29b5c71307a14da62c28420a1f3015487c4bab8006001414a90f305c92d265d5835b16914d9e3fa8752a6cb0f7c1f183dd149628ec1458a2aa6c70f7c1f1934ea6c3067c8e2535f80ae4d762c98e52a6b70f841ee8adf95ee0d5c56f535987be0f8c92f53578cda04bc9aa82e30ffa1fdc3d288af02b60d7434b535586b20d5c9a9c15b23c21a5a9a8c3830bb646c29a7c0b105314d360ad912b114d4d2e2ce934980c210a29a3c03f02b64d16895824aa68716748da51cb89e2472a9a0c4f10b5610ca99fc673027212a220fc58f09c2107a99ec04b21e94cee3368696a67319e48e853378c56194a99ac3d70df62212999c80110414cc63b69231846248c2997d24b21b512d62ac843109694cb611f823d05a512d625a84fca657174432e527b8d0649ea994c6fb0e4d4c9e01f8244a64b031c11481e8a647163c8fb53218ede1e7c0ad531f8bd6185a93fc0f724fd4c763ad865c89df1ac40bd84eea63700d42be9319810e45541255317a302103a98ac0f901f600b2906c8df241a0fc2989c1bb0df60e3a988c6b703020cfa987c3b90516498a986c17b0d6213b2985c7d30f894c2616d868906554c1e1bb83f6a4530ec49145305a1e200b4174834ea60702c4070530186b605e4359833ea5ff39ec1598f48a5fb39b41598f3aa5f7064c27e50df9e9a437c81e52f98d621b6a0a2c149028a0892545c171040129ee97c8a8b0c0629ea97cc6050c0229da97bc37307ed4bd61e583f4a5e7004c00e80e0a5e307341e28200a3531be48d4525b8ece1be492d52ef87be073411252ed839a0e82975c50b1ca54a9614e863b25494ba63218109090d4b9e1528cb8a5cb3cf473782a51f594afe0c092bea5c70e9c1459226a5bf0e4496f83eea5c30e4496fc81310454b7605892daa55f4abc20852db8bd60a723f3c62b074e0a2c15b87e70fd645e441382c7040e483a96cc29d016a4b5e0588126a5ab0a2c1d382b70fce1fac8bc8827058e1d141f7526d84521d94063926ca513221494446218c42046a969c04501b14b4602f825ea583190c96052cf8df2) (ReplayFast.packedGroup 6 0x182a661c061198534862ce8ce38c9a170a66bc2a719b133560428ccba386170a661c471084d2eae1c18baa98f731849e48c7a997b16742e14ca980da4f7a61bd10b088d30be33c91c6984b160c2708e528783197c2e9428fa7a2092a099ccd7277a04cc1368273051e30946178cff0782010c01b8c36878309b465c857f07c20f8c2d68267003e007402c801304e6092c3e887cf0f1220dc40e8c3d1a3a0c340438085082633dc0cb810d098205cc18f86eb19fa32a465e80c107822d6e1ab835d16b532f69d78c6499530abc06e8c64993b07e40704c8d96820d6c5cd43c183b213041dd83c107061c4c64681fb18c132362c183e107c616b4133801d07be0a842af8c518dd61aba617cc25051e30bc67f4c4d8dd6174a625c13118a130be1f083e304e609c42d68267003e01641368c2f192a010c2bf824b0fa220dc20984c1098a3144626819f189531461ef83e126e60be433d8d92989b010c2bf824b0fa21e2426284c1010e312e6268323065230ce2c1873b26ed30be139827104da4e8c6618c37191a335401b819f0b0632d43c387a3185e056c26084c519961bac9b98679276130be0978131197a4dcc6654c25851e0f841f185ad04ce0164138827304da4e8c6128cff0af630bc6618c37191a00dc0cf84c9196a46042094c2f8af61a24021824b0fa220dc6198c2f033e104c2618ca526e60ca2619c57b0086092c3e88789010e30be61984c9185d30966128cfe985f15ec6648c36984b0f841f185ad04ce007c00e8059002609c4139826d184a30ba622c037188930be6178cb8988b104c8c08084985f15ec6644c258d1213042619391184a07f419293731a1d30960b98197197215ec021824b0fa220dc98d8411185e11a4625428f84e233e2099d3bd19ae0a3c0994871899e471a3f2c5e30fca4692346c037107220c43c58775010e0d6c8da428f9a261a3467f826919f24e8c4388269184a21441474c438cda4aca590c35b06ba2b5a147c03707f60f7c3ae83e31a0633642ce8cb5046e067c64a83210de2347436a8309063646d49ad8cf719fa1dd4336838311060a3c5904c2584d630f2438c26b10e200dc61e4871a7460944134887119f209a43c588950f061fdc428826b0442355c9a1831d06420c2c0dc8cd9187a325467e8cf7033e0e0c097936506b20b7a438c78b1072104420983df0eba0f74378887119f230946bb86d50992327418d81fb1522350a612c78b19f222549a186d51a3921c644a8cf9184a11b423188711a0616749a185c30daa191c8b48d8290e3366c4388d72984b31dc64588718daa4d0a428c3df07c20f8c14d939b05311a363468d5d0af615dc6cc8d95062e21449ac8cec90a31a346ae857b1b324e8c6b7826b18a200dc2a08d3d18a20c2c18e83211a5235246548383033e04bc17287fd0d5b1e2465a468d8ae233fa099d3bd0266128625085730ae232fa250cd5d0afe333a099cd1319ae4ef465c84a10eba04cc366837b0de216243528c430086092c6c587cb0eea1a3403d82868d1b4e8c1f083e327b231142e0806d0c8e099c0bfc5570c2d04ce66b93bd197208cc250817f1aa20fec021824b0f921f443e587710fee1e2441b87750d5a22e446c84c10992130c69a8d39236a170c36786d30d1a1f1c312813300c232d42138429010a122c21d80ed261a11dc2f0c85110e104ce1aa8cd727460f4c6129359193a338c17f83110bc234846a187530706201417282e102660cfa69cd3a30b3a340a69ac68927460f841f18d350b2e16741338c9d1ad6004c02c801f26364dcc0cb832503fa05ca69ad1b50b861b5469a8061084e122c69c46ad894232e4021824b0f961dd41f083e327b230f403682670a9a155c35685c29aa34ef467f46ad8c8e186a0bfccd7277a32e4250817f09821ab4664c0431991315e3e9824a8d5b4ef46b385890d5a310e66b93a3277a35442ce8c430f961dd42e186470c39310e1f083e3049600d49cf8c4282ff335c9de8cb9094205fc44a87d30496091c021803f1ace32649ac831f19c20a8c6a0417f99ae4ef49d1817f1aa216742e18cd7277a12846b3864714771cdc108443d82721dba108c5890d5e157c30b417f99ae4ef465c84a12746010c12587d1106e104c0bf8d7704224f3c64e42118b1213146b58679279505fe66b93bd1972010c250824b0fa220dc20884130f921dc41fd823307c20f8c2ce8d8b0b86191c51d84c527ca0d54137817f00b201841338c570a9a155c39b861682ff1da421384290c52122c35892f9118621cc42984ed042205fc23b843d0ef94f963238cd7277a4f942504a3b99ae4ef42508cb91b161674021824b0fa21e243e487710bf228ec64a93e704de0c6462b53e78c8e4f961f083e3050e01b413393e38a9a4f862ab861aa7bf011c0d9809694771da40308cb5010a109c2148197045a123c31493db27be0d7451d53df82f64be49eed12703494f6e99b87ed119d4f562f49172a79f16241f083e306321cdc357855904ce01b414353cd8b124f2e39b86aea773222c34b539f80da099c9c5c5570c3d4c6628c84b69da713247694d8b80864e2c1254cb580c2021a629c03f033e4c62250c4a119fd17ee93a85c08943128465a8d571a2617ec66880431b16314c1378d3f04961b549c5c7cb0eea4d0a6c5c0430b3a19b411c83fb00c24f2c9e687710f8e))) (q (q (ReplayFast.packedGroup 6 0x305c6488caf19660a9c2ed866d21b619bc3e487cf0f8e222c2d185a10d321a5c38a8719110a22ec36f40a586264d8c1aa857f0086130405285fd19ea366c15390db0fa220dc20a84671b1117f668c9363074a15fc02181330bfa335c86d45fd8cda04bc1fd82350f921f443e787f70f4a20dc445887b082a1a642fe87c70b3e19c438e40a58afe010c2608133046a307466d8d2d1a6219bc15388a9014a132c6934135826a33fa549c57d0cda092c17182918fee1f2209ac135197212841488c6494a31dfc41042918522325426481ff07be0f741e8873b1a391f16115929a85230a445c5471d8cda0b8c17286990d2e0cc419c92630e321b7c45f8814852333dc2bf80431a8632541d2871d0522347238ec57f008604cc12586718cda04bc3e487d10f9e1fdc3d2888b05c60b9443d815b0d321a5c19883390712089c3b181e90dbe22fc3db466f8afe3522148c29102660f7c1ee866f0e3a1f1419883130ce234fa3e2c3df07c20f8c59c8b1d05162b7238ec3df07ba34b4338c73926f519be2bf8043054e35021ddd32f08290a46148857f0086348c650812f077635fc15390db0fa220dc20a84671af10eee2bf804307be0f7439c83d103b20ef2148c291077634621ded34502b90eee39c83ba85230a9c1488c9705ba1f2443081ff0e7614dc2898519194a095609c825485bb15fc02190da85230a9c2bf804321b61f243e88861106e105423381ff0e7614dc28985191b0a04c469282558ce612aa09accfd1972128410e829118e631a462c8201008615fc09782bf21b61f243e887cf0f9a1f4c3fb87a5106e2264191832b04aa0b943328135190e1bb49e641358fee443460a81351ace31ea12ac12f07f60f841f183dd0706318463d82dd02ba131463f86790dda4f34643825707562a4c12a8a9885bb0e0c63d8c61025e0fec1f083e307ba0ec41d48257190e1cdc5a68b2504ab0b7412a425788c217643074255826608d41ef83e304ae09543e2876f0baa026415042bf85460ac46309359190d0a4665c84a114a233fa09ac81d06aa04bc09983d30706176c1de82e505be0a4414a871d0e2e19bc19b82bf057a029c4438ceb042e089c09a43bd825e04cc1e983830bb60a4414a82e5077a0efc16f8609057e0af4053866f0ce21db40ef833723212946191832b19ee1a245b58a511929309e00682e4877716240e3c5e90c3d04d61c1881d077608bc3b383f11052208410b8885026a029c37c81c694a3010c2bf8d590f961dd43e688990f9e20743e887a50f921fdc886868906aa04cc1ef83d3025e131467282a307060b7c8d282e5066e0ce42a485470cca0a4414a82bd014e339c3768a510d5e160c613871d19d605541dd822f07e2209441488bf042e1b6c2e28c2a99d70f7c1ee8157076e0de45254c27877e05541bc8a5294a30d54389860f077e119c0aa81df184e2942673cceb0dda339c3574ceb8a9e16246bf93871b1d339e1aa8713077e05540ef8a510e6e30b2672c4c5008615fc6ac87cd11321f4441b8d6326c613142bf8ceb0cf21bb46b586af0e261cdc6788ce50c1e119c6734ce58baa17649c38ce49ad715fc021854f0b124e1c6788ce51acf11842084d6385624d8c6788ceb0b1219e439b86ed0d5d356686d82a317152dae64a8b6b17174d8c66c4b6b825e0d542bf804302660f7c1f083dd05460e0c86d8b3916d61f4419c87a502ba0dec0ef8d3d1715350686d84610fa220dc20a4d3d8ed61b6c1f88ced90562312670c2e519bf1ffc3e2481b8fee206a528c13307be0f4c1ee8337042e20a41bc8a4b14a233763b583f099a3479434c4ccf8a9e157c3574cbf8f0220e264cc5ab2705145e2a382e28943128428b8cb898a307640704aeb8b3e468228bcc5106062bac184851726e633fc64a8d0f19fa35cc45a88372266119c6854c5186163472625c19f15592bae1858d1d19fe346428b8aeb18c930ee36a8a9095d74d64344937307be1d741ee830906060bf46258c9119d6337466f8041099204c4628912f02b6067c61d82790de233b436a8aea98a304c433584c90f3e1e8c4308835095644cc289939919ca116c6734c4b99f233f41fd868907be1d741ee8c951a1e0104264866b0262312c13c86f11a261b54575869723c20572625cc95026608d411083e107c606e461e805f033e056c9b2879f26aa1dbc513828d146d145e28b857b19fd145e2508c4b1a3a15c42bb856b0cf60c2c667851719a1312e65f830b1acd12869b982431ad615042b584a10afe15f42bc8c731ab2359c6b18307061a19ec69e8d411932338401f8c4b05464c9c3e487d110c21e949ad84c10e6e31429adc4a902b613ac0cb86eb2567137428851698bb6182a89bc043049544a6011801701b9442e00e80dc9b3301149cb4d95882a44e43054d6b9ad6325467f93731992364e2628d0e989704b46254d83804603826bbc55f0aa21cf430f45178e6e1bac26e86ae814b19ac2638131080204cc11a83d30f921f443e788610f4a222c25484ab225e056c34b86990d6205ec37c81bd044e1d8c36f91291186017c40f82170ede029428b4d73898e19ac89b4d6b9ad633fa6b7cc57116d35ae18693731992357668e84c31a1d355e2ff879c9aa31b5434b4d498086350e94988a69a7b0f7c1f185eb27ad34e62ce80610b86021424784269a6b1f4c1234d29a29a) (ReplayFast.packedGroup 6 0x40ec2b582b321b61f443c7885d098e153c068845508de04dc818846b229103460688137822a40c2068d02901421194068400d801a3bda04ec401026e02743b7400d801a36da0bec1b1044900362a8854f0ad61534718817d067600347648f210566115486d846f0fa221748a58f26801b153c2b5854d1d863bc415990db0fa21e3c3e488610ee219ac22b84550a2611bc648800d0012002c8a384ad09d610cc78b400d8566436c3e4877108de324428987d10f122184335800d095a13ac21993851e2d003600682b321b61f443c791471de50cee7958ec71e3e19ac9e0845708aa1f243e8851308de1dc4430878919223c6421984eb1e4a12b408a800b010905f605088c71e563b1c33593c10f921fdc5c585450bba177c2f18ee502fa3c1409c82e507020a7a0becf2b1d8e4f043e587750f9e222c3e490f7046619ac6588cad08020b6c19d805f18ee1dbc197817d05f20e4c19683550b8a1b4c36792c686773cac7688c570b8a3b4416d8cb1195a1b5436986cf0d1e3c2c3a98341100a0cec17d8f0f055e2b8262bcf2b0e261a4c36a8f0b06823e7417d873e97174f043e4883b046619ac05084010f8e167478c843108de2e2c2234b25a58a0cfa463cec308ca176405082b321b61f243e887cd10761e3c44c844901a6183c2898c6a8f03176432693be887f16f434942558a9e15ac2a6802f002a004c200843f0f0209544638e3d1c5e38fc119866b114e1f243b8883b10c22c9471b85d90f8e167471a8431086611bc27584a9001a111c22e8e38964b115c22a851308de129464884eb086638d2463c54f0ad615342008b251e563b1c3358233118e3c640308baf18ae1e0c3e480850192436a62bc59d0ee21f1c648843b08de115478f48c78cd610cc27588a718ae1f2478f8861118e115a62bcbaf1717117c7924b258a9e15ac2a68b251d8a2c947938b8b18b23bc25c5c66b0566436c3e488610ee22c9422b84550a2611bc25584a5001613ac219888f1e2d2ce605085d91671231e28984a484ab153c2b58dc51b6a371c6ce82b30cd609343e487d10f9e21843c7888b0d321a5c87287130daa36f46dd82fb1b72095428984570a6e37040ec80a108ca034a3c0c54f0ad615340178017002a004c62b8781118e367c6eb8b251ba1231e3358131080208cc4638db1171612a425584eb0a2610cc22b8da91b5616742ec854b11161e8c34c912f18d71c4c8a84b8ba78621a2463c2331716231c33581310956144c22b8e1b175e117c70f47818aa215ac2a68c6b0f0132462ce8061084d321e2ce8cc2990735cc0f088b50f4a44ba63fc5db055a46c2635cc6b116a1e946414c6b8a9a15ac635866b0a9e1a5c3668c7f10d21e9c641d12f175e032c57e4c7f8cd604c425484ab09d6144c21984570a22065c0ad87a10f0a31fc65a8f6898ff2ebc65a84651ecd31ae335813118fd1e06335813118d61e0463fc24b18f71f243e887cf10c21e944458b4c8f0339543c0866b116e1a5c6b986d51c920bec72347819caa19ac09887a70f0244bc0ad81d9033e391c63d82f905f639246b988af10c212ac28985370e0a1cfa63dc32f0682390463bc59f25a131ae335813118d6056c3cf87a10f4621843c287cf0952229c2758433196a3932635c19d033e06640cb866b02620ca4195837b06e60d9c1d28511179a2e4c5a984eb0da61b3c1f684a9104a20a443488030f721e9c3ff833d225e49ac1724c578ad600bc62b8c6b1b6531b62ce85c498d704c472b934d1d223b0412587c90fa21f2c43087a50eea056c0cb837b0a2213ac2548c619d72151c6714c57826215ac2a68c571efa38b49a6908118c241847be8afd05f60abc84b4c61826200bc009867304961f243e887cb0ee221843c48775095213ac21990bb1a72432a62cc465175d315e5928f7505662bf259cc465088d1e662ff8bca887f2ce421f90cd1d7e2c94864443f8a9e15ac2a6802f002a004c21f8f791c523af41198799171721a43d387d3225e22a40658bae8f3319ac098802f002a004c25484ab09d6144c21984572172431c03080a118b110fe33581310a9e15ac2a68b8b0f3236bc62b8c5918c212ac28984571d5a10fc5d74c61846621a443087d3115e22a434c8605175d315e09880611d4a10cc27584a918ae21a262cc2330cd604c4200876f00221e7c4578869169b056c34b84a9032e2d325c5c8c7164a3dc25b5c7a702b5231e335813104660acc46388a9032e1f243e78861111612a434b8b4d89d61b342884b399e5238ec7918b2588d62eba58ec46d08211c76355873e89cf1b2497d429182720b9414890da826b04d463442bf8522092a09ac135063e31b209ac319057e010c2bf90db0f9244343fb84e7026a318463d883b21ee04cc63583310e3a0b8c2a386650ce6097c63f8067239631da38ec23f02660034005813904be31fc2a285970b3e102433c91d11906144c2c184490ad211842f58c86826b04cc1c1813506620c6463546718a32474209ac2e105be15240068294814b128409a80a509ba0caa337c88b0b470b9443d83b10d31029667f81351972128405283290afe010c9b585a28bfb15fc89b45a3826631a462c8c6b025e0cc412587c90fee0b8c33984cf18fd02966328cb919fe04d425080a507a70f7c1ee937c814b4d8c1aa857f00860fec2608133046a0f4c18980a5192e)) (q (ReplayFast.packedGroup 6 0x4b161ec86b7258a4c429e8c49f09d92d8e1ae835716c54f3e1d99240a7970d9c19653c9a32614cc91580e0a78709841b3827ea77f0b9c635433d82f20cf29dec08527631e143b953af86f60a1a967c8c924b24b3a1cbc39704494eb62ce93aca757010c20a51c380c2470c65e53a397320d5c5ac539f8d660d6c36f4147828e08929cdc0ff015e02cc726929b09054e5e1d2873ea72b1184460539183aa074425e51278352449c36d538b83260d429c2c4cd08354df600f8096a6f71a3c3705377806a010c6ef425d8b4a097238ec877104507b60a284bc83d707ac10181ec840b0b6c95f41ab8eae1c720d3c1ab040a069a9b5c31307ed082e10581e6a6c30f241fa535b89920eea082c431020a0b429aaca63171e0d745db521b8a9e15348c9921aa6a32e645ac835714d94d360e890e6a4831dac92053459c6a02c499cc3c501c1486e90d8126a48308bc920526d815e49b2999c0b301b94cbe0258096a64f01ac27e53138c02180c5dc530186ce099a97dc1d507454b1e5f08605176946068c0808aa55b017c8d0522b820248aa921c76b045e490a1cbc21b072e0b4294dc07709f210ca940c6b302f2464293cc013272932fe65f8f66a4db07cc06c526b88c222e2934c6f91109499e58385ff15f1373e2308dcea4cb136c9285263815e07cc070514b802a452a926cb0506ba2bb2921d30126660fb2513c359144d48d63ad86a70b9e1bc21cbc3970172493a916c3ed19eb33d4412522b81620b428f0d1e1043e048a90dc0ff0c89470e8e18084a427089c915520d83fe037a904c26118c147862a7854d0ebe48640918e4d01fa19128e5c6b30dbd468601b91a0a36301bc8e051a1810a463e8c088b8a31303f41685151816203728a5c01d012d45261d092ed03a6038289bc06f0861447e336812f05c9315e62b8410a1cb0bf41cf50c9825e387a85dc01d053907260e4814c852319cc1484c4b8ae2312a85cc23124191f961ff87e49aa315bc6a84135894204d2671c56d19c5320e2ba8c82994b118465250978c564f6a6c5c5711b15420697f9038a0c312449364fa38eda48b27bec3af24253dc611892349d0b169c74243bb8afe0eea7b4c03f04953d9e2b891ec971708cc5c54d218ada348212bc57704ad3cae1ed93aa9e530aac9a84f2781ee4a02792c1c524853c8e11892649dcb15fc7724293855a0a4a72ac18f1ca93c7e1d99210867700d419d4c61830e318278cc3b126253c5e26891ca9e1f08ac93448db87f6236a46cc3fb11b122a611988a889b3136499c4f0b81fe463a782c37307a13b9602184109da3086c0934ec98b3a167c7d14ec78ae222e2762c05124093b060fd81ff06590a4e04f85db05253afe28c8456819b0ffc05080cd0edd3af692782989d4f169c2d48760867b1acc19e4ea584fa161c1424e91816202b416a44b58eb61d5c3438fa6831b007c0c684b49d0b17942c085689cd716bc2184e5780e6089272ac26306a131ce07d8224826b04d46394e4d81fe0892720c22f034938fe11e84050b6e45da71ec661050218d41334e3b8c7615a271cc67b0d5d38de05d852108ad38d6058829e9c5f08ac9354be988ba11c45f44e298ade1b549b04e1f8cda0b8a6ecc1f9223d37461d28200877b00fc1de4dc5a33e0572435c86b1175370601992669b7b131c34b4dbb8082104c41787f7025e0b8c9808aac9b6b00fc0ad4daf906622643034da98b2647da6cec55f0aa2187a6cdc0b1053936563c588429b1f22346c4c77122b5361695691b49ab30abc6ac4d7f88e2350a6bcc67306620b8a6b5c5eb053d359e20084c311b1215642a84769ac700f40698791107210426acc5731a9300ec86d4d4380ce169421347b190de1ec23bdc77b106935062a6938a9a7f162c8fb4d31825e056a696c57b1559349e2c5841c9a4b162c9d34b6b96d620e2691c057220503d61e7873e81e303c407a876e99eb22fc36f43bb80860eea678c15b19d7478434c4ce7869e0d441758ce584ca15a23c6c0f724f11dde3c6877699b748244134a8b95162a4266bc141097119be336812f082620bc41c88350fee1e9c3374cc38bd21142659c06f085d32be24880c704521d941db924d253532b638781d5074132962ec8ca18aee365264bc23d047609fa63fc079243531ae1e391c898c30db41a84c59a3120b9262bd2ad0b8521c60a2887084bb019c12e4b8b856622a2570c2a51bc5231e17290f318fd21761c991b8900b1cf43624781801a1062362c5eb0c3d17762f5861a882f1b142b4433b8ae6436a15fc5e908a903462fa8456801b0144025805700aa00bc00b80150026102c2a6856b0a9e163c2c584170b0a095400684c7207603447168dd91b660acc12687cd11320afc2a48e2108d6193430542bf849a1f2c3ba87cd11321f2443082b3026238843c08e1d08ae144c25684eb0866348470c40d18026005400b802f001a131c81d80d11d82131c2b58e570a9e0afc86d87cb0eea153463082bf21b61f243b887d10f121f2c3ba833b1d4e10cc27587cd1132218409884ad0a26115c75887811d710cee69c8eb8857f04c415382b11cd63a5414f838107260afc74240d18026005400b802f001a131c0688f4c826f04540958a0a81a3004c00a8017005e00340688136857f19cc15f82e4826f131c81e40cd80fa0332068c013002a005c017800d098e) (q (ReplayFast.packedGroup 6 0x4a4095824f0a66518a25ac533028618dc31a9483226e185499e809100f61964a65943d25ee17943ad852f0e7a1cdc293851108a2504c25a87aba86a51a225ac52f0a22149c31b875701825074070946d2292008c012947b02ea13d425a82db100230ec8b68acf154e2bb45c98b9b14aa2d945b786d50f552b3ea688acf14ce2f341ae93cea9a32af45118a8d153e0d741d39240a2db404c81d9033204a4074261845b08e22f9261dd001206240b461d8ff090030b6c1aa82fd10022a9c5768b9b14aa2d943d5c3ad0f55200640093cf159f2dbc5678ef5a2da3bd29e7cafd14ce4f3c5e64acf96de05542638acf2005200655e8a2315361dac1178800a907050c32c94cd287e04ac127947b01c1486e2c0861a82871794a68861b079e48b43af855504a2520c355921b01fe03540fa81fb025208948738143065553462f2861b04a21604a6680912906153498854cf85160b12988c75f2622529aa66c281050e04ac1b392f328fd532e3ad837b298153261e382ef2881531e43787b6a98b1db432754c38eb6530635286f0a97f1db432794bb915a483a673c367285a339a672c367285a064c9c5940f19c951068499441239152dea5d9453837251eca29549995722a7c54a92e315192b3e1d983a914512b26117822b1445235646a87269547207c3dc949915922a8c5628f25159d52665c681e892f71d5ca4394910e7d243e4bd890e99db118c83c46dd99da1b72033c06704bd43a68749260a877061c0d7943a900305e40d486b30f521ebc40088c3067a1b6c16d8689296e0caa8f4c75f293247a413353ef84fe01149f754bd829612f2a5dc187293152e60b481b8a96f14bc0b94b638d660d645b154b5808a025aa59c019004a036aa58c2eb0d0d52be2988510a7f71d5c3ad93faa8270d9ca0954ad94960d645204903920a0d64481498f84562d8a4bdc98f06ae25eaa55c5890c2d52a635082eb0649051e0a1814694a303dc528534d83a64d32a53c0ff024d529613a826b06a1528e1a7826f06a5528605c9492a93f15742b18644a93b1dac1f6522d880a48b2a4dc14102e548b6203943722b303fc2414a3786b228da5b1c76b2459297601a9158949329241ac8a5c96932d8c5a4549980ea51faa4bcb9917be0d7453654959caa4c12a49c5ef054152462c19424a91f16bc21654838a9a520a795c17b1e5552360eb8e4ca91705ec0bc8b54a9131dac3b68bdea90f1604a1254858ebe1d5c75394252907153c3224b8d837a06ec5c64e3d8ebe1d5c3ad9131050e0db471e54818aee4682a1dc185036250eaa1bc55b286d51fe3af875728e151f62f68454a87716c4a1d547b8ebe51e605780ad04490e5e3af82cd059e0e5aa3bc75f28c24ffc89d547580e610c2a08c0af282151ce2f7829ca8e3473c133544fa1de513c01645b18b4e16c4142546989fa51a40148567097951be1738c6b04320d3a5a3c5ed22e51eae11381a90f521eac40087b5067a07a40de8b46a87b18cc14d829d078e02e4a1e546d809a0384a35c02302e551a631a86370eb6049c768812b043e03e489b84fd08124ae631b875f0eb63e9c0c8818d2571515e1ad9456a8cf0d74a2250e9a1d24ca2a32c01d0861518e07c80e0a8c317bc14d545f86ba51763b59396a88721cc41453978766082e0aa820aa427055406582270eae0d6c0bc944324261a249cb545b8c72508aa2ccb9302aa2a9aa2bc763044e0554a2ac68f288525a63508686920b24141ad8968a8271d6c72a9135032639aca0984fca397061c1b6923703720c241435121a242472aa29c16b01c1514639b861ea89f058c0dc544d847a08ec13e474386d21d0aa25c4b30d0d512611583b7119233b4a0f54478ab2157c3224af38a7a3c9437e94268417089c10583ec95e32bc4577843915e551160aa822f076e2324105c82510521eb43dc820aa88705e435993dc9037206c1df529f85de4a7aa20c1d3053950fe10f8128a86b087c09342f58eae1d6c17a943506a550f63198757073e0e8412082ef053a009c7d3543b84ce0a12a1cd41b009a024409154378ac21912a1ac219074550ce04287890ff950c62f28618a85f07341e282e7073d50b611e8241069950ae2f78d9a8417082c0d240f58eae03d2a14d3350df60ec44658724a84f21dc44452b9a62a089278ccf19076206ec95c54258b4e174aa11c5e50c3538ee31f8e3aa8430bbc1cf541f8ec61a3c36d541d8036009c070541b8ebe50668808172a82b0d9c1309414a1cb0c3c8725417809a05caa0ac2eb0699502e3ad837b28152c86576835715b12b7e5908adea827090420486850ad1240647f89010ad1254e4a889530ad150460fa80e0a81f0bac1a7540d86d248daa05c69f0de11d0e17592368a2b1bf40e285148dc308fc11e91888dbb1b843a186dc8dbf1ac436f5409819638baa03c3ab0df650163478724a807042c112540185163b729ffc0b50539213e792884f1e4d4ff657c8ae515f63c9458053fb8a46086427e53f98e4a235646a81e6a7ef094c13f4e3d825203ec71e53f59b360a7405a8122877b04c41de53f38ec61a3c39553f181960ee40aa93e8a7df01b404b53ed82aa07aa91ac37b24694f769ee86daa7d70e4c14d53e98c0a07ac46a872aa7cf031c54653e585ce44d29edc19306a54f660c084eca45748ac92753d780f60a02988d39b01c1) (ReplayFast.packedGroup 6 0x20028c0c0ab27693c3616e857f00864a4a784c57b1ef53c1e7838f0d09863c22556c131098a2ab21a0c32d06820caa8b7c57d20793de62bb85711ef141fe2b985790afe42c283ad03d09923be2838c0372305371e8b7857d0afe405a6e1cdc30992131483f4dc3a0ea131c8384dbfa30236fc6e184c31b8d46068c084c9098a389a8c0ce17098e384a8abc64d1bed43462339480a19f0134795c4d729353b865b784c7099240426c1c0171b053b7e3358698888f21142234d9f9bee372c1538dda9b0f40bc1538fb499b74074238902496eb3ee480282a31e912ca6a1f92ab02523934a3a46ab8d562ca20d5c7570e7e06ac594c6a11f4d2b4e1d48ad295c32ebc5db8ab115f22e3ca2e8a6295472dd457d828b165129e66d082a71b3d29de6d88ae11bad28c602f896892f70b34a394969806a455c1254811917200dc8c047ab808213248c145b180c2017c7c741ed8d0a52f20a1c3230e760ca2071c14301c618dc31a85b1226e025404886390fce18cc97b875b0a6614bc29393bb0a22198c51885cd04f609e4a0987ab08a214443ab80c128da2ccca0e80e10ad251ec35094c909ea1cfc40883a512d22ffc5c781ed148a29e22d8c0e30fce16c41bc812b287e14cca2947e78ba2532a2d8c0e30c72050c31b86350c664bdc08687570eb614cc297852727ea1444228866302564aaca1f92e30b9a43ec060946d16664bcca0e947b19ce15a4a3f92b90d42093c39f827d074a0d5453b81ed14aa51647768ef908ce2e3a0f6cac91545038e071850f01c602548ba80e306f202540f6942512f6478475283cf296d07b604a83790b621d6c142943b239652e4a29921923d1038e07187e7012207b4a658273279118f67a282b31ced07b6299852f01c61b840f686ab0d421904a0e919283db1f9c048841b0a22038c32180fd0c7a4bdc0a1875f0eae1cfc2939193279211449a2926304de09cc135822509ea07b44088969170b2ffc58ac64d176929465c28b148fcf45d407141eda0723fd4809902508c24d5207acf491f720a9c81c40e3a5ee050c3ab87e7012207b43529235299603d439f933d0b4e09e41e394610eae1cfc1d285090a06149c988944701c612dc408896917fe29445c74bff88ba119c8064a5195920f545da8a6316e62c9c5588bb317622eb490781bb0a7205ec5284bf39f5e0a9c79f4acf9e820a9c7d84969a02a409c81e903508b6130c5d74811a05e403c7da90311e8a430481582a709860eea0f6c5330fce07b404881430a5e106c97b87570e76149c9168969293e28c4567881117e62fe65748aa715da0eb45b24bf39ff6401c7f48bf320012b3e9a683a0946317bc96c41ed8eae050c293873f078e1f9c048852f011a4bdc2888969102207b45c88b8f15da2e642458603205d07b6297841b12d239aca4287570a4e1cfc1e383a50c4628c45fc81ed024e03e4a3e93cf0c9a40547fb902708b64d520f6d4470182048456781ed09cd2fe681c8ff520262fce233935494633fc4818902d2872361a408c36710222e3c5768b99172629545cd8aa716821da490949698c7e4c423f3c757028628c4352873f078e51841d294cb0b7603d41bd85b125ee188c28485030a4e25a4095943f0252511c071946d28f6039425b80e1049e09f4194825305b651b406087e716462a9c16487ef15da2d9440981bb05160e325c2d0cf1f760a8c7a54b3b9f5a0ab48034b31855243447dd4b159f5a401c1538f3c946314cc5184adf95be28aa53bd00f1be246147c990c1255928c6a1f92ab0ebe3934095947b290a038412794cc8fcf1f9c1158b1514ee28c458bcafb09162be253bc22b14ee1db4a5f87c50c0606f40dd8b8294ef29dc5e08bcb17b229b45bd8b2d02aa10e4a004b1584562c5c58a8a30962f1db466d9210962b2f2c5368b7b165a05541458ede959f2ba43f3822b15462c4c3b687c5159e0d6459d4b1397be0d645ac47e795622a5455d8a8d0fce2a7a574cae907660ea45724ae9951a0e9c54f4ad383761f12519c23b049e00b24b4c0ff0a4e25a40924a2795be289c5194a7797e62ffc5c28a7716622fe40aa828b093e3b82518cb1716262ba458a8a3115a620640dd8f2aa5c70f1c1d0481195920d541b393cf0eda30ec9e9882910422a8c40f881127fa526406592e2962f2c5c8b38ae8a5c72dcc59392e317652de60de81bb16f150f640b87f10f1947be1d483b315cd3b663af819323de139a36ec76b0dba0fc25fac3ad16cd2e1e0a284b88fcf180c3f34b33803200940704ac585161e3253ccbf514f22b145af8b87161e2ccc0aa835705163b62a1ccac90eda483c4148821104e207c40888a327fa52644008603175e298c9aa9396a7a72b2454893d307e249341ac83b315354f4e4148821103e20449fe83b3293107b63af81eca49b493451653cf97be2f2c55d8a6d22db517c5814aa387d220a441087b9154620443b594990f8a38bc0de8b7892d31d7c31d863f22d64e6c24180e12536005ca46490f9206243a25ac7570eb625a20a1c14301fa12d404a8128896b14cc25a4e3d84a2186a61dc76d07e12e362bf93d2948b0d641ae8a44920b39ec36a8e7e9207240c1ae8904967706f40dd8b3a959f2e3455e48018eda194a25ac4b5028603f431c85e50a5e50e439e87370c360244128832d04de4f2225ad1750287050c25a80951c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x126610a85bb1a3e090c2ca88c11716116c2b5804329e6153c42e861d093230d406f81fb19e6010c264841310721f4c7b44c358ad6010ca7985510a9e320463e8ebf0a32008c26584bc8933191c2b5804329e6154429e810d0932215c42c877110624e2420984c9186a32ea637d387240e313a61ac56b008653cc2a78c351a0d21765c5845b0e7a15ac02194f30aa2341c6888c8118de146442e80d118b6318c26482a31e1934462b5804329e6153c61ad3871a212e2ea43948d021a191c30e853301be319a460c56b008653cc2348411291a20bc41c864710761f4c6ac88a91a0e451429c8d470a322eca454c53d0a72537a10acd1f0aa2153c10a8d150b02161c454882f107220ec3e98d2f18aa30e423394e3008623046248c4f0a324e1c42e8c31171630d2697c83110b220bc41d854f0ad614f401b94f31a36119ca718495022a0a3c62f8ccd270e331a679cca3270e329a65dcc8118b63c5c63c48a98ad622a401b88b929e64634a7848a998aa30e4021918c842b347c10a8d1490bb135c8e8475189861292338c4d70ce108562c3821519750e4e09783311c3d085610a824988ce0a3a10ac07b0ad61d4429e8539041208543a394ed008653cca7894871dca5234417883910761e9c3e98771072616046c88d4b049232c4454864f11561e6c08b88df01860a94157887b088a33cc6a78d2f10ba3602124c5550aa614f429c8047028200b404c84451b0202cc05e8c89049233ca6a5c53d0a76016403784251ae90e4ea768ee5105e1dc441c87d30f4e20ec03d853d0a760e4c6558d4b00b201bc2128d709a9715ac02194f31b1a3b94417883b29e90e4e3a8853d0a72082410a87471152193c455879b022e237c15280c3055e21ec67784451a9634ac1c991b91af953d62aa85530aa214f429c804709ae05048e8802d0a3202642228d7ca9e7130ca7954f188d2116ca7854f38826469c25254f18a9e53bc2c08c851afa4e1c6c654ef991236049c38d90894b14e429d866b094953b668a85810b0e334aa75d16b08f6148411254e7816600b2460c5390a76130c33594e71181327e2648c9f29d306cc86754e7a34e1292a72c0ad01661212a71c53d0a72176422154e1810a1e2c42f53898a7a14ec9c454df81421112a6ec35d27b9536e5da917f1759521e29e8ee5290e1252a46c53d2919536633982e2a9af176422454d590861dc43e9888d0676180c65e468d8b3e017c417868d21ee4b42a69c71f0aea1822a68d461299b4f1c24254cb87c21afc3b040d1817a0342a5ec07929791af635e86f0a993006401280dca98b434c13353e781924f9aa5ec5b7086152de28286caa93318e4891949905a519f6340867d0ec10b5636087610d0213f2080c10105a9527e2699220a933040414f548d9dca521c249449b8936521e42d8832a90b19dc33a8760a9071be4390547b84620e9c1f751bd81ee46f2a3ac5810ba51ae635d86b90ad151a68ef86b90d3a1bc21b8c371244551760bd86b10ed60fc441287ad10de22fc720930d098e1b6a8ffd1ff1875516607f812701fe18dc242865f0a5a4e62045c0ff21d6197c0e384848113022c0008088a8a715ec43d866d19d5511e1e292eca87710b4a4794398b661d82a0dcea70ba550562d6827ca82731fc16b8643291d1fb611883ee8ca718ac32987ed05914d9e29e83db0c5e4d9c164540f830e06e2895c03f049644ac0ab46dd84621b72a00c68f237d4ff633c84b6a7eb09f42d685d2a7a715642e953cfa43e047a49cc939127600b29e4c55928e94ed637d820282ff15340bf53a5886601cc242538ba066404c2628ef699eb33d41f8405580aa106a9a2c5f108a14c9e1e48375232d4b7e3ab865c8fdf1d5c32f4203874e0a2c3b6862b04060b1c103820d25bd080e3f79179102620841c88203241d4c462e485cd22ed4b8e2e8866082bf15fc2628131268d05660af800502b10916119805f274a09125b4c5a718992aae5558b6907622ea296cc4c91e194ae673d82a51f714ab68098e7b08c640926b9c5751ae5320e01c8c829ef315fc7bc50cf83f6433a94fc70525c54a4e32c9486a45b1b0ca0752198d86505219ec35b0679484e387929e831b1b040c647438d861d0a8f7c6c92715033601880cc90ab14f442a4ce184723382871c06f264d3cde0228f36a1c30c8c39c83289ee71cf439b832c9e6f14cc0704ea99d523996732846708d6117474c4e8f9d1e3cdc233846b1d113cde746846d20dd3a3e83e907308d23a3a798c2b31e61392632184071c9251f279ac45d20d93cce36a90309d6f438479990e3054a39f2727c04b2775392e7278f371d6e0a947b94e439c860acc1568f349c87399c1538e4a93b727644ed849f13a537267218dc89d5f17b42284a8f95de47bc5474e659cca117c23490a29ccb3a8422d8eae9c9300943204e43856a0aac1588e429b93372472482a71cc937261598dc8a3d301bc73551e59e8a3c3480751e18b164cf28e5c1a923fe0fa277ac5af08f244da6c4cd89105d0a3e2bf8043051d3b862bd80410992479434d4b6f9dc23bd45b74fd589be506a79bce4f1fa939a65598abb09162ac2456c8ad1875393e72782a71cd1393e72782ad1e6d25a62b9806112d146167ae8e8f054a3f12799d0e1054e438a6e4c2ad056a3cca53cca79055a0acc6e448ad915a5312400d20f115a) (ReplayFast.packedGroup 6 0x13dc21587610ea31c1c3858568888b103409d87570ebe18dca18941b088a365a1e0c63709090b565e6874f04121d1c5338b9306ba33d2017c0ff090d000600085390a762f44000853d0a762ef4000802f0a32149409d84190782347c28f85270a520b5429d844d0ea218dc23e94250c2e143c5e3885d08ce11ac6ad8c75098e326c0268fd490bb35942618d908ea314ec24382230ec21b945e38bd70d1e2f521e0c40d1a3e14ec6c68d5f09862f1a16ac4070a7a14ec5f389bd17de2ff4561844d0d1e2fec35c850f14ea055416a8e3b090e088c3b042d5841214ec34382db05de3c645c0402f805e148428f85190002103409d8d1f0a4a106416a847b08f20f0494d9381044a308c4dc803718250f062d585b318561d8216ac42d287616ac615402f908e0006206813b000200bc16a875108a2115c00a80b721ea357c611885d0782121a42ec7570c6e140ca0d4751805e000425242d5805e000416a84a58176115a212c75b08f213f216ac02f0002114416a84f1084a088c3af8486884b0b5427a8001044a02dc75f441797922f743478bda85ab00bc0008d1f0a720b5426f916b082e130c5e444178a7232042348bb2878313e423d822485ab347c01780010a7245ac16a8ca71902132423484ff17e10b562bd84c3094a219c41a82d508d200f420a42d58af6217c62d402f8002103468f85190a3e14841e0857b084a113c27f85270a0a140c29487511b1a218c2068d8d1856101c09d8857005e0644112847b08fa13f416a8416805f347c2bd802f29e51d46203813b1a3e1d4442b849910ba00bc4dc941b0c6e1d824dcc57b29e630a242ec857093206440b984fd027e16ac42e47519a3e15ec203813b1372119c3a88beb099247b25f5cc1717d6506a3a8c82f10c2302c3a88ca6981720bc43084c9094a187c6c849b9880e04ec68f89b909922eba4dccca7182e130ca0d89b90c6e12643b04beb982e119c2348cb118b644c427b84991e1652ca431ccab10bf0104a7944259a3e04ec20680010782147c203845522e61094012846708d232246428c15093244c4293861690bb1a1c2b44857803200a40b9483f802a51aa24cc5a90d8215a21e0c13b09fe10646804001881a04ec68f85570bd217b424c8519089a0004212846709fe140c20c83c11abd109629e84ff0a4e140c5f28bed0d1e2faa000c13b1a3e14f429d8d91274e35942bd84c3094a218c41e94f3000200dc2128c55226e35d224cc5ed0bd2126409d840d1b2e155c41f44998bda17c42ab813b093213fc20c8647081a04ec68f853909fe140c2e98c2b1abe1d8423384f317e2130c6c64499893217b42f48557027620fe28183c0893317b42f485f1081a04ec68f8539185613fc32d8761181613cc6c684190986357a222c4671abd110e27884cb0a323afc2af84b6881b111468f84431a0219342fc856f0b76119c24c885f10ae21643b88831271244cc206918d1172130c01e8c311872103426188b910ba306441f8c4e983313c429c853b0a322fda42ec4c31ada327c62348478a7214ec5e844938bd215a2221c443088b04ec9d344439a02346c09d844308d2116c6338d070bd24e64293861e888704ec68f853d1832111424a8493021a191c30d85d50abe17a429980df235e15bc29e853918fa110c423883b107a20bc42e44458ade14f429c885710b21dc441d88312712104445c9133081a00bc001803d0986111461a861b18723124618cc311901312690280b322e6516406e4c31997631e46188559270530e663e8d7b189253a46514c358abe17a46bd8d691e2e328a60ccd1f0ade04ec29e85390c3e18742ea855f0bd2191c249885710b21dc441d88312712110c899840d1ad2328c2618f171af5112e29e85390156178c225485f8a7a1174a71849310b72164423413b8276216c2c2858b10be30d4331864d183130d62c58d1a983314ec5e984ff24a12e2e00f817290bf162c2c9858510be334c62f864d08d614f4a6d485f8aa2217c26d841b002e012c0068c311902471c9e087c90ee24e242788c7890bf162c68d853d0c9a11ac249885f11831f4c126485b8276161468a483f976a3bd432d413b8276340224cc53d08ce193424942158a762ec209dc2151a3e15442b5853d093204ec234803d29e6104441788310ee220ec42c93891152124c326885b0b1a3334662883f198d216e6c88d751b0220fe28c84f1099612da09dc499042a347c2aa85530a9e15ac460883f098653cc252802f006e01044318867107a20d49c4840d08ce116c42d858d196235d46168c551b02352c09d485b8aaa154c2a78c191872323c6628cc700de04ee0599173005a04eca75483f9a3e085424c88c10aa2153c2b5853d0a72216c2c68ccd270e331c22d84cb171633149c4883f0ee221244178445000610425c5c53b1e2e13c464784c917dd216e68f8215093223042a7885b08ce116ca77485b8a7a14ec42d938917161324899883110b2124c3268d911aea13c42658bee90b7153c2b5853d0a7220fc3b8885b109220bc24984110c9a000c22294ee9717154429e8b8b092619346c88cb11e2e35d25c5c5510a9e15ac29e853910ae216441d88311d8e1044001844519e62e2c6bd8f171ad12e2e0fd854f18dd23062a8856b0a7a317c2c68c8908ce1934249885710b21dc4418885da71244cc20684c31975)) (q (ReplayFast.packedGroup 6 0x45fc092853b084a2b3456588470bfe346a212c0010b12160c8bf84c102761b340d481250a7610942b58bd7176214ec433844f0a32148423e85ff17a511f6000858f0b12230c2a9847d10c643bc726456b884a00042c4858322fe163c09d8125098214ec2b58bfd18222a1c43388c311aa0554227851908fa218c38380ff283115ae00085890b1e1a243a6820f04121d1c29d92f71092219c28c85210a3e15aca3381550cae1c1c1d283b1061a0e7c5b6456b8e9a083c10487470a76296c54283b70bfe15ac9fc484997422ff4a338a74908f14ec56148438b12187a383c001196211ac2338c5b2646326a36ec1d50e1e0e7a2b5cd91098a359209dc125084a14a400086890e9a083c10487470a762f5455b850f0dda29a409d8657074a0edc8cb8b9489670edc32b447f8b564e02212c847024b14e421281250a062f6a215c5890b06196a092c1250a0a109407f842b0b760004344874f0a720824109874714d6284438393dd02aa1b7455c9361172d10ae092842522e212ca212c1250446130400086890e9a083c1048747084a521429485050a06149c9e686af0ad616442c1865b0856120443384f722c2266a215c4c100024dfc08180ff08f61464273842b108611f64318d6501b611162348c8888572ee45a78a631562515c5db44258a061d6c092821f08fe13f4000867908fa1304344874f0e9a083c10482130e8e14a428285270d5e219c5318bb715622ee40aa94670cae4f745c783a506aa465a0d4c5550ace1aba092c1250982000429485050a064dfc42488a9088a2174212848709e213dc21581a91187308c2338c2c884b113c20384c100024dfc31b84792922084446186af0ad615542c888430a321094431819090870004344874708ce23546a98d5f19822aec5368be127124fc469a8842918711e431b840700021a243a7820904261d1c2b3867909ce10940c8886311aa2aec5368b5902aa0d6c9ee48639b223594262846919620134644485d890a217443386372862218a222c0011152141409285290d121d3410782090e8e111424184f105aa266a222c0011152212409285050a521a243a6820f04121d1c4618487088a266e5dc8ab114c62dcc1d88657a56e195a461c0010d121d3c10482130e8e11e45588a6302aa4f741ad8ed9169d22a6293812490cb0554a6e4849824a149c09285290002140c28286890e8e2edc55e8a6f17c64fc4582444589ee11e48b0442b8b121abca428c291846131443241a98a3e1d82092c42b0982000429c8445024a1214241863b0c6e1014281884903522f6a424c58f1ca600642b441a98a061414000853917b206a45354125888a1304000853926fe049427884870c6e2f64282850314d62f6c0d4c7070351049600084c1088a10ac9bf86890e9e14e410482130e8e140c28289a317b629ac249812508f21c1c9ee81a902aa2f6455c865b0a661ebe2c186ae8e0f0d54424835d172e0c1c8cb41a98a722f6c26080010d121d3c3a6820904261d1c9ee86db02aa22f455c88a10a661abc5ee8bb30b06235439041258a7214140008a6b0a062f6c344874f0412084c3a3848709ce18ec31b8b5706b61b6c46187af035245ac383807b024910ae31f842b090d12d60f88172888b11143a38213041214e43a6874f096a0002432c6790cf6199429c853b026630a460e8c17027212b418c8869183e1ffc6bc44b58cf6157c34485050a0629ac5ed884927ba1b6c0a78155117a2ae445086a117ba45ac86e8dd10e49111600086790cf6154426086890e9e1d3429c87472236121431b8b69088a2f6428285030c9a29ac5ed88490db622f445084b50e422f72424c35506b644d45ab444b8aa21062222c0010cf219ec2a8866508961064222444b8a7214ec6be8d2b1b1a04e425688651092538c22588a91b2e33bc96e8c848927101c2c4849291ab119c3268d5e90cf00042c4858f10ba218e6c0845b1ac9217622e84671aa91e665e78799175d1c2e94b83ec8e0f2f643838bb2896714f429c84b3177e2ecc07f870789222842259c53917b1105e99e812a881b1204241875b06ef087c27e42d583aa48f2000c53b05aa105c2848707027600045e3413b8a4e1032000c4170a1e0b5429d8a6900020b5420b87070a52217409d85090832347c287870b09660ddc42fc3a5232d217629d8ab68e1704ec20b85090832143c16a80011a3e14ec25983b7172912ce0aa874d041e08243a3853b11aa2ec4259845d1aa91c1e16a8846888b35f422d8d5e882f0b5429d88470a4e14945e384171a3e1a3c20644178a762f52206c53b17ad0b56282850305aa04ec27f8419082e14cc20685390a4e2eca206c001081a347c2598d5f1aaa1114949845d1ac912ce261846908b6132463e8ca3219e35ea222c001081a04ec6af8c231aaa117422f8d6518ea1cc4753876128362ccca0e86c123bd105e68f850305aa1c1c29e88630a7213fc20b813b083214140008529088a4a8c2594707976e1a3c5dc44b38a7a347c43180010e0e217409d84b3088a217c240870b085615a2431cbc30d1e2f1242fc001088a120427b87608e0f1024202899b27f61202259c53d09661b0438386870ec20bac2228b51178629945e29457156521764d9868f135d0b56281850509fe0004206813b0a7a14e45dd8bc9133a267c16a852707ba10645d784450902) (q (ReplayFast.packedGroup 6 0x36475b4c79a5ee2632637c4070812260c16a89a498cf139c4b84c5f8806101c75449199232139c4944c5d8aa6158430f4c5b85ce0c9262ac3b1265112263218405080e04242444c4f8c6e1202624c1092231273e173874c92eb25d427389ce8b8f15342ac85c70ced311e398876098730ec48744c358cfa12f2618cc2d06a10d4e1738352985b16cc364938098571ccc6a04c2987564ca2613c5f30539308e3968616984318dc8f44c1f8bca179c3b04c1da8f2500a60cd28d044a049c06a90f0982f17942f5920a982b118483c4c138cf212f2351d07f1ef23d942b68f628d3b1a74351856898234b043064c0f853a0a642f9839e981b11a401e841097df17ac5f74c0b9c720c8a604c0410821301e1e49196980b03fc07c8454980719b41724c018ae2167c62b4bfd9d2203825fdc5891c712fde3ad866097e30e0c613829497df35ac14d80b505ad2fb62bf8cc897d737142084be78bd238f25f2c0fd05ad2f7604b804904fd1e063c0841a8bc303fc1e044778d6205ec247862901da11dc2f084ec97af124499b4bd58a0a31fa171c66d05c52cc61d28b31236d235e46b8f4b055e39f25e8c6c927b52f266c28ec6978f14640f64bbda07a39fc1568fbc97530c5c185913497434f9c4fb4b8989aa2e2228fc5f10a3e115a225c0d1239a114a12ac5590aa2174a006c00d08da3f6a006c00d08d64414780400d89b6003400b841a801b112c006807b26be053c235846508da17e40608ba9174e2e8420c937f0836095482b4ba9889600342328ba108d610642c7905b098e415a5d0d35f238e13c45d08b8120a62e9e2c293a69743471c2758b810ada3d4482894d526951ab635687d0973f1dc4648400d88ca00325c4c6791703146425e400d88324aa420d854f1c0200540068ebf1c090dc635f83708fbf08c41d980c5279d183e155860f0fbe46925b6c299020653425b0d3230401136628c84d884b31fdc11a866d025e1f1c3b782591c3d2d5e93d82f88ecb1d946ab4b558aa2185a588c48f10012b7e06587c4959b06ec1c64acb8b1a0a1a563c66b02624d4a561c0b323321d7c31f939a823f2d2454441198232081c08f4ab987b205e43de4ab784320e7a555c767037a1f12543c3a9242206ec9704a858e125082541c623058d2a0602f8a7f8ae2311253ec2292329146e28d84b694eb370c78349bd9e8a26f4722490b83da139a484c90b121200b252dd1350a21069e0d38a59845e4a9a523c40310923aa2513c13929b126f622f84691ec126e62f48456936708bca2e49af8ba2198a4d1c5cb0b9e15a209ac13518b926762b185550c3d266e46a8e891d1a116c74548d591aa41bc22f906c91ab11a467648c395f22e3c1da8bb8915305c4288489f8aba15542e9487790ee2c441d58ae690ef0ed41d38b8890d307b426c8324895b12b456f4867847e3adc49e48658aee15c42bd90cc90c715c4784444788e2111a42ec5630aaa185a424c5610aa6185a423c5570a9e174a3ffc3e30e9f18e43b0474d8d7e0d3a3a3c2e906951c1e94682008cef3e9c32e46579c863f3c7b282a51d4115ae11a805f033e4c82069c03903c2034a29ec5791a520932290c89f231512ce56d8aef06b22c3a256c3e5144d11f62ed860e85c7167c19885c5111a43dc3fb825f00160b8a227c237013e1dba223c45b088e3b92222c57d1ade3b7a212c04d1939085609884c7042719ac255420f90ee21b2092cfa70cc1000629e8001024a14e45df42098b5610b2000c1250a7a14ec00085031779000629e81250a522acc29285290a4e085428280010a7a1d3c092937f084a111471c820914fa2a0c5408a59289211f41aa9135148d082600085270a4a1d1c1098209041e14f43a6874f0d120494294937f042a141421284450d5e113c5dd84b30cae0e949098aaa889f300c604886517511096000936b07e90856000853b0e8e0824107853d0e9a04949bf8ac717ce144421286af042a0dfc5d34445824a0004344874d0a7a083c10487470a4a1114212c0010b12153c092886722e6109210acc0718021a2425983b714fe143c6028743042a0d645b04445973e2fb453984b317c9109621284451ac910ae02294e6884b11ac2338c7486ef0c2c1cf42158e4a4964a4e413b86ee121a092c00109ba14ec0928bc70a06000426e8215024a14e45e48527175e4dfc2488bcb0c6e04ea10ac00109ba140c282812500021a243a7820904261d1c5078a67179a03fc10a835d25ee2e4a10ad12700f604a209dc42b0d5e04ec461948482770004357855f0c3d049609d81250a7214ec2938bd0827714ec09d812517ad04ee092853b089e14a455b8001098204ec36684250d5e19d433c86770cca38e429c853b042a1d840998c29183a04e425688690ffe0b8c17283310762307c1898c20842b18dc21294310002130409d86cd0d5e0494344874f0e9a083c10487470a7608549bf85110e862d5423e8b9506ea465c1d2872511a61ee40f4846b08d2359223ec359289108560928214889f0004260937f0a72049429d8bf70002130409d86cd084a1abc33a86770abe113c31b87610446230c611885d273211a460a444f8a7214ec5fb8001181a08442ff8d6508d2116c644916b1b01109609280010a7214ec2a7858f0b12160c8bf84250a52303c6068bf70bfe219c6b2916b0889109600085890b06) (ReplayFast.packedGroup 6 0x251a1ebc605128d0d964d881e70a46156c1b28d150a5215942a98cd30d5e0f5c36c898d0aa615842018407081a1c9630f8ea8881b07fc1fa43d78d1e1d8c37d8403080a101c20486b10d66341c4bb81c507ae426c20689728db31a3c3b183e5280e234445f941f06b2240c4bc85050db225da1b2c36509fa1c86294892086cb0cbc2ad852313621a3c3b186fb0aca154c66981e70d5e100c20383650d62341c0e283d7214a10e44b990a91902117442490b487af101c1eb921710ea232c86184670e410f5e2a985610872118422d897319da432a1b2c4050812139c29189b10d1e156c2b2855319a6079c35784030a6e0f5c52381ff03f63c441d5898d06ca465a1ebcd1f0ec61bec1eb8c810f6a27244eb8725110a18bc4b18c7924aa0eac47c848d01da495c4a647258d1e1d8c37d88bb11964be4a03872506aa217c4c647b58d1e1d8c36c89c71e4a21d4465940718f11b6637d8403080e102424f88dd215e431443a846111961c822adc9b10a461d8c37d8cd307ae101420487b50a5226ec4e0868f0a72156c27389bf0d62237443c8875103e22fc4658c67110e1b6439089c30c4616ec2fc865a8ab7334c4dd85230f6a26c429489c112e21acc2ad89bf0a0a1d8c663835b283e22f445094071a351ed627e89228ab73554107c20f11b913f60ec8cd303ce13f429b452383ce26d227ec1d9004e006c203840909fa1d54291855b01c23b4227ec55b03b2009c00d80e119a61014204812b286a13f404a85108ab707642b2855319a6079c35789b1004e100c00d8405080e036c4cb8a471902156c47b88fd11ea1a3c889909b08c611a4861455b83ce291c64080c7037615942a98cd303ce1abc4d88403080e3aa42fc855b264a1ee446987b513aa1d8c62a47b5880e100c75485f9080a10249f989cd091a444c75984c31d35156e1d283a91989079e29381e688e74ec404343ed845e30ea105c76b06ba082a0f3c533134a071437e89b10f6a22040f389c3124632044db847312ba18bc07b83ed131a32ac49f83ad05160e4440b87f11506197a1f6c1c50dfa14e41eb802b0042009c00d840508121dac11583a907da26fc273850512e24a0448444738a66248c63c92550ed60ea447987c5127d079e44087b50a66269437e853907ae26c46698405080e10243dd848918f20f943b5855b125a272c0f384391e4a27644ed881f0d6242dc85e8473110d156e4d887bb18f21dac24483e3110214cc4d28cd30aca009c201801b080e495431c80db1d521cf49e68c470ab624944728915091a03b4945455b8702009c2b0829f136231e41f284890aca156c11583a903ce33243658829293a0d5495847bb8f6a14cc4d2890d12ca245c640895f1e4a21f43dd8929131a5024498490d8f6a14cc4d283d71362100c203890d125a246464089250c5e25d4579490d91021ed44d289b11252263411583a9135a32040f389a107db1dac46e887d10560fba0f3c98d075208ac4d8876b038a101420484e70a0a243c1f688290f72207c0f38f2502aa2432494c5330806101c49448818f6a14cc4d28cd313a626ec4938c81138a3c9443e87bb110125d63b5898d1253507469a488198f250244a347b58a6626944d88cd3080a101c3b487b512522204311862909022712494c9b119a610142048974910326ec37e853907ae009c201801b080a101c443888515e6207c45289c5244a12248ac896111ee036c4408bd68f6b26c43b48533134a1bf429c83d7080a101c20487b5124624646ac888715e6207c49288dd081a24a26acc405080e188c314848112491ed63da8c789a6b3aa4655c73d07e9323e74d8d351d65319e3b484050812323c44386b10d66319c4df47b593621da429989a5038a1bf46698565004e100c00d840704560ea43da80db19563aa439e93cd199220a49074cc987521bf420184091ab132ae115802b0042009c00d88f30fda33244148155103e242465592b48f6b0ea44d286fd00560084013801b0f6a484441487b9103e476495a8155195624223dac405080e45641d4822b134a26c46ad80c11c5e1ecc3da887510463c9446e949d06b225ca6adc3a9134a1bf466985650806101c2048ea90e7a4f3490888291ab31ee440f91d9256a053c2638f109aaf154c2b0861a9aab127c9ec49758d621acc4ba4d07880a102435886b31a0d354e8888c6c9a97132475581fb1e35351e28281729a6b130c75c4d2f81c62f92669c52f19a5255e1eb83db12ad34ae7d58f3b054e3fda694cfab1e760a947364d1ba6c22632669cd1b19a5347e29d853913ad291e2038a469a37265c0ec8d158aa6158420184070c3e50747544d118762475a4b9c405081225cc27389c69233101420486b10d662462683c9d709ce25e2588c629162134062e8828299eb3cec5c68fea99e70a7475b46558eda1952677c9c50a622492676cc810c2d334e2988920999b118c8474cc9a7261fb2663c02b0042009c00d8908998b0fd44c647c5818a1f12660c6bf069932ee1c182e521e64692422c471181a211459c4cb1839a0e6a655c5270a0a4362653c233007602849374ca3846615e42ec930b21b5327e2bc8d2921b5182e2ec84610c1532763cd8f22956f0b9c1a6834b0eaa2ada64dc57724d5323e315862912ba12244db4c89a31e021a033c5a500cd32163aa873e990310142038c4e98fb)))) (q (q (ReplayFast.packedGroup 6 0x22b47c48cfb1fae208438b8339110906a647088ff12aa2344120823b12a20d747f48323064a0edc0d481711225238611e823b04fa09040d9832291bb0b8441248d190f224da1b7c241047a0dbc66048bd80023512440c4391281207e40f893690fb19cc5d5829090f30dcc11d8241064a0c8c98384e5035121ae06c872a90bf08ec012823f003231f242ec367069521567ef83831f6920b647588e90752238a40fc3ab12691f9e3f38913075224d23f3c3a70766246a3ebc23116211eee11d823d0dde09f23b2c995047e08f44ac82d1265a039431191630dc2159c11d85551c921eeca5987d70a5e217475b894f1226239c4aa80c7045212443b247d78032155472989590dc208f411f9163265a159c72487bb29663aa43dec5550ac6186a3ddc555003214cc42e85311ca6532475447b58ac6155430d823b047e532475b47a9847608fc75b472b847608fc9724729933a3ada201c1d508051c96120823f078e424a390c72b0e821ca22d2c28b0c5647f432742e18d6605e43d68803117e069419e86db029e4c220dfc57f1461068633685a50af600dc1fd805f046a0cc403387db0fb21f5c4208789106e1fec4418d43196a02142088e1f05c218b421d848d01da06840cd81bf10a91bde2788c7e8deb0e7c1cd86a98be6366a30bc0ff0251158636f886b09dd154e37187608a8b15146d74409985a488a203c57f0ae23d22201c241047e1c3c1d141e79cea403423690268383124424589ea8057160430b401b803624ea010c22f23fe390200dcc79038200ac00d8021045e30ec41288230f5a2284015876d0036079c20184090a0614244d0899f02f639046e181550d121a9449089b50a521804a4189a4880b15ec20941c186f6079a015c1c1080a1c4c01581e706f6154c2b089ad0db21d6c8d941c183ce1aa44cf81e706f600ac0e0440583ce26b44da87e725c5070600d81e70d9a100c20284091fea3fac7f68ff31b1613142618f3b1dd20c847fc407fa82e29d2015c1e70ba226b2013c6b71aa9006e00d8021920e143c0f3401b83ce0d54983898d06ae006c4b781e70d7e26b40f385530ac2174433194c10c3d006e03f81e7260e26341ab8725080e0d540158021004e006c323898312de0704a1b895b29961bcc10189388db3174437845238c561bda213cf451b16403a0d1c28b1cbd01fe203835503ce009c03f8c7906ae068c4b741c183ce009c0d1c2610aca087c927407f880e101420489570db2139c03f898311de256c4d081c1045a03ac29d817b0efe1ef43d4887d0346079c284899f02aa248429488dd13490fe641d918086c329e453b42a1905a4924467407f92b601fc129819b0342101420486d909ce101c4ab898311de2684075853b0382085c3f9802b0042009c00d8523058507060e281bb0e42269203fc19b0342079c36c84050812139c1978027080e158415089570042006c0cb809706aa00ac477807d00fe260c4ad89a10a760a1437581c10a12267c2918403080a10247e88fc709863f4a0e0c0eb11c2079c36683f90b76174437589ad0c56142437a80670b4a1f6c3ec88411016109c1b0848f0caa22ac10b81bf03821df237ac99f0056100c00d840905923b343f98173042e14a40e289a48db31b6463c4523851624e2203c52306ae25bc0f385090812101c16a835503ce1afca3782e71982098429b83c50de91bde12982c88deb079c17389cf0432009c2b0829d07351b661ab896e8acb1afc1a8452386aa26341e19196891300dc64443658dee1bd444141e7932e079c3da8365091215942a98cd3103e1abc4d88407081214dc29187bb08d2217c86286d91d61217e20384090986352a3ddc403080e21e48524523903e334c1b28523091215942a986af190226c42b0840308b611743dd868f0c3e42d2424c4691101207e244836519a6159420184070812212442f8469103e399475593cd1103130c758485f8912100c203885f103e399242fc40708062124204909f0a660d940f389b119a615940158021004e006c9e690a5098e3c4c0b991f9131a1dac49c8c6f07ae2482424c4890a66149c2918c8106ca334c2b2802b0806006c20284070812116c22f881f1cca3a5c74e93cd08e23a8c4e484c7093e38cc6a389c68db313140fd8f2089131b6429183651102217c42485330e6e122242fc403080e102442f48818db20d944d88cd30aca154c357884910f31a3c4da485fa13a130c85e4849880e430a36cc1e70f6a148c64083651362334c2b2855308061b6435787bb0d1e3174865846121511eee4ef843913991b661b28cd30aca14cc40f8c5f0f764f3421c892b0db2253240fc53328391eee2918c810a6624941b28cd30aca317c9e689430db3032c36c47b58a2631ba392c407080a456236cc4030812323a2adc6cb188d148e6ab8403080e148c806902708ce4302291c4030a46405422d902e8a47100c2038bff08c2403a27ec1b50649122601384030036101c75480db081b038c32f43d7837a0ecc56f436599a6267a0f3ccd30a46156c1b283d70ab6148c1b28cd309fa26c43b181e7124e103424485530ac2100c30f8947075e421a244c5530ac2100c2038488881b249c2a985610806101c206848983fe1c92206c9270a52274437d840d244a21d44658c2919891036493852913a2116c21c8cef091232044b089d31efa) (ReplayFast.packedGroup 6 0x5d63dc80190352079c47d83cb079e238c39288e9037623ac11583a503d200640f388fb0352239c1e788e3019623c200cc1a9038a0f3c00c891e804b0a2c07587f310520e3200cc1e7035207141e58725079e009400c80d902ea0ccc3b280eb074a159c2aa85630aba068c49a81bb066e1fcc40c88290fda0fa43a087450ed60e3c164895306620dbc49943378e4a24d40dd81a907960f3c19987170f7206a41d281e8834707143928981018a06a40e283cf004a006406c8765047e068a0bac3330eca03ac1ed8241047a08fc3948879123a25fc062828b0f6a318c7308e59042e0cdc0ba885d12cd0cce1188229123907160f381a9038a08c41148991079224ba0e2c1e712aa06a42aa8563038a261c20183c50786214c4ee892f037a255406289910eca03ac0d483a50666237c03d929903520e9411d823d0fda0fa43b583551a022782199c9dd125e06f44aa80c503520e949508794838b079c4aa833303760714497852913b90e36163874528f50cce3b2828b01d608fc3da88d10eca0f6c120823d042e05d4199885d12f90cce11e823f071a05e4199833712220de47c147b58eca0a2c0d483a50fe62064163874b24a50e360d483a50eca0f6c120823d047e0e347c08819042e05e419a891106f23efa394c1a9120224da0f3c8ed0e26532442f81e7133a06a42aa80250ac6006487a8ea908ae100c29483d083cf1c4c4ce81e7224a06a43b2872920c212441e487b490bf1c4c4ce94c910cd1ed60d487b507861d944898f7d12351ed63da8937127a217c489488184622d8a42fc76d03520e943b28491018e3dc2429c61910bd1ea60bc88f88e531ed44a741e783ce23b44cc848d13290f36145943d261d079e1e681e7047e08ec012801901b21ca4725891311ce24f40638e768e531cf40d441e7879a4bdc0d4823b0aaa00942b1823f003203641e8840308b243d44ce88671d6e079c440894a879b08ec11f94c9079a14cc39443cd8ac6009422a83cd11ce24f44a089370f5214cc4aa47a98eca06a41d287671ee21fb4414882310a62284793927f1296119420188f512690f36a6481a90aaa00641e6899d0f5224f487a8ea880ef01dc72b4973818a48c24b8c0bd0bea0a724b7d1d304012596083802c92c7035c10046058ece18141da92ce92c31cec33c93912391257e8b9854f23ea45f42958ec492bb010c8aa85fc895704c4255495b8eb61bc22d7c5af2871083e10780268037006c60c469d80361a722e3c01b0b8d256600d92c292af006c4d1442b803610aa3a8c01b0ea1126600d84988cef006c33b470780361c1a092c01b0249254600d928e929b006c946494980364c424a3c01b28d11ae600d86b8928b006c91f46ab80361aaa0d5c01b0355250e00d8ce6927f006c672493b803628ca49cc01b269924c600d9494925b006ca27492b803638ea494c01b1d09249e00d9314924b006c982464180361902491c01b23bd248600d8fa69233006c8ae48cd8036233248bc01b230d245600d915e921f006c8bd490d803645da484c01b21e1241e00d90ee8323006c0c849038036439a016c01b005915a600d8568820318342258eaf020124061e5895491ff090411e83691f4123f6097866d19c123e611791ca91ef1d5c330486b877221aa47ac767185119563158654908b15dc42248f3876e2aaa433c23b10cd20b62c18b68872f0e5c416451b8d02146a431c57f10c523be2b98f6891cb13849bf474783161d1a470c0011a1923760008d3a91a3000467448c980360aec3b28ece915b4d54570487187b24a02435c0cb27d1213e021914e905b17bca3b453b8a764b1240fc767280d1f9e3b1937a8fcb0d74920479d8cf221c23bfc2370fc91cae1ab92428673361c7a241a9867214cc0d4400d801a3a0229cce5f0546391221cc4910192180c3ce433988720ce440f89128873090411f81a921260ce41fa87e712390ce629c8241047e06a4849802500320fd419c88e7105a21aa19cc3f5048208fc0d490930eca159c0148555004a158c00c8b33067224d449b893d0fce529c4a084550a5e251472985271d52252c25e87370872213c841884921190ce60d48b3307ea090411f9093067225fc3f3872a8a730fd4456810d048208fc0d49093004a006406c88dd11c2232445688e5037a14e43b2822901d6090411f81a921260f6c477877f042e234441087f3103224cc3f683e922ce1d1419888ce91df090411e817511de24cc5e8834b129205ec1b488fe91df05e40c088ff0a0a2522472c10d004a006406c88e491c32324456810d004a006406c81a911c22394293894a91cb08a43b280eb047608fc0628dc925a923860d48241047e424c46ec72b126923463b280eb07b6090411e877f042e20843f987ed07d21d143b58355058e33044c2828b12a123260868241047e06a4849897f004a006406c8339126d22b61fa88ad07520eb449b48ad848208fc0d4909307ea1f9c4bf487992fe06ec48e481f96661caa38bc0c712790ce61d6872a835306a411d823f133a2942122c035048906a643c8241047e23444aa81a9103e0edc1cd81cd122506a60d4895511a2159c2aa85630aba0ce41bc890086730d9c499837b12a20d543b3823b045e237446441a991a225543b3876507b6090411e8c970b76238447f822f035233042e88933129e0d5c3158c3b1fd2)) (q (ReplayFast.packedGroup 6 0x44726b6c5ad298935a604a923901f203eca269247125b05ac4964d5f86f20254a1f8c6f28f204a421292449ab7307c30d47338b0251d40bf8733283535660cf815e9aaf0b9c1e84ce5874625fa644c0b126724d3a4abc2cd04f9233636488f8866f1c243868956852f4bcc6c18b330b9a0a5c1e98b5f09f60cda14bd2f3166617342e48c6f25560a5c5f2827d25ba0bec4668d1a93bb0f7c3b0916519c923364a489dc8d8b339c1e386c51a360b9c64442978b9a172414b8d15119a277214bcce7226212643648267052e47526aac27918de2ca26a2c7551a89354e027827918de50fc0ff8c789a97347c3b04c6385f60e8a34fcd41133a16343628ce71a6919de353869f0d4a318c33b4619983e18626a3c0d512a10e662f983989a8b17dc6634d3b8e1e4bea69ac3030746074c0e8893a832b00740ca4d1f8b5e10cc360892287330e6414d41238446048a68dcd151a82339c1d14d1587a23c141fb4395872a0e8a686c0770865341e1b382869a03473ca624cfb899a4d7a679c4db0a6d214642893ff0aae5312677c573225533b66638760872b1d541ca834e88070dac20186f099d701dc2174ce98d7e0daca604ce78bce33963848568871b1b541c64ce18e1a15a266ac557197d334e3a8944a99a3013c8a84cc9828a471a5a1c0331c5125564aa835b168510c62d78430998f1b1c36185688be317c43b04cc58122038265fc55f0d9532ae20185e70aa50b4e5f782d2991f17ac2b4419580460652644c761074649ec365419185761d941f1829f032244ea640c7330ec124ce10f8933037131f62f9861098f351e40704c6f844604a2633c1fb064d042e05a810a98c7307c30f4c5f9206249c05f4c5d8ebe197262bc4a116ad3156675815c927306a449c83a08c7709a412893a118fe52f403c91350d9224fc31d94e505d224ea614c0370ae2470a37fc61f0dfe15a260cc877171d305e20186b98d721bc25ffc0cb019227b25ebc0c5154d2f460d68224975705944934b69a0c6419422d906685c71b542b782e296bf307c623861e96930e8438688d0962318347544a85950a1d54a604af381621bd414c4ae1a126445c4a74adf92b64caa567c6bf0de12b1e129813324f60d1c60f85689557094447c85690eaa1d6c2fb4a858d4a1cfa4ecc58d13b12a0e14b88d1835209444684a798eaa1bc24ebca7913ae2a9a53cc3b507662afa53bc1f50449292627891dc948f18e41398660947f2aec1d98b98946f521493d832a9467469c0f34a31898214424f5c4c517d927860ca822493bf1624a2849dda506248a4edc58b0c3d276660b861a93af0ee45ce49d58ae2315a4dac65925b617ac5f780b9136922562cf85730b8622543e985fc93a70d9c9d049d19a8244da4e7cd4104cd273602f859f19a9272e32c89b485e7011403682f29393452c4e3c1af04490bce6cd80b10aae0bcc14c48ed88b623b24e2cb23147a0d7459743f9806e02143c1845b07f1270e02291b108fe13e427b85e11c9a307c86e92049383179c88e49bf8b024f842e949bb8806256a4dbd47901b926d60d485c90b0249f42b442f3835200b413381d105e61bd24d8c94d044926b609f802c86670f7c1768332934b280450a8359140d18f631e902e93473d1473b82af200126860718916933f088c09349998eb6197a08fcb491492047a4cbca37147d26462b283510b52174a4c6cacf203d261e2be8f68930b4bf47fb498399e612b24c0cb91091e2e62441c5d5110525fe07183d092fb39dc7a282a51f69183e2ed860e92f3049c768814d124d25de0e981d1005925d697a929f17f1259e2c0936e92ab0d5c1ae8b5e92a739c4807845f2019253e128861e882f105c33190fb26da04aa20bcd3f0b16105a4a5d29d12832ffc813845b2029062e0c5814c927b0f840c38224926f18aca674935995a07b2499c16302d623223dfc3692971135e46482d8839f086c0e790dd0c76121a031c46900c50b9626b8cd680c715ec01e866d07fa04bc264913310fa246c4178835044e460c0ed87f711164324172869902f21bec3b1872721d2228422780630f7d24c633581e6925f13245f6491f9f4247bc25d491d8af647b248dc4c910f6467c2024913880a20c43ba91b50a8e460a488c0b90449240647d9267160523ee98992c691f30d9c49848f5a7a61aba123c579048d23c63b194048e1708ac1d4870b23b123b6238806129c2125a475c077086123a6271935e91cf11c45d641c58cd60712471c45b051d237e3368331219243fc6a848d1950a15a243ec57b1da521e665f806690cf0acc2368b8c90bb44cc41787f7025e217242fc35b1969217633690c90af644cc3ca883506b64ee2429c331144d1fce1c1887c8f6b01040ae919f081d1e56899804116d51d162fe857f24964eaa346c68d1d8d1d062af85510c351ca6009910a8e4b106c20c801322851c5e117872b16c605e412985bb27ae1f922b3d3c304c2486412782510e8e158e32089588aab1adc9ec4377863a0dda201c6a70d3e15a21f4d2e30ba2502c490438f8cda15d438f85db0d3222bc88687f717e10e366a9934a866f0114199d47900590b260cf8ac683cf04c426284a8838b15fc02184c319a1068e26691ac82eb0be41838cac803306a41d2876503ce006447d83cb0e4a0f3c47588e911c6239c11581bb02ea2064414920124a5) (q (ReplayFast.packedGroup 6 0x308433042f3852e04343238f0b1ffa0bcc6f5812b068a40143318c291a7e3fea1a2c1bf052e4004030810d0b9a09b48ed834527aa34fc4da8fff1ff60fe47d64345a0020184086900721a247dc7fd42f3852e06fc1fa8647012a09d413582791f16105c8028ffb11f215c41978cbd0faa019a0dfc349037e198c179828104a604cc1a28297021a191c69f88430d0616dc5944843a3e64b72341cb750d060a8c5ba93771f62376c2b991c2869306fc1798281052e043432383490c2e52f2341cdcb1e8230a479f43499e7a40146f58ffd0ae600d48e141bf86920d141798297021a191c2e4827123b61a0c69f92dd18de06fc4ce861716524f544218f2d1b963cbc7a08f431e7e017c1fcc47107f1210e1518fb31f5e3ec46ed937711d906fe79e8f8b1bd606fc7fd4683869209c48ed868306890fa64eb82ed01ae249c9774349868a0bcc14b83f503520a1c13e85cd0b92094c09983e90cb2210c1a48ac707a6275c0fd8322908750fc32c8d3f0352400479e8ffb06922b1c6c685e912fd0fa6179827d068a0a5c52880b112f6197a1a4d2ab04a604cc8ba8d6c868b04ac179c29703520bcc1bd85d10cc64b8c2f2863512b6251c42142f3811a025414b83e90692198c47b82f304de476c96e89390cc6476c96e8b751a7e0fd40d48647068a26bc0908bf901aa2544a5743459e7a3e2c44a8ffa85e70fa41a486631a7e23dc0908091011a0a5c1fa81a904fe094c09982f31272270c00d92050bc252f45fc90011e7a3fec7d68fff068a3ff24e1d1d504a604cc47b947085e7291c17948f99fd2235e5ad8a6f14860d6452a434987d20484048808d012a0a5c0d485cd0b9209ec13988d70cb223e41f0801b23de0f4c63c861f183e0d2428884dd064925fe4718ffe91f3235c32c83e904e6476c96e85c90b9a04840488095052e06a447c89af28222d7c112897f09f632fc30f49af99b20a8c65c499d9e8a0a8c7da48f99a7e400467e8f3d1f163fec2fe87c90ee223e48d893d51ffa35fc7ff48f993863c2a46bc27323b60fa4341c2971b2229421f4c3e906ce0a5c17a86c50d060fa42f5827f04c22e8a341c27323b626d21f4c2970d8a0fa413786828d8b4b9429cc539055e0aa47974683a3b60bd42f58ba287d3267c14b82f503520fa43ab85e711ee43ac2e48569290a1a0c19243e9a4aa0a5c17a808d11ae1b144be829707d2267c17a809507ea06a42e68273226223e49b6812701f226744bfc6130a5e126428848f99e16178423f85e90931235e14b8ed105ea02342f5925f13961b1613f8c5f139d19de9ac8dd087d33fa473682af1e750f4e3098615121a33b217ac8d71e7a39bc1599006852f0bd411d8297072f26bc2c683e885eb0a5c2e893af052e0bd44d793070ba2024492a92e325ba1d7c1cb88f724c60f4a17ac2f51ba20a5c971837b072f1d6c2e88c970cee256a17ac2f5052e17442f5812b286a47cc971808d27d61d6c31a94a304ce4e3217ac9af052f0a5c6af88f8852f0a5c11d82f50cc6163462f894f0abe049217ac8f91aa60a5e14b839723aa0bd41438281255650fc3318c5f04a604cc63984479a824c0217ac44711f20a5c95582f50b9a0e5c362861f0bce0dcc1e946c58e7a111e14b88f9072e50fc9558c6f18e6105c3f78339224a197c2188633131a45cc4a58bad08e23ecc81382a71e850bd614b943f255609f41298133289a17242e688f9072e4754639826705ea19645638d8d0c2607fc68d42f5852e09f42e4839723aa099ca1f85cd0cbe1d6c3198942852f23e41cb808d052e09e447b8d3518be07fc68a4297872e23e414b82f506e6024447c9263072e0a5c17a866311ee0f4e0ff873d18c50d1605585e3088d0bd60908091011a325c1fb827f04a604cc931822504a604cc47b866323aa1984615801b068a339214bc8f9012217342e482f50cb207fc39e83d324c6345459982970d890bd613d83f7072e09cc2e688f9012234ac32f81ff240e4eec4bf894b12aa2ccc17a892091f3295c09588f904f235a462f8c8d929e17943304c5f81c6198247cc08d1ad20e5c62f8dd11da223dc4be88f9294e1984218873d062647842f28c8d06e6318a646d4a7024e14c46028dc9175a2ee45d79401176d23e662f88f71da20e5c6e8809123aa325c13f81270cc2340407c875b11f12d6e5ad8c8c9ba333649738c649857094c0998267185651c262fcd69072e09ec139897d07ee34a4a53936d024e03e439e899d9da2024415f899d18be37243a389549b93254c234845b1ce937167d78e71055a4052665cccb0111365e2b8856d202935a609583971d6e09e433143999f563fdc1568e6c872f0e5c1cc925525b90e6609583970bd60e6413791db17451a7e0208ec2873335a41cb8399050e16344024399a32602346b4839724be0e6413f83c70d3d0e662f593eb07324d6411f943528e236361a78d8d0eb643aa6b4c3970bd61964095827317ca2e8e9ff8126872f49541cb4a5786f235a2522c57922dd25569d98955148a295a4aac95517450e5e6c881270cbe087c1cb4d91a856197a6c6ccc7069d361e66392369b0b0de41944d818b02187a6bcc1b31af135f611080a5061e09e40dc4d7b845e2d8a3cac4c90f2917de2fb85689af306d413e4d75844206e26b8cd6d04f9318e63183d08c33160430c4ce187461c246704d6f8a9e) (ReplayFast.packedGroup 6 0x3d224ecc035049525ce04589d892c30ecc4b942c9898e0b222b3c3670acd246e3b18ae48e0f06a438348518596214233dc0411235135626a896082eb19ec0ba4959a65a256249fc4c928a52466364893e8e131b8448c42ef8e120bba3dfc1870f7d1b86370801896331464269854f08ae008c2a884bc960f1854309808b003215a2580c253174515ae019856a95e30ffc653484988b62122572c35b28a91eee3dd889e8f8b0ecc3e2453d856614f2492d42d124906ae0d481aa95bf133c9ba42a59d863b541528e3092a737244a9902308c639da515cf3f202a0acc738498f9d863be41598e30928f251c2338c14928f41ec22d907c881f01045b5840e928b3d047a18f2d1e8a1f54797440d81160064206436996de2eba192c369064924261a7942d121124b64968e7d240639da496c92d201e11b4817492d88d611a480a48bb91763fc2491d42d128923765f18a7106ba2e7245dcff708ce3faa3f3cd1908da3192380c1a9124d1a767f885f79fd611a473645c785da0e6a177c2ef0739105e0528a36881b24842fb41bf837e36ac2308db0837f11b42318e1a81af2c14576835915b1022e06b808b012a0636a26812901f203ec49692448117035c1fb81bf082e4934045840d0b8e172420b808b01ae0fdc0df86130cb214bc29385330e7a063428884510352178469b83df1a662ba457845e18c2a248c48692828b8f317c045441781ae022c0d3c5d1192e1aec64b8c5d263a171c56f87010d39022e92a85e101ae0fdc0df924d01ae069c20b808b137a22ec1fb81bf0fce2bb245dc3e123de1b2489a84ff09ce08f42d681ed0d0a17343a889210ec11f9e0df85e1034e16ec06b83f7295e2bfc4c7441781ae0fdc0df8aed037e17840458b05034e035c1fb84ad145a23742dd822f128e13fc58c83d515a22c1c57d8ad9082e1f9c31786b30a5222ec9348b00937b47048d8922e928f06fc06b81a70bc20fdc516822f0b7652bc20bcaff16c5022e31b808a834f251c331823d01ae36740d38125850e163409241a7882e17845fb8663128e094c09980d707ee06fc03d826b183e277c5168aed160a2c641ae8feb1ff23cec96c81a6928f198c06b827f0b1a035c64b89bc8c6b0bac49045e18ba2035c3308c970c691266129813300da4aac86940d781ae09c447b826f2556094c099925506ce34020c6c5e1294e185ca2c920681af0de44a380d704f60dec2e680e318de103409586130a5e14cc5af85111666126206bc367128e0dec1b9827704f60d540df80d7145a2c1456c8aed15fe1c5a06bc12b18de50fc95585cd0b9206fc6398617295e14c40ff81a901ae063449085690cbe17ac2f38ae4945328a45154ae5945a2c1456c8aed15ca1c5a4a3cc5f0cc6251c646828096eb163433189bd9b3a04924a3c36706f626f4331917127aa01ec0df86610c6630845828afb13be46fc62f8355037e2c1c3478afd06e62bb44a3853115fd26f613a8127294e03e433181bf0c8e105c15f866118422be44de92ad12a6372476485730b8649d416e4a3586520f1c17c40d781aa035c01647e7960a1f9c57e4a29946a0eac5144b198ed61d9c58c4ae5874a2dd458392ed07562b9257fcb07076e2a324c7cb05131e1ac457f43eb8ed60faa4ddc16b02c600b24a3caed15b21ea451646bb928e1aeca6046358c6618d44dd498f95da2c144c78a8c96c72bb45828b6315b12e8e09991ce96ff16bc6864b75960e28b45768a8d288a2bf25b8c3ff194527362b789cc96cf3eb47fd90011f163ff44da8ffe817f086405f890895430e9c1d98aa096770b9c37a4b318b121aba09ac13501492ca607b936692f350d44bc4ad397ee04942c486f093c3466c4f04aaf85ce5032552c76b15a526ce1ae89b2953b521435747e582f61f92541ce7f14f33d341528fbc83170ba40c54a579ce23cfc1528fae948f1174756449b981a11a424d49cf93ae07341cb49cb8daa067c537485b8a9a1564357449788ba125a164c0330591125e238849710b646024e1cf9b20ee1f5483d49b588b61f562f187d4933b0f4417d8d3a92ff02aca6b47d5815611c461b8d7e8be717cc14d42f38faa0bcc54e83af155d25ee1558e6692a33fa479d82b11fed23e62c790f491db29e435e943a912b319468c82b3197101560b6805490ef461443b82ad1e6121de72382a71cc5210e7d58ff705563fa2341ce6d1fee0ad47f4467f96622cec8db463b97e640521a9c1930d920d4a1f4c5a90d950bce1d383b515490a5e43b8b67075e2e920dfc63b287e4aac34181bf1086163414b83f504760bcc33f861f0bce0fa233fc683108606fc31d8c6f255608ec17982970c26317c07189cb1c6a09dc2e489490ec2248c33f86a118ce25d2421c29705e606fc11d83f50d0618eca1f92ab0fde10341f4c39707d20e7a31dc683037e09e4331829707ea0bcc62f88f704d6476c96e863a8fab0ecc1dc83ad16e11a0e0df812b04f2198c62f858d1da20a5c1fa82f30c3e35041cb85eb169118ee49c839687f30a6c14c855728c90e5e1cb8b9d075e2d921cbc3b5074e2dfa1a4ccd9055634621a2ce7b056a40e2179c1bf052e06a41cb81bf052e0d1409582f31b523fea179c345255604ac14b8deb05e606fc0868647006e0d248028571139a3e2c31d94bd0b6e475454192bc869306fc17985c91aa90d1617981bf04f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a06a2184ee873b32b40f6839d07361a049c84b8b80262e2a5e7c0c7023114de6568536961b44540334aeb9c8e12fa2f1c2390bc62baa252c5e9094924d649a9370923708b448d4b0b85ce2abc3aa839c955307d460e416d850a17440b6420f95b62c2c573820f16192a8657e8b93175e283c5e78e8b1775243610d822316fd241e5e1835916a11a865508bf515511a761e98e6c82db05b4142469195360d6455e449b9fee3fac79d88671cd908269b8870f03d906ae486873e831301dc11288eb020600b20b6c18904fa0824127849b06420c240b1831b1f423a4c0b4816d07ee065c04586910116035c4d286a117f2275c0d5861328811a467408ff90d3a3fac6f48a15141e1a44408449b831209f410483f70936241c3df896f079e35d449689530bd2253a483c20904fa241c1818fa10312126c92291d30b0e0fdc6c04a7389ee29ca6c0cd8107a21cf4730c92d1ae9360604591230b920064670897112a635d65a78b8f06b22eda483c5c9041209f40c4849b23a6241a0d5c1ab0cbd241e1fb808b120e3e841738b4987a627565fc8e6e920f022c06b89a50d422fe44eb8b490e0a0ddc46885eb0e7d1a867379001022a37aa24dc209093607644b7831d06063ba47f58ff90cf63f5a24dc6a1063a191c24d46a181163a047748e6d1fd207844f641898116483413e808b0d42161c10489d503111a8635081ff1cc91a8610487ef04fa013c2e483f70116006473294b9120e4a6c668914901661a844a58c1916cd27560b480de831319642e4808b0032474c9228d7513aa15a406f8c1f0f7e06241f44d7b998e488a62bccff051e32e25ffc9070371244605a8910926724cc16c4ba1a4fa3982123c53f229a091a5b9cd3b12e20b521e9c3d3235d2bfe36a856f0591075e2198d0d003a075a104c2090509294e66082e716e527768dd8bf91d0d18d64eb8afe87a72ffc5d042098c6a17442e4827d041227741fb85810cb2022c00c88d726aa0f841e981c712a5277631a827d0b92174404582091d021a7450542098b02196404580c101be44a45298cd10a6214cc0ff81fb0abe1ebc28889dd064e47bc62b4107841210cc00e81071372121224dce810935294e06f85331b01126e7f58ff11ff239b42bd849a8c6b1744529863519370fdc28891ef11ad294e0458c9b14a609f264dc63507ee16ec64d851123de2be46bd83a50d0535ee5318b8f176e35ec5a74c9b8c6a022c13e804f01ba0074059865f224a144473584eb19353c167f58f3b1a562e324b0c0eb12c118d61fb8f011332197c892827d125a13fc31a948f1fd637a47fb8e810b625202780c5311cc92f5e5eb8a069deb2e74538835716b92c865908a2c9dcb29c41da8a54993f176c64f4ed99e8a3b4e5f6900e9da338c408a8ef29d9f0a3c7224ecd9df23b541568e309b133fac6f48f891fee3fc402f90d099373fac6f48f891fee3fbc7f68d8919353b2650a835d13cd32862ed8ca09d8b02dc22b4eb9a272104205fc34d0696331c10f85e9017d36be05b822493ab49eca4283268c6b022c00c895504a218d41a6456b880204c42b546a181160064128890d081a1a8439f4545882215144ea49dd811600644ee875525d929862bb8daf2319294e7478947009e4cca525ca5314c20ebc5254a35946a0cb2758d47901b53ab65318b4f171e1cac5db4ea38cfa12da749c63912b12b06009843294e74e941044947928e41cc79a906e94331cdc30e49e993d2123c53949ef9432032c06489ee94332b040628a189d1b07ec06f4e8b81da4a12744c433282642ea742c5ab1a193a068d58ff09cc73a9c2b446438c86398a732c08b01bd398e08482d89cc349c42b44e5f97da372a529c3b5074e294a72cccc706991a6e80a8ffb056a39c2207c00b081d020e01b80828d2b4404a0b45418d36150434a4e5781fa4ffa25ac4df0969392e49584809c932ee45c783b7156116be2d784329c8f0bbc0eb445fa106421422f8e928b5f46742d74e4381a2446a15bc0cb056d245648a8ff49c772fe45b34857835207e442b4e338c9a3be2717cc951a3a19ec67b41f383e60892714c3e1028e4b226a2c75b1a89387e02091ea9ba3022c30e49158c9a3fda396c72d160224526e4c75d0de1308e2c48c1f184536462b9927721b536362f884509aff3afc2af8b809adb167c7c74d698be2115a6afc4c50e8917c62f685f090ff51f443f4d5b8a322dba6abc51909712e8e5d18041007a38c2659ccb3270218fc8cc4917922e32040d44d5587c21afc60f4cbf997e25c26a9cd551aae354c73e4d5788d6117473a4d559cee408c232902e9aa7117c8134aff95fe2bb2676c3e119d934de36e80d090ff21fc3b04d3581c6311a699c51f0ec1346e64a8cf710bb132442e4ce58d7e2492273d135178e139a65fd2e90c19329e1968d570651328e73d8ef720763f8c80981e10e3e24fa631c75701c6318a646c2f515f1319e8048eeb09923fea62fceb715f131764b88eb6986f3fe477484c91fd530ae99d86970cd63f82371c6e3183e52aa60acfeb1dd213147f94bfb865a2fec1914bf39256121a5d2c64105ad2e8e73880391dd92dae79e828f1ff52d8e2c48d5a96ab403c7ef90310cf63bca3eac945171a402c8068f8d201e1f547d749b59fe23fac7c48fed1f5626d47f746af869a1b0c3574b338abe2d52572d0130776) (ReplayFast.packedGroup 6 0x27cc4fe871713c5258e1ec83d516811f5e1958a3705f22e848dd8d408fab18d45fc8daf15c11c065e58b9317761f5c50746efa0ea40522dac5571add12d673f846d202d06360c6812a82df05940b78700831b063425a81a9009a50fc0948bab18f112d6188818d831a1bbc095818d21f609dc04588472436185c8b984b504e245d44de8d9b14a216d225ac12b031a0dec1b984b521f60f3c04587330116211c04a852f0c2e45cc4a588ac8b6b252c3ea44b58256022c0c6837b108e0dcc1388277255650fc25a81ff0b6a45d46cd471192962a3a2dad2ab21f6022c015899d18c645ac8cc894b238224044a2828f202906363888533025606342da871112c60d9c4e94bcd97260ecc55a496385f60d9c4b149d381164f8c8ba8f0892c7360c79143a182fe4c7c1d047118b6a06348ba828106ce04aca1f92ab096a099c2ac855713a60bec1b98bcd0a52258c19987111a012f36045861d17992a063a4941e8b6b45d40c685b5065525a6786902c8b6b0a044e9943f255604ac1b3808b096a51fc13385b5005e155c8b98d9b1832022c086833901ea26346cf8a810c9a25a45f48f4298330a041b38253074a0dcc1bd809518312a065408f4a9e1b3d146f8896920310bb601182ed1ad516d6a3f82670b6a3c32791cf9d0e7d30665828ad915da1cac5164a819bee25a480f49cd945a2c1456c871715d90636095818d009e022c4e68a7f8a6618724e6d43f18f10636095804f04d20c3c12882fd25562a0453f90f509824aac579810d031a273253fc12b061e0bf49558a8115e64d7c53f4a8184d203f45f2922b0eae439253fd43f25560bf41b9830f0256013c134839b1502393453f85330a5230648be894a95034aac1cd8f8f14ff319c53f418d9e6206347928a811e453e3e902894b0d4127368008f8b1bd640248028eeb21ae00cc4e64a7f821a29fa7c4c90119a9332627a8cc89f0f04bc7c04f83806647127c0c3fd00c24ef27bfc5750ada40ea534d48b14d206045214f798b3e097a784d2ab1e111c060fe870103e13d7e3ab873e8ab71d049f1855a9b1f086ca5094cc979b022c08689010c6a2f347af41bf837e363a68dccf91a3634720c6cfb920763f8c80990391dee13241c74095812a0632485c90b226935c66b88286831b0de40c64bcd9c1a42544b4908a96a72e4c5a9835917992d765f18b9d06b22d72495d06920d6130c8314917a81648d449543a183520e82322c645122d3d961298133281e474ca624e2f9c5e33fa791cf231bed3d8e4328f63216615d48584f638ada15bc85a4a7f9bd63e2c02f8ffb1bd629fc80242efa22e0bba6ebcbf9239218d2041c037262e020a6e7cdcf1bad190e6d7931e85b331fc16c8643291d1dee2bd877a98471d546114f618b264cf2543c6fd150d3cd65228f4b0ada3d22151c5db05450bbe17785689e3318743a085dd1e31335680a903d1fca19ec77c41cb8396437466a8d689e63405c7d78fdb071e4052792cf871f2e3e641c78f7e92f725ec7504f239bb637ac6fc838f1bcd3c867e7809f1d41363e70a8e1108ca369a203c4071e7e15cc8094d6d9e42363c2fe87c90f961dc43ba8d6d203a456c7ca4d8f9b1e3d22790d00b1f1a456c4208893197a404a78dd2b91e91363e7a08f2d1b1e32f2213d02d084e40626b6c5c3197a35b24d7c9af19f93b3e7678e7088070ed492e40d9803200b420180d89cbf397c6f64e8b9bda04547384d878b122a72672cce51af52e0e58082668ea31bec37c8b828b731d842dc875099cb1ea46c34c8f8596042a605cc0b06592fce05b8bf298e7229c2b993b68fe71e2400580868dc71b8c1084403929a05321b7c36f080512d6639872885470a8c3f9413d827a12d25d2c36b19c927663708ba4912b15f44ec45678dc2159a1c7c2ab071d214633b88948bdf086c42842cf8bde0b3a4d6c24113592b4e11f8c8e9353006404589a8955708ec55540638002018a170c35b05c106460c8829c80370f8400d48ed9b9223b2563cad30cc5100e35f84028667090419947a984822b1a313c3570f51189631286270f8d0bc6725848305e2040a721c88b0a810abe1578f3e89a3134474542d785ae0b4c10d91c8951f3d14147900e855f3fec1578e708bc73bb47738ecb1daa3bc477b83fb0af6178c76347b59df63f9c0978efb0f6a405a26bc26109ad1a863508a8e93f7031c4fd4daf8bd6510492f49b99c86190a252c4a5032a26e2608cc1112e10b3e16793fe894b12946d789b890ab21548004f19a53e0be21d0cce7074127a60c38943998e250a0e0c1c113d13c4624284830c7e10ca786cc8102fd07be0f7919a9e17005c9be4ccda1c61442424c103090d117e666845f098621248484f07898a403a735d0131dee40ec43e8fe299d7254c29389b88e1339346754105a742473408242f78e120bdc78341059cd652f42a681049e1353141404f0791920b42666cccd21113aae030859d09d610a274ac1f1171524d6195893516dd3a4e08a8dca9d1713c425d4e819e9a2e3480b4e6ba39a52f438493c905a1391e7a28b8d201d36066db8ded1bce19ec6fc4b8784a604ca4b2cb9917c20edc55d4103820625925bfc487020626e228dc51b121a2dfc28e8b86909311a422d8848999b333474a41f183e208925faccc3057e14a441f491b94c62edc5dc8a0b12362d3a424c8491d55)) (q (ReplayFast.packedGroup 6 0x34520c4d1171a7644fa09dc5d10cb2018c26f890f153a35dc09d84fd0a2104ee04580190b9219642f08d9c820f254c48d8bae80c7018c6168a9d1a4a17442e485810cb2022c00c89530bd238dc2b4948524f604ec0838d850a4a144209dd27b290a19f4360928319a64d1428f813b002a008c94d818880c72a74692858100c62be452b8805055d018e6168a9d011600640318adb1c6239140c88e7e80c72a74031858115f225f440289a280c730b454e8d250b92160432c808b00322be437f8b5f15b6018c2b48ad30bd20a9453c9133105e20e441d87d3130e3d0c797918108e229cc7a040638bf2157c33e927b1b3a4a0c5b7873d00c61b144868e88985b2a7433b8d25185931266c98c94985b029467f8c1d184332e45c68cfe983b11a468540638e8a32dc7228f411d863d3479c867b03c2018a60cd35f0925292e9f28c7f069910f611c843c938741f44e18fc4831f063c1a54a29949628a25f5c4df107d2fa66e484ac970f07ec02680e101be008c04a84df02e52a465488cfc8d2b048434a8b8704fd2eae27192a8974343f463b4a7b84ca35ea465c04117d508fe2c0817f047d229604a808b1dea2c8430093a28e9f025404586e794f628b2167cbf711ee1d3a05ac0b5059e309c373448189020b3c2414723a15a42d42638f148da30634143464f8af61a622d2cc6f03190ebe4bb91ba80033df400086010ed218ac1d786fb0c9e1b442d2464f8df61da499a88a51196193c36a872296ff1c7c1df4b09832a2442577c66b1b792b860d58a8495b71cdc26e89df1b3a35042f28cab27992a865078baf177612345504107820e2b065bf8cc2953b348c24946ff8bce1bfa530c095035a3ac251bd1331c8620d248ec4c912391a5e2c18c4c80a3014461245618cd604c43d1888b1dbe056c34b8763033e158223bcc6d197a32449a58477196927ee616834c93e7011c0d98f2a813b21cc10b809d09d9103e3c791468107103c04149e385ae4b6a4f0c51901a127066598096903b09d40c647e3817627223d4cce715a61ea41d1472d8b061bac26e89c10f5d0efe79483830fc620741df45cf8142095c943927283931cb435c41ab8352172c2e781aa82c305840e449c18e5e5214731499f88ce298208bc231022d260e7ac84611eb9062e36584b70315124e13b84929303106420d854d15810b6616c8c48929f3bfc2308efc8363022c6808c1d036205b24a4c0a11ac500ee01d938f1a91251e01d80351b450446106811103d124d64fd8b08921f1cdc6c342f78b061d844a48a9c85db06f48fd42d38b1a0bb4a2d82d285db093c2c682f70bd60bb431c861a85db163417b85eb12b207441768c6b129d23d64c08a06913f07ec34a487f8c3a19642c08b5e90af0cdc1b747d58cda04bc62a46a9845e1ac41ae8d3c8cab0254288464586220bd214ac5db05291866a5d8654847f50c44e0802a832313243a2402984f60fdc1398279047e00a4a53812726da46c407c81910b96173c37294350aca267c8c4808b10fe1aa460f86450c311aa675b8ea90d510646014812701f2529c8d8936d047e09ec1fb8273011a09e4048808b108e227c016874701f2462404a808b180a486c4c189b480530254139823f04f60fdc0458029158602cc06a936d23621f54a36852f0a1218740c847d58faa1bac014809515864db48d880b304e608fc13d83f70116211c90d8191832249344da47d5805202bc090809504f24db406080a5044a09ec19687d50a5e1cd407187610c2213ec28847d5812a09ec13c8273047e04840148ac3015e02cc06a936d23620304052802307ee022c30e8ca713c2140c0c884ad128e1aa604a8a2f15de2b6c1ab89b48053025413d8279011600a44818241113e14243758857065100a613c827b00521bac7608cc4805309e404690fb0052024407081210182025429881fb0a22029448745b58b0623d211fc27b04e608fc3ea8935024209e404585b507c62f948808147105a0ca22dac935047e1f54011808b1b3651cc9b186a90b6924d611f87d50046464c4cf893528e631f414e49358116227c3ea8023108e464c14e47d58122249c96b89028323022c13c809104f6211c04a87d5126a048428889e31a562544058819093c709cc13d8095126a326a4a2c3f711ad24d6045884704f21f54090827b07ee4db4046889f04e6025449a89451a56252c2158e2911ad2516045884704f21f5413d83f7012a24d49aa8d2a926b0244058853101c11f56093919327fe3ada303c5750ff21fec3fb88990a9622bc21f86068a73333404b449384da09e40b642d78b1a177413482770bd6448ca4c821b11ee439215fc37306ce0de400c82bf0c3a4f8c3a0853307a6124c187858d05fa09a4737942305ae1f52249ce710a6639141478bed19d6254c260883f092602f439e8934880f2ed4505848f17590afe203837306f60d9c1bc88f717ee1ffc3b08c1f0c6e0afc18782fd129e51042998b48857f0a041299471003a4b6c15f895315f214e4756440786f20dcc1bd840704de452c13a807b06aa18742998ceb156225149608af9176e282c5c78b2701d61dac85c4945975a2a3c505848f1769101e1378379229609d41b9837b0c8e23dc5fb87ff0ec24b6c31b8c21080e35b415f895315f22edc5318b8f128a295c4d98bec93a71a8467e499d99fa0784717471793ea) (q (ReplayFast.packedGroup 6 0x43545e540f18996355c0118442814719ec43e82270fee447c0dd90c90cda04bc11c84c900820fec07883910bb61f1c05185a30b3221c2051c05b01461dba078c6b307b205e4097823900820fec40a88191026200c45f8217111236ec9cf80f10b3219242eb82c10c611dee0dd9329245230e4469844f00b6085a339c81b223d190e3fb911e81a70ad42ec80a123164a1c06941b1a06206c46008f988a4313ac33981e68363193481d407d899206c2008d00d1bda39c41ff80a10bb214843d3879102ae004403e80ce8c1f410c0f08e828c0f19b48f845e3807200cc0208da68b472ae4462939e8a8b15d42bd90868a7f42647e38b7f1d2d145674d81e121090bbe0f08039025e19b41c18c5902b90b5e1c78869214506c62bd812f0cda168a091c3df13a502e613a8d2302461634001830f05fa0c5c18a823b06e602e417781b105ae07646c042d781be041a0d8c1b11bda37e46f58de70cf607645fc413b9c1e382433d8dfa8247048c03d82690a6604ec30e412385ae048a23ec77b0809048e691807b00060c3c17e8317062a09dc09182bf133a3192224c1e119f90bbe637881c85af02e4027830f062e037c070808b103a02bc30e897519f9048e091881c817309dc2c6830f05fa278c16b80b90c86497c47b839e831b40ec3368fe280070c54001818d1df106c6849817f05dd06362c68275049e43d4127826904ee0c5c18a8efb05fa06341698c95057e4b749998eed1dce36dc7798ef10cda116c2f1418d862e0c5464a881c81bb022c5054003862e0c5477d8575031a29dc38f80dd036211b401e80031d7214fa001c003062a3bca001c317062a29dc06e800305fa09dc326840b194510fe2ba869923c6236a0d8c315000638c206ecd23062a3bb2001c317062a3bec53b82fd0006164c2108a79098225f2001c27701ba0c5c18a8efb14ee063417e80030362253c53c866d0e3e15d42248f131db644241c18aab0efe225c457843f29a511262308ef08007037418b83151df629dc38f818d0aea0bf4002860f000611f4569889d1dfa20dc7638aea8007324c76b8edd00063b6a002c31714f1000e1fd866d04721c7c2ba85d904ae181c8a08897113616642cd883b11161a6434984c30da616f42a28003000a001c2248c0307b20e1ca13851495d709d46dc4ad38e3e15d42ed847d112e2aae88687f71555183e7818f1d1dc60e0c3074aab8cda2fc253cccd126c6207206ec0b3009e0c5c13a85a501b925f64be8ee68beb17d469b8e3494ef0c3c18a8eea831b0c54187818d1dd529ce34c91e311b1063618b8315056a29cc13a8c951c6206346684a73861e0c5477582ab1da9291e70482ab1bbd28f62998e6893d300cc8e143cd945a28f45328a7114460f3452640c986d61592012c0c9193a00924e6c41d065926ee28883f7226a235a12fca930016097a4bec38f1da904de060807b026d134e58c84d31ca6005400b8d7e854715e41514973816e040c22a493d8362136c3c0841916323aea0d8c1b112374094230926520251fce01f8987268e1fcc3e8490f825e19b46784869825e19b465d4805833e055a0d8c1b108d6291a0d8c1b11d690ebe0d483ae887b100421e460b8aee182a361c57119790b6647f89e88213042416c41838d8652c20b0c18302c1171e0e885c680e301c464742cd81160b323ebc40b12951d761278aaa8293052457545458ada15123acc75d1a3d0bc612082f08d832c346a14687892212345e0467d8cc2018c32f4677a85e2d922f0c911053913f622b8bf308a113ee1aa8e5911ad0cf6890833c859b187427d8d2f09f625cc27e83e30bd6486c368809101fa29fc1668bfd024d14e67a28745201d13ee27d861c8a6f14bc28844fb89f617ac14e80b9277e497a27dc0950bd64d6414e8b0926b217ac14e8d3509f6244227ec5890bb911c60d489d7075e2fe20e3c58b038d111e1ab8020882f16dc13f43e9865a26ec965432597ba0a12167c5730c9a11ac887853c855f01849d4934a8363119485f41078116018c08382be8313167c639407589b6022c0318379020e0afc09f82cf00e904fea5a8d9900d201ac53b407589b614bc031808b0276094c09982bf027e094c099927900e201d453b413f8a5e111c09dc08b00c600645ba8280820f1d7c3304063820e3c04031410780c603046928a9d01163a34052920d0ba217242c086590032243c08385110bc22d7c06f91290c3e1b240fa85eb0fad041e03180c11a4a2a740458e8d014a17242c086590032041c0fa813b003a02b474894e50dfe24f44e481b08277018c0608d25153a022c74680a50ba217242c0865902762d7c06e8045220e52da09dc0c11d1a483420b41079cca018e54e8d250ba217242c086590116006403184df02761d743ac813304a635e4288813f031209f418c810709e21a1c2b485e912a6315a083c67707be088c1f083dd090e041c5fc89cc820f0f840a7853317ea041a0c4c75d09be09ec0238f0b02e614e40fe852910d104fe09982530eba022c17f937302da011c29c413b80c6137c54e85d10b92160432c808b003204ec93d813f15a62c1c5af86ff03120be4a2383050a6d062636483471af2144209dc5d10cb2018c26f890f029e2a7469285c90b02022c00c813b0ad22b4c5838b5f0bd2062415783250d921414083432587d20c9428842af83fa) (ReplayFast.packedGroup 6 0x3c475f90990baa16741fe854a837f000c04d8033001a04bc11c80b921460ffc3be805f00c23e7c37b909881a70c5418b80b90e4604ec001800d033a447c3fe88410136003c06990990b3a324447e85d508824e1c85140d3817203c485180ab01a50216001813b001a00440ce911f0fee02e418b8f630146021404d419d8146003405c838301a700147e74085809e19b4019812f0f3e22bc0ae869903b20ee41c88fcf240a0b5a008c00d0276028c001809b01720c5c6918f630022034c0df819d0006028c0f0809b00660034097815d0f421e1405c8269214e3e7c08a805f0109067605c80110006003404d80a30276348c18b8f63037e034c0f08033025e08e418a87230426067484c80f121460ffc85382691d5204547cf80cf00be1dda0cecf6301a606fc3918213098e42c46b28d6103c200cc097823907fa0184157877d0ee61de43fe883d0f46432488f8c9102ae429c2aa8181070a11d40ce87b084273c8405089e1214506fe06981e1025e132470f40d38cda00cc0978ea10992387c209845d03be20bc38d92290c850046051813b0e3e02e418b8d231ec600340018011037e078415a82c1077e034c49f90ab1f9a278485041bf8e3e19b422e8e9e8023028c09d871f01720c5c6918f63001a19b404d8003061e00440df845d1cce25ec1c185db155619cc44b94d30c9a14520dfc71f006604bc0f082b519060b041df893f09823f2c0df8fc901a7119406941bf8cda08e428c80f10a7e06fc2758d57096e008c2af8456837f16741fe82af2696026441e888308ad03c627880f08023028c09d871f001a000c0df81e1056a19cc1c091b91a4602e40df80a302761c7c006800303c224fc15a809b006604bc11c82751d5200420dfc0a3027602e418b8d231ec60034001809b06aa06fc0f4c4c91ce106fe38f866d006604bc11c87d5121e1a645398199115e22c463a8c710fee2264864911f070e0eb40df8e9d13c23a641ff85d929a61f1c32586250b36167c59241bf90c219b411c840104264cfc28980d11d321764a6987c70c9618942cf853a836334dc8dc413b81720c5c81e8d23062e405c04d9031000600cc2338277207609a40d840a3861e0c5c804830f1a4602e40518d4d1a9e00343368003013600cc09790870a8a0fec2648277212a29cc46c867b10fa1eac3b1882f033a06643fb877b223d028e69180030146132409d40a3801a000c04d830f027622f42ba866d006611f448e87ab0e321c5441780a3106104ee1878ffa8137000c006812f04ea02e418782fd062e0d5469182ef037e383c6208c3f0a8a3824264813b0512026c6d285f50722382c0ec84611195026e264804107f619b4097846d087e236c3ca88cb0e321c544178835044e076c3fb888b2192447c99d817924c21acc40a88191026200c10b8889067e026c2eb8258827709d4691830f037e382417783171c1e000c020800d0cda13241fd80b90a8a30fc620812f04720d546ee85db027644cc3ca88cb105e20d44198227221a1fdc3e3888b1132432488f8699267605e41c583890e3208540f4844f227a0a4c079862510e1085635a87b70f66200c44285a1067d04ee177830f037e09d46918e09062e000c17e846d08c23694705804f240a076409d41bf85de348c001800d04ea0c3c18b8315037e085470b825708ce388212bc275062e0c541878003001a0bbc0df82151a46385c0978de505fa095c1c182ab0aee232c2608dbf073a2b9a12bc21503c236cc6f283831a46385c0ec82ab009e110a10acd230cda15d438f82150082132449f838f0582193c0ec8da1116a013c41b9395240a378210ac71f0cda04bc6ef8a47071e0e0c4348dbf118e19cc70885191b4e07641ec41bf85de348c001800d025e09d418b8315037e385c2bb80051b66078423688cb1b7e278470e846d056a07842bb8948837f0bbc691800d04ea02e40018317062a19b42ba871f042a22bc34c84c91b7e27840028e111b4e06fc069421585de348c00682750172000c3fb8861223e001410a8da71906166470942158e3e19b4264864f087e24fc45883ad1132095c6d580d113c2144c10a8dac85df348c00682750172000c18783171c5a383470a82ef1bc6183c43d879f0f46218441a9133000a06fc06889e10a26085471242ef862e02e413a8e2d0006348c70a84c9001a19b41878e0d07060bbc88f8db10ffa1fdc02787a5115e21ec32781d9077221a49028e1a8c1f07640f083911b6116664f081bf01a6384222ec041099211f2221d411240a0e6c70e846115cd0e460279302858300e40f087d4801b09dc17e80b905820034691904e801b0bf418b8fe705820c3c691903f0e3e4124826864d0172166422e9047001a193417e830f1a4640fc13a8dfd062e3f9c0018a791f820aac2ed94d3112e226c3b8883b111635cc825839122fa02cc2378443192241122cccbb9176a3d7c32d43918a261464823845d12fd0b0600182fd062e3f9c13a891d105e218426480b910ca010418782c1026219ac70f847d07220764307871320864164109851307b2415422d83f51c910f66027917d0166185c06d43919fce19ac264804108fa1c7c7ec42c185fa0c5c7f380030992010405c830f0582132c82e905f2082415c38f864d08fa15244cf42c185fa0c5c7f38003099202e41608baf08ce3f7a160c66320b2)))) (q (q (ReplayFast.packedGroup 6 0x2d8414940a59972028c64a803f000604cc0528d130b3e02e4687937319ee19b4a4f92651a3221445b884d31a0902e665c80a51a26028c64a803f114e1f443d287c910c2000c33584c7088a12ac89787130a26076467940a59972028c64a857d007e027c67c81330b7609ec4c38c3d0f921f3c87b88611116029467b93731a1e19ac09884c7088a2bbc25493470ec6158419e8066814b32e40518c95130e1f3c44587d10f4a1f2443087f721ee04cc04f8cf904f630f402f85bb0afa00fc60d812f0cda43240528d0f098e111421e84ab267e44bc57793470ec6070c2b082270b4603bc12e40a58266027c67c827b187a017c65c80a3192a261c3e480030b0a15f401f83df07c613349b48e5318ca21440098af12682341468193c707fa113c66c40a3a20a000a04fc00306aa027c68980a30172029464a40b98006027c87c8d12814b000c04f8d1326da30f41aa81330442053c0cf81b9014a33ec9af8d0f098215aa052c3e1014a0f74256813304a60f7c11183e301323af466c9365051a265a052c0031a46027c68980a51a3a000c87c8c950d9a04cc65c857d130e1f243e787f711162bbc6879373072633da052c09f1a26000c0528057184902960018355014704cc129936d04f9027e1aa813304a616ec04f8cf701460c2c13f40a38b76027c67b80a3192a4dcc68780031a3a15bc36a8aef116e1f4c4778d231971028e1aa813304a60c2413f409f8006027c274809f170e04cc2dd83550006094c1ef821d07ba34746e486d504fe0c6c9af8a8b19f9027e09982db06aa000c64a80a3013e347446f84c126be0ca2051c1330b760d54052409f883e000e09983df07c20f7467f809f000633e405184a118ca02e467b8b8726c60cc464a8cd9033a347418e8cfd07062cd456a8349076a1cdc59f40a584a60a12051c09f0266000c2dd8253050a028c060800319f204cc1ef821d07c20f740528123026a0c2c18e8cf7040233f4134833115320e9c54b4135992a028c060800319f2027c2dd8cff02660f7c10e83dd1a3a372436a84c911be33dc18182011521048e0018cf9013e16ec09983df07c20f741848321063633dc68e8dc919fa0cc436a8b3d074e2d2a052c0a3013e16ec0018cf907c20f740528c9503660c845f440a5829e028c0018cf9013e33fc09980a5063a0c0c68e819d19ed0296060821d0529028e04f8133000616ec9fb400399fe027c0018cb90146010c4538c650fa220dc09a8d0a81470304051409f842a33f404f813304a60f7c3af812317de344c12c84a1026608841ef83e119b2319467b8b870706029464a800504f233e40dc8c3d0662067c520412387be0f8c09180c1170e4d3c25080a5069204cc1ef83e1000a336412f8cf68247027c3f38cfe813f027c10a8cff02660f7c10e83e107c633f466c93c71a0a497c9b1829b0532346463285d50abe008c2bb82b505f233dc091833119f20a5415a83df07ba0c5465c803b242a0edc5714123856a0f7c1f083dd15aa2b5c1d483ab0b9d027e10a8213013e048c6898cfd192a001467c822104f230f40dc819f26ca0f9c1578a2f02660af467e83df05524b5452742af87be0f8c51283a71471048e04f8289042a087405289af055d027e144821519fe0f745c382c1135e32e463282dd013e1f443c7927303b2048a160c21506122e1c09983df07c233f46328cf7000a0aa412fc38319f20cc456a4213851208542fc825f170e19fc1098321061233f468e8ad319ed084e12f8b8719fe084c65c425f8bf20a2410a821d04be029452882af81820a561008293951a09a62248c9484bf001410a8c9519fa33e412f8cf726e612841858d0f1906347212fccfd02660f7c1f0838306622cda12bc08f012600b210ac2151a2633fc64a804104ae096463284a1014a4d8c67b831d000a336468e82791afa33e42bd84c926ae4de461e4259983a33fa12bc215192a344c12c80c104ae33fc1ef83dd26e60c1c6878d5d1a3a04c42bd9133106a222c4658b1b1dbd095e64a8cff04ae32e4428935b077634742608c331891095e12b8cfe84b333fc25080a504af0c740028d1a842b344c5c38c65042a3464031825719fe118c682873d12cd095e18d8b8710a2308210accff063632e45c3821390ce3192069c04709be06cc06940b98266167c67f84a1017232e40528043114e2e1c3e48c8b18d243dc198825e837f15c4957419d8992237a09dc19f06620e0c52041358ae23032069cf0b02e502e609a80a3970e029204dc12f02ad02163978b0080fb13c461740118daa31b2007c19f1a5900360818482800704ec0518003013600cc00684c90af619ba002c277001a04ec051800300fa02e4002871f0aea19b415583830bb6447c55587f9112e22bc3f086090d260a542de800f11f900160028085000604ec006866d014601f438f845d1f5d00160028010817302e4051813b00fa1c7c006866d08ba000a05cd013010b36a4008407d8022013c8818011009e04ec0068003010a01f404c80b9223e1ff43d28c5110f502e6006813b0cda028c001845d076219ea03ec13b0006028c04d8033001a02e403e805f01a61fdc88f8383000a09a47c240d3905e247203ec3fb025e08e43b787790f3e22bc3fd807c810b02e418b8f630022003409d866d0472000c18a90b1033a447c3fe87fb010a1c8c06981bf0166) (ReplayFast.packedGroup 6 0xefe0018c2283e7000c0f943b9800617c21d8c0031a690ea60018d8c874f000c5b1439b800632021c9c0031a190e460018c78871f000c5e8438b8006271a1c4c0030e650e1e0018d4a870b000c21843498006340219fc00311d501de0018076867b000c2a943398006307a199c00318690cae0018c4682fb000c0be430f80062d5a17ec00328f10be6001943a85e7000c72642ef80063a9a16bc0030f390516001814485a7000c8cd42cf80061d82112c00304490b065dd8a0f091a2eba15eca69176a2e3c5a7844714c50abe3cc8a0f17961244817429786b22a6a038c07104fd0a56030848885272c1455e8b7d17be285453e8b2e851b000ca3c870684d309ac169425f9bee067c77c425d8006184212ccbeb246508de00189b08447283c2488bae8443000c4db421d89962e0210ac32b000a0c9a109d2e912e212020e1c2cf24ea09320d5c2a722d10636014812a82cf0f4c04a8a2314c6032c5164165800617820a6c08f037104ee33584c702622d3209ac73d232d047e494895a815727bc49a8a8c8023167c5d04007861e03bc11d804f124e086c10f8303029a33ec02780f9026a087c181800704da0d2c05a812104da02540868b211b11001e0908285000e08ec0278927024203fc07e810d0155001e181831d01de08ec0278927016a03ec09080ff01fa03e404a810d065e1d1c1328ba5119a10d400383f7024600449268de881df08ec027892702ca518a05ac0ff01de52f408f80f9084a087c08680fd01fe048405a823b009e249c077811f0156001413682e90e9a0cbc18e8007024600446fa859d1bdd048e816859d20310046086801120763bdc80e8fe300664324030943280230254045859d203e3fb48108eef0c9a067c36a8a88800f09b400280110baa048c11c85431fba3f8c7ef80071bcd048e0b381231bee37c46f78df91bce3dfc69083fd1885048e09d902f20323fc48188ef31efe048a0b3d0392076063477b901d1fc63dfc86483fd19bd04ee09d8f7f0ade40f209dc007203e3fb4777864d033e332a003c0071fee40f477c8123833e1b547c140078c9a338c8e1888d00661fdc77d80071dcd00466cd812d002102ae001831d04da0014096821b0bde53149d085570b2e0c6c1818011802237dc6fa8df11bde37e46f38ddb1efe176c1fe8d210472310a008c0ab205a40bc80c8ff11fbe40c47e18fb51efe176c1fe8c43002102ae8b98123204a3bdc80e8fb9015600cc11b8f808247048c3268ff7207a3be45a1901e824704ec0918fab1fda125c7f7413ba07a3be480f856f13d1048e7bf8ce3199622340cf87711de2321c777411f816a03bc13680050476013c49380fb024203fc07e80f9012a022c0868123232e047c8008deb1fd2435c9a8900521ae0014027823b04a20ba449291351a8a1b1c21a895f1ffa30a47fd411f816a03bc002919701fa08ec0278927024603ec07f80f9043e171c08f8265245a1d7423883970a5a45f208fc0ef016a013c07e8005232e08ec493812304da171c08f8a85072d047e05a8167064206ac07e823b009e249c0778123000a465c09d85c70242025408f8df71f763be47f2819f070652b452f4167835602d402780050476249c04a832702ca059ca3641ab81de02d402780fd01f600148cb823b124e048c09d826d024203e418589ad02960ba40d5811f05563dfc3668ddb1f7a3edc1648ed4835737dc81c903d206a2bfc77c413b83563fda091c21b15e60ba42f740ef816a03f407c821b024603bc18e8c0f000a04ec42141ab85563eaa09dc0b5009e03bc0908005050a0c7411d89270e8e048c190809503561bac09d41ab9f1637ac7758fd9033e0cc4521413b816a013c077831d000a465c11d89270e8e03f410d812301f2303c1cd83210242025408f8df71fca3e5c77c813b1f75047e04a808b023e180c4aa4135980e0382077c0b504a202d4002823b009e249c3a38123024203fc07e8095011603bc09a85d3260e070c10983270356059417983cd200e22947f442138006022c2e981c3042602d4983823b06361b944d083d103b223ec66a42139a4602d20e1c0b5009e08ec07e821b0dea32246704135816a348c07e85571b36048405a804f01de172c09a8005024608ec49380ff01f2087c10d8095038645cc4dd89b4838702540b3814d096211644da83f709f504d609080ff0269048e05a812101fe0c2c0918135937a03ba091c0b51a4603f407c821f01f602d4027830b06660a641818005232e08ec493814b135a04b407f8b6f02462cac14c8b7705163eb47d78fbb1daa0eb42bb8e1e8247000c63c852b0a6a45f44a5829716cd03be001881d050902d6001812101fa022c0778e57024604d413e80b5108d04d604580ef1cae048c10f85ef04e204d43a68846826b03f407780f90bde0b9c14c41338af215cc81c412381de04841408d070bdd03be0908d9f0672294407d80ff01f204342128123026618ec077894b08ce114c7a58ef90afe146481a84c51ab23114695805f04e23e5a077c0ef00c247044c64133a1f6048e0018a5102420a1c18986d081df43448d0857f1e9502e600187370dc5029636a8efa81471f3c4458aee813f296472040518afa1fca001c09f19f200140528d1d0006107c028813304a60a02028c09f19f2029468e800300a20c4c4288c65014a34740518003043a)) (q (ReplayFast.packedGroup 6 0x28ac6088ea90396437c89984c9105e1d1441d8e451e863d2c59c846f23623d0442282a285ef022c03b4271a6da09ec54e8063011609c467a849b1e0a37644a8427180c609ec1fb827313322a742e8808b04e10a8e1518063205e2a747a285cd0b92022c00c864721f610748d68e771de6130429e824d0a9217542ec85db0f9215a48118fb510c2034428984af095640aa151ca9d1e8a018c817808b05460ac431e80df03fe4002151ca9d1c8d09c66bc92cb1caa2552124cf451abe3bca122c65f168e252a03bc04500ed072e26e808b003219f435580988273000c96940d98ba21ebc33a808b00320bdc04cc5d10f5e19942c193751c72018c60c86390396036413d831306320de428884eb11ca09c416e813901323d2c7a38ec31e7e28cc8c64139a0563bcc9488f0723c9026609c8475013237b209cd0350492404204cc40108ea40547ed8f8d0af20ac409c82a3052209147d783810132524a23acbed051e13142338ef884e33cf47fd8eeb13d6400a06cc1cb183209f49b680d8839717442c182710c72333c0e580d928fe004c61241cb92320b6428840d980c6306423d86eb08ea0c7c3d786750b064dd471c80630b92022c4dd837f281a072c04780931cc206bc00180d8839718e40e544758dd61ebc33a85831c72018c60c9197181611ec4dd8169281a05ac23a8b6b13ae035a23ac475125911ee79d8feb11760a3a12ac6eb105a211c12a844688c72e347a5445785761d943204451a57a2db2217c27f050e01b45c1409d91c20272212c8e123210f86470928887bf2384a1443dd91c218821e0c8e10f81085e4708216872723843a9438b91c222221b4c8e1110d0bc67f88ef3024637c480c93491b2a370216ec2dd0d3e3cfa16ec043007e3bb2157c731052b16040318237a84609744df420f935a24220fbc27f19520a1a0fac6390cf907ce75490232002403c8178e77056a173a0e7c06b2595071e25e8b6e83174f8c2c094750dfe09720bec0051e89058639e85e90c6e51f48b9808b0c3e071c2c6802b0cb2022c15f82868217133c61740ad83e60f4203ec4cf00f9000e05680af000502de15882dc80ef04fc0d7822080e32ce4460884a805b00f42bb8b1c805702dc23140238a52008c0d7809509f6142c01192a9035e042c0b485050a1e14cc047823701261c1c30e802b063a333c9fe83071d8a058475488c902ca317a015c10b0a66008c0498169011e1c1c30e8095003206bc11b821b264e00ac0db850b255201dc282850f03b201c42ab855f096e0da475483b9016e062c01640718c3a3b14754807106063e22038c0190b2a0ca44a182f115f201c40fa402b8046142c95481af021605a4282850f0a6616d44238255005612dc11b8ec51d520da2011c50b0216143c01182550a0a14a425b81690a6646b42da836903ee14a40b4810b0a1e008c8838533108e00ac28591ad04aa01dc04a80191d52073c22884fd1d8a4ba42c3817d088107de294810b0a1e008c423916b0a16095428284b702d214cc01591ad0b6a252c1b440238a52042c03b81690a0a143c2858533032e008c4728211199e4ff40fb894b22d624b20fbcbb5175e2ec45d98bb72716127c2df90111be60a5480d4023821605a4282850b0a6607640cb81f7097612e425b80170046157c599841b08ae33547358b5512962c520fbc10b02d2142c299809503ee083c4808ef9206a1e0426382af06d1083e81b903d0f022dbc3cc41f794fe042e0b485050a1e142c29980950a520dfc085866322e2367491084b716622dbc550410b821605a45d380630b92454c1bc81ca82170dfc29480770a1e142c04a81af255206dc0fb80630cfa023c11b827304f2454c89289991d5e042c1f08c611d6e252c25989b483ef198c2fc852922e22fdc1d488f723e6142c95481af06fe05a42998095011e08dc049810b07c21c1c4a983a5171e2ee4505944704621d4492e41f59aea21da0e5cf6502d906e636a85fb114d01de28285330a5201dc0dc83930c7e19f4285850503720e4c2a684190a1e14cc42d842502d22dbc299850b0a0a06e41c9854d083218742948077039611ec4a5842e839714140dc83dd18fe05f41c582848373141429485330a1e07341ef806f03721efc0e541b982d2086428285330a5207341ef806f0372004c9dd8c7f00ee26e46c781f503ee086c1e0861d1d521874282842f0cfe0d9c10742f98eae147c242407780ee10b417c81cd233913ee0228220885f142c5d74237812a0064049808f046d01de03b842e896318dc33e44a9816a04a2252c601076a2002250c0fd04c248641b3856717ca0b444ec80290b0e255a24bca8d045608a44fa4483a78200d435644819df61b5477b42c99be240c47798f45205615f41644469890211a42368fa4890339742338e5a8007000c4e4423f800608fa09fc003027d11d60018a6088e3000c44f41ef800607ba231c0030fc51176001891088b3000c40e444f80062b6a224c00310fd111e001872c85ef000c17b416f800605ba15fc003057d1116001855a8887000c6644441800635c20e5c003039510fe00186e2887b000c2dc443580061292218c0030e111096001851a87ff000c74a43e7800634ca0f8c00303e10f8e0018ea283af000c0eb43e180062aa21efc0030b5d0f760018e8487b3000c6b441478006051a1e6c0031a8d) (q (ReplayFast.packedGroup 6 0x1cf48cb809500fe1cdc297811f0a221b2446b411f959e10ba068c08b0b0208da03fc5330a5e349408f841b0e821cf439b8527232e034412e807f1d0e266c57c8ab107662e3a03fc0df1b06025425e807e81a31cf48cb85270bd245ac71b80d113b9047e157873d0e6e030408f86bd0a660f4c04a91971a4a14bc45688d50bd23014093411f823e14cc1e9852f0ca910d62978533232e2f3457e441b811614cc21a411f8a66106c08f843581be1a7220dc52f24421cf48cb85330e6e149c28181a912b62b3c35d850f07c610d412e8a751b8651b44cd82bc84bb2bf455a8baf17260ecc5b4411f8e6e1cc439e81a901161d0408f825c832b03840ca8390883324b4903894a874f1afc1d38ace828f240c0908146881f5054a3a440d8b5a0d12201c39b0c3910062d681f887cf155c2a78344877712ec8f7937085df0974177834487530184629436f88d624f21b4c3d713ed01c65c8848d140d00e67798ff1205a37c48188aff2055001e00381288027004c01c84db0f02488481a403989e213344c040139a4600e426d87810832153420d8013086613c47b7803909b649443c0872508de10642a6841b002610cc27884f7002a3acc03890bd08f20f9a159c87306d1070e2d282828073136c69192510832106c3c091ad25521534009843309e200e47288dd31eee11ac08a864d01bb03745da40398072070c73c40399d76388c159803886a31604565434580c6174a193d49b09760852175cc7f04f90ab687b87f70a2e4b42154c50d0a0e471a14dcea9156100ee2bc82b30075026604c861c853316ac0fc4205812a00642a6855714f507e6031869682e335541b740bf840a085201cc1150af2352452e87d10012103a012c35507ee0d44926806307760d541d484030ace022c0128039263a10b472a80bf120a0ab42008299002a025c201806307760d541a883a90ace009401c842d017e241415684010536153c9e382a9065e0764143817109024e9c75481f90daa401423a82b98992404a0fcd009060644d451887b4817f0ea4031803906aa0eec98e8e5525be100c2b3808b269e52d4142828704ca093c12881712666103417581ff064d00e615483a900c600941dd84030ace0cbc04581d90bf2497c200847b2076402436b8039018207e4240834520120d541438df904860c0c0cf803305723f9c3f5812f104e055c3cf87a10fee202416f835f051651ec4f2403985520ea423d900900c600941dd83550806159c92f832f011600640ec89051506093c12881710606120405f8fe7007209ac0978df9033e055c3cf87a10fee1e145138cb5206e1bdc810447b80c60eec1aa83a90806159c92f82a9004a0cbc045801903b21b54802847b120a3c6c127825102e20c0c2408fe3017e00e409790c904d61ff46fa87a5100911ee03182a9004a1b540ff900488eb0a1c6fa83030066181c7f1434581160b4a154c3a900c600941dd853306aa0fdc2018567011628a41a28401055224147468481033e11d436a80771be911d604580771bf110b681e86d520710d1692f934f120a0d1415a86d5207910762b791c4804b022c031835507ee0d4420183bb0ace45c49aa89c517862df45cd8a15091a00920b8c35506a20eec0b8830914b5100e1dd806308064b7ca174403839a0eec1d48355078a50bc55b8c5b0bce099446844019f721b547de43bb86a20d544a243a980c60ea432e808b0032113a1d4c63300c6277c331435186a2022c00c835500c615442af8559182d0d46031808b00320d5456342f79a462732160c17b27a10a8e49d8142831f098c0c741db83b6085a138d2f1078a2cea123c0630cc5091630084028443185c73441cf859a482a035c1b300d201ac1ff411380c60a0206ccff11be23bcc8078d592055034e81e82a71f79026629980de80c7018c5d380990926034c2e880d9224a266429283a881b31fbc4cc84c10116252c29c852f0a1614c429284ff0ffe19f45318bb31762282c5db8b2715622ee431182271cbe1ac40bd811307b606f43b186f9084902660318ba7224a03645d3867d039e026403191530ba2449424985c901160a8c11091c1085a13c419f80130a0a04f45b782c084432ebc5dc8bad176e1a3c8df8e81168e31720e7c08b0a66037c5d38063224a266429383a912960a8c24980d30116282c745828f1d263b3a06cc2451259034e031899904e609ec04580d318c20d4472a81cf296a4cbc49680d881a7022c03b827b01a6072c13c832d0442174413d80d3232e09e403182f5095a43e4747827081a7022c12393df03de034a123c221074a09ec13c85d10b760bdc1fb808b048e1c5a169c045296a49b416941919fd63cec7fc81911dd1091e56c8b0511022bb2110d36d036609ec0d7837f0126018c2e8808b04420bdc06c80d71d1d03669b68a9d00c6191c1dd840101b239c480a8f3f0a7a072c2ec85db16de40344f08fae81b32a7426480d903963d3206cc063048e13249b68a9d05ba0bdc323857f1ed21f3444c8c9f01b2072c7de4247839641d206cc4c10c8e091c305871301b240a46ad80d088034db454e80631dda3be476188671c610eee9b68a9d05ba0bdc9b68273153a018c32383bb1ce2405479f853d193e17647d78c1120190eee1398a9d00c6191c1dd8f4b194a32847a18c111e5d0bde9b68273153a018c17b8eb7131e) (ReplayFast.packedGroup 6 0x52e262935f201d052673b81e1062640020a1d00f028640aa007d03120560174807800f000a050e4f58f44801f403c81584c5026237c40078ff0826b161c059c5ab0689017613d80b30b9609e402e40b3816604d480790310af640ac262802900c609e429c8f45077a057c4df81d9032e366449641358052006409a40b380520064059813583960952059c2791e8a403c81884c904f63fc464c9019029e17f402e87450f9215342ab85590b5a43dc7c9813500ce3f7c197814b26e228d419683c50c3e106202ecf45201e17f43e888370f4a1f244308ff103f240c489984c9016640640a1902b00ba065c6da812d025e3f7c34282a9039e08743eb405da01e3d147f881f9206217f43e48861016640640a1902b0fa220dc89990f70052053c1398f0b1f26017403180670d0a0cbc51a832d0c3a0b4c49641438bfa1f4441b913309921f3c44587c921ee00a42bf83bd15de057c0ec86cd032e0d6c6cc81cf04e6019c23440b388fe326427589312055021614380851e8a403c2fe813d20621f243b881430d9a3b4c26084c520564e0c33c901902464f345478711125a4c6428c80b309d6114c237842282873d1480785fd205a04f481887cb0eea1f24430857f029e109c9c1929b270240ac27584f70262131412484a703ce144c2a385c10c8e137405c892d0fae0bf41ec413da01e132476c4085a05a3fc47a2900f0bfa1f3c44587d1106e15fc0208597010a40c436a81b9226613242a086470e2617fc0bf902e810b105c2ac902d1e8a403c2fe87d1106e053c21386cd1ece1304262885b279a40ac0a18bc70e2101767a28fdf201e03cc2fe8f930fa209cc41b902d00ba16dc21386cd0daa3d9c81884c1010a216a02ed02d1e8a403c2fe87cb0eea1f24430806d06aa04f421390190daa1b0c818864700b904f69c18c7f0a4240aa02ed02d1e8a403c2fe87d1106e3d9c54784c1098a40ac05c86790e2224b498c85190166139c2258266807303cc7c98fdf06aa04bc6f8819f00720a1c7a280630b5a0174807857f268e132434b9030811332d480c405d81e63e4c1aa8039050e16b40318f451be2053c2c293f503f21b3481882c90afa1bdc1d49018807303cc7c9826d00ba37c40cf80331fbe0d54097814f26be13040ad87a10f0a370480c84e10dee00e202ed02d1be2067c0198fdf06aa04bc0a7900f0ae2312c43e84c5098240c4815867900ba0cbc04482f1203213ac8e2806126321b3424493cd0fad022652484f127424c6488d405d9fbe04bc8078c4b0982067c43e9031098a40ac33c831d200200cc684805d02ae1e7c3d087f70f0a202416f8dc101120d8c1af83ab10aa406408686cd279a03c466881f280bb067c019812f03be07740f0805d0f061e1c3fb880b05be0d8c552835e80bb021c044805b00ba0f72079cfdf025e0cc40798df10066067c02f82ad0f06021a079cfdf0662094c1aa812f01e609fc7a2803f152640c420f81358662403c2fe87c921ee1fdc0338a272032326481540f39fbe012413c902d01e604d418e9030826b067446f900f09824d72079c5bb06aa094c13f82851fbe03cc818819d1ec2403a079c5bb06aa094c142827f00ca40042cf8fdf066204bc20f84dd201e010443c901913f62b74079825b057604d43fe82df070221545b683f8826b01043d2815d07660fd45a240f3825e1f6c3ec87a50ff605741d682de80cb16441358f9304ea3fc413c80490982107c80784c5205619e418e80650d9a2b7c9e6853307e6135420c818280cb40048078041205a15c47ef8331025e167c6848065032e03cc44685c481e73f7c2cf90f70fee019c7bc825b05be406402c82bb0702215427893c713810196198812f0b3e0d8c403880d101643dc3fb87a511223de412d82df02ae170403280f30c5606ec1c181df023f0f043f882c682131cc414a80d100fe14cc09a80ab02123dcc127811f22963c2c134826b012e01bc46b8f7325b6348c2c6873d0e6e085405581a9034e530c35c86bd1e320c3c2f481d502922dbc21a8b66823f04247b98d2301a201fc29980df026a02ac39b828511ae1b3435e8c7f07a62e8c6d18e7f1cf638c4739819f08390426068807f0a66037c09a80ab0e7a06a439887370bf2053c693823706a20a1c142824f0612047c5c188d7034e072435e85dd1e56137c09e85e90212375c15e845f0e0108de965811f89be2e2a055c0d10e7a1cdc055811f0b02163411b8350823f04d403f80ab0a66034439e8737023e17a46aa80df05ee254c9aa4237a29606a413f826307d1047e08f80ab01a21cf40d4873119da08dc71e94a8846f331c72a89290ad2099419241838d42400208fc0ab0a661cf40d487310e6e1854309852f19da248448c94a90306093c19340ab840a1cf406887370156047c0e7827f050e098c9ef8340839f16041a2411f8e6e2b3c6aa858105b102ae39b80ab159e09b41b840ab8a5e08142c683451a4614cc39e919701a206a439b811f065633942f580df039e09ac48f8fa106122dbc05584351cdd073e1428347222e2d2208fc58d0bca0b62068c7370e62034403f873d232e038c08f8237049e097415786bd0116186c2f481cf1a4a025429982cd233206544768127043649c41a48e3a855f025446b425d81c60cac39880d1012a022c1d386c90a6d08de2c6811f81c6073c195873101a2))))) (q (q (q (ReplayFast.packedGroup 6 0x28201ac01b001e005c01c80a88037005c00780050642006c01a803900ca012a01cc4cb09e2335c28e8f170ab24a6c9a08073071e0ffa01ac01b201e005c1909031000a3fc40238df11a12406401a826d1f2606840c14035a032003c2658017064240c400d900f0af6011c6f88037000a3fc40a0902d02461b541c68bc9238a13ac0cb8d57219e254a00bc035001e132c7798047002e3fc401c84bb09e240642758df1033e00cc02e878305e21dc4136915b1f2500d60238df1001e132c77980171fe200e425d84f1203201840cf8f45006a25748074035808e005c143827d0b5a3d1400784cb1de63fc401c84bb09e240646f88d2503f229141d440179de6003c26580f11e8a005c2699023006a40c433c86ed279a4c8c8178d531cee052401d403581e23d140238df10066003c24e8d090afa261c3e487cb0ee21dd4066902d05021bdc80c803501b2120a00bcef301e23d1480780170bfa1f4441b8085123a40c2042c063062606a412a40179de603c409e90311db2005c04240f1808e09dc18b902d2062006c80784c902e503be14380630dd6160c9fa40d9a75a4d2c6488cbd0cd2199c369930d0c520aca066c1a3001d02a60078047050e0a0418c82ff0dee02868188fdf0cda00d2044cf45201e24b431e8b8c802f011c260800f0cf201f400b88f9201e0a1c54786ed279a03c2042d02d1e8a15cc11980471be2406403083fd0066003c24e8d09278225a424187c90fa21f2c116815103321dc43c487750ede11dc07380a901420f7201ac0471be240b47a293c10f961dd43e887890f921dc42b980350466003c24e8d092032048c4b483fd18da324465e87c708ee1b3c369862d0bb2177c1f0406580a608ec81684c102ba003a025d02d008e05ca00dccfb001f011c00d800f2062139477980651fe2012c185803880cb0014025c01b001e40c427284e102863bca007c01b0096003c7a2806509c6261c7794065801e006c2608ed8801f1a2400d84c1008e348c0b9800f2059012e3e888370d12006c0258065001f003c26f8ef280cb136c00d404b803613040238df1205a236426d900e803740ac0238df1003640c4335804b1e8a00d42be80651de604c42638c7b00ca3bcc0258f450036261c8184065808e37c40258f4500ca40b49e08065205a006c818902b008e37c43e88837220a359c8074065a056006c81890f9201e130c02590f91db1012e00d90312056011c0258ef300ca403c2618173205a02140448e7711b620bc3fb83151fe20c241368fdf10a63e4a044ce8d01de4aaca1f8224810b40bc00d903100963bcc02380652056403c2618173205a0c547f88df1006e19ac0428713011240642029071105e20e43fb878b10be289c0c140898b0e16ac1a286e50891021681590310cd6011c6f8900f006e130c23e4065809623a4779404b8036012c9af800e8097006c818902b098e011c816935f02e5006e815804b00360c840a58ef2803701947f8902b1e8a0214779801b21f2403c1868fdf0bfa1f243fb8a27066210047c9401b803613a48074085808e37c47a2803500ca3fc40a7819f01b246b481688ef0fa21e2465a801320310196025902b008e37c418c8ef300661314098900f0b1e46b41898421060240b473b80050292268c7ef8f45067608e467785730f921f44148878f0702215406690230c1a4f1c00992e88097012c77984e9201e2fb41908f44809740ac09880471be200cc0258ff1033e056c3d087a30f0a1f3c032902d18964f04807935f1e890196023829900bb02246f8404ba056012c807805d235a40b202ec04b201e4d7c7a28573077a4c8c0a4404b97da05f2023c0471de6017413d902d04ea3d1401f804b01e6012c807805d036e011c77984c1099240c4376851100ba09d47a280471de600fc13d902d0096403c45387c90ee21314815826f1f2613ac278915b2031012e025938500ba011c77982751e8a107c81889870f9e222c3e887a50f92218413d902d0ae600fc81584db0275017602e936d00ba107c81880651e8a15f40238ef31fe2012c81688ef0daa1f3c4458aef270a40aa032cf6100bb3fc40238ef3201e017400d902d010a3f7c0329031033a09ac7c94065808e3bcc042805d201e006c816900f008201940794085808e3bcc02e900f003602141859030810b403c0238ef300ba40b402084c901e5011e035804703f650d40b74047810a3d1403580470052069c8188bab201e010c81689f32056130c0794085808e01ac01481a72062021481641a7863223e48078321003501ae0d9804700d6025a042c26b04ea3e4c7f882e3030501ae26f806a803704142058085003607ec00d8287081602140d984df0d2a096200dc287081602140d9827f205a3d140218ff1125a254c00d85e90246069c4f9902b01e6130c4ef9030834f137c7a281fd004a268c05c8f331b2104161478f44810b0214779401b98fe13dca5e823d00de011c0d993df01fe0b34082820f00362faa078c0f10fad060e1848fde82e7403c6f8803701e505762788141097214742688fdf20623fc41718f931492040c1c7852902e503ce807815d01e63bca06ac94d040203540a340f397da3d140028ff102be40c41858fdf025e312c6f8826b01e63e4a0afc6d512250576807857108262fb441a8f4511160c241908fdf206219b40028d511fe1) (ReplayFast.packedGroup 6 0x470c446848d173d06fe01d828682eb26940638691154d056e002919682b31bac0fc83e70ab215742d3844682af00ac13e414b9c721aba089c3330a0212fa083c07b281d01d60ee921d00c21d9c1ea86df09de1aa4358856f197a1674345888d0eea1dc43e38365111e18b41c9403b80ea4994002814b0a6635040ab803b011605641bc8367020e52d4133811282b300ec045872900e9055e0fa803a80eb00ec08380752441052e01d814b0a5e48840838e650075052e01d808b01be00ec083803b00c62fdc19c89da8277167c0df412d8d0e101a01dc03b0c3a14cc09680df0b16160415f412d8c3a1cf401d85890b4a023404882cd0c3a0ebc2c580e306ce0dec1b985330e2616341d8812d027500ee50c942302960dcc8a281a927c61bfc30e82cf0a661c4c2ee87410b4a11648f08939007604b62798bf90259052e30e853301be45140d493e30dfe508c16786e91a4a26fc15f41498c02097a096d0091e7a3fec0e2900281671614059410182d2052c4b780930e0d01b604a815a80cb01043d38157025a002c0ac84c901361f4c0a7840b0bfa077c0f380651fce2dbc26484c1029e12ec27584f100da218c7bd8f6b178e16742148f6d0ee220bc604845b1ee901b626084bb09e61a140a481ed048209d413594a5077609441819391073a07a4293806d0db20e84373903c80db102c1fb8c3718ce3b94256406583ce077c02087a702ae04b40ac84c50982026c032830b1fc20c74609827506161b740368fd918261b747d481010a662a3415587371fc9040633c859115be0aa48cb8a2880db30bc2798591009209ac33c810100fa304c11d9461087901963e985fd00ca1e9c0ac84c51e8d01960ef87d30bfa01043d38157025a002c0ac84c1013630bc03e84eb00ca3d4c7a78571171216742148f510ee220bc4468c090d8611843238a191ea901963d381590082055c09681e703be1f4c2fe800b101e053c18081ef081601942998b890e6e3d0c7a5846115610196260830104fe01b418382410cf2052461780650a0e095c0498b31051a0bf417a8a8c80cb1304180827f0cf207cc104937102ea4e440324175867a1a9c22b842e80cb304c0ba806d0cf2052442d806504cd07ce197836309821b3433c8b311712252c53141ef898230bc275807d1eb63d5c2b88b890b3a10a43b8882f111a302436181ef130507a622e825683cf077c3e985fd00821e9c0ab812d0016056426284c101361e2c0f381e90082021c6ea8dd30ae22e24617807d09d637342ce84290ee220bc4468c090b86373c0f7c647143107a63c587a702b2010404d81570016077c0f3812d098a130418581e9185e01f427580871c0e37fc2b88b890b3a38042148771105e302422d8e0283d3021c70241e7898a132426080411fce079c0438e2683cf010425d84eb09e2021c7158e190ae22f1c2ce8e1d08521dc44178c0908b638820efc7a702b21f4c2fe81df005209e400c8063099209547a641df80821e2c3d381590992055c0058063010e1eec12a8df8839311fc175402b83d2077c9b6802904f207240d781e7005611747548c5e83cf00a49b681df03d2072428783e70a0a11fc13c81e708aa07ca0e4c27903d2077c9b68029039209cc96081fb0052452c13c81e903be4db428183e703dd07ee23f827903d2077c9b681e78426079a0f9cea903c107be14e81e683d300a403b41c98392079e4968c5e8393072400741e1880e003a0efc0290032062e2c0942303150776117868119b906160c28f0e839f455c6fa4089905202243cd92ba8397153c2af85e91c95072658884068373131481a41ab86622b620d3c5a9039d068e5ef835d173106863158800833b03446424199878a2adca1782650e1a215a0c4c07f0e7d061638e88b283070bb43a482c082fb38c40f48e7e82e740ec15c8ef682df119c600415d825e0cc41564043806e010c6e540d381a63d320adc02301bd05460f78b8a829b15e40d5414b830a05320a4c21f0885050e1b6820482830c6c18e8efa827b08f43d4413b888a187209ccceb125904c63aa875882470b9c5254111899228da082c22902210406370856281e7018c1c440f185ce0d2a070c6d5150503664828e6c819b031450e8601144102e69f389fd019627c2057c4a9025502a66918e4f050d028e0229205027202a4051802922b2499405c85f91fea40b40579024817340b405c8cdb175902e648d90c708b642c2054ccb3008a13e41c840a38272499405180a9001e02bc4718fea815f022c022826f06e602e4166861d01c24f8c05780e3253e46645fc833f0e7a2d9a05cc8e3202902a600780a324ca02a41378fee815304840458045204e3e4480682cd0c3a010c1688fb301c2038c0578189051e466494f848b1545028e0459265170a003a050c08b14fd022607582310eda1fb430c88210b7645e42918282810b3d3481e901710ce39fa039c34300cb0b2c112405d87ce0a7a006d15900320032025c6bf1245011e3b5876915e900ee1bd83670d9500e60518986806b160c1a2401b8c5603ac8769249058d005e080939c801f003c2658017003600e403190f9201e041401a903109b202e43eb4035802e00e487c900f006a011c00d810500c637c480c80611e8a003c265931b032e433c044895312ce17a475f8533107d00e601a801b002e011c143831905fe)) (q (ReplayFast.packedGroup 6 0x324057410581e2075a070c06900ba493401480e1059a2e1c007908105ea02ec18f8b9b0daa437a070c029001e2e1c05d86c51e362e6c18f80e080d30174926802706aa0414965914b04c639540c7806901e209fc0d383051d7a2942082c01500e201749268355050e0f9c0648165170e3ada02ec01500e202540b4816b004e0d545c381b3050e09f42dd83e70192098c0b28eb700ba2b445818aed092e2fe405d861880bb23fc1738b0b12ee0e5200ac015004e09841aa8105156d00561aa8027057600542b3805d256104161aa802704c21d1c15d801501d201c40ab8567004d03a649d8303031d00561aa80270eca03a490c84a104c2452c00a8ea508ad0056013826106aa00543a3895881d309843a3818724121d6c074801508ba135a074d2090eb609840c380f11f421d1c12b910712660c2414f83e7050502ee08280e906ba02ec0388a6c8177041405d80e9022e0d744f3849126a9045e1ae8a71004e0d5404584a114da27143158117149a4f94926874f076a046456481cd115209c208cc76b07de52fc41186d511421c8208bc35d011629b401384a1138a4ed492640e9820a02ec0138be301d2285404584a117be27149aa848b1786045c5be93b51609045e07f808b17be17fc01384a114de08bc1aa93e505ce063c9268f11076a25c492d8d3b17b503a60828a6f26aa124424680e90345041604a80bb020a046450a4105804e02ec3b58023012a041450b89ed14160edc787822b1046228408b84b1142617fc39387210e961b54a5f4117812a28342458071142504160118105156212442468abb09622aca082c0230c6a08c43b58023012a0d541f788290f721e6c08283d303d6045c0a7810682332edc5f18023157a32bc2468bdf01d312c45e140bb804e0d5407481191d9214bc07185270a2247bc48586c9032652f416782f3233203fc05d82f8823314cc04a8a1513da149c505876b06d22842074c53300e2522429380e909222ecc55881bd0f8a2be2074d48915762ed45ec83d71605039e086812c804f235c04a89a5004e003c6ba8491091a2c4c258890681af2d7446b8023004e01c458988d7012a269406b802700e22c4c46b8095134a039c55e8caf1ae9039e01388d7012a04640ba8d7480e30094123402780e22c8c01380e681af12446ba402791ae02544d2802716ba03a43238b9b01ae0494300806d259903a601188d6804f235c01180711646235c04a89a51aea009c24880e783ea2e62013c8d7012a35d40ba8aa7134a01e45a0898913162d6c4b1850b0a0a2d4c5ca818102360f740738bcf0f2e21bc01380e8823706f4074c527172d039e10680e701d21f74239815309460794a63855480e3235c01188d7012a2e6c4d281611732035c092807900c600948bf811b172e35d45c880711e4e479c0f3411b8a4e2a9c46b8095134a01e40b08b9900c600940758b9b16821acc4b18b5d0ec645fc5c8862f02622e5c2858b531aea1a3c038817507be046c5b287930e1e07548bc884d058e49fc144843707460b5428284ba82c3235c011816082631be40de813082c3235c04a89a500f218ac5cd876901d6035c21c8d74826303ac1c984250fea0cd4467411986b2046406b83b3076a2a6c2998b5c82330d644b5896d0ed602544d28231032e0fbc9188829041a039c07487b90f3604643ee84730046142c54d8b5302a6078a092cbd7018a0a5a03cc22904622a9a012c0631a4a003c03c808b004a065c011816701be0494627816c824b04c40928cc2826300940118d2500760fdc09840259a4a00ec1fb808b004a037c1e981c70263198404583d301be003c03c86371ce604c465f8161195a27520e3cd25001e01e40928cc302db39cc098c95311ce39d2092c0790c6e2b04627402580f214a40128ac10c6e330a012c08b0032113c2998d9d0a6214a4692807900760fdc6278aa1024a3a348e881fd004a266c461892a824b00ec1fb8531011614cc6928aa10032113c6ce8529026200ec04585330032367409241319e16071a03cc03b096252f409884b100f22742098cd2502d901e604580190076185400982170c6e04c40b680791c7e0e1a098c2170c6e022c00c806f02620caa10bc013007652f40b6806f0e620e12080c0930202082631a83af17f1070e54186d51e35063680f8d431f2d03f60028fea807315f401c40f9a6be4aa414340c98076103a053cea9171e0254531822f01162ed4907882122f2529c5d68127043e03f407c8b27237a094c053807b012203245db87e51762265431388cd169d032604a8a63045e022c5da920f104a1eb42818bb10c4e48745a783550ac9029e75494a7175a2e3c04a8a63045e022c5da920f104245e409380fd164e46f4129878d0512087c10d80e5001e063441288bf100621bc41483d5132604341048431176205ec10b80a7038603245a782bd06ae189c95f923b00663e1a0e1cb8f01162ed43b6809514c62edc9aa86df0d52193434489c308b2070a104cea9294e2e3c0078503176e13fc5d780951d52298c117808b176a483c41188a104160a6c51e852917722ecc34791a8840b1b942174201800a3fda0fdc6a306423d8a023c76d008e2bda0fccafb15664e5c5dd41f38b0a10320bfc5a90b4e0e6c0bf41ef86aa028a0f6d2ab22ea11020f3c48d2529077e0688dd083bb2a0447841c5997a) (q (ReplayFast.packedGroup 6 0x2dbc5a9401d81160074068861c803b0fdc01a801d012a011c29785330a4e007c8be89411159011e1fb8001011624047fb403581fe00d4093401f812a000400e852f0a66007c456403587ee000407f846f003a00a4045810d1586325c7f58ff5170e240c79b85711dd205140208c15082620c442c84950c3a22ea00fc0d11d1d007603d83f71ec200a400780950116000400e8d3f1fee3fd479d827f192e19341298b0317be29b45cc8d2b05621cac05887e516b2051c89a8bd2803b0004014800f0116478400e8915160500767b080011a520b344c2401b833e1e5200ac0250c39004600883b31605004600a9489012a284c0638f7124622cb4076801117810056a448bdf07ca02ec1158cdd104a22fc04a8a13018e0de4285850517962f4c3588aa528921b6c5bd8be10d121c141e3818880234ba45ea92c080030054038802706aa007404a818711fe004402e800115a22c0c4fb8aed008e050c05d801b074a4f2c191803505ce0ba413f828715d2095c13180930519006e11880eb01120fba000c01d012a0054038801b03b200045cd8b231732281c3b4862b01d601e421c8b8e8003006c0008027003a061c02e8095002200540388355017652240a1801f163e2584501401fa91208ac1d983ef104e228c173832306520f1c01a828700f61f7c50989ff225a285a00dc001004e00740c3805d012a004400f801500e20d54047801b017652240118abb13da2a7c17380f10646094c1e390970c022afa00dc677154d0006013801d030e017404a8011002a01c41c0810100d2023c00d8b9b17322a9c00085331739006e00a801d00e202540138187002201741c0810100d2023c14580bb220e008c03d8abb13da08c400d408f80462a52034c09500e2009c1aa8069164627fc05d9489020e1f7a034c09500e201a45cc8a13017652244b04069812a01a45038a7d09222e3a034c62b05160d5405d822b1e3e186441085bb22f209fc12982c4803b0054038802706aa271492680ad0c5601a404788dd0a66030c08080c906ba293400e86fd0a4e29aa064c32f14aa2a9c1138b65051606ec06482db159a205440b886f0fe20b143c682530d8247bc2778b9481930a2c89a818f172a05ec0648b9101a603ac50380e3005e31fc21985b30699034e1ed811e81930f6c07b8ac50fe20f02061c08f11ba009c1aa82e718d6063c10c81d303a20174151408f815a005492680690ed2271431583db003e009c1aa8713000218040478a5516ca4f94173942f172a2a9c31a86b102f6030c5cb86f923460e2a061d24d00d21ac45b98d3b093a0a24276886d0fd20adc9aa408f815a180400a8069138a000401380bb06ba0ed47d18a4d285e288a034c9c5015a18ac5cd8a6f017608bc03484a511b901a65cd80bb015a27142998abd07663e8c3019354803f005401383550eaa1bcc3ab801f138a493403493e505ce1c14091834f069a237410f8253015a18040478b9b14de02ec11783b5034102b60389496811f1d8c300808f01760ed432982070341023e5ca86b11652121c5c84069938a0f6c92686f300e2009c1aa801d0202023c0d1835d0c561da45b2828b000223743818b97244e205c40987f1071624dc358825323de2e5200fc755002a01c40138355012a061c911805d04a6007c5688b0313ee2bb431580bb020e0a8200fc0150eaa009c55785f3030e0254008807106aa48dc00f83bf060e294200fc071002a1bcc3aa8027155e023c04a8187002201742f98101003e0d5491b82e924461d0c0cb8757068201a475b80d30daa03d413981f3248a367c6e3863b015a1324556870300a2044c7a3408f97362f7c597820316f901a63aa922306821d5c201401f8eaa1d5c7758ec31daa0a9c2018ef8803b295453682031499004600e802700ba0064008924d04a2250c0478015138a01c41aa8ba9063a0c2c775834b1fb209ac63f8239025e37ac7fe819f00660ff40308a5513ce29b423980bb01d6030c998401d804e017400c8011249a09444a1808f07ce0cbc1aa8069003a007c13180e9050a30c40704069804e017400c8011249a09444a1808f07ce093c04b80691dd640146f589cb201101a603480190022009c128894307ce00540388355060644d4064853301b22e6c05d829281b3037c1e980d8819352bc1e8406980320044013825112860f9c2ab824f249a01c402e8355245a0b9c078870d069e063c13580690eb625dc9df813d11ba0324537814917bd0326480842c811f093c1aa83a502020b9c3868215031e01a64bb8376802301740138355011e01a40088101155e0b9c078875504d6474c1cf406986aa009c02e8303019100461aa80270032046402e900500d20cbc1aa8fa11f160c2c80481170ade1b540088dea82330f9c13685871af5045e197827904d61024070410197f214cc1cb40e19c9e40147fe8f8b1ff63bac6338878811f0054038801900ba009c1aa8ad1160627dc576804701d608c405d80c905d20c0ca07807b04ae023c0f4811d0006040490f40c9869601a6135940e80bb0d54013801500ba0c24190831b226a0d2c1a7826d00d23a340648169022e0384576411786aa03845cd8bd701b1038605d800e8193137c28840698eaa09ac0388355012a06744e2924d11ba003c95580bb073e2e6c5cc800116c90176038835500ba493403480e1050e) (ReplayFast.packedGroup 6 0x1c045801700e50076326836e802f00740458017120200a200bc01d001e005c30b804a805301342948029001e005c04a808b159202241db82208113001c1aa8c3b1046228400b87210d121692026c029003a003c04a8089009601345318bb3045e1be41228b16809b003c00e8089009600a40038355012a122c5328bbf045e181457d404b978a122c5dc4029800e0dcc0078017171e122c30b8b90803b005c30b852f000e0dcc1aa800f012a022c51e801d0916298c5c78baf0eda4e5c58b401d8a5e14cc003837306aa02545328b910eda07e2003c01d1a46005c09580290096022c008801d009e001c8cb800f002e50fc09491751fea3fa417e80fb0c9a3fdc96d80a10411012e014801d001e005c086826d03be185c4de8feb1bd23fdc2d890d0805300740039197002e025400081df005202bc5904029803a005c04586bf00521bc42c3826d287e2642014c017061650fc3a6401d8096005c026828703e6007400b81df025202d4014804d802e45d402687550d7e0812026c01d03be499428185090096005c143943f03da1264057815905fa1d3457e84bb16de01341074089802e185a03ac603175d012e00b827c808b009421f4003804e005c022800301b6008c9f74049802e04fa013c017004e09e4024809700de01a4007827500e23c2c8a5826b003201d4044804b011a0fdc47a808f06ae0702047ca01091e2d42046c917109102261fb800080eb003c7b082791fea19347fb826925b62f9c4da4027804e01c4691837f036e06cc13580170a1e142c007807900ea164456f814b01ae305203cc223179501d661b8b6f123e035a013c37f036e01d4287802680eb09ac00b807106fe348c03a892d03c24b040d781b70a0a143c03b8af900020e6203bc45d254a084c613890c804f02ac013807e80eb005c03b406980e200464d48073002201e4536808f17c22c0c03a806915764c1c5cc9351045e0ed40cc8b7b0df6240492e406980e60764034808c80eb023c5f0807914da00440398089179601d455d8155044e01a45cc919707862dec68887b70f5a0242034c08f17c201e40348a6c80eb2c0c0478be100f229b40089307173208bc29480748123140c0d2817b17a5023e581808f0a6628fc03c8a6d157600440448bcb176a032c9f687b70f6621bc43a850317a6149c0c18bd880f3143c008c01117be4bdc5cc876b00f22aec0398089179629b405681551366027c5e9817916b24f943858b7a802301e455d92f700222e62047c07307e501e6011807300f2301c056407997be02245e5807314da14cc5f0868f0a22023c8cb8b99045e34f403c86b307562d649f28b7a811f01cc2998be117be0e9403c808d87ee2e6203cc08917961a3c53683eb045e34f44118749114223c203acbb50c0a2f62039c37b17be01cc0448bcb00ea2e64a448079079e0f1c2938abb16f22c0ca2f87c514da0254509407980e62f7c0448bcb17c20d541d2807517320fac41188a1104a22fc0ee407580e602245e5837507960f24536807517c101ce03983f5173101ce044807914da0dec5ef807317c214cc55d916d179501ce0398373173101ce0448bcb00f229b40028355045e1d9c1f888251042208c8bc88a100d202345ef89b305c2207c5e98b5916f60b9c0c981cd06a632c49778253051201cc07282c31659023603c8a6d06aa08bc3b383f1104a200c3d6807914da0dac5ac817906aa1bb42818e4117a6053c05f407986ea0df45cc802300f10226044852f17c1022697b8b99011a2aec2928bd901122ed2046cbb525ee2e640118a6d045e14945ec853317c2142405686051605022611588f3030a0edc232925a80f32aec008c011176901d655d8b030ec61a3c0aa886b176901a611787670e260f944b283ef10521ee455d806927da2f2c1f28713045e1d9c4b283ef104a22fc43787ad1056269c4d584ff17a614245ef81a300e901a60608abb176a031c00e8a1280bb1b5408840479d963bdc1718ee6800f011c00b80070039011e045861d00760342017c7bd031500a61fb81df000222ec57c401d8256005e01780170632393c0178017000a00741898046803b00bc0149323003900a6090802f012a005c04686ed062606a41e692b2803b00a400b803b000a09bc00782dd03de0072017ce4f002e0254002802f0622011c09084df08e1011e01d8046805f00a400b803b000a09bc00782dd003a02340488355005e06a410a80d50146011e4968c8c805f005c014803b000a09bc00782dd003a0dcc1aa83a5008e24b40538c11005d011e0ff80a2805f0b7479a824b005e03d40b98ae4805f00bc01ad0150dde2fb2017c7cd11321f4441b864d231a05347d7401d9e923cb47a58f3f0c9a05ba00bc035002e0244293853303be007428480290a06025464b827f150a530c674831b06060f8c0ca8978802f0fdc04885270a66077c00e8509255200a4281809518fe2a14a618ce9074a00bc0ca8017014d00d60ef801d0a124aa401485030d9a022c480803504d631fc7a59039202a362c80f4035811a022c48081df003a142495486cd0052025401a812108e2325c81c90151f2e3be46cb859f0082171409d88930fae20dc2158413028a06e201ac01d0a124aa40ef808b12023fdc1fb9193125a02540458af9176a298c5dc8b8f164e0d5c9da8a53169d007600e800e803f)))) (q (q (ReplayFast.packedGroup 6 0x1a004c533007e036c001400780d206fc02a800f00760fdc00580090922123c8d5802b0b1a00ec284850f0a0631fc02280ab000e005c5324007807602ac5678017000d00260348d2500760fdc04b80090176143c04a8357012609940b8400987aa37a47fa8feb0bee39b47638571007a20448d08839045e0fb4004817700b61e4441480cf03b60082015cb8f011a02ec8d5400b8132348c0348003170e01440078915039e030c3268033033e404c8c6857708ce20e4244800b00c21e5480e903b155a0194015903280ab0a14028c005008700ec0288003001e01a432690131e92010c8c688390fa602dc802824d01ae39ea028c0130076000c007806924ca19340e781371cf5001e0388006809701c4069404980e22f2a020c071018100fe0388900807301c447d401d80e25092009c0131a4a000a009c03f174e499401c856d1a46004c7278e45001e39cc6d18947003a071201fc46b001d00e65d3836f001d00d60138db6803701c404540118022090c00d91050109006e18c824301dd00468828b87125a00446f68b871ce2090c515800f022a012a008cb870022130c147800308da3aa406c8e78802324b43a24003802240f4001815900360c64068401180e200446fb809d00363d2c2be8689002237dc001806f203e0ff411985bb0b3a00d42168ff704de0bfc7f2866d175640544278bed051e1dc43e384c3031a40d406c843b204d00d60088df7000601bc80f801b1e96362c5d59014803700440138df68023006c0018321006a006c008842d040100d6001801b006a0c247f24035807e40f400d803500c6004481c90151d8e20c43ba80391fee4d0c80f868d1f2e20d44458d972676130c37b9034807f006c19080028073006c18a8002806b000c474801b80f60044143801b000619140018035220a023a01ac003220a24b400dcb8700050046001801100362e1c4964011800600e41848039003616ec01a8ff704da3e5c008901f026a00fc7f28cc1035500fe00183090636401c0ad80e9139e0e5c05a839e8073006c02a9014806b000c0028035170e191201ac01b202a0014231401ba1f2000e00d8003207200147a5803902b200d2001c039000637dc01f806700ee01fa01fc01b007e00147a5403f8072365c00190151df2302441c87d31bee00cc4534039803600140018f4b174e04cc81c8ef91bee00cc45387c90fa21f2c00787710f121dd469c8013203d00ae0ec8d8300f9006e0158ef9000637dc7fb819f0066348c80a8063008220e43c58cb5010e407c005805f00363e5c81e81592072365c37b8aad206900ae0018ff71e960a1c0018df71df2067c0ac903d26360144263805900c240d49a0901e800701c40158ef92072009c7a5803f278a393c0018041009224b2001c071007240540138f4b0afe3be40db8f690fa220dc020802b000624b201ccef926da009c7a581b71fee107c81e842d007240d426680f8813b00ac81c4041a02a3be40209133207a056481c8d97082101fe3e88837202a24b476340778fa220dc77c9015014e01dc81c8159123a40f203bc7d1106e1f243b88ef911b241d4262903500fa042c755901e80cf3be40318f4b202a4f0481c8159125e40f2031c0630982405449687d7170e013c77c9075240a13142c88533206a19e456f85032631018e03d8063125a2e1c12f820080c7405449687d7009e4814298802314cd0046038903900c2405401b8d1700f6056481e857b09124684208822d105e20e43b890f70fa6018c7fb825f033622547a58b871cfa0454087801104da19447cb88ab046a456c03386b70139018e80a800500ab0a3c7a54007802203541ab8006801b06d4282802302d6058c28781ad001a015406385ed0aae157c1dc80c90d96018c045800e80c7155c2f680af089a31fc082405580e22e1c02a89530a1e018c00a91f9000201fa031c00d170e06b40b1816b00aa06cc282819703f6018c18d800f01162be488d80770cfd018e007808b15f202b488d807706c2195c788805909110036287816302d614141f38063018e003c045800d026a0722075cdc51d9a13245de40e986f61a94570850f01d102ee1f280ba81d300ec0844025804a08fa073c0251475039601d90e081c700ec7b940e1804a084206fc0251c790336012817e8133009404c40cb804a4512064c0250cb501fe01d807e8183032c06640bf804e02fa04fc169019101e6012850b00f1022e045801080df01bc04f40458e6e011205cc1510181022605c8ab1161e031404440db8a660052017c025005d030e0618ef6814b029477440c79c6e031c1c740d98a3219c4172855f09ea38dc75f8ec503e20e3c5f540c39c66003a045c0e70186122c04540d780e200ec00c92650a662e1c0ec831305f63e22047c4632029001e003808e81ab001c47a4079800e01e2069c00703c1005e00b81ca8133001c04c406b800e01aa05cc0070171033600380cc81a3001c0fb40c9802e2ffa063c01712e5030e00384068183001c96540bf800e4fba05ac017066d02be00b8848815b005c08140ab802e1ae2053c0072251028e003920c8143001c8a5409f800e4f7a04bc007140d025600389e68127001c5004091800e27da046c0071415022e0038a0c8113001c50f4073800e2812026c0071411012e00389f88053001c50d4019800e037a00bc019000f) (ReplayFast.packedGroup 5 0xc1aa803901d20072004c02f00120d5400ed1970001002612880090042004602b92ea801300440ac802700122e8c00e8003060600b200ec92d005e09b4001803106060072018c26d026a16c40cf8577091100760cf8e711fb63e340ae805f0f061e7c04080c501350046013800900060d5418e803301523dfc01b8ba302e62dbc0be80eb00220c0c0168285003a405c36a91c50dee402a00ec01d082100b601a8dec803b20e401e881080130074004807b04f200fa00ec3031c6200240018355003a3bdc18e80a500623bec236802c803b0d5401083031dce09b47658fa106620102004c02f0006007400440419b6e3b44049401d8b0e00e400e873505dd002618e831b00060d540548009032e3dfc0138ba31dee36dc77d848116de0c0c8e280470dee3bba01fc027000636dc6d18df506420c0c0188df908da1b5401640378062000c01b8303006900de019803100060d5405485e3006e39ec0af8e7e806f236c236883900ca031404140359b46379c6fc846d10b900c60018f7f06aa02a45158ded202639c480b803106061b547ed933b116a0c6c3d28eed033e34c2019c197004100be014850f002d00b62ba802d116a20dc46d8415006e368a016c5750a8230ac30084cb009100464f08ea8801300cc2fc80090022013401a84c9004e37b2008c4c10bf2005c01682f501720042016c0090636009c01740098bf2005c03d803f0022002418d869a801300cc261803f0982005c03d80110612014c7bf831b005a39e4004949a805b17e433f81b107f60ad47ff8fd9200a00b42ec82390cda20bc41b87c31076167c2ce8b391f1601147fe40118bf20bd451580111c8a010423681fd156100fe0198f7f0bf205cc5b780eb02fa278415a8ea918ce298c01f804d931e1324515403f8bf23aa4181803f1dda3bc477383fb1172176411c866d105e20dc3e1883b0b3e167459c8ecb1dde011623794bc807f13240cf80fc806739fc25a85f90066437a01ec0c500c900ce15a900914c600147fc8141033e009c6fc402f9b460ad46f5402b802e0052014c0390005008600180170071006e001801980ea012200bc0170a6614bc29380190042298c5588baf003600a407483f5171e0ecc10580891cdd00a65d78a630a662ac40aa802b0032005c39d831b01d605f414480c507960f1c06e804d00e62a1c014401b802e14cc00c800f05ea3adc1e38451003500ae2998019002e4d7c17a898f062243e40544021802624b200bc5331a4a005c00c8953027217a439e80bd01be1b1200bc737005e002c692803b0e26001c05f802701420cb40c883c71ad60a945418a5703863b82005c06b005e)) (q (ReplayFast.packedGroup 3 0x10a003c005000e01b417a4007800a0034285850f01c600ec5fd40058016001c5c380090022001434140118636001a005c00706360074004c00b000f001c00b80150042001e00380090022001418e86831086013c98180b1004e027a008c0190b26004200cc0050012000c0038c370a160062004c007007634940138009186e01e400740098076141401183f71a4a001c922850b063a0b5c7f48c151799001e0048007003e142c28780e6803f00ac0044007804e0024692800700560d541fb85050a16143ca0784bb003d001e10a80090b1a001c066802d002e0092016c50f0689001e0048027000d002600480a3003b) (q (ReplayFast.packedGroup 2 0x2cc109804a801300240544007800200a439d80068003143c00380010e720382000c03b07ee143c6928003001a000461b4003800a0034001801b0076039407083288007002c0248007060e0bec00880cb00050046054806d001a00142fc86030c024bfc97e898f21be0174515400b800e03cc00d4009836e) (ReplayFast.packedGroup 1 0x1e00040348af909220242000c001002e005401080018a16143c036800d000a000c0008eb7000e437c02680130012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33649 : (runProg 6 (evenMask 217) (s33649,get4 s33649 0) p33649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4431 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h84 h86 h88 h90 h100 h102 h108 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u104 := (R u112 (R u110 (R u108 Z2491 108) 110) 112)
  have u128 := (R u112 (R u110 (R u108 Z2492 108) 110) 112)
  have u80 := (R u112 (R u110 (R u108 Z2493 108) 110) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s33649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R (R (R Z7515 u24 24) u88 88) u104 104),(R u1 Z3 1)⟩,⟨(R Z718 u80 80),(R (R Z4828 u36 36) u100 100),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5817,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,Z6810,Z2768,Z2768⟩⟩,⟨⟨(R Z162 u20 20),Z3763,Z7687,(R Z162 u20 20)⟩,⟨(R (R u84 Z1019 84) u88 88),Z5034,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6079,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u113 Z2955 113),Z6961,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4060 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1318 90),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u108 Z2272 108),(R (R Z6363 u24 24) u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3152 127),(R Z7100 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4474 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,(R Z5674 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2568 113),Z6623,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3328,Z7294,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3614,(R (R Z7538 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u79 Z752 79),(R Z4875 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1763 u102 102),Z5911,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6868 u104 104),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z201 1),Z3820,Z7745,(R u1 Z201 1)⟩,⟨Z1075,(R Z5129 u102 102),Z1075,Z1075⟩,⟨Z2086,Z6138,Z2086,Z2086⟩,⟨(R u90 Z2998 90),Z6999,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z380,(R (R Z4152 u36 36) u100 100),Z380,Z380⟩,⟨(R u90 Z1334 90),Z5452,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u110 Z2330 110),Z6414,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R Z3198 u46 46),Z7151,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z582,(R (R Z4568 u36 36) u100 100),Z582,Z582⟩,⟨Z1497,(R Z5719 u102 102),Z1497,Z1497⟩,⟨(R u49 Z2607 49),Z6716,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3413,Z7361,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,Z7582,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4979,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1887,Z5987,Z1887,Z1887⟩,⟨(R u127 Z2850 127),Z6901,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z3861,(R Z7801 u104 104),Z247⟩,⟨Z1148,(R Z5158 u102 102),Z1148,Z1148⟩,⟨Z2136,Z6195,Z2136,Z2136⟩,⟨(R u127 Z3056 127),Z7036,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4282 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R (R Z5598 u36 36) u100 100),Z1369,Z1369⟩,⟨(R u49 Z2511 49),Z6494,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3232 63),(R (R Z7206 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4604 u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1526 u26 26),(R (R Z5765 u36 36) u100 100),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R Z2669 u20 20),Z6740,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3463,Z7413,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,Z7632,(R u1 Z92 1)⟩,⟨(R u84 Z948 84),Z5011,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1930,Z6042,Z1930,Z1930⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),Z6933,(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z3934 u36 36) u100 100),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1257 u26 26),(R Z5351 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2176 108),Z6310,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3097 u44 44),Z7076,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z486,Z4344,Z486,Z486⟩,⟨(R (R Z1416 u20 20) u26 26),Z5626,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2535 113),Z6561,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),Z7249,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨Z688,Z4730,Z688,Z688⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5787 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2718 49),Z6785,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3521,(R (R Z7495 u24 24) u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3582,(R (R Z7521 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z730 15),(R Z4850 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5837,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2775,Z6829,Z2775,Z2775⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3773,Z7696,(R (R Z166 u20 20) u36 36)⟩,⟨Z1023,Z5054,Z1023,Z1023⟩,⟨(R Z2029 u111 111),Z6095,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2965,Z6972,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),(R Z4086 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1322 90),(R (R Z5383 u86 86) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u112 (R u108 Z2280 108) 112),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u127 Z3163 127),Z7112,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4513 u36 36) u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1464,(R Z5679 u102 102),Z1464,Z1464⟩,⟨(R u113 Z2572 113),(R Z6650 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3357,(R (R Z7308 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R (R Z7545 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z760 15),(R Z4940 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),Z5931,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2814 63),Z6881,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3830,(R Z7753 u104 104),(R u1 Z212 1)⟩,⟨Z1084,(R Z5139 u102 102),Z1084,Z1084⟩,⟨Z2107,Z6158,Z2107,Z2107⟩,⟨(R u90 Z3007 90),(R Z7009 u104 104),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4168,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u90 Z1338 90),(R (R Z5465 u36 36) u100 100),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u112 (R u110 Z2378 110) 112),Z6438,(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨(R Z3202 u46 46),Z7170,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4578 u36 36) u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1503,Z5731,Z1503,Z1503⟩,⟨(R u113 Z2622 113),Z6722,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3432,(R (R Z7398 u24 24) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R Z7590 u104 104),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),Z4988,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1896,Z5999,Z1896,Z1896⟩,⟨Z2860,Z6906,Z2860,Z2860⟩⟩,⟨⟨Z263,Z3868,(R Z7831 u104 104),Z263⟩,⟨(R Z1154 u24 24),Z5170,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2156,(R Z6206 u104 104),Z2156,Z2156⟩,⟨(R u127 Z3063 127),Z7052,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4290 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1383,Z5605,Z1383,Z1383⟩,⟨(R u49 Z2518 49),Z6522,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),(R (R Z7212 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4632,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1538 90),(R (R Z5769 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u84 Z2680 84),Z6749,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3488,Z7445,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3706,Z7637,(R u65 Z115 65)⟩,⟨(R u84 Z998 84),(R (R Z5015 u36 36) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨(R u49 Z2917 49),(R Z6939 u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z305 15),Z4002,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1264 90),(R Z5360 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2182,(R Z6323 u104 104),Z2182,Z2182⟩,⟨(R u108 Z3107 108),(R (R Z7083 u24 24) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u90 Z497 90),Z4428,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1423 90),Z5655,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2540 113),Z6571,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),Z7263,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4742 u102 102),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1627 u24 24),(R Z5793 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2732 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3528,(R (R Z7501 u24 24) u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3589,(R (R Z7525 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z735 15),(R (R Z4863 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1735 u36 36),Z5861,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2779,Z6840,Z2779,Z2779⟩⟩,⟨⟨(R u84 Z179 84),Z3797,(R Z7712 u104 104),(R u84 Z179 84)⟩,⟨Z1045,(R Z5086 u86 86),Z1045,Z1045⟩,⟨Z2046,Z6110,Z2046,Z2046⟩,⟨Z2979,Z6981,Z2979,Z2979⟩⟩,⟨⟨Z357,Z4118,Z357,Z357⟩,⟨(R u90 Z1326 90),(R (R Z5389 u86 86) u102 102),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R Z6379 u24 24) u88 88),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3175,Z7127,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),Z4550,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,(R (R Z5709 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u113 Z2576 113),Z6667,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3380,(R (R Z7312 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),(R Z4949 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1814 u100 100),Z5955,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2829,(R (R Z6887 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z226 65),Z3845,Z7766,(R u65 Z226 65)⟩,⟨Z1094,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1094,Z1094⟩,⟨Z2116,Z6163,Z2116,Z2116⟩,⟨(R u63 Z3024 63),Z7015,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4256 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1343,(R Z5478 u102 102),Z1343,Z1343⟩,⟨(R u112 (R u110 Z2387 110) 112),Z6446,(R u112 (R u110 Z2387 110) 112),(R u112 (R u110 Z2387 110) 112)⟩,⟨(R u110 Z3211 110),Z7190,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4584 u36 36) u100 100),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1510,(R (R (R Z5755 u36 36) u100 100) u102 102),Z1510,Z1510⟩,⟨(R u113 Z2633 113),Z6729,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3446,(R (R Z7402 u24 24) u88 88),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,Z7597,(R u65 Z68 65)⟩,⟨(R u90 (R u84 Z905 84) 90),Z5000,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R Z1918 u102 102),Z6018,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2882 u24 24),Z6911,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z270,Z3876,Z270,Z270⟩,⟨(R Z1176 u88 88),(R (R (R Z5317 u36 36) u86 86) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2166 108),Z6226,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3080,Z7066,Z3080,Z3080⟩⟩,⟨⟨Z463,(R Z4306 u86 86),Z463,Z463⟩,⟨Z1392,(R (R Z5609 u36 36) u100 100),Z1392,Z1392⟩,⟨(R u113 Z2527 113),Z6534,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3244 63),Z7219,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4656,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1550 u86 86),(R (R Z5774 u36 36) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u84 Z2691 84),(R Z6757 u104 104),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3495,Z7455,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,Z7646,(R u65 Z126 65)⟩,⟨(R u84 Z1005 84),(R (R Z5020 u36 36) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1978,Z6061,Z1978,Z1978⟩,⟨(R u49 Z2930 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4014 u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1271 90),(R Z5365 u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u108 Z2217 108),Z6342,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3119 u128 128),(R (R Z7087 u24 24) u88 88),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4436 u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1430,Z5662,Z1430,Z1430⟩,⟨(R u49 Z2544 49),Z6591,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3318,(R Z7275 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u110 Z704 110),Z4766,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1631 u24 24),(R Z5797 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2743 113),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R Z4869 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5887,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2801 u86 86),Z6855,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z194,Z3813,Z7739,Z194⟩,⟨(R Z1070 u86 86),Z5116,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2055 u36 36) u48 48),Z6130,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R Z2990 u26 26),Z6993,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z376 u24 24),Z4140,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 Z1330 90),(R Z5417 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u110 Z2326 110),(R (R Z6394 u24 24) u88 88),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3188,Z7143,Z3188,Z3188⟩⟩,⟨⟨Z567,(R (R Z4558 u36 36) u100 100),Z567,Z567⟩,⟨Z1482,(R (R Z5714 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u49 Z2595 49),Z6706,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R (R Z7319 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R (R Z7564 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4954,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1873,Z5963,Z1873,Z1873⟩,⟨(R u127 Z2841 127),(R Z6894 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,Z7794,(R u65 Z237 65)⟩,⟨(R Z1102 u24 24),(R (R Z5152 u36 36) u100 100),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2131,(R (R Z6178 u24 24) u88 88),Z2131,Z2131⟩,⟨(R u127 Z3045 127),(R Z7021 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,Z5591,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6466 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3221,(R (R Z7202 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R Z612 u80 80),(R Z4594 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1520,(R (R (R Z5760 u36 36) u100 100) u102 102),Z1520,Z1520⟩,⟨Z2645,Z6735,Z2645,Z2645⟩,⟨Z3456,(R (R Z7408 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R Z7616 u104 104),Z88⟩,⟨Z937,Z5004,Z937,Z937⟩,⟨Z1923,Z6030,Z1923,Z1923⟩,⟨Z2886,Z6917,Z2886,Z2886⟩⟩,⟨⟨(R Z294 u86 86),Z3881,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1181,(R (R (R Z5342 u36 36) u86 86) u100 100),Z1181,Z1181⟩,⟨Z2172,(R (R Z6294 u24 24) u88 88),Z2172,Z2172⟩,⟨(R Z3092 u44 44),Z7070,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4330 u36 36) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1401,(R (R Z5614 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u113 Z2531 113),Z6546,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),Z7230,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,Z4684,Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5780 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),Z6763,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3503,(R (R Z7490 u24 24) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,(R Z7660 u104 104),(R u65 Z130 65)⟩,⟨(R u84 Z1012 84),(R Z5027 u102 102),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2015,Z6067,Z2015,Z2015⟩,⟨(R u113 Z2946 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4032,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1287,(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),Z1287,Z1287⟩,⟨(R u108 Z2224 108),(R (R Z6354 u24 24) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3127 63),(R (R Z7093 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4452,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z5667 u36 36) u100 100),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u49 Z2548 49),(R Z6602 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3323,Z7290,Z3323,Z3323⟩⟩,⟨⟨Z714,(R (R Z4790 u86 86) u102 102),Z714,Z714⟩,⟨Z1659,(R Z5804 u102 102),Z1659,Z1659⟩,⟨Z2753,(R (R Z6805 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3557,(R (R Z7511 u24 24) u88 88),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R (R Z7516 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z726 15),(R (R Z4839 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5822,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2769,(R Z6811 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R Z163 u36 36),Z3765,Z7689,(R Z163 u36 36)⟩,⟨(R u84 Z1020 84),Z5035,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6090,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u113 Z2956 113),Z6969,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4072,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1319 90),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R (R Z6366 u24 24) u88 88),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u127 Z3153 127),Z7104,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4476 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1452,(R Z5675 u102 102),Z1452,Z1452⟩,⟨(R u113 Z2569 113),Z6626,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,Z7295,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3615,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z754 79),(R (R Z4911 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),Z5915,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,Z6871,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z206 1),Z3823,Z7746,(R u1 Z206 1)⟩,⟨Z1081,Z5136,Z1081,Z1081⟩,⟨Z2087,Z6139,Z2087,Z2087⟩,⟨Z3002,Z7000,Z3002,Z3002⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4156 u102 102),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u90 Z1335 90),(R (R Z5454 u36 36) u100 100),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2347 u111 111),Z6418,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3199,(R Z7155 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4570 u36 36) u100 100),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1499,(R Z5723 u102 102),Z1499,Z1499⟩,⟨(R u49 Z2609 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3417,(R Z7363 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,Z7586,(R u1 Z45 1)⟩,⟨Z864,(R (R Z4981 u36 36) u100 100),Z864,Z864⟩,⟨Z1892,Z5990,Z1892,Z1892⟩,⟨(R u127 Z2852 127),Z6902,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z250,Z3863,(R Z7802 u104 104),Z250⟩,⟨(R Z1150 u24 24),(R Z5159 u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2144,Z6198,Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R (R Z7039 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4284 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R Z5599 u102 102),Z1375,Z1375⟩,⟨(R u49 Z2513 49),Z6498,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3233 63),(R (R Z7207 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4612 u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u90 Z1527 90),(R (R Z5766 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6742,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3464,(R Z7416 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3699,Z7633,(R u1 Z101 1)⟩,⟨(R u84 Z951 84),(R (R (R Z5012 u36 36) u100 100) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1931,Z6043,Z1931,Z1931⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),Z6934,(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3978,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1259 u26 26),(R Z5352 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2177 108),Z6314,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u108 Z3100 108),Z7079,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u90 Z488 90),Z4352,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5650,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2536 113),Z6562,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),Z7254,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z692,(R Z4735 u86 86),Z692,Z692⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5788 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),Z6791,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3522,(R (R Z7498 u24 24) u88 88),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3585,(R (R Z7522 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z731 15),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z5844,Z1712,Z1712⟩,⟨Z2776,Z6831,Z2776,Z2776⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z3774,Z7703,(R (R Z167 u20 20) u36 36)⟩,⟨Z1025,Z5055,Z1025,Z1025⟩,⟨Z2033,Z6098,Z2033,Z2033⟩,⟨Z2966,Z6974,Z2966,Z2966⟩⟩,⟨⟨Z349,(R Z4088 u102 102),Z349,Z349⟩,⟨(R u90 Z1323 90),(R (R Z5384 u86 86) u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u112 (R u108 Z2281 108) 112),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨(R u127 Z3164 127),Z7116,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4515 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,Z5691,Z1465,Z1465⟩,⟨(R u113 Z2573 113),Z6662,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3359,(R (R Z7309 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u65 Z32 65)⟩,⟨(R u15 Z761 15),(R Z4941 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,Z5943,Z1808,Z1808⟩,⟨(R u63 Z2815 63),Z6882,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3831,Z7756,(R u1 Z213 1)⟩,⟨Z1085,Z5140,Z1085,Z1085⟩,⟨Z2108,Z6159,Z2108,Z2108⟩,⟨(R u90 Z3009 90),Z7010,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4172,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u90 Z1339 90),(R (R Z5466 u36 36) u100 100),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u110 Z2381 110),Z6439,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R Z3203 u46 46),Z7172,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4579 u36 36) u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1504,Z5750,Z1504,Z1504⟩,⟨(R u113 Z2623 113),Z6723,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3433,(R (R Z7399 u24 24) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3670,Z7591,(R u65 Z65 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4991,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1897,(R Z6002 u104 104),Z1897,Z1897⟩,⟨Z2870,Z6907,Z2870,Z2870⟩⟩,⟨⟨Z267,Z3873,(R Z7832 u104 104),Z267⟩,⟨Z1167,Z5180,Z1167,Z1167⟩,⟨(R u110 (R u108 Z2163 108) 110),Z6210,(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨Z3068,(R (R Z7054 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),(R Z4294 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1388,Z5606,Z1388,Z1388⟩,⟨(R u49 Z2524 49),Z6523,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3238 63),(R (R Z7213 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4640,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1539 90),(R (R Z5771 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u84 Z2682 84),(R (R Z6750 u24 24) u88 88),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3489,Z7447,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,Z7642,(R u65 Z116 65)⟩,⟨(R u84 Z999 84),(R (R Z5016 u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1940,Z6054,Z1940,Z1940⟩,⟨(R u49 Z2920 49),Z6945,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4006,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1265 90),(R Z5361 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2189,Z6326,Z2189,Z2189⟩,⟨(R u108 Z3111 108),(R (R Z7084 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4429 u36 36) u100 100),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1424 90),Z5656,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2541,Z6578,Z2541,Z2541⟩,⟨(R u63 Z3271 63),Z7264,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z696 u46 46),Z4743,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1628 u24 24),(R Z5794 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2733 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3531,(R (R Z7502 u24 24) u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3591,(R (R Z7528 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z737 15),(R (R Z4865 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1736 u36 36),Z5875,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2781,Z6842,Z2781,Z2781⟩⟩,⟨⟨(R u84 Z181 84),Z3799,Z7722,(R u84 Z181 84)⟩,⟨Z1046,Z5091,Z1046,Z1046⟩,⟨(R (R Z2051 u36 36) u48 48),Z6111,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R Z2987 u26 26),Z6982,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z360,(R Z4126 u86 86),Z360,Z360⟩,⟨(R u90 Z1327 90),(R Z5394 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2295,(R (R Z6390 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3177,Z7129,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4553 u36 36) u100 100) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,(R (R Z5710 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u113 Z2577 113),Z6670,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3392,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,(R (R Z7554 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4950 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1815 u100 100),Z5958,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2834 127),Z6891,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,Z7767,(R u65 Z227 65)⟩,⟨Z1095,(R (R Z5149 u36 36) u100 100),Z1095,Z1095⟩,⟨Z2121,Z6166,Z2121,Z2121⟩,⟨(R u63 Z3025 63),(R Z7016 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4262 u86 86),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1344,(R Z5479 u102 102),Z1344,Z1344⟩,⟨(R u112 (R u110 Z2390 110) 112),Z6450,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨Z3212,Z7191,Z3212,Z3212⟩⟩,⟨⟨(R u108 Z606 108),(R (R Z4586 u36 36) u100 100),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1514,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1514,Z1514⟩,⟨(R u113 Z2634 113),Z6730,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,(R (R Z7403 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,Z7609,(R u65 Z69 65)⟩,⟨Z917,Z5001,Z917,Z917⟩,⟨(R Z1919 u102 102),Z6022,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2883 u24 24),Z6914,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z272,Z3878,Z272,Z272⟩,⟨(R Z1177 u88 88),(R Z5324 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u110 Z2167 110),Z6227,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3082,Z7067,Z3082,Z3082⟩⟩,⟨⟨Z466,(R Z4308 u86 86),Z466,Z466⟩,⟨Z1393,(R (R Z5610 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u113 Z2528 113),Z6535,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3247 63),Z7224,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4664,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,(R (R Z5776 u36 36) u100 100),Z1553,Z1553⟩,⟨(R Z2694 u100 100),Z6758,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3496,Z7460,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,Z7650,(R u65 Z127 65)⟩,⟨(R u84 Z1006 84),(R Z5021 u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1983,Z6062,Z1983,Z1983⟩,⟨(R u49 Z2932 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4016 u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1273,(R Z5368 u86 86),Z1273,Z1273⟩,⟨(R u108 Z2218 108),Z6343,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3124,(R (R (R Z7088 u24 24) u88 88) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z507,Z4440,Z507,Z507⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u49 Z2545 49),Z6594,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3319,(R Z7276 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z705,(R Z4786 u86 86),Z705,Z705⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5799 u102 102),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2744 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,(R (R Z7506 u24 24) u88 88),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3598,(R (R Z7533 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u79 Z748 79),(R Z4871 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5899 u24 24) u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6861,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z195 1),Z3814,Z7740,(R u1 Z195 1)⟩,⟨(R Z1071 u86 86),(R (R Z5117 u36 36) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2056 u36 36) u48 48),Z6131,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R Z2991 u26 26),(R Z6994 u104 104),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z377 u24 24),Z4142,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1331 90),Z5432,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u110 Z2327 110),(R (R Z6395 u24 24) u88 88),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3190,Z7146,Z3190,Z3190⟩⟩,⟨⟨Z573,(R (R Z4560 u36 36) u100 100),Z573,Z573⟩,⟨Z1494,(R (R Z5715 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u49 Z2596 49),Z6710,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,Z7341,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3642,(R (R Z7565 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4955,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1874,Z5970,Z1874,Z1874⟩,⟨(R u127 Z2846 127),Z6898,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3858,Z7796,(R u65 Z238 65)⟩,⟨Z1129,(R (R Z5154 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2133,(R (R Z6179 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u127 Z3049 127),Z7024,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,Z5593,Z1363,Z1363⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6467 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u110 Z3222 110),(R (R Z7203 u24 24) u88 88),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4596 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1521 u26 26),(R (R Z5761 u36 36) u100 100),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨Z2647,Z6736,Z2647,Z2647⟩,⟨Z3458,(R (R Z7409 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3691,(R Z7617 u104 104),(R u1 Z89 1)⟩,⟨(R Z939 u20 20),Z5006,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1925,Z6031,Z1925,Z1925⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z6925 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R Z295 u102 102),Z3882,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1235,(R (R Z5343 u86 86) u102 102),Z1235,Z1235⟩,⟨(R u110 (R u108 Z2173 108) 110),Z6298,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨(R Z3094 u44 44),Z7072,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4332 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1404,(R (R Z5615 u36 36) u100 100),Z1404,Z1404⟩,⟨(R u113 Z2532 113),Z6547,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),Z7235,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z676,Z4700,Z676,Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5781 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,(R (R Z7491 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7665,Z141⟩,⟨(R u84 Z1016 84),(R Z5028 u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2016,Z6070,Z2016,Z2016⟩,⟨(R u113 Z2947 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4046,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1315 90),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2225 108),(R (R Z6355 u24 24) u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3128 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4464,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5669 u36 36) u100 100),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2549 49),Z6607,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,Z7291,Z3324,Z3324⟩⟩,⟨⟨(R u110 Z715 110),(R Z4792 u86 86),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5805 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2756,Z6807,Z2756,Z2756⟩,⟨Z3559,(R (R Z7512 u24 24) u88 88),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3579,(R (R Z7519 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z727 15),(R Z4840 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5826,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2773,Z6812,Z2773,Z2773⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3767,(R Z7690 u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u84 Z1021 84) u88 88),Z5044,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6091,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u113 Z2958 113),Z6970,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4080,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1320 90),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u112 (R u108 Z2275 108) 112),(R (R Z6370 u24 24) u88 88),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u127 Z3154 127),Z7105,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4506,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1453,(R Z5677 u102 102),Z1453,Z1453⟩,⟨(R u113 Z2570 113),(R Z6630 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,Z7305,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3616,(R (R Z7543 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4937 u86 86),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z1787 u36 36),Z5919,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2808 63),Z6872,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3826,Z7747,(R u1 Z207 1)⟩,⟨Z1082,Z5137,Z1082,Z1082⟩,⟨Z2104,Z6146,Z2104,Z2104⟩,⟨(R u90 Z3004 90),Z7006,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4160,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u90 Z1336 90),Z5463,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u112 (R u110 Z2375 110) 112),(R Z6422 u104 104),(R u112 (R u110 Z2375 110) 112),(R u112 (R u110 Z2375 110) 112)⟩,⟨(R Z3200 u46 46),(R Z7156 u104 104),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4572 u36 36) u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1500,(R Z5724 u102 102),Z1500,Z1500⟩,⟨(R u49 Z2610 49),Z6720,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,(R Z7381 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,Z7588,(R u65 Z62 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z4982 u102 102),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1893,Z5994,Z1893,Z1893⟩,⟨Z2855,(R (R Z6903 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨Z261,Z3864,Z7807,Z261⟩,⟨(R Z1151 u24 24),(R Z5163 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2145,Z6199,Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z7046 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4286 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1381,Z5601,Z1381,Z1381⟩,⟨(R u49 Z2514 49),(R Z6507 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3234 63),(R (R (R Z7208 u24 24) u88 88) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4624,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1532 90),(R (R Z5767 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6746,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3465,Z7432,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3701,Z7635,(R u1 Z102 1)⟩,⟨(R u84 Z952 84),(R (R Z5013 u36 36) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1934,(R (R Z6046 u24 24) u88 88),Z1934,Z1934⟩,⟨Z2912,Z6935,Z2912,Z2912⟩⟩,⟨⟨Z300,Z3980,Z300,Z300⟩,⟨(R Z1260 u26 26),(R (R (R Z5353 u36 36) u86 86) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2178 108),Z6318,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u108 Z3105 108),Z7080,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u90 Z491 90),Z4360,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1421 90),(R (R Z5653 u36 36) u100 100),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2537 113),Z6563,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),Z7255,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z693 u46 46),Z4736,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1606,(R Z5789 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2727 113),Z6792,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3525,(R (R Z7499 u24 24) u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3586,(R (R Z7523 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R u15 Z732 15),(R (R Z4860 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1733 u36 36),Z5854,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2777,Z6837,Z2777,Z2777⟩⟩,⟨⟨(R u84 Z173 84),Z3793,Z7706,(R u84 Z173 84)⟩,⟨Z1026,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1026,Z1026⟩,⟨Z2034,Z6102,Z2034,Z2034⟩,⟨Z2968,(R Z6975 u104 104),Z2968,Z2968⟩⟩,⟨⟨Z353,Z4092,Z353,Z353⟩,⟨(R u90 Z1324 90),(R (R Z5385 u86 86) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2284 108),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u127 Z3165 127),Z7117,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4516 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1468,Z5700,Z1468,Z1468⟩,⟨(R u113 Z2574 113),Z6663,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3375,(R (R Z7310 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u65 Z34 65)⟩,⟨(R u15 Z763 15),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1812 u100 100),Z5947,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2820 63),Z6883,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,Z7757,(R u65 Z221 65)⟩,⟨Z1086,Z5146,Z1086,Z1086⟩,⟨Z2109,Z6161,Z2109,Z2109⟩,⟨(R u90 Z3010 90),Z7013,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z406,Z4180,Z406,Z406⟩,⟨(R u90 Z1340 90),(R (R Z5470 u36 36) u100 100),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u110 Z2384 110),Z6442,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3208,(R (R Z7174 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4580 u36 36) u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1508,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1508,Z1508⟩,⟨(R u113 Z2624 113),Z6725,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,(R (R Z7400 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3680,Z7594,(R u65 Z66 65)⟩,⟨(R Z889 u26 26),(R (R Z4992 u36 36) u100 100),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1911,Z6006,Z1911,Z1911⟩,⟨Z2871,Z6908,Z2871,Z2871⟩⟩,⟨⟨Z268,Z3874,Z7852,Z268⟩,⟨Z1168,Z5182,Z1168,Z1168⟩,⟨(R u108 Z2164 108),Z6211,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3071,Z7058,Z3071,Z3071⟩⟩,⟨⟨Z455,(R Z4296 u86 86),Z455,Z455⟩,⟨Z1389,Z5607,Z1389,Z1389⟩,⟨(R u113 Z2525 113),Z6525,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3239 63),(R (R Z7214 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4648,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1542,(R (R Z5772 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u84 Z2686 84),Z6755,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3491,Z7450,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,Z7644,(R u65 Z117 65)⟩,⟨(R u84 Z1000 84),(R (R Z5018 u36 36) u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1943,Z6058,Z1943,Z1943⟩,⟨(R u49 Z2921 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4010 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1267 90),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2212 u44 44),Z6338,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3113 108),(R (R Z7085 u24 24) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4431 u36 36) u100 100),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u84 Z1428 84),Z5657,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2542 49),Z6579,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),Z7271,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4758 u36 36) u100 100),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1629,(R Z5795 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2738 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,(R (R Z7503 u24 24) u88 88),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,(R (R Z7529 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z739 15),(R (R Z4866 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1737,Z5879,Z1737,Z1737⟩,⟨Z2790,Z6846,Z2790,Z2790⟩⟩,⟨⟨(R u84 Z184 84),Z3800,Z7730,(R u84 Z184 84)⟩,⟨Z1048,(R (R Z5092 u36 36) u100 100),Z1048,Z1048⟩,⟨(R (R Z2052 u36 36) u48 48),(R (R Z6114 u24 24) u88 88),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R Z2988 u26 26),Z6991,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z366,(R Z4128 u86 86),Z366,Z366⟩,⟨(R u90 Z1328 90),(R Z5405 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2318 u46 46),(R (R Z6391 u24 24) u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3182,Z7135,Z3182,Z3182⟩⟩,⟨⟨Z562,(R (R (R Z4554 u36 36) u100 100) u102 102),Z562,Z562⟩,⟨Z1480,(R (R Z5711 u36 36) u100 100),Z1480,Z1480⟩,⟨Z2593,Z6702,Z2593,Z2593⟩,⟨Z3393,(R (R Z7317 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3637,(R (R Z7555 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4951 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,Z5959,Z1817,Z1817⟩,⟨(R u127 Z2837 127),Z6892,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,Z7768,(R u65 Z232 65)⟩,⟨Z1096,(R (R Z5150 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2125,Z6174,Z2125,Z2125⟩,⟨(R u63 Z3036 63),(R Z7019 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4266 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1349,Z5587,Z1349,Z1349⟩,⟨(R u110 Z2393 110),Z6458,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u110 Z3213 110),Z7192,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4588 u36 36) u100 100),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1515,(R (R (R Z5758 u36 36) u100 100) u102 102),Z1515,Z1515⟩,⟨(R u113 Z2635 113),Z6731,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,Z7610,(R u65 Z70 65)⟩,⟨Z934,(R (R Z5002 u36 36) u100 100),Z934,Z934⟩,⟨(R Z1920 u102 102),Z6023,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2884 u24 24),Z6915,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z275,Z3879,Z275,Z275⟩,⟨(R Z1179 u88 88),(R Z5340 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u110 Z2168 110),Z6230,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3086,(R (R Z7068 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z472,(R Z4310 u86 86),Z472,Z472⟩,⟨Z1394,(R (R Z5611 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u113 Z2529 113),Z6539,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),Z7225,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4672,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5777 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,Z6761,Z2700,Z2700⟩,⟨Z3498,(R Z7472 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,Z7651,(R u65 Z128 65)⟩,⟨(R u84 Z1010 84),(R Z5023 u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1984,Z6063,Z1984,Z1984⟩,⟨(R u113 Z2940 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4020,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1274,(R Z5370 u86 86),Z1274,Z1274⟩,⟨(R u108 Z2219 108),Z6346,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3125 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,Z4444,Z512,Z512⟩,⟨(R u90 Z1432 90),(R (R Z5664 u36 36) u100 100),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2546 49),Z6595,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R Z7277 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u110 Z706 110),(R Z4788 u86 86),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z5800 u102 102),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2745 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,(R (R Z7509 u24 24) u88 88),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3602,(R (R Z7536 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u79 Z749 79),(R Z4873 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5903,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6862,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z199 1),Z3816,(R Z7741 u104 104),(R u1 Z199 1)⟩,⟨(R Z1072 u86 86),Z5127,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨Z2992,Z6995,Z2992,Z2992⟩⟩,⟨⟨(R Z378 u24 24),Z4146,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1332 90),Z5436,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u110 Z2328 110),(R (R Z6398 u24 24) u88 88),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3192,Z7149,Z3192,Z3192⟩⟩,⟨⟨Z576,(R (R Z4562 u36 36) u100 100),Z576,Z576⟩,⟨Z1495,(R (R Z5716 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u49 Z2597 49),Z6713,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,Z7356,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3644,(R (R Z7566 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4956 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1875,(R (R Z5974 u24 24) u88 88),Z1875,Z1875⟩,⟨(R u127 Z2847 127),Z6899,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R Z7797 u104 104),(R u65 Z239 65)⟩,⟨Z1141,(R (R Z5155 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2134,Z6182,Z2134,Z2134⟩,⟨(R u127 Z3050 127),Z7034,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4278 u86 86) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1364,Z5596,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6482,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u110 Z3223 110),(R (R Z7204 u24 24) u88 88),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4598 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1522 u26 26),(R (R Z5762 u36 36) u100 100),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2652,Z6737,Z2652,Z2652⟩,⟨Z3460,(R (R Z7410 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,Z7620,(R u1 Z90 1)⟩,⟨(R Z940 u20 20),Z5009,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1927,Z6034,Z1927,Z1927⟩,⟨(R (R Z2907 u88 88) u128 128),Z6930,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3885,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1248,(R Z5345 u86 86),Z1248,Z1248⟩,⟨(R u110 (R u108 Z2174 108) 110),Z6302,(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨(R Z3095 u44 44),Z7074,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4336 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1413,(R (R Z5616 u36 36) u100 100),Z1413,Z1413⟩,⟨(R u113 Z2533 113),Z6558,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3259 127),Z7236,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z677,Z4706,Z677,Z677⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5782 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2712 49),Z6782,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3506,(R (R Z7492 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z146,Z3741,(R Z7671 u104 104),Z146⟩,⟨(R (R u84 Z1017 84) u88 88),Z5029,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2019,Z6071,Z2019,Z2019⟩,⟨(R u113 Z2952 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4048,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1316 90),(R (R (R Z5375 u36 36) u86 86) u100 100),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2241 u111 111),(R (R Z6358 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3140 63),Z7097,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4466,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1436 90),(R (R Z5670 u36 36) u100 100),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2550 49),Z6619,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3325,Z7292,Z3325,Z3325⟩⟩,⟨⟨(R u110 Z716 110),(R Z4797 u86 86),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5806 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2761,Z6808,Z2761,Z2761⟩,⟨Z3560,(R (R Z7513 u24 24) u88 88),Z3560,Z3560⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3581,(R (R Z7520 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u15 Z728 15),(R (R Z4849 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5827,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2774,Z6815,Z2774,Z2774⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3771,Z7695,(R (R Z165 u20 20) u36 36)⟩,⟨(R (R u84 Z1022 84) u88 88),Z5046,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6094,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2961,Z6971,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4084 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1321 90),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2278 108),(R (R Z6371 u24 24) u88 88),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3162 127),Z7108,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4510,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1454,(R Z5678 u102 102),Z1454,Z1454⟩,⟨(R u113 Z2571 113),(R Z6646 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3355,(R (R Z7307 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3617,(R (R Z7544 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u15 Z759 15),(R Z4939 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1788 u36 36),(R Z5927 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2811 63),Z6873,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3829,(R Z7752 u104 104),(R u1 Z211 1)⟩,⟨Z1083,(R (R Z5138 u36 36) u100 100),Z1083,Z1083⟩,⟨Z2105,Z6147,Z2105,Z2105⟩,⟨(R u90 Z3006 90),Z7008,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4164,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u90 Z1337 90),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u112 (R u110 Z2377 110) 112),Z6426,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨(R Z3201 u46 46),(R Z7157 u104 104),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4577 u36 36) u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1502,Z5726,Z1502,Z1502⟩,⟨(R u113 Z2621 113),Z6721,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,Z7387,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,Z7589,(R u65 Z63 65)⟩,⟨(R (R Z886 u20 20) u26 26),Z4983,(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z1894,Z5995,Z1894,Z1894⟩,⟨Z2859,Z6905,Z2859,Z2859⟩⟩,⟨⟨Z262,Z3866,Z7815,Z262⟩,⟨(R Z1153 u24 24),Z5166,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,Z6203,Z2146,Z2146⟩,⟨(R u127 Z3062 127),Z7051,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4288 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,Z5603,Z1382,Z1382⟩,⟨(R u49 Z2515 49),Z6511,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),(R (R Z7209 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z643,Z4628,Z643,Z643⟩,⟨(R u90 Z1533 90),(R (R Z5768 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2678,Z6747,Z2678,Z2678⟩,⟨Z3467,Z7444,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,(R Z7636 u104 104),(R u1 Z104 1)⟩,⟨Z969,(R (R Z5014 u36 36) u100 100),Z969,Z969⟩,⟨Z1936,(R (R Z6047 u24 24) u88 88),Z1936,Z1936⟩,⟨(R u49 Z2914 49),Z6936,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3986 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1262 90),(R (R Z5354 u86 86) u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u110 Z2181 110),(R Z6322 u104 104),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3106,(R (R Z7082 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u90 Z495 90),Z4426,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5654 u102 102),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2538 113),Z6566,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3268 63),Z7257,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4741 u36 36) u100 100),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1618,(R Z5790 u102 102),Z1618,Z1618⟩,⟨(R u113 Z2731 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3527,(R (R Z7500 u24 24) u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3587,(R (R (R Z7524 u24 24) u88 88) u104 104),(R u1 Z14 1)⟩,⟨(R u15 Z734 15),(R (R Z4861 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1734 u36 36),Z5856,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2778,Z6838,Z2778,Z2778⟩⟩,⟨⟨(R u84 Z175 84),Z3794,Z7711,(R u84 Z175 84)⟩,⟨Z1027,(R (R Z5079 u86 86) u102 102),Z1027,Z1027⟩,⟨Z2040,Z6103,Z2040,Z2040⟩,⟨Z2977,Z6980,Z2977,Z2977⟩⟩,⟨⟨Z354,Z4116,Z354,Z354⟩,⟨(R u90 Z1325 90),(R (R Z5388 u86 86) u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u112 (R u108 Z2287 108) 112),(R (R Z6378 u24 24) u88 88),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u127 Z3166 127),Z7126,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4548,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1470,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1470,Z1470⟩,⟨(R u113 Z2575 113),Z6666,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3378,(R (R Z7311 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R (R (R Z7550 u24 24) u88 88) u104 104),Z35⟩,⟨(R u15 Z764 15),(R (R Z4943 u86 86) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1813 u100 100),Z5954,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),Z6884,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3842,Z7758,(R u65 Z225 65)⟩,⟨Z1093,Z5147,Z1093,Z1093⟩,⟨Z2115,Z6162,Z2115,Z2115⟩,⟨Z3012,Z7014,Z3012,Z3012⟩⟩,⟨⟨(R u1 Z414 1),Z4186,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1341,(R (R Z5471 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u112 (R u110 Z2386 110) 112),Z6443,(R u112 (R u110 Z2386 110) 112),(R u112 (R u110 Z2386 110) 112)⟩,⟨(R u110 Z3209 110),(R (R Z7188 u24 24) u88 88),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4582 u36 36) u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1509,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1509,Z1509⟩,⟨(R u113 Z2632 113),Z6728,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,(R (R Z7401 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3682,Z7595,(R u65 Z67 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4993 u102 102),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1912,Z6007,Z1912,Z1912⟩,⟨(R Z2881 u24 24),(R Z6910 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z269,Z3875,Z269,Z269⟩,⟨Z1171,Z5185,Z1171,Z1171⟩,⟨(R u108 Z2165 108),Z6222,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3073,Z7062,Z3073,Z3073⟩⟩,⟨⟨Z459,(R Z4302 u86 86),Z459,Z459⟩,⟨Z1390,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1390,Z1390⟩,⟨(R u113 Z2526 113),Z6527,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3242 63),Z7218,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4652,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1545 90),(R (R Z5773 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u84 Z2688 84),Z6756,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3493,Z7451,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,(R Z7645 u104 104),(R u65 Z118 65)⟩,⟨(R u84 Z1004 84),(R (R Z5019 u36 36) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1977,Z6059,Z1977,Z1977⟩,⟨(R u49 Z2927 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4012 u36 36) u100 100),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1268 90),(R (R Z5364 u86 86) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2214 u44 44),Z6339,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3117 108),(R (R Z7086 u24 24) u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4432 u36 36) u100 100),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u84 Z1429 84),Z5661,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2543 49),Z6590,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3317,(R Z7272 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z703,Z4761,Z703,Z703⟩,⟨(R Z1630 u24 24),(R Z5796 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2739 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3538,(R (R Z7504 u24 24) u88 88),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R (R Z7530 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z741 15),(R (R Z4867 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1758,Z5883,Z1758,Z1758⟩,⟨(R Z2800 u102 102),Z6847,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z189 u100 100),Z3810,Z7732,(R Z189 u100 100)⟩,⟨Z1064,Z5115,Z1064,Z1064⟩,⟨(R Z2053 u36 36),Z6118,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2989 u26 26),Z6992,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z374 u24 24),Z4132,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1329 90),(R Z5409 u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2319 u46 46),(R (R Z6393 u24 24) u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3186,(R Z7138 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z565,(R (R (R Z4556 u36 36) u100 100) u102 102),Z565,Z565⟩,⟨Z1481,(R (R Z5712 u36 36) u100 100),Z1481,Z1481⟩,⟨Z2594,Z6703,Z2594,Z2594⟩,⟨Z3394,(R (R Z7318 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,(R (R Z7556 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4953,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z5962,Z1871,Z1871⟩,⟨(R u127 Z2840 127),Z6893,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,Z7770,(R u65 Z233 65)⟩,⟨(R Z1100 u24 24),(R (R Z5151 u36 36) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2130,(R (R Z6177 u24 24) u88 88),Z2130,Z2130⟩,⟨(R u63 Z3037 63),(R Z7020 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4270 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1355,(R Z5589 u102 102),Z1355,Z1355⟩,⟨(R u110 (R Z2399 u102 102) 110),Z6462,(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨(R u110 Z3220 110),(R Z7195 u104 104),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4592 u102 102),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1516,(R (R (R Z5759 u36 36) u100 100) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2636 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3454,(R (R Z7405 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R Z7612 u104 104),(R u65 Z71 65)⟩,⟨Z935,(R Z5003 u102 102),Z935,Z935⟩,⟨(R Z1922 u102 102),Z6026,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2885 u24 24),Z6916,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z284,Z3880,Z284,Z284⟩,⟨(R Z1180 u88 88),(R Z5341 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u110 Z2169 110),(R (R Z6238 u24 24) u88 88),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3089,Z7069,Z3089,Z3089⟩⟩,⟨⟨(R Z480 u26 26),Z4324,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1400,(R (R Z5612 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u113 Z2530 113),(R Z6542 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),Z7229,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,Z4676,Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5778 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2701 49),Z6762,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3500,(R (R Z7489 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,Z7658,(R u65 Z129 65)⟩,⟨(R u84 Z1011 84),(R Z5026 u102 102),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2001,Z6066,Z2001,Z2001⟩,⟨(R u113 Z2943 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4024,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1280,(R Z5371 u86 86),Z1280,Z1280⟩,⟨(R u108 Z2223 108),(R (R Z6350 u24 24) u88 88),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3126 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4448,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1433 90),(R (R Z5665 u36 36) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2547 49),Z6598,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,Z7280,Z3321,Z3321⟩⟩,⟨⟨(R u110 Z707 110),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5802 u102 102),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2750,(R (R Z6804 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3553,(R (R Z7510 u24 24) u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z7537 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u79 Z751 79),(R Z4874 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1762 u100 100),Z5907,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6867 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3817,Z7742,(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),(R (R Z5128 u36 36) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2084,Z6135,Z2084,Z2084⟩,⟨(R u90 Z2995 90),Z6998,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4150 u36 36) u100 100),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1333 90),(R (R Z5444 u36 36) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u110 Z2329 110),(R (R Z6399 u24 24) u88 88),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3195,Z7150,Z3195,Z3195⟩⟩,⟨⟨Z579,(R (R Z4564 u36 36) u100 100),Z579,Z579⟩,⟨Z1496,(R Z5717 u102 102),Z1496,Z1496⟩,⟨(R u49 Z2598 49),Z6714,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,Z7360,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3645,Z7578,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4964,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1880,Z5985,Z1880,Z1880⟩,⟨(R u127 Z2849 127),Z6900,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,Z3860,(R Z7800 u104 104),Z244⟩,⟨Z1142,(R (R Z5156 u36 36) u100 100),Z1142,Z1142⟩,⟨Z2135,Z6194,Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z7035,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4280 u86 86) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1366,Z5597,Z1366,Z1366⟩,⟨(R u49 Z2510 49),Z6486,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3225 u128 128),(R (R Z7205 u24 24) u88 88),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4600 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1525 u26 26),(R (R Z5763 u36 36) u100 100),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2658,Z6738,Z2658,Z2658⟩,⟨Z3462,Z7411,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3696,Z7621,(R u1 Z91 1)⟩,⟨(R Z941 u20 20),Z5010,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1928,Z6035,Z1928,Z1928⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R Z6932 u24 24) u88 88),(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3886,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1256 u26 26),(R Z5350 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u110 (R u108 Z2175 108) 110),Z6306,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨(R Z3096 u44 44),(R Z7075 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z485 u26 26),Z4340,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5623 u102 102),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2534 113),Z6559,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3261 127),Z7246,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z683,Z4708,Z683,Z683⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5786 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2717 49),Z6783,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3517,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z152,Z3756,Z7677,Z152⟩,⟨(R (R u84 Z1018 84) u88 88),Z5030,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z2022,Z6078,Z2022,Z2022⟩,⟨(R u113 Z2953 113),(R (R Z6958 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4058 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1317 90),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R (R Z6362 u24 24) u88 88),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u127 Z3151 127),Z7099,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4470,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u84 Z1437 84),(R (R Z5671 u36 36) u100 100),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2551 49),Z6622,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R (R Z7293 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u110 Z717 110),(R (R Z4803 u36 36) u100 100),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5808 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2767,Z6809,Z2767,Z2767⟩,⟨Z3561,(R (R Z7514 u24 24) u88 88),Z3561,Z3561⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33649 ok33649)
