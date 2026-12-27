import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s29275 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 57349) (lf 57349)) (node (lf 88521223348365) (lf 981902379597906006) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 860288693830090772) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 9003074038853966594068) (lf 7315742763) (lf 7315742763))) (node (node (lf 1122313) (lf 3391821) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 819738699897421848) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212802) (lf 882806688410271800) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974505) (lf 9002902918560800620594) (lf 1974505) (lf 1974505))) (node (node (lf 13892706443) (lf 3506553) (lf 13892706443) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 117660227125306) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16577650839) (lf 7231862342004387381256) (lf 16577650839) (lf 16577650839)) (node (lf 16712130793) (lf 8707908153360427843666) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838659603) (lf 14362894422) (lf 5838659603) (lf 5838659603)) (node (lf 136901614297241) (lf 9150449853951027707962) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990819) (lf 9002776796880513089548) (lf 1990819) (lf 1990819)) (lf 8658067577))) (node (node (node (lf 1597575) (lf 3326251) (lf 1597575) (lf 1597575)) (node (lf 86441664369572614215221262) (lf 9150269686876188377104) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 1062954525352886292) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 7453376408669798318116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10268844169) (lf 3539287) (lf 10268844169) (lf 10268844169)) (node (lf 1515685) (lf 102265050841116) (lf 1515685) (lf 1515685)) (node (lf 13893197967) (lf 1044942878508122180) (lf 13893197967) (lf 13893197967)) (node (lf 16309182643) (lf 8560172056890246201400) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940489) (lf 1335363) (lf 9731940489) (lf 9731940489)) (node (lf 12685090965) (lf 786504) (lf 12685090965) (lf 12685090965)) (node (lf 12765696389844702937114) (lf 7305739390291907379208) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 16980599027)) (node (node (lf 31338296188949) (lf 107214061273134) (lf 31338296188949) (lf 31338296188949)) (node (lf 32439015923739) (lf 138546787385428) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638241445) (lf 7453367388276404027404) (lf 15638241445) (lf 15638241445)) (lf 1157563659344281792))) (node (node (node (lf 4630683653) (lf 3277113) (lf 4630683653) (lf 4630683653)) (node (lf 6509830173) (lf 7084369458605781860368) (lf 6509830173) (lf 6509830173)) (node (lf 47833655336967) (lf 860280998456541222) (lf 47833655336967) (lf 47833655336967)) (node (lf 138554573168874) (lf 8707709970787567370278) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476787339) (lf 3228003) (lf 11476787339) (lf 11476787339)) (node (lf 1053944579064422562) (lf 819740899725983772) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033483997203) (lf 1098989367538212938) (lf 50033483997203) (lf 50033483997203)) (node (lf 16980549861) (lf 8560172059089269456956) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 837759151089598488) (lf 5570453523) (lf 5570453523)) (node (lf 31339772698647) (lf 131955757547606) (lf 31339772698647) (lf 31339772698647)) (node (lf 794719) (lf 8707745983091911983112) (lf 794719) (lf 794719)) (lf 14020102025499227553852)) (node (node (lf 6789122479188201341064) (lf 1135014320695902262) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548349) (lf 860285394489851912) (lf 1548349) (lf 1548349)) (node (lf 16040927463) (lf 8560027921910960783380) (lf 16040927463) (lf 16040927463)) (lf 3522827))) (node (node (node (lf 4764803079) (lf 3178821) (lf 4764803079) (lf 4764803079)) (node (lf 417827) (lf 702645111196188696) (lf 417827) (lf 417827)) (node (lf 1477237857281687620) (lf 909832139498405930) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 8855513644349823500462) (lf 8707746001783609655338) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321394720901) (lf 3408241) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971431) (lf 136351119769646) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 7453115184498247565320) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 9002920942854914785348) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046451145187346) (lf 12214362166) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1515577) (lf 7084387493895012302902) (lf 1515577) (lf 1515577)) (node (lf 942183) (lf 7305577262904345001996) (lf 942183) (lf 942183)) (lf 1007727)) (node (node (lf 8043618171440365453450) (lf 5637767203) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980123837) (lf 860278797688422412) (lf 16980123837) (lf 16980123837)) (node (lf 13282196226605860044900) (lf 8707691946493453205524) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424537)))) (node (node (node (node (lf 90119) (lf 3326245) (lf 90119) (lf 90119)) (node (lf 12684894365) (lf 119859854442586) (lf 12684894365) (lf 12684894365)) (node (lf 12953559201) (lf 891817739512496148) (lf 12953559201) (lf 12953559201)) (node (lf 8255266859) (lf 7453286336677250744356) (lf 8255266859) (lf 8255266859))) (node (node (lf 13745036271621) (lf 3457359) (lf 13745036271621) (lf 13745036271621)) (node (lf 10847144907794593103878) (lf 8855256894083166552088) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551710789) (lf 1044940129259290680) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679219) (lf 9002920932959310135346) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (node (lf 16308986035) (lf 138550948364346) (lf 16308986035) (lf 16308986035)) (node (lf 16711868569) (lf 9002749773083725561864) (lf 16711868569) (lf 16711868569)) (lf 16712114361)) (node (node (lf 12282175639) (lf 1597536) (lf 12282175639) (lf 12282175639)) (node (lf 1515673) (lf 1135012667535720512) (lf 1515673) (lf 1515673)) (node (lf 7852597349) (lf 9002812825677532119052) (lf 7852597349) (lf 7852597349)) (lf 8658034801))) (node (node (node (lf 1335443) (lf 3506479) (lf 1335443) (lf 1335443)) (node (lf 1564833) (lf 7084252365015470014480) (lf 1564833) (lf 1564833)) (node (lf 97926681115943860034904130) (lf 860278799299035172) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68726792478797) (lf 8707773020082839044132) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1812045835) (lf 3490139) (lf 1812045835) (lf 1812045835)) (node (lf 1515657) (lf 113260167282716) (lf 1515657) (lf 1515657)) (node (lf 16174932113) (lf 945864786217418822) (lf 16174932113) (lf 16174932113)) (node (lf 68727597867093) (lf 8560181064089500958776) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1187981) (lf 13087408144) (lf 1187981) (lf 1187981)) (node (lf 16443220133) (lf 13825065036) (lf 16443220133) (lf 16443220133)) (node (lf 16846119115) (lf 8707691939896383438856) (lf 16846119115) (lf 16846119115)) (lf 16846315739)) (node (node (lf 10330320810210796666888) (lf 981891932828155950) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 103916399648939) (lf 105014367084580) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443547845) (lf 9002902897670079692812) (lf 16443547845) (lf 16443547845)) (lf 3219847))) (node (node (node (lf 13221568645) (lf 3506491) (lf 13221568645) (lf 13221568645)) (node (lf 4362346513) (lf 7084387473004291375120) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821732469624815622) (lf 882810541465698342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211023) (lf 8560199068592405823526) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624500363) (lf 3178857) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 864776895999770652) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 1098993770618060882) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147495) (lf 8560199080687033729084) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1080971123154092056) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 16912449632) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 8560199052099731406856) (lf 1827035) (lf 1827035)) (lf 16980598973)) (node (node (lf 3959644179) (lf 107214866743354) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311901) (lf 882810539452432392) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 8707610881700160389140) (lf 16040911047) (lf 16040911047)) (lf 3293453))) (node (node (node (lf 4764917767) (lf 3342661) (lf 4764917767) (lf 4764917767)) (node (lf 1466531) (lf 102264782405656) (lf 1466531) (lf 1466531)) (node (lf 43435877294091) (lf 1098983323848310826) (lf 43435877294091) (lf 43435877294091)) (node (lf 13577380161132323242088) (lf 7231952437086679138354) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771571798154) (lf 3506545) (lf 85771571798154) (lf 85771571798154)) (node (lf 1974447) (lf 12214403126) (lf 1974447) (lf 1974447)) (node (lf 1761367) (lf 6051198663690790535176) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 9003074065242245660740) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657363) (lf 13087752250) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524816023577) (lf 9297996782744185028662) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 9002677717688710758412) (lf 1925349) (lf 1925349)) (lf 2105591)) (node (node (lf 18143888187405) (lf 13087014988) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 860290892316508172) (lf 1564735) (lf 1564735)) (node (lf 136905372803303) (lf 8707709960891962720276) (lf 136905372803303) (lf 136905372803303)) (lf 3375389)))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 1106053) (lf 1106053)) (node (lf 12684861581) (lf 136352529055840) (lf 12684861581) (lf 12684861581)) (node (lf 565315) (lf 909808494965243924) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 7231952429390097743908) (lf 16846266603) (lf 16846266603))) (node (node (lf 79791760533807327459983364) (lf 3277139) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15503646887) (lf 864774696976515096) (lf 15503646887) (lf 15503646887)) (node (lf 1495254455082893380) (lf 909832140706365500) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 8255332403) (lf 9003074055346641010738) (lf 8255332403) (lf 8255332403))) (node (node (lf 1224988445433233416) (lf 3539325) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12416606357) (lf 12885590080) (lf 12416606357) (lf 12416606357)) (node (lf 16644751512) (lf 8560054936911655288840) (lf 16644751512) (lf 16644751512)) (lf 9445854497302812360888)) (node (node (lf 12282159239) (lf 16107724912) (lf 12282159239) (lf 12282159239)) (node (lf 16711688377) (lf 1080969471202164800) (lf 16711688377) (lf 16711688377)) (node (lf 7315693637) (lf 7453313345080875483148) (lf 7315693637) (lf 7315693637)) (lf 8657969217))) (node (node (node (lf 872488965) (lf 3227955) (lf 872488965) (lf 872488965)) (node (lf 1826971) (lf 105562780467216) (lf 1826971) (lf 1826971)) (node (lf 15302435010) (lf 860290893927120932) (lf 15302435010) (lf 15302435010)) (node (lf 13429788193594314408012) (lf 9003074047650059616292) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5033287691) (lf 3408225) (lf 5033287691) (lf 5033287691)) (node (lf 1400875) (lf 131951865233436) (lf 1400875) (lf 1400875)) (node (lf 16107815056) (lf 1098987173548294214) (lf 16107815056) (lf 16107815056)) (node (lf 13724918087124272316500) (lf 8707773031077955321912) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1204243) (lf 107212048007184) (lf 1204243) (lf 1204243)) (node (lf 1098981675520901284) (lf 16643981388) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 9224371956382669815962) (lf 7453331357280361742344) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16846119099)) (node (node (lf 10268893321) (lf 837769597188259894) (lf 10268893321) (lf 10268893321)) (node (lf 138001260109995) (lf 129755190755423) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 8560235083095773691916) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 10805813393) (lf 9150449830861283524624) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575865442498) (lf 1044940128051331110) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449731119) (lf 6936804527508742930474) (lf 7449731119) (lf 7449731119))) (node (node (lf 42333143932939) (lf 3342697) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142112669538808283150) (lf 102266258800686) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222074355730) (lf 1099008066416705644) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798647) (lf 9003056046445689634876) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 13087506460) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 6863008546213539004462) (lf 100617327796375) (lf 100617327796375)) (node (lf 193520556818464) (lf 9002956938666584981512) (lf 193520556818464) (lf 193520556818464)) (lf 17249050813)) (node (node (lf 10537361547) (lf 105558753960000) (lf 10537361547) (lf 10537361547)) (node (lf 1423205656265465884) (lf 1044940126038065160) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15503777959) (lf 7453286327881157722132) (lf 15503777959) (lf 15503777959)) (lf 3457297))) (node (node (node (lf 11208302727) (lf 3293511) (lf 11208302727) (lf 11208302727)) (node (lf 1315106069256880132) (lf 10201333784) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033081278475) (lf 891817741525762098) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200706664) (lf 7305793456577180106802) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154255887) (lf 3228021) (lf 3154255887) (lf 3154255887)) (node (lf 16174817425) (lf 12214599734) (lf 16174817425) (lf 16174817425)) (node (lf 12617996332616565440534) (lf 7231790284410349322248) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 70926621122665) (lf 9003056051943247773766) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537345173) (lf 1335368) (lf 10537345173) (lf 10537345173)) (node (lf 12953526455) (lf 9150449851752004452406) (lf 12953526455) (lf 12953526455)) (node (lf 1925351) (lf 8707601870102859120652) (lf 1925351) (lf 1925351)) (lf 2056431)) (node (node (lf 10478020867438799962132) (lf 963883583041880142) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516143) (lf 945860934504169484) (lf 516143) (lf 516143)) (node (lf 16175145189) (lf 8560181044298291658772) (lf 16175145189) (lf 16175145189)) (lf 3522845)))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 270351) (lf 83572547584016) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 1044940126843371540) (lf 1614019) (lf 1614019)) (node (lf 16040943787) (lf 7305793448880598712356) (lf 16040943787) (lf 16040943787))) (node (node (lf 84122371432583) (lf 3424597) (lf 84122371432583) (lf 84122371432583)) (node (lf 1515687) (lf 1116976278525280280) (lf 1515687) (lf 1515687)) (node (lf 12322920488879339945998) (lf 1098983325056270396) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 8707709980683172020280) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724190736521) (lf 3441023) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443220147) (lf 136352327729216) (lf 16443220147) (lf 16443220147)) (node (lf 67626072694859) (lf 7748434226463977652232) (lf 67626072694859) (lf 67626072694859)) (lf 8389615675)) (node (node (lf 1253401) (lf 16912769148) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 6443073608) (lf 33539064487979) (lf 33539064487979)) (node (lf 6778560549) (lf 7231970430594467725324) (lf 6778560549) (lf 6778560549)) (lf 17249050817))) (node (node (node (lf 1409392645) (lf 3359031) (lf 1409392645) (lf 1409392645)) (node (lf 8191210140627507527822) (lf 9664462864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 125357547602052) (lf 945860936114782244) (lf 125357547602052) (lf 125357547602052)) (node (lf 139104396091621) (lf 7231952430489609371686) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 10994520702000933650442) (lf 6863008536317934354460) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 50033618231379) (lf 1044946171204460618) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114419) (lf 9003056044246666379320) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422740499) (lf 1135014318145765392) (lf 3422740499) (lf 3422740499)) (node (lf 1098981675520786580) (lf 786516) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 16913219740) (lf 9002857859474782650376) (lf 16913219740) (lf 16913219740)) (lf 70926889492541)) (node (node (lf 12416393365) (lf 107214598209590) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 860277697908342792) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274535) (lf 6567779561946705330196) (lf 7047274535) (lf 7047274535)) (lf 3211529))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (node (lf 12953329809) (lf 9298275985030361579536) (lf 12953329809) (lf 12953329809)) (node (lf 57729259987013) (lf 860288695306485802) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194287) (lf 8560136020396645777450) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797112474236461066) (lf 3309933) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11745452199) (lf 11677630510) (lf 11745452199) (lf 11745452199)) (node (lf 1089990970752647314) (lf 6789032397843495747592) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130775) (lf 8707755023276515573828) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190509587) (lf 11678277678) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 837765193840148526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 6051198665889813790732) (lf 843877) (lf 843877)) (lf 16980484285)) (node (node (lf 14698111123) (lf 131952334995528) (lf 14698111123) (lf 14698111123)) (node (lf 12685107357) (lf 1098953083654496264) (lf 12685107357) (lf 12685107357)) (node (lf 62129454243913) (lf 9002812830075578630164) (lf 62129454243913) (lf 62129454243913)) (lf 3227925))) (node (node (node (lf 11208417415) (lf 3244363) (lf 11208417415) (lf 11208417415)) (node (lf 1876133) (lf 6715398552731947221016) (lf 1876133) (lf 1876133)) (node (lf 99740291233317385788735498) (lf 1098983324385181746) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177961) (lf 8707746006181656166450) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301985295) (lf 3252619) (lf 5301985295) (lf 5301985295)) (node (lf 63225878470707) (lf 105565599039546) (lf 63225878470707) (lf 63225878470707)) (node (lf 16577650899) (lf 8559955857719852957704) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070710259515448) (lf 9002956974950468698186) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1237015) (lf 13826023502) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 1116992771199762486) (lf 12953526455) (lf 12953526455)) (node (lf 1990891) (lf 7305658327697637818380) (lf 1990891) (lf 1990891)) (lf 1958111)) (node (node (lf 10537361557) (lf 1135020368882270286) (lf 10537361557) (lf 10537361557)) (node (lf 1564847) (lf 1099000914021089292) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 8707773011286746021908) (lf 1925227) (lf 1925227)) (lf 3473695))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 90117) (lf 90117)) (node (lf 10805813397) (lf 117660831187030) (lf 10805813397) (lf 10805813397)) (node (lf 11806492703664705601568) (lf 860290892853379092) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449960523) (lf 6936723459416915230756) (lf 7449960523) (lf 7449960523))) (node (node (lf 13745036271623) (lf 3457357) (lf 13745036271623) (lf 13745036271623)) (node (lf 56628003266567) (lf 819738700165857304) (lf 56628003266567) (lf 56628003266567)) (node (lf 981897982089117834) (lf 891817741928415288) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105585) (lf 7748542335944778924082) (lf 2105585) (lf 2105585))) (node (node (lf 13892706439) (lf 3539321) (lf 13892706439) (lf 13892706439)) (node (lf 12550856883) (lf 12483035194) (lf 12550856883) (lf 12550856883)) (node (lf 135804116164807) (lf 7305649318299359805448) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130745) (lf 9003074072938827055186) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838921751) (lf 14631067738) (lf 5838921751) (lf 5838921751)) (node (lf 1581241) (lf 105558217130048) (lf 1581241) (lf 1581241)) (node (lf 8929278100447367282850) (lf 6936777489418304241676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658067569))) (node (node (node (lf 1204363) (lf 3359023) (lf 1204363) (lf 1204363)) (node (lf 1319067) (lf 9297843639466133225488) (lf 1319067) (lf 1319067)) (node (lf 46734412161093) (lf 1062930883168428052) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941613) (lf 8560181053094384680996) (lf 1941613) (lf 1941613))) (node (node (lf 684626317392527492) (lf 3359067) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1351817) (lf 105563585773596) (lf 1351817) (lf 1351817)) (node (lf 16040714439) (lf 1062957277017636932) (lf 16040714439) (lf 16040714439)) (node (lf 9224480056519836713138) (lf 8707746009480191049784) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731940489) (lf 107214597963811) (lf 9731940489) (lf 9731940489)) (node (lf 16443220153) (lf 16107044936) (lf 16443220153) (lf 16443220153)) (node (lf 14698569931) (lf 7453313342881852227592) (lf 14698569931) (lf 14698569931)) (lf 16980599019)) (node (node (lf 31337759285257) (lf 927848737299611694) (lf 31337759285257) (lf 31337759285257)) (node (lf 67623924949035) (lf 1117024657037197408) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443613413) (lf 8560172032700990390284) (lf 16443613413) (lf 16443613413)) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3326265) (lf 4630814725) (lf 4630814725)) (node (lf 2214797329) (lf 819734302656217104) (lf 2214797329) (lf 2214797329)) (node (lf 98531217821735768226848834) (lf 860285396503117862) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 138554371817700) (lf 7305793449980110340134) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624270987) (lf 3260771) (lf 13624270987) (lf 13624270987)) (node (lf 1053937981793255562) (lf 819740900531290140) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63227623530515) (lf 1099000918181838922) (lf 63227623530515) (lf 63227623530515)) (node (lf 1135043461982863588) (lf 8707746011679214305340) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10134659219) (lf 89620398833688) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 131956025983066) (lf 30239992635415) (lf 30239992635415)) (node (lf 778331) (lf 9002893888271801679880) (lf 778331) (lf 778331)) (lf 16980599029)) (node (node (lf 1269787) (lf 864793393975787578) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 801715506838388744) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 8707601874500905631764) (lf 16577798375) (lf 16577798375)) (lf 3178765))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 1351843) (lf 8855139800492854706200) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 945860936517435434) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 8560181056392919564330) (lf 1974385) (lf 1974385))) (node (node (lf 702640716170477700) (lf 3441009) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 138550143057966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1531270608053633044) (lf 8559919828922833928200) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 8560235113882099269700) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981044251920580612) (lf 13087719478) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737953558553) (lf 837769591349788726) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 7453151215494289850380) (lf 942187) (lf 942187)) (lf 974959)) (node (node (lf 1286173) (lf 13086916684) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 860280996711710732) (lf 139101174472861) (lf 139101174472861)) (node (lf 13282160193960349040712) (lf 9002839851673342902292) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3490073)))) (node (node (node (node (lf 155655) (lf 3162407) (lf 155655) (lf 155655)) (node (lf 103914386137229) (lf 1080983770423492698) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248559293) (lf 891794096455729172) (lf 17248559293) (lf 17248559293)) (node (lf 7181262891) (lf 7748434241857140441124) (lf 7181262891) (lf 7181262891))) (node (node (lf 40133315338245) (lf 3490127) (lf 40133315338245) (lf 40133315338245)) (node (lf 10847144912192639614982) (lf 7084387477402337886232) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 1062954527768805432) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986896979) (lf 8560235103986494619698) (lf 7986896979) (lf 7986896979))) (node (node (lf 9346855575561) (lf 3391869) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 12885491776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2031830) (lf 6936741458422261956616) (lf 2031830) (lf 2031830)) (lf 17249018089)) (node (node (lf 14429659287) (lf 16107044899) (lf 14429659287) (lf 14429659287)) (node (lf 2039993) (lf 1116998268757835840) (lf 2039993) (lf 2039993)) (node (lf 7047258181) (lf 6936804511016068513804) (lf 7047258181) (lf 7047258181)) (lf 8658034785))) (node (node (node (lf 1597587) (lf 3522863) (lf 1597587) (lf 1597587)) (node (lf 1269911) (lf 9297861653864642740240) (lf 1269911) (lf 1269911)) (node (lf 97926681079912863791333380) (lf 860280998322323492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68727060930637) (lf 9002920925262728740900) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885787659) (lf 3539291) (lf 2885787659) (lf 2885787659)) (node (lf 1908921) (lf 10469670940) (lf 1908921) (lf 1908921)) (node (lf 1966286) (lf 1044943978019749958) (lf 1966286) (lf 1966286)) (node (lf 112434676557187077582389332) (lf 8707755016679445807160) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10805715081) (lf 878297594512916496) (lf 10805715081) (lf 10805715081)) (node (lf 16443220117) (lf 688204) (lf 16443220117) (lf 16443220117)) (node (lf 14698504347) (lf 9002839845076273135624) (lf 14698504347) (lf 14698504347)) (lf 16846315707)) (node (node (lf 10330428900450345598996) (lf 107214061436974) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916399583387) (lf 105014501302310) (lf 103916399583387) (lf 103916399583387)) (node (lf 16443547813) (lf 7748542315054057996300) (lf 16443547813) (lf 16443547813)) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3244349) (lf 10000375941) (lf 10000375941)) (node (lf 6509830161) (lf 837748701971038224) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 891817740720455718) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584210991) (lf 9003056034351061729318) (lf 7584210991) (lf 7584210991))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 864776896805077020) (lf 25841409253391) (lf 25841409253391)) (node (lf 102157552558725185994768402) (lf 1062977068226936936) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 9002920938456868274236) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 10469269532) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 136355548954736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 8707773004689676255240) (lf 1827031) (lf 1827031)) (lf 17249050869)) (node (node (lf 6107389979) (lf 1080971125435793466) (lf 6107389979) (lf 6107389979)) (node (lf 1423172670715281436) (lf 891817738707189768) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16040911015) (lf 8707628896098669903892) (lf 16040911015) (lf 16040911015)) (lf 3326221))) (node (node (node (lf 4765048839) (lf 3162439) (lf 4765048839) (lf 4765048839)) (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 860290894866645042) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657386792662171752) (lf 9002839868166017318962) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 85771370446980) (lf 3539313) (lf 85771370446980) (lf 85771370446980)) (node (lf 1581201) (lf 12214435894) (lf 1581201) (lf 1581201)) (node (lf 65426781003847) (lf 6567707497755597504520) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 8560199086184591867974) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268876947) (lf 12886237248) (lf 10268876947) (lf 10268876947)) (node (lf 1405158271937331224) (lf 864791188845625398) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1990885) (lf 7231862344203410636812) (lf 1990885) (lf 1990885)) (lf 2105583)) (node (node (lf 33537050976269) (lf 131954482479180) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 882810539720867852) (lf 532543) (lf 532543)) (node (lf 16175145191) (lf 7305793440084505690132) (lf 16175145191) (lf 16175145191)) (lf 3391773)))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 1138821) (lf 1138821)) (node (lf 6936696433977169445004) (lf 138551552344160) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 581699) (lf 1004413777510744084) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 7305739405685070168100) (lf 15906726091) (lf 15906726091))) (node (node (lf 9740205138888510980100) (lf 3293523) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486322024707295297670) (lf 864774697781821464) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 945860937725395004) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7718199347) (lf 7231970454783723536440) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784716) (lf 3359103) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16443187379) (lf 117660629778496) (lf 16443187379) (lf 16443187379)) (node (lf 16644751512) (lf 6936777487219280986120) (lf 16644751512) (lf 16644751512)) (lf 2056315)) (node (node (lf 14429642887) (lf 16644333688) (lf 14429642887) (lf 14429642887)) (node (lf 136902151184537) (lf 9150666030031676768320) (lf 136902151184537) (lf 136902151184537)) (node (lf 7315693605) (lf 8560117989505461846028) (lf 7315693605) (lf 7315693605)) (lf 8657838145))) (node (node (node (lf 1409359877) (lf 3277107) (lf 1409359877) (lf 1409359877)) (node (lf 1237135) (lf 9664266256) (lf 1237135) (lf 1237135)) (node (lf 13222035588) (lf 882810541331480612) (lf 13222035588) (lf 13222035588)) (node (lf 13429788191944845590604) (lf 7231925408891845099558) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2885902347) (lf 3440993) (lf 2885902347) (lf 2885902347)) (node (lf 32438747488267) (lf 136349911810076) (lf 32438747488267) (lf 32438747488267)) (node (lf 16107815056) (lf 1098987168514957382) (lf 16107815056) (lf 16107815056)) (node (lf 13724936101522781798484) (lf 8560235107285029503032) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1812111379) (lf 927848735286345744) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675520901268) (lf 16912449612) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 16980336797) (lf 7748479262460251439112) (lf 16980336797) (lf 16980336797)) (lf 2072701)) (node (node (lf 12416393367) (lf 107214598111286) (lf 12416393367) (lf 12416393367)) (node (lf 138001260109979) (lf 860264503768612872) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449944167) (lf 8707908114877520871436) (lf 7449944167) (lf 7449944167)) (lf 3326211))) (node (node (node (lf 13221666949) (lf 3375425) (lf 13221666949) (lf 13221666949)) (node (lf 12953329821) (lf 9298023783451228373008) (lf 12953329821) (lf 12953329821)) (node (lf 963883583311200390) (lf 1062954526560845862) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175194347) (lf 7231952432688632627242) (lf 16175194347) (lf 16175194347))) (node (node (lf 42333143965709) (lf 3539307) (lf 42333143965709) (lf 42333143965709)) (node (lf 11142328850567594852390) (lf 105564793733166) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089990970954113218) (lf 5460866824533992112136) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986667575) (lf 7453376426261984362564) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 981891931620196380) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418983) (lf 7084369475098456277038) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 8707908112678497615880) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 16980549869)) (node (node (lf 12550643867) (lf 5100863523) (lf 12550643867) (lf 12550643867)) (node (lf 12953559227) (lf 1062954524547579912) (lf 12953559227) (lf 12953559227)) (node (lf 9076870068535266164902) (lf 7748434233061047418900) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490065))) (node (node (node (lf 13355786375) (lf 3342663) (lf 13355786375) (lf 13355786375)) (node (lf 1315106069256880132) (lf 131951596797976) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 58829174300683) (lf 1044940128856637490) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194345) (lf 7453367409167124955186) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301739535) (lf 3277173) (lf 5301739535) (lf 5301739535)) (node (lf 131954281660560) (lf 131953610063926) (lf 131954281660560) (lf 131954281660560)) (node (lf 12618104422856248672278) (lf 7305577260705321746440) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926621122617) (lf 9003074066341757288518) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10268876933) (lf 1597512) (lf 10268876933) (lf 10268876933)) (node (lf 1515703) (lf 9298023804341949300790) (lf 1515703) (lf 1515703)) (node (lf 1990887) (lf 9002749775282748817420) (lf 1990887) (lf 1990887)) (lf 2056383)) (node (node (lf 10478020867438799962124) (lf 981897981551394894) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1581247) (lf 1044940126306500620) (lf 1581247) (lf 1581247)) (node (lf 16712016101) (lf 8707754996888236507156) (lf 16712016101) (lf 16712016101)) (lf 3359007)))) (node (node (node (node (lf 1138823) (lf 3244331) (lf 1138823) (lf 1138823)) (node (lf 221207) (lf 6715299469142098378768) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 1044916484390510612) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 7453367401470543560740) (lf 16846250187) (lf 16846250187))) (node (node (lf 10268778631) (lf 3408215) (lf 10268778631) (lf 10268778631)) (node (lf 1368201) (lf 1134990677303263256) (lf 1368201) (lf 1368201)) (node (lf 12322920488879339913230) (lf 891820491177246788) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880243) (lf 7305793459875714990136) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956877) (lf 3506559) (lf 9731956877) (lf 9731956877)) (node (lf 12013838485) (lf 138551351017536) (lf 12013838485) (lf 12013838485)) (node (lf 50033349713947) (lf 9002812823478508863496) (lf 50033349713947) (lf 50033349713947)) (lf 8255332411)) (node (node (lf 13745439023113) (lf 16913031292) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487963) (lf 6443139144) (lf 33539064487963) (lf 33539064487963)) (node (lf 15906709733) (lf 8560136003903971360780) (lf 15906709733) (lf 15906709733)) (lf 17249018097))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 2214830105) (lf 131951059927056) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 1044940127917113380) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 7305739406784581795878) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403029131) (lf 3539297) (lf 10403029131) (lf 10403029131)) (node (lf 10994736874783047434250) (lf 7084369465202851627036) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63227757764691) (lf 1062960575552520266) (lf 63227757764691) (lf 63227757764691)) (node (lf 139104933028069) (lf 7305793462074738245692) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570224147) (lf 10939990040) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 16107044948) (lf 1499191) (lf 1499191)) (node (lf 16913219740) (lf 7453367386077380771848) (lf 16913219740) (lf 16913219740)) (lf 68727329366077)) (node (node (lf 10805780617) (lf 981891933365026870) (lf 10805780617) (lf 10805780617)) (node (lf 9224227824150620029082) (lf 860278797419986952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7449927719) (lf 7231862348601457147924) (lf 7449927719) (lf 7449927719)) (lf 3260681))) (node (node (node (lf 1006706695) (lf 3506497) (lf 1006706695) (lf 1006706695)) (node (lf 303139) (lf 85772107743256) (lf 303139) (lf 303139)) (node (lf 40136939708425) (lf 860290894329774122) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943823) (lf 7305793452179133595690) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797112474035109892) (lf 3342701) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16040452267) (lf 117659421818926) (lf 16040452267) (lf 16040452267)) (node (lf 64327135158341) (lf 6936606350433440595976) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 9002902928456405270596) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190542357) (lf 11677491246) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 864786791067549742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 6789068428839538032652) (lf 876645) (lf 876645)) (lf 9445872513900345131196)) (node (node (lf 12550627467) (lf 131954482479176) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 1099000913752653832) (lf 16980091067) (lf 16980091067)) (node (lf 66527500755017) (lf 7231952420594004721684) (lf 66527500755017) (lf 66527500755017)) (lf 3277077))) (node (node (node (lf 13355901063) (lf 3260747) (lf 13355901063) (lf 13355901063)) (node (lf 15369281669) (lf 7084333434206809341976) (lf 15369281669) (lf 15369281669)) (node (lf 129207314800843) (lf 1098976173398679602) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177961) (lf 9002893911361545863218) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956875) (lf 3375481) (lf 9731956875) (lf 9731956875)) (node (lf 11289668611578869858322) (lf 12482838586) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14430134423) (lf 8707529810309797806088) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259417144) (lf 8707908148962381332554) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3691192343) (lf 1335380) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719513) (lf 1135007169977679926) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925315) (lf 7231889365801174908940) (lf 1925315) (lf 1925315)) (lf 1958079)) (node (node (lf 103914386186381) (lf 13087014996) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 860277698713649172) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 9002920916466635718676) (lf 7449976939) (lf 7449976939)) (lf 3490079))))) (node (node (node (node (node (lf 155653) (lf 3260709) (lf 155653) (lf 155653)) (node (lf 103914654638221) (lf 1080981571400237142) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806492703664705568800) (lf 882810540257738772) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960491) (lf 6936777502612443775012) (lf 7449960491) (lf 7449960491))) (node (node (lf 40133315338247) (lf 3359055) (lf 40133315338247) (lf 40133315338247)) (node (lf 10846928735012479320070) (lf 819738700702728216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053955576127045770) (lf 909832140437930040) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 8560199075189475590194) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 3187075) (lf 13892968591) (lf 13892968591)) (node (lf 12282388627) (lf 131953878499386) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 7453223270889304653832) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249018101) (lf 9003074085033454960744) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893331) (lf 14631329882) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 105558754000960) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 7231925394598193938444) (lf 1876069) (lf 1876069)) (lf 8658067553))) (node (node (node (lf 1335435) (lf 3408175) (lf 1335435) (lf 1335435)) (node (lf 1319063) (lf 85771570872336) (lf 1319063) (lf 1319063)) (node (lf 55531042086981) (lf 1062972117538930708) (lf 55531042086981) (lf 55531042086981)) (node (lf 68727060930667) (lf 9002902910864219226148) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 1908901) (lf 10469572636) (lf 1908901) (lf 1908901)) (node (lf 13893165199) (lf 1098986074036666436) (lf 13893165199) (lf 13893165199)) (node (lf 2007157) (lf 9002893914660080746552) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 10939924496) (lf 10805715085) (lf 10805715085)) (node (lf 16443187349) (lf 16643981384) (lf 16443187349) (lf 16443187349)) (node (lf 16846119123) (lf 7748461248061741924360) (lf 16846119123) (lf 16846119123)) (lf 16980599003)) (node (node (lf 31338296188937) (lf 107214061338670) (lf 31338296188937) (lf 31338296188937)) (node (lf 94905178124558541550665754) (lf 105012488036360) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15906676933) (lf 9002893890470824935436) (lf 15906676933) (lf 15906676933)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 4362346521) (lf 9150404794865009737744) (lf 4362346521) (lf 4362346521)) (node (lf 98530627489893313900199942) (lf 860288695038050342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 138554573168868) (lf 8560172046994641551398) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11476885643) (lf 3309923) (lf 11476885643) (lf 11476885643)) (node (lf 1053944578863022218) (lf 9150404801462079504412) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63227757748243) (lf 1044950575089516626) (lf 63227757748243) (lf 63227757748243)) (node (lf 2023543) (lf 8560181066288524214332) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 107212584878104) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 16107044960) (lf 65424633258023) (lf 65424633258023)) (node (lf 778327) (lf 8707754990291166740488) (lf 778327) (lf 778327)) (lf 16980599021)) (node (node (lf 3959660571) (lf 102265520816186) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311931) (lf 860288693024784392) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638257863) (lf 9002749779680795328532) (lf 15638257863) (lf 15638257863)) (lf 3195149))) (node (node (node (lf 4764852231) (lf 3260741) (lf 4764852231) (lf 4764852231)) (node (lf 1368227) (lf 95667712540696) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 1044940128319766570) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856946281) (lf 9003056036550084984874) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 702640716170477700) (lf 3457393) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1581231) (lf 102266795671606) (lf 1581231) (lf 1581231)) (node (lf 1531287650685304852) (lf 8707493781512778776584) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16577650871) (lf 8707908145663846449220) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046450943836164) (lf 12483584058) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 837769591886659638) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 8559955859918876213260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 115457138689183988937637950)) (node (node (lf 15944730714125) (lf 117660831105100) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 860285394758287372) (lf 16980091037) (lf 16980091037)) (node (lf 13282196222757368004680) (lf 7231970434992514236436) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3522841)))) (node (node (node (node (lf 155659) (lf 3211559) (lf 155659) (lf 155659)) (node (lf 10537312397) (lf 1135026965952036954) (lf 10537312397) (lf 10537312397)) (node (lf 9445602264933595545760) (lf 909808493555867668) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 109412288176133265261412394) (lf 9002812838871671652388) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 40133852274697) (lf 3539279) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282355879) (lf 9150422813661565763608) (lf 12282355879) (lf 12282355879)) (node (lf 59928551710733) (lf 1098983324787834936) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896947) (lf 9002956961756329164850) (lf 7986896947) (lf 7986896947))) (node (node (lf 18143082815497) (lf 3416479) (lf 18143082815497) (lf 18143082815497)) (node (lf 12685090995) (lf 12885524544) (lf 12685090995) (lf 12685090995)) (node (lf 1753240) (lf 7231889363602151653384) (lf 1753240) (lf 1753240)) (lf 17249018041)) (node (node (lf 12282159251) (lf 16107462768) (lf 12282159251) (lf 12282159251)) (node (lf 16711622809) (lf 1116998268757901376) (lf 16711622809) (lf 16711622809)) (node (lf 7047258149) (lf 7231952416195958210572) (lf 7047258149) (lf 7047258149)) (lf 8658034753))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1269903) (lf 100065222246416) (lf 1269903) (lf 1269903)) (node (lf 97926681115941660810297348) (lf 860285396368900132) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429788193594314408036) (lf 8707908128071660404772) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033271307) (lf 3318163) (lf 5033271307) (lf 5033271307)) (node (lf 1908873) (lf 117658213859356) (lf 1908873) (lf 1908873)) (node (lf 1687696) (lf 1062958376529264710) (lf 1687696) (lf 1687696)) (node (lf 13724936103172250681444) (lf 9002902921859335503928) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187977) (lf 878301992559493136) (lf 1187977) (lf 1187977)) (node (lf 16443023509) (lf 786508) (lf 16443023509) (lf 16443023509)) (node (lf 16846119067) (lf 7231970428395444469768) (lf 16846119067) (lf 16846119067)) (lf 16846250203)) (node (node (lf 10330428900450345598984) (lf 1080971124630487086) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001394393259) (lf 107764958093380) (lf 138001394393259) (lf 138001394393259)) (node (lf 15369543845) (lf 8560199054298754662412) (lf 15369543845) (lf 15369543845)) (lf 3285391))) (node (node (node (lf 11074117765) (lf 3277117) (lf 11074117765) (lf 11074117765)) (node (lf 6510092321) (lf 9297996761853464100880) (lf 6510092321) (lf 6510092321)) (node (lf 127008023109831) (lf 909832139229970470) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960527) (lf 7231925411090868355114) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 3228009) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 9150449837458353291292) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438002440724053245970) (lf 1099005865245966440) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 8560235109484052758588) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 10940022812) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 138554572243056) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827023) (lf 9002920909869565952008) (lf 1827023) (lf 1827023)) (lf 17249050861)) (node (node (lf 85232590957988797898440714) (lf 1116994973108994106) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1423205656265465914) (lf 909832137216704520) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16577781959) (lf 7231925398996240449556) (lf 16577781959) (lf 16577781959)) (lf 3375377))) (node (node (node (lf 9597689991) (lf 3211591) (lf 9597689991) (lf 9597689991)) (node (lf 160531180961796) (lf 10201137176) (lf 160531180961796) (lf 160531180961796)) (node (lf 50032947060747) (lf 882810542271004722) (lf 50032947060747) (lf 50032947060747)) (node (lf 1657395039200723052) (lf 7231970451485188653106) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 85771571798148) (lf 3178869) (lf 85771571798148) (lf 85771571798148)) (node (lf 1974465) (lf 12214501430) (lf 1974465) (lf 1974465)) (node (lf 47834326425623) (lf 6789068426640514777096) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393785) (lf 9002920943954426413126) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537312403) (lf 12885450816) (lf 10537312403) (lf 10537312403)) (node (lf 1405189058262908952) (lf 864791189114060854) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1876163) (lf 7453223273088327909388) (lf 1876163) (lf 1876163)) (lf 2105535)) (node (node (lf 85835946946058649289785356) (lf 138551552344140) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 891817738975625228) (lf 516155) (lf 516155)) (node (lf 16712016103) (lf 8560172037099036901396) (lf 16712016103) (lf 16712016103)) (lf 3440925)))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 1204357) (lf 1204357)) (node (lf 270363) (lf 1117024662070427760) (lf 270363) (lf 270363)) (node (lf 614467) (lf 945860935041040404) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 7453313358275015016484) (lf 15906726059) (lf 15906726059))) (node (node (lf 9740205143286557491204) (lf 3342675) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1368229) (lf 9150449835259330035736) (lf 1368229) (lf 1368229)) (node (lf 1495254455082844172) (lf 1044940129527726140) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16443662547) (lf 7453331383668640809016) (lf 16443662547) (lf 16443662547))) (node (node (lf 1224996691971784712) (lf 3383707) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12685041829) (lf 12885688384) (lf 12685041829) (lf 12685041829)) (node (lf 2031768) (lf 7231925392399170682888) (lf 2031768) (lf 2031768)) (lf 8389615731)) (node (node (lf 14429905047) (lf 16643981379) (lf 14429905047) (lf 14429905047)) (node (lf 16711622809) (lf 9298239982621621616704) (lf 16711622809) (lf 16711622809)) (node (lf 7852564549) (lf 8707691942095406694412) (lf 7852564549) (lf 7852564549)) (lf 17249050873))) (node (node (node (lf 2483101701) (lf 3309875) (lf 2483101701) (lf 2483101701)) (node (lf 1564823) (lf 9664299024) (lf 1564823) (lf 1564823)) (node (lf 125357547602052) (lf 891817740586237988) (lf 125357547602052) (lf 125357547602052)) (node (lf 13429788193594314358860) (lf 9002812839971183280166) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5033517067) (lf 3473761) (lf 5033517067) (lf 5033517067)) (node (lf 58827831894059) (lf 138548935098396) (lf 58827831894059) (lf 58827831894059)) (node (lf 1966224) (lf 1044946171204288575) (lf 1966224) (lf 1966224)) (node (lf 13724936103172250566740) (lf 9002956965054864048184) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3422724115) (lf 107212048171024) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476094877844) (lf 13825212494) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 2064602) (lf 8560136001704948105224) (lf 2064602) (lf 2064602)) (lf 68727732084845)) (node (node (lf 10805780629) (lf 107214598144054) (lf 10805780629) (lf 10805780629)) (node (lf 138001260044443) (lf 860268901815189512) (lf 138001260044443) (lf 138001260044443)) (node (lf 7986815079) (lf 9003056020057410568204) (lf 7986815079) (lf 7986815079)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3408193) (lf 13221798021) (lf 13221798021)) (node (lf 10805780625) (lf 1134986279256752144) (lf 10805780625) (lf 10805780625)) (node (lf 1035941177349128326) (lf 1098983323579875366) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194343) (lf 7453313361573549899818) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 3178861) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11142328850567594852366) (lf 11677532206) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 6051162634893771505672) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130803) (lf 7748524331441874059332) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 107212853477404) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 819750795330633774) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585337444088922144) (lf 9003056017858387312648) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 139104664527037)) (node (node (lf 14698127515) (lf 5637734435) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187741) (lf 1098953083654234120) (lf 106115557187741) (lf 106115557187741)) (node (lf 1908841) (lf 8560090972305744085012) (lf 1908841) (lf 1908841)) (lf 3522833))) (node (node (node (lf 11208351879) (lf 3424585) (lf 11208351879) (lf 11208351879)) (node (lf 1315106069256880132) (lf 136349643374616) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291179273090748661770) (lf 1062954527366152242) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194345) (lf 7748515314347014651954) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154239499) (lf 3309941) (lf 3154239499) (lf 3154239499)) (node (lf 1466419) (lf 136351656640566) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 7453151213295266594824) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306077753) (lf 8560235117180634153034) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312389) (lf 1335372) (lf 10537312389) (lf 10537312389)) (node (lf 12416639129) (lf 1116992771199664182) (lf 12416639129) (lf 12416639129)) (node (lf 1892547) (lf 6789149493632830849036) (lf 1892547) (lf 1892547)) (lf 2023663)) (node (node (lf 10478020865789331144716) (lf 113262784675918) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564859) (lf 1062954524816015372) (lf 1564859) (lf 1564859)) (node (lf 16712081641) (lf 9002902902068126203924) (lf 16712081641) (lf 16712081641)) (lf 3408159)))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 1204359) (lf 1204359)) (node (lf 221199) (lf 7084234350616960499728) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 1044957719029415956) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 8560172045895129923620) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122371432581) (lf 3424599) (lf 84122371432581) (lf 84122371432581)) (node (lf 1908903) (lf 95667980976156) (lf 1908903) (lf 1908903)) (node (lf 13893198023) (lf 909834889686761540) (lf 13893198023) (lf 13893198023)) (node (lf 16846315731) (lf 7453367412465659838520) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187983) (lf 3539327) (lf 1187983) (lf 1187983)) (node (lf 16443138213) (lf 622664) (lf 16443138213) (lf 16443138213)) (node (lf 12765570287405265141786) (lf 6936804508817045258248) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 8255266875)) (node (node (lf 31337759301641) (lf 878301994572759086) (lf 31337759301641) (lf 31337759301641)) (node (lf 67624059232307) (lf 138546787385416) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443580645) (lf 9002857861673805905932) (lf 16443580645) (lf 16443580645)) (lf 17249018049))) (node (node (node (lf 4630618117) (lf 3506487) (lf 4630618117) (lf 4630618117)) (node (lf 2214830097) (lf 136349106503696) (lf 2214830097) (lf 2214830097)) (node (lf 47834058006599) (lf 1062954526426628132) (lf 47834058006599) (lf 47834058006599)) (node (lf 1135039063399416036) (lf 8560118003799113007142) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476770955) (lf 3162467) (lf 11476770955) (lf 11476770955)) (node (lf 10994736881380117200906) (lf 819740898920677404) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 47834460741651) (lf 1098989367538040895) (lf 47834460741651) (lf 47834460741651)) (node (lf 16980582645) (lf 7453367414664683094076) (lf 16980582645) (lf 16980582645))) (node (node (lf 3422773267) (lf 10201096216) (lf 3422773267) (lf 3422773267)) (node (lf 31339772796967) (lf 16912449620) (lf 31339772796967) (lf 31339772796967)) (node (lf 16913219740) (lf 7748515291257270468616) (lf 16913219740) (lf 16913219740)) (lf 14020102025499227619436)) (node (node (lf 12416458905) (lf 107214598307894) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150619963546) (lf 747672311309844488) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7986798631) (lf 7305649324896429572116) (lf 7986798631) (lf 7986798631)) (lf 3293449))) (node (node (node (lf 1543577607) (lf 3522881) (lf 1543577607) (lf 1543577607)) (node (lf 319523) (lf 7084252369413516525592) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 882810541734133802) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 7453367404769078444074) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797112474236461060) (lf 3285391) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11745419407) (lf 11677728814) (lf 11745419407) (lf 11745419407)) (node (lf 46734814781461) (lf 7231754255613330292744) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 7748542345840383574084) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182728842672787832836) (lf 13087653934) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 864786791604420654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 6936642381429482881036) (lf 942181) (lf 942181)) (lf 1056879)) (node (node (lf 14698111115) (lf 138551552344136) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 860268902083624972) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129454227529) (lf 7453313349478921994260) (lf 62129454227529) (lf 62129454227529)) (lf 3293461))) (node (node (node (lf 13356032135) (lf 3293515) (lf 13356032135) (lf 13356032135)) (node (lf 1368103) (lf 6863008534118911098904) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 860290895269298232) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974509) (lf 7453376416366379712562) (lf 1974509) (lf 1974509))) (node (node (lf 9731956871) (lf 3424633) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357227327522) (lf 12482871354) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16577650887) (lf 9002677715489687502856) (lf 16577650887) (lf 16577650887)) (node (lf 136905775554793) (lf 9003056054142271029322) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838675991) (lf 1597524) (lf 5838675991) (lf 5838675991)) (node (lf 12416639129) (lf 864793388674187322) (lf 12416639129) (lf 12416639129)) (node (lf 1925283) (lf 7305676342096147333132) (lf 1925283) (lf 1925283)) (lf 9445859000902036996286)) (node (node (lf 10537361549) (lf 131954482479188) (lf 10537361549) (lf 10537361549)) (node (lf 70922862534689) (lf 860278798225293332) (lf 70922862534689) (lf 70922862534689)) (node (lf 8255283307) (lf 8707908119275567382548) (lf 8255283307) (lf 8255283307)) (lf 3522847))))) (node (node (node (node (node (lf 548869) (lf 3309861) (lf 548869) (lf 548869)) (node (lf 10805813389) (lf 1135024766928781398) (lf 10805813389) (lf 10805813389)) (node (lf 12953559225) (lf 891794094777950228) (lf 12953559225) (lf 12953559225)) (node (lf 8255266891) (lf 7231925407792333471780) (lf 8255266891) (lf 8255266891))) (node (node (lf 40133852209159) (lf 3440975) (lf 40133852209159) (lf 40133852209159)) (node (lf 10847144912193109418018) (lf 819738701508034584) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1053962173196812426) (lf 945860937456959544) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852679251) (lf 8707773027779420438578) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16308953267) (lf 136351925076026) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 8560027915313891016712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712114409)) (node (node (lf 10268893319) (lf 1335392) (lf 10268893319) (lf 10268893319)) (node (lf 16711688377) (lf 1116998268757803072) (lf 16711688377) (lf 16711688377)) (node (lf 7315726437) (lf 7453286323483111211020) (lf 7315726437) (lf 7315726437)) (lf 8658067521))) (node (node (node (lf 1597579) (lf 3457327) (lf 1597579) (lf 1597579)) (node (lf 1319055) (lf 6862891436130552741904) (lf 1319055) (lf 1319055)) (node (lf 46734412128261) (lf 1098983322371915796) (lf 46734412128261) (lf 46734412128261)) (node (lf 62129722712141) (lf 8560199067492894195748) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1006739467) (lf 3473755) (lf 1006739467) (lf 1006739467)) (node (lf 15637717129) (lf 10469605404) (lf 15637717129) (lf 15637717129)) (node (lf 8781650092016033906830) (lf 909835989198389318) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306159701) (lf 7748524324844804292664) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10805715085) (lf 9664225296) (lf 10805715085) (lf 10805715085)) (node (lf 12684927125) (lf 16912449608) (lf 12684927125) (lf 12684927125)) (node (lf 14698569883) (lf 8560117987306438590472) (lf 14698569883) (lf 14698569883)) (lf 16980598971)) (node (node (lf 84626873552489231146975240) (lf 963877534318641198) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124558541550600218) (lf 105012756471820) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906676901) (lf 8560181039900245147660) (lf 15906676901) (lf 15906676901)) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 6509830169) (lf 9297978747454954586128) (lf 6509830169) (lf 6509830169)) (node (lf 98531217785703672605851654) (lf 860290894061338662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 8707755006783841157158) (lf 1957999) (lf 1957999))) (node (node (lf 13624369291) (lf 3342691) (lf 13624369291) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 837755298235498524) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026183699) (lf 1062964973599031378) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147507) (lf 9002902924058358759484) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013707411) (lf 107212585041944) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 16643981408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778319) (lf 9002902895471056437256) (lf 778319) (lf 778319)) (lf 139105067180221)) (node (node (lf 6107144219) (lf 963872585778118714) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860061) (lf 860290892048072712) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638257831) (lf 8560036929110215540756) (lf 15638257831) (lf 15638257831)) (lf 3244301))) (node (node (node (lf 2617434119) (lf 3293509) (lf 2617434119) (lf 2617434119)) (node (lf 1400995) (lf 100065759117336) (lf 1400995) (lf 1400995)) (node (lf 58829174317131) (lf 1062954526829281322) (lf 58829174317131) (lf 58829174317131)) (node (lf 70926084186217) (lf 6936804531906789441586) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 79174300680324) (lf 3482023) (lf 79174300680324) (lf 79174300680324)) (node (lf 1433745) (lf 105565330604086) (lf 1433745) (lf 1433745)) (node (lf 1531287650685190164) (lf 9002641686692668473352) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 9150697582724241866934) (lf 9003056050843736145988) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981046451145187332) (lf 12482797626) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524279136281) (lf 9150422830154240180278) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892581) (lf 8707529812508821061644) (lf 1892581) (lf 1892581)) (lf 2105595)) (node (node (lf 33537051025421) (lf 119859854393420) (lf 33537051025421) (lf 33537051025421)) (node (lf 1135012671898730652) (lf 860288693293219852) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13282196226605860028488) (lf 7453331363877431509012) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3244315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12684861589) (lf 131954482479200) (lf 12684861589) (lf 12684861589)) (node (lf 1597507) (lf 909832138022010900) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 6936804524210208047140) (lf 16040960235) (lf 16040960235))) (node (node (lf 9739988966106397196292) (lf 3162451) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12282290311) (lf 864774696439644184) (lf 12282290311) (lf 12282290311)) (node (lf 59928551661581) (lf 882810542942093372) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255332435) (lf 9003056040948131495986) (lf 8255332435) (lf 8255332435))) (node (node (lf 10035172900632860393480) (lf 3441021) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12416606373) (lf 113262583201856) (lf 12416606373) (lf 12416606373)) (node (lf 16644751512) (lf 7305676339897124077576) (lf 16644751512) (lf 16644751512)) (lf 16712016057)) (node (node (lf 14429642899) (lf 16107044931) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 1135012667535818816) (lf 12953526425) (lf 12953526425)) (node (lf 7852630117) (lf 7305739392490930634764) (lf 7852630117) (lf 7852630117)) (lf 8657969249))) (node (node (node (lf 1089541) (lf 3195187) (lf 1089541) (lf 1089541)) (node (lf 1564827) (lf 102264245534736) (lf 1564827) (lf 1564827)) (node (lf 97926681115943859833552900) (lf 860288694903832612) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13429734148749317144652) (lf 9003056033251550101540) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 2885804043) (lf 3375457) (lf 2885804043) (lf 2885804043)) (node (lf 1044936279761125512) (lf 10469769244) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16107815056) (lf 1098987168514752575) (lf 16107815056) (lf 16107815056)) (node (lf 13724936103172250681428) (lf 8560199078488010473528) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1319057) (lf 837759150552727568) (lf 1319057) (lf 1319057)) (node (lf 846777896962130068) (lf 16107044940) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 138003407855819) (lf 7305757404690416893960) (lf 138003407855819) (lf 138003407855819)) (lf 16846250171)) (node (node (lf 10268893333) (lf 1135014320159031342) (lf 10268893333) (lf 10268893333)) (node (lf 102816351084699) (lf 127556167467103) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003074085041038983332) (lf 9002920912068589207564) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293443))) (node (node (node (lf 13221601413) (lf 3309885) (lf 13221601413) (lf 13221601413)) (node (lf 10805813401) (lf 864770299735310352) (lf 10805813401) (lf 10805813401)) (node (lf 118211393151111) (lf 945860936248999974) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449927727) (lf 9002812842170206535722) (lf 7449927727) (lf 7449927727))) (node (node (lf 42332338626571) (lf 3309929) (lf 42332338626571) (lf 42332338626571)) (node (lf 61026049810447) (lf 100067235512366) (lf 61026049810447) (lf 61026049810447)) (node (lf 102158438020455122562727954) (lf 1099008064269221996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896951) (lf 8707908141265799938108) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013756563) (lf 10469531676) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 138555109113976) (lf 101717107957927) (lf 101717107957927)) (node (lf 193522637217886) (lf 8560235080896750436360) (lf 193522637217886) (lf 193522637217886)) (lf 141304224653501)) (node (node (lf 10537361555) (lf 1135014320964337722) (lf 10537361555) (lf 10537361555)) (node (lf 1423205656064114716) (lf 945860934235734024) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16577781927) (lf 7305712375291212873748) (lf 16577781927) (lf 16577781927)) (lf 3440913))) (node (node (node (lf 10134560903) (lf 3260743) (lf 10134560903) (lf 10134560903)) (node (lf 160535408844834) (lf 10201169944) (lf 160535408844834) (lf 160535408844834)) (node (lf 58829979639883) (lf 1004410480989077554) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200723048) (lf 8560136024794692288562) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1171471) (lf 3195253) (lf 1171471) (lf 1171471)) (node (lf 1974417) (lf 117659958689846) (lf 1974417) (lf 1974417)) (node (lf 12618104422856248672326) (lf 6936642379230459625480) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440295481) (lf 8707908146763358076998) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86321931657349) (lf 13087801408) (lf 86321931657349) (lf 86321931657349)) (node (lf 1405189058732695576) (lf 864791189650931766) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1876131) (lf 8560027917512914272268) (lf 1876131) (lf 1876131)) (lf 2056439)) (node (node (lf 10477894764999764770828) (lf 113262784577614) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516151) (lf 909832137485139980) (lf 516151) (lf 516151)) (node (lf 136905372803301) (lf 7453376399873705295892) (lf 136905372803301) (lf 136905372803301)) (lf 3490077)))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 270359) (lf 1135039060579942512) (lf 270359) (lf 270359)) (node (lf 680003) (lf 1044916484390248468) (lf 680003) (lf 680003)) (node (lf 16040943819) (lf 8560118002699601379364) (lf 16040943819) (lf 16040943819))) (node (node (lf 9740205143287027277828) (lf 3391829) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11208532105) (lf 9298023787849274884120) (lf 11208532105) (lf 11208532105)) (node (lf 1695823) (lf 1062954528037240892) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 8560136028093227171896) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224996691971768328) (lf 3408255) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12685041813) (lf 131954281152576) (lf 12685041813) (lf 12685041813)) (node (lf 1794139) (lf 7453286321284087955464) (lf 1794139) (lf 1794139)) (lf 8389615707)) (node (node (lf 7896026202252887867526) (lf 16644595832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 5637767240) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 9002839847275296391180) (lf 7852564517) (lf 7852564517)) (lf 17249050865))) (node (node (node (lf 4630585349) (lf 3326259) (lf 4630585349) (lf 4630585349)) (node (lf 1564815) (lf 9664364560) (lf 1564815) (lf 1564815)) (node (lf 125357547602052) (lf 909832139095752740) (lf 125357547602052) (lf 125357547602052)) (node (lf 139104396091627) (lf 6936804525309719674918) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 80396297311661228071944203) (lf 3490145) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 58827831861259) (lf 7084333436405832597532) (lf 58827831861259) (lf 58827831861259)) (node (lf 1728595) (lf 1044946177043005514) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 8707908139066776682552) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 1080971122617221136) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675118133396) (lf 131955220676686) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1786012) (lf 8707709954294892953608) (lf 1786012) (lf 1786012)) (lf 70926889558125)) (node (node (lf 10268876937) (lf 927848737836482614) (lf 10268876937) (lf 10268876937)) (node (lf 7010609527555859234970) (lf 1004384089891045384) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274567) (lf 9003074034455920082956) (lf 7047274567) (lf 7047274567)) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3440961) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12953329817) (lf 1134986279256850448) (lf 12953329817) (lf 12953329817)) (node (lf 1035945575395639430) (lf 860285396771553322) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194319) (lf 7231970447087142141994) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887797105876965343236) (lf 3244397) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11142328850567594819598) (lf 11677564974) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 6272523563778688778248) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130791) (lf 8560181070686570725444) (lf 16712130791) (lf 16712130791))) (node (node (lf 46730922074131) (lf 1080971123422527516) (lf 46730922074131) (lf 46730922074131)) (node (lf 7010591510958326464662) (lf 9297978763947629002798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585337444088922144) (lf 9003074032256896827400) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 16980549821)) (node (node (lf 12550627475) (lf 13087014984) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472891) (lf 1098983321566609416) (lf 139101174472891) (lf 139101174472891)) (node (lf 66528037642343) (lf 8707664924895688933396) (lf 66528037642343) (lf 66528037642343)) (lf 3178773))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (node (lf 1351813) (lf 138548666662936) (lf 1351813) (lf 1351813)) (node (lf 99740291233316286277107722) (lf 1098976173398417458) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1974511) (lf 8560172053591711318066) (lf 1974511) (lf 1974511))) (node (node (lf 3154239495) (lf 3342709) (lf 3154239495) (lf 3154239495)) (node (lf 32439284424723) (lf 138550679928886) (lf 32439284424723) (lf 32439284424723)) (node (lf 14430134471) (lf 7748299118475156291592) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515496) (lf 8707809069770579001418) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 702645114753925252) (lf 1597516) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16711622839) (lf 1116992771199696950) (lf 16711622839) (lf 16711622839)) (node (lf 1892515) (lf 6936723446222775697420) (lf 1892515) (lf 1892515)) (lf 2023615)) (node (node (lf 86322065875085) (lf 1080977173353726030) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 1098983321835044876) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 8560199058696801173524) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3440927)))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 188431) (lf 684626314640162832) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 1062930883168165908) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 8707745998485074772004) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268778629) (lf 3490135) (lf 10268778629) (lf 10268778629)) (node (lf 12416508041) (lf 100066027552796) (lf 12416508041) (lf 12416508041)) (node (lf 16040714443) (lf 945863686705791044) (lf 16040714443) (lf 16040714443)) (node (lf 16846315699) (lf 7748515317645549535288) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417976457) (lf 1597475) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443138197) (lf 688200) (lf 16443138197) (lf 16443138197)) (node (lf 12765696389844703002650) (lf 7231952413996934955016) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 8255135803)) (node (node (lf 18143619751945) (lf 878304193596047406) (lf 18143619751945) (lf 18143619751945)) (node (lf 67624059232299) (lf 1117012562409111636) (lf 67624059232299) (lf 67624059232299)) (node (lf 15638241477) (lf 7305793435686459179020) (lf 15638241477) (lf 15638241477)) (lf 17248952513))) (node (node (node (lf 2483200005) (lf 3522871) (lf 2483200005) (lf 2483200005)) (node (lf 4362346525) (lf 138548129792016) (lf 4362346525) (lf 4362346525)) (node (lf 56630687899719) (lf 1098983323445657636) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957302051044) (lf 7231970444888118886438) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624254603) (lf 3195235) (lf 13624254603) (lf 13624254603)) (node (lf 837765199679471754) (lf 819740899189112860) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63228026200147) (lf 1098989372571549770) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712114405) (lf 7748515319844572790844) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570256915) (lf 13087473688) (lf 5570256915) (lf 5570256915)) (node (lf 65424767508531) (lf 14362083414) (lf 65424767508531) (lf 65424767508531)) (node (lf 2064540) (lf 8560172030501967134728) (lf 2064540) (lf 2064540)) (lf 14020102025499227619388)) (node (node (lf 12416393353) (lf 1080971125167358006) (lf 12416393353) (lf 12416393353)) (node (lf 9224227823600260169882) (lf 860280996443275272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 7453223277486374420500) (lf 6912794663) (lf 6912794663)) (lf 3326217))) (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 352291) (lf 702645109585575960) (lf 352291) (lf 352291)) (node (lf 57729259970569) (lf 891817740988891178) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040714415) (lf 8560172049193664806954) (lf 16040714415) (lf 16040714415))) (node (node (lf 86321394720907) (lf 3375473) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218744414351) (lf 131953073193006) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135158293) (lf 7305541231908302716936) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 8560199085085080240196) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980732527781374738436) (lf 12215148598) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 9298023799943902789678) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 7231790286609372577804) (lf 876647) (lf 876647)) (lf 1007735)) (node (node (lf 14698373275) (lf 113262784528460) (lf 14698373275) (lf 14698373275)) (node (lf 12953559197) (lf 860277698176778252) (lf 12953559197) (lf 12953559197)) (node (lf 66528037642313) (lf 7748461254658811691028) (lf 66528037642313) (lf 66528037642313)) (lf 3326229))) (node (node (node (lf 7305658333200028598407) (lf 3342667) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 30239724199943) (lf 7084369463003828371480) (lf 30239724199943) (lf 30239724199943)) (node (lf 129207314768011) (lf 882810542673657912) (lf 129207314768011) (lf 129207314768011)) (node (lf 17248952553) (lf 7748524321546269409330) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892722831) (lf 3449251) (lf 13892722831) (lf 13892722831)) (node (lf 11289920813158002606098) (lf 12482936890) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14430036119) (lf 6789140484234552836104) (lf 14430036119) (lf 14430036119)) (node (lf 16712130805) (lf 9003074068540780544074) (lf 16712130805) (lf 16712130805))) (node (node (lf 3691175955) (lf 14362632278) (lf 3691175955) (lf 3691175955)) (node (lf 16711622839) (lf 8855301948771138011194) (lf 16711622839) (lf 16711622839)) (node (lf 1990851) (lf 8560054939110678544396) (lf 1990851) (lf 1990851)) (lf 2105473)) (node (node (lf 12684861595) (lf 138551552344148) (lf 12684861595) (lf 12684861595)) (node (lf 11806492703664705601592) (lf 860280997248581652) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 9003056024455457079316) (lf 7315742795) (lf 7315742795)) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p29275 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe14794501d849615527bbc7931eed3eae3058faa9f0310747c04f4588223d1280dc59304e93e1e20e8f869edf104c7b74435883210d280cc04f1e35405e029843285c70fe417144a78a9a129a15fc267057d0b0e13382c28583099c1604431883210c2241c41d0905120620e848086b30fdc1ac435d87ee0d721afc3f706bd134e20f84d2877f0fd41df43b987ea0ee21dbc3f5076d0a4e1328292858b099c16242df81820b7a26ac41f09a9115e20d84568a0f152c283435787ee0d5a1adc3f706b50c2e134830a858f099c163445588361152228c41b08a1114e20d8452890b10742424487883a121a26cc41f09b110361f9840c8a63152429850038702400a7e8c41f1fa13ede1338fb69e930fdc7a45015809e3c7a78ec0531e393e6e17f8f9b02c9404e0d5901191661f8647f87e08feb1fd4110500f808210b23efc1650fbe10b2806c83d113f22e444f483b91fe20ea805c07504714026358886711e9401e3ee88f48b9f173c2e38710a00b18dc31c8582885b1044216500387ee1b6c0c4835aa00315043c985529ffb1e4c0ad8fe11f163ff27ffc3c31fe5135e20f84d69ffb08fc1e18ffb838a07c27fcc4e109be3b8a44dc78b0a8a3fc425c88a3114a245448688af1136154c10b84f29fef1e2c7facfe1048222ec0f887f190be1fc27f9c24d1fb13fc60e5871f0972147a7f7c25503813fb639383b88aaf15042ab4437809210da7f5c6550ca6160a7f4c3f703120d5a7f3c2411fcb15043c585530dee3f8e45988fd91fe23f27f0c5410482154a7efc489091e36ba7eec4110082058c3ef842c89af1a8426b4fdb9fae2aca26bc15309ad3f662a087930aa63de4201451d838e12e428e4fd796320f0c58343bb87ea0eea7eac22304560702410c6010156159415d88c710a220827e9c14909b13f462a4854b09a5172e2e785cb0ef90bfe13082fe9f9f093c0e04fcd883e052426b4fcb8e4e0eea7bac7971ee93f263cc840c9f8f107c26b4fc58b6e01847e1c5e51f8302547dfc8cf0f7b22b43de4fbd8836171422a4f2987e6095c1f0840c90473ca44114fbb81e20b5a2dec5bd0d1a0d142b2828b0f6a231a1dec3f507793ee61fa872707793ede30f80c905893ed62c585e49f67097c05582bc9f63117c2c5842c9f5f1e0c39f4f25882a182c7928faa9f5b00f47d44fab84be02d415e4fa98b2210ba433c8ad10cd230609b803f09be3d0440dcf3902c51f7645687dc8fbf21a43e8c8510fbd1b3e125878f0a82192c1f880f1072e22bc45a891511ce1fcc41189130fa223947d382d702260454336866f056216e402f80ab006218042c382bd103e206c45688f90f5e2304407800f0aca0a2c0bf86cf04421d940e1871307793e9e32583f101e20b527d2c7830e2e18ac3a0866d11c3242c48688e09f471e1c20045558a821e3c2aa4fa18b1e00d47864f9f8b1e1cec3194f9d8b26180412f80ab04ea0aec40b87fe9f3720b43eb4f9981da1e543be4f97816a0aea416c90510593e56596862b16910d261f783489f271ee44314f7787d63dda7c8c03708553e3e48a88229f1b15042aa81ef1f1722c43f5c90d0fd53e263c785410c92126c3378f29110903b639187210b0503a6074801301d93e1e05f84849f0b08740894f83838e14827c0c0bf090d3dfe2cd8f7d8c2618fa7bdc541049a3ddc2aa8f7990b622de45c88b69eef09342024f758ca61df27b9c54907ea1cc43be443580a610d27b8c4e1026a0592139c58d04e53dbe2df806b08913db67868f6b8126241e40087b9920e1ee27b4c12301c93d9e0cc80949ecb04a40734f638e4e1df27b0c8d710053d7e33e8f5d8eb219027adc75907cd3d662b6856708a909be12d826e84eb096c01d82749eaf17fc3174f55808a3d427a9c6010c5d235e47c88d69ea304840734f4f8e761aca7a6c6270bc51ec643387b11e97201c7864f498dca06541ad4f478ffe3c32138c03d04be16641384f458b2a0104270842e9e87137c09b81649e83165c13a4f3f84823cf611085530fe624544574f3b882e1a1c09b84ce9e7320143edc8dd0fb521de43b89050f853cde0be86cb035a1bec79ac7e311722402799c3ef02f61b341a586fb1072245447d46358e021c2c3be4631883a3cca2adc6350ab618c2799c61f01921212798c145028608e2797c82d120a23b2796c54d0cbe129a40ac18906ea07023dac7b510293cae4098871915a21c2794c91511bd21ae48288768f4b1e94435488391ce220a40bc905102d10e62d284389e4f175c3564e45831608e2421c7b51085224630085ff1cb91eb63d68890800f001c00088cb8b6e111a2d6c5ad1e351ea63d488ca90db0a5472248338f5a20ca417c7a910d910ce20c8432901b2034483882e9e4b11d443e881e9e4718cc43b890511a93c86483880c9e3f167c78d4f1d883216a421c487d8f6221f240cc80d120e206278dc419086d3c5678a8d6b0b3e35ba405c90510153c664188f1791f2206a78ac5a10b5a368a789c8b50c8b239c3e8418f831e064c01646418c8a15a4320418d832206340164f11830e06140164f0f81e20452201c3eb08050b7e13282df057d3ac67878eb1091e3a72787c48d09163a8a786c25b04e13c2e3b6876703a60eea784c07500f208e266accd51e1200c401a8d589e133354674803b19a533560198039007e3352783c24d0801) (q (ReplayFast.packedGroup 6 0x73c04e8099005940ce8198404a1b7071438c83a4a1b31e4c83e50878496421a86bc17d0d9613ca86ac8090ff10c1617a86a5066d06360c6802d060a0d6a869c6490cd943467ca8b4482a30d9c0a850cf86ce05ec366834aa19b065428350cb8d961be20a8c17b20bd05360a8814d047143263158b4ea18f29dc3158a72a18b129c255505f8f16091c82f50c383a60f6410950c187ea074c11c50bf83a60ef285ec08d210142ee12983831f91419e0c19066a14717dc1574fb9a14610aa1eec3dd1f7140be126902ea17306e40db82ae8fab08f43c180d30fa941fe45e907ea16f3c4c08950b58fe6044a82ac24b20aa0452859c04501c53cf62a0817d1e7942c602f828aa15f02340d64849909207c2856c4992157222445a50a9848e3ea62ab8fa90e7d429e1a4883f0ec93eb63c28faca0cf1b4c1a44887a0ce221a446c7e7111921263f78848a14b211c41250a38bca42863d48862a13f0324161509d809210ca84dc7e110ae101284cc5cd08ad425e2958238a12b0b9c161509383aa08e2848c2ef0c813f167e28498a11f056c0f7508d914a22c2845c40303e642263f7885aa10f03cc0895085a0b210b23eac62b0fa9420e0e781d1005942060bd81ac8fe719143f9507f91be19b27dcc1d31f7141f61258556a0f718cc3e588da92231e1c1e28910a0f31b743be50778ca2126234dc69b0ef90b5632882d4a0eb1ea44005073807a036a838c7a31e8d1f56078864b0fa940f61e4903c9f8b3f1408946d1847a3dd41e386d0a0df03c40894fd987923f62836c615058139162a58e44a0d71e1c201874111a62152834c16f02d200b2833c89d09e941960468114a0c71ea43e25021a04219b2830c24b011a417e2ab9011035941760278432a0b708744885059901221a282bc08d022e41567898556a0a73e3c3e6505184660702827c71f08ca1482826c0f909353f6611f8fd8a0971cc42984f6d8da6060c27a46d18e3207141f687850482150445788b1108a1fac46983a7074a07c40f987410e7e3db405586010d1204d4069862f11aa205c41687fb05760bfc368864f117941260c4835aa08f03c4488504580960392488c4032066044a3fac7eb0fe91fc63f88910a08706241ae504185860efa81fc5a5086140f63c38402a077174422b50398b261f9680d875d9ec218ca338c7e5115519ae338875d0cd540de11f90358f22100a819c7d310b540c642d88b70aad40be3c98402a05b191408a502b91ba19ba814c1f31f16155a813c649087a126a812c85d11d5408e3f1885aa043155c7f8c8b711d13f1644287cc9f77194416b4fb18e2e147a7d6c5570e823ea646988b09f473c4c08a4f9790ce1fda7c8c06d00de08e27c6c7af0fed3e0e11088c28fab044c33687d511d53dee07981149eeb1e142ab4f7199d2137c6844f6d8e7e163c3a046cf87ea1b3a7a0c5951e8d208612f88209e7f150479f489b8d96226a2dec25d0b793cce22e8fc49e4b09047c64f07806a3db228ec5430a39154e3c58552923b0d9c799491b8b2e3d3a48cc3eb1ef5245e2a18ff0922b123c7d64913806e3ec2486c7231ee9242e05a8f24920b0fc47dd48ff87d63e8a460c25b118123e62088fa891e710447c848e78c163e5a472c5431f05232e20988ca917300fc7a0427384b609ca456c0411ee10bee13082fa84db096c136440587d6101216ac3f105a90af612f82bc8577097c15d4479882a11e2454c2491e1d110e20984428893104c224434b87de0d2a145c25d05150a1e12e828685130974144428584ba0a1216bc3f105ad0b461f882d088eb105423a434d87de0d321a3c3ef068d0b4e1f882d28573097c15c430184c20c0217ec26105f9217e1f58f0688030fac20043ff87d60ffa215c411085510a62088428885f104421744cd882e1332222c4130889111e20984468897104c22544c9882e1322268c41709a1132e20b84ca8a43150c29044998a8e12623f3c85f0fcd02de42f80b690bb217c42e483f90be20fa415c85f10551f9642f87e48fab217c3ea4221917208823f7c8b90fdd222e45c888a90a322e445447d391721f4a3f1c8b90fc5003e428800e9013214440447cb90a21f2a3dfc8510f7d20de42888368f5f22b43d747c9915a1f22449c8ad1125237647388e49113239c444482791ce209a44cc8ff1131227647f889c90eb23fc43a48d3921a242a452c90d1149225e4868896910324344404847921a211a45ec91511791ece48a87b2914724544514885922a2212422c915108920e648a8838918f2374479484d91ba2132420c8dd1081073647c81cc90f323e443c484b91f2212a3e3c8f90f8d1fee48287fa8f4724143d1488f920a223a3b2c91d0ec9231648b87649187246c3b248bf92321d9245ec9130ec91836469860c8acb230c2b247fd917e15923fdc8bd0ac91fe646385648fef23142b242218ff608823f9c7f904411f9e3fe82208f831fdc11047b38fe608820e6c7e7039902de3e080b6801f1ecc00747af8f5e003a3d5c7ab001d1e9e3d3800e8f471e8c00743a587da0e921d3c3ed074d147e2a1851e89df151427744f38a8a13ca278c54509e113d62a284f48937151c24d4477882a11da267c417099d153e2a0854e8aa315042a84439883210e280fc24d20013fb61fa8fec886f106421b4fc987e63f227e5c3f51f953f4e20f8fd29e53) (ReplayFast.packedGroup 6 0xf2e1e08a95185207d4628858d06de00fc7868805118e201c3ee815507ea0fcc352833f066e43546278f4309be1acc1cec3c715f10dbe54a8c2903ea31442c68bab07ea0fa41fc83f317fa0dbc1b08321064a0c446238c5518860e241378805109a406437586f107960e741cc8c41170243b456982c117c2314c2fc882b22210f2e1fa83f707e62d8454583cb219e05ec11d883d0fc606aa80ccbfd06de0e2c80c4b53900a231c356436f988a07d41b78a9507ee0fcc85c8b5306ce2b9a5a9c3f314d529ee1fb83f907e62d4c1b38a7a86df40640fa8c45152a30a4628858d04de2014420836f033220043d482af21fe011c62490fd227b312c03990f0a0330fcc58c4b8f83ea2a5415741f583ea247654a8c290b3231242c2843083eb2a5461481f5007e0fcc7868807100a213448e8c550b3a44fc07a913d13a20f446238b8d87ca2a8a4e8ca95185200fc786880311ae078c3ab8c4703d62f843a9901918a6312488b8633091213746268c4f0a4614da07ac7dd22562a54614803f04b62eac1fa83e907ee0fe41f9816302ca08ec5c78b7d16ba2dbc4e886bd038a05ec5c690cf107a088407b80f50f5d44fe3998a97227b07d448e913918a944ee2ce84dd189e1c1c34a86c2a273167438386c30d2a313c26e91378862312248ec33f152a30a40fa803f1e1a201446388070fba446c48e86b2867f1a2419f8c42923b07d489583f707e624745b7512b826e04d462790d51885446e2708c4921d3167c218491d952a30a401f85d50d62058c3c0891ca1ab0fd41fb8f1f82a61a841854a918e660f9a19fc3f507ee1a14343830b02a6313a0facbfd21d2314c54a8c2915220cac62a8597067e07d488d8be083eb2ff402581f4867f0fd41f98733225d07d65fe90e918a6445c548831718860cac62a8689152a30a42cb8321188a0f045d583f507d20fdc1fc83f3019a082c89083e718821ccc569896d15f22b9c55183a307420cfc0fa87e921aa1ab447b88091e3e3c340218c48a1ab165c12d86f3117a09bc32790d4a1d343a4548831718860cac62a8689152a30a42cb8f0d100a231c89586ad0e662a441fa83f3225f083c1f3512b95220cac62a83f3152e1aa43ac8b1a952f0fcc5884a91952a30a41fa83f7188e44ac6218311063e051c6228c550616165c3428a97159243a47868805118e44dc54886b0a1d32a54614802f008644bc6244ac987ea0fdc0a3830b0d42313c18f90e918a92a461fa83f707e61aa45be8b6f078e0d9c5648171152144de1fa83f7028e0c2c3508c4f0d0a2a54614831f18aa165c35990e989b631245b9c0531e3d2a5e8958c4307ea0fdc0a3830b0d42313c3428a9518520c7c62a85970622311462387730eda0fcc629875b0e762dcc89b8805118e1ab4359836709b643a454b5137952a30a462a859704dd446e88b8a951852406c88d875ca26b235c31951178c02445c620513391ae18b2898d11301ad44ae156912aa25f166c78d512d8006001415e8f19060143b61fa83f315f241b4876512b988e2e045dd83f507e62f8457c8a95185200d46238399188244a4084912b20da314a895ca951852164c80d9117100e200c3e488d7223603741e38632a237123c624859f2235444654a8c292036200c46b85930c5a18bc39d848f22223152894c3f907e61a04179482b8c960b4c415876497030fd41f98af9224243b254ac2a5152a448462082a1188a0fd43b683f70eee0fcc628912917fa0cb418d832718aa1c446218c470dea3f6c1cc8b6702e22e041b18a74a2532a548908c410542311411a83f504520554894831d0652310c623839905462eec0e081a314d144a60aa8c510542311411a876d04521ddc62a87110dea0a8c5dd81c1224b068c53a512187ea0fe48874a958542311411a876d04521ddc1f99125064e0ca45fe8c5522420a9462887110dea0a8c5dd81c103462a52890d121054a3142890cbe1224a0c9c5fe80390652315418a8c43054231142c4912109c23124893c0550b5944965f082a1188a0fd4114822f07ee0fcc6239125065a2ff410981eb153e2a845518365078a3f6c35e8ab4a24b2f8462382a1188a0fd43b68229045e0fdc3bb83f3224a2ff410981eb153e2a8c1b28fdb054a1c42892cc55054231143b68777054a314438886f507ea0fcc7ed912502e229d2892c3f707e6448e58c836315e941b61fa83f920d944863448135223e0bfc41a882d0fba23b40b183690d61447e1b28363223b058c80386b0a237123c21a8c48a23302ac06d511787ea0fe42fc85ff058e0324626511587323ece3008fb2a1d343a462451138f8e200a888cf1d1891443e05e82bea21b058c79c8272a21718bc884c55f0bc1441e27484f71896441622e85b700c21122881c03f02c6440679c8f0ca1d3167c11a822921d143fe3b687770e2243cc15750fd88b216dc7da50fb87f20fcc17950f989ee3f3287bc4f721eb171422b50f38b5210da878c12d014543be78686b1118e2012876c399188143ae34486b0a1d33c6c8748053038143a62cf8436a1cf1a547e950e58c9619b2871c3ed0e3222f234dc69f0d351d0638c8740a1c300fc13650df8b52406286ec7a30fae058a83bc0f920ed42b612580f3215a155a7d4c0350b2e241e04a81d1920e3c320e7c24703561f84459855681f71e147d4409d81f603f4016409983a2))) (q (q (ReplayFast.packedGroup 6 0x83c1984be183ea2ff407a8c5116e6312454b8a951852010c2cc8f0d100e219c62181491592312c3e4877b046e1f8c7e9842b0a46116c2538bbb095a011c0db8109024605dc5f081e301b9310e11a8777189e141c26d850b0e0e31523f1c1f517fa05247e987e30a4631325c7c1f517fa2dcc6248a951852010c2cc8f0d100a231c3b987770d0a2e0462a86a302921f8c62685230a6a14dc39981710d5a1ba428a4b81846a1ddc34a87070a0e142a54bc1f517fa2a5c07a8c51152a30a45b98c49008616647868805118e43e427b86850d2a142c2868c550dd205c45c04a9781ea31443b9822f171e3ef424e8c4d0a622a5a5c7c0f518a21dcc117801b171e14c4620c49d17571a042554b8f952e313424e8482952f07d45fe8a951852405c29b8c4903c608342cc804317c23c34245882b815a0cfe40387c901b503d60fa8bfd01ea2a546148773045e163419f8c4f082e405c62480431e1a1ffc4038801105a219c3d4882b09b63154192832b063e31146238c4302821a4c18082ff07320d9462090fd18962a4429885350a6e1af40b8851495231274318482b952a30a4021858d03ea2ff4489842d1776116402381b7227910d68428f0c867f2a54614858d03ea2ff419f84351892010c786880710ce1ffc3d290d5029220ac21587e3189a148c7e984d50af213a427b84811896125c2db8442905707d45fe845908be312c5dd90f90ae62a423f1c1f517fa2a54244848b18a62f84025820d02ee14fc0dc87590ea60cc219fc1f517fa2a54614858d0ef608dc2b58fcd1fa6148c62690171892010c78687ff100e1e9443390f9220e312c2538bbb08b212b4215812309162f820fac33f0fc6315427084df1892313c0fa87ff0f4a446c628882b0ad610cc84e80151776441c7e349d18a463e02415c33f0fc6315427091368fc71f8c19f912b152a30a401f80f503ea1ffc403882d0fba057454b882b06460c4c3848c4718860f0c1e483010aba1a144e886c2952f44ac3f18a95185200fc0fa88070fba05740f186c10a7d2a4622c8c4b09ee24760398456905707d440087a90ffe21ac19f8155152a30a41fa83f9086231242cc84dd189e1a5486a832f0eae44ec3618c510dd243f462584f709a63f1c28b85230046007462684570ae216c416385e51882108c05a860b08ed1f8e3f1882b05563142415c1990fc61c2454a8c2921c21ffc3d282a9177624743d2913710560cfa48ec33f0b3a16a46288c491057137462791070a1d1f8e19f8155152a31140d18bbb21e6312426e8c4f0fc6435419747e38632310c0d18bbb01ea0da41b1833f033244ac1fb81f50eae1ffc4009139105a1ea46288a910d26313c57a86bf086e312487e8c4b09ee143219fd12b152a30a401f81f50ffe201c402882d0fba231c0b28163123a0cfc62a882b188e1d5c3f1482b952e44ac0fa87ff105a20144638a95185200fc40387dd02ca058c48e833f18aa20ac62991171006235c07a8bab07ea0fa41fc83c3079218b43c88b8f188a0c4c62182fb0d221a340bd834b10762d6432588be971f44ac0fa8a95185200fc40387dd02c603d41fa83f706c62d9254bd12b03ea1ffc4168805118e2a54614803f100e1f740b28163123a0cfc62a81e301ea0fd41fb8a91188e0f0c0f5830117c2310c1898697188a0c2c0d1801500463da45dd4a9181ea0c8c18c8c4518860d8c17f433f81ea08fc19f86b30d620f243c38369188e10046228857061a20ec62190cf05fd20ae3a987e3a2562a54614803f03ea201c3ee816503c614fa1b7c21107cd07d654a90e1185103d60fa80f520ba312207ac0f518aa0dbc2708a9681eb03d462381f504220fd41f9875707cd07d60fa87e3207e31220fac3f301ea311c5488b8d06de2a54614803f03ea31442c68f0d100e1f7462987e318922f844158c55161a3d0c627848d189a148c29a4a9198a61f8c6248a95185207d4628858d06de00fc7868805118e078c4158c55067e2a445c0cabb0d592a460f187e3189220ac62a8a9103ea314454a8c290b1a0dbc01f8f0d100a231c19f86b315771ccc29f4a918fc631245f0836f1056315488b8a95185207d4628858d007e3c3440188d7100e1ef4354815b0c6618b406985df012e42745dd482b81ea311c19185a9086e2e3a3f1cbe10fc6310407a8c47152a30a40fa8c510b1a0dbc01f8f0d1006235c40387c90fba44ac1fa83f907e62b4c57c82b51056314c548848b189a1d6430983e70c86078c2d1816509c23152548ca95185207d4628858d06de00fc78688070f92200c46b80f5188e1f8c62083f507e62be41fc8ad3056a20ac62988671e8a446462a81e30eaa0f9a415c3f507e6123c31983cb22311f8e07a8c47152a30a40fa8c510b1a0dbc01f8f0d1006235c40387c907ea0fe41f9906d05820afc62985f9014a123c06d86330797078c54840f586de0554114822f07e60f0407a8be1042607ac55140f581ea2e0462140f587ea0fcc86a8c4f079603d457c43cb952a30a40fa8c51079631541898c4521aa313c1e0858d06de00fc78688070fba44ac0aa8229045e0fdc1f98be1042607ac55d815d02ca0d9c26e8acd21fe312207ac3cb18aa2a5461481f518a216341b7803f1e1a201c3ee912b01ea1f8c0b240f58796315454a8c2903ea31442c6836f007e3c3440383c701ea1f8e26e90df1891) (ReplayFast.packedGroup 6 0x18327cbc52309a531c60218c711e193d06030809497fb2f5c37a8bc4959300fc0d189068f6344ac62287b11936328461985b705362f2422e80351e1a20043d485e511f31bd414c8c7e919741d42f047b1a256311447c86890f62232c61a8cad15923114656914721e6452c300910d18bd232e3d888cb187a010c5fe8bd3053e322c78686f518e320043d490fc97fb010c22c85b70d1209842088061222244dc3d287fb085a10ac22384db092e119c6638cbb0a462ff2465c7b10d123d0414d8bb9175216dc130841107d243b461b910d1856180446587f68f6331143d848f9882244ac6228c71195630ec6658c7300864354662868709b63c34403880510ce231c21688f9122a246c22d848917e632545e88cb7008a048c05f821101c931c62088c451f2e30d46388cad04b6010c86a8ca90d0e136c78687ff100e201443388c7122623e435991490c521fea7cbc45922aa43547cb8c3d198e010c26d84349f2f435422c85b708220fd41fb83f91e8230e434384db20320a4c2b885730616008c0a382c717f630ac020825f0c023e5c216501988b210441fa83f707f2016400d801d00e20c2c5dc857912260b1c4308c2b04be40627a0c04304b611642db84111e1a3d04403880110ce1ea4216842b21fa178c35386270ff544ae62283f507ee44ac8a1915122aa44f400e807106161a5c6528cb117ae30fc667803722723c3289ed155188a0fd41fb83f9052615cc1858147227a329464d8c33180a0c4c137803f18fe201c3de829b179201840d18094a27b0fd41fb83f9052615cc185814721aa31148ac913d186a32a48ab8c08a2b330f46638c2122af010c13984dd210944f61fa83f707f20a4c2b9830b028e008c09885b10ae2435489e8c3f18722fec18984dd1fba30bc0d1913ea27b104412d804304e61ffc403880122721e9443387a9228e10b421585e32296189c242913d0ff6125c25d8442a2ab31146368c71185a31d4021827322720a6c5e051538632323a8a8cc45228b451464d845d22994516622845908be45128a1c3f507ee328461d8ccd199631cc208804321aa1a5c185831f198a0c4c00a81310046306464484dd1e1a201c3ee886702ca058c48a81e303462fcc072812317a144ae622912b19421ec66558c3b1996010c14d8bd108b6450c5f9848f0f61450e6228cab08b6010c8a18cb709121ec63d888f2a29f02f41635143988a32ac22d806100860fdc1fc91431e1a00443ff82930f4a3e1a8a1c0bf188a32ac22d806100860a647868c89100e1ef404980950212068c072820d18313e1e2b885b11f0e125c22351418156035a895d12b2282450c8a6c29b1791450e8a1829b17a5450e8a3914b221a45343009142a29b451c8a590f30d0a1a4c89e514b85362f3289ec043188a0fdc1fc829b17962f3c22c8f0d100e219c215848f227a2eca879c0430822452413090f30ff1452662283f707f216c42db829300e22f2a8a3c48900863114786880710ce10ac22c914585362f2a8a1c29b177d4506895913f85362ee2895cc452256326c61a8cad1593010c22f8ac9194e122487f842a9593117c0218c4507f20fcc7868807100620043de886711ae1ea4479848f17da44fc3318ac8a27f31148868c5f0c0208d41fb877707f2178c2f3862d0b621ba4399829300b202540cc850f0a6a148c283512b87d244ac6198ba9187a43b489f8c36a1db00dc2db845d00c2104c13084890bfe10ac430886910c61e943fd87bf21d944fe01b8ba90b6e1174030841304c20fa48868c2b0c02232c46787f70bc6179434286930d221a343c486651872230c44f913f0856218443487a50f7e112486b8094a27f0fdc1fc848f17be44f629180bf09b2121c00e913b8ae20a4a465d10d1856180401b85b708ba0184209826110e21ef44658449012a125c274819917fa148c61c850f0d261ba43fd88c921f944e601b845d100e219c479848f09123f1289bc0350b6e117403083f907e621a443187bf0f52024c2f181090cc60bca7e2c5b708ba01843ff880710021e943de87a91196025404985e3048603cc3328fc4a25700d42db845d00c244443d2844909d209cc40388010f7a1ea404a85e52237066488bc6e90a1d444601a87ff04e544361fa83f9220f187c06482c6a1ff21a4879c80904e543b63d488cb08921a4c348868d012a178c2f2864921ae1e2444f88c2a1c33c3462484cca1bf00d413950198b6e104c80c50b981ea10c41fc83f70ace0a4c0088432a0331e943fd88cb0c16180424b848519753ef630087fa98ab1f740b24c538c1611d254cca9917172e2c5bb4c518ae212125c5c36306ce2e2a3d3c82f0f4d286e50d83651439313e09a910c989b125c0848663095d312e3ff88070f461f7406881649893224c4034c478f5e201a622c3f707f2310e2e8807d052530a601f81a322192ff61fb83f90902120c5f0c57100360a4a5ddc6131f012e3e051801b01c92e061fc83f30cfa2b2609482f2952f010c2cc87b1085d2a564048f0c8fc718bc46d81f5901209ba07ac1f517fa2a5461482350eee03d46288b73189216640218f0d100e219c54b8c4b159210bc216845b177606dc286850721aa2e3c3f14ac981ea31440fa8bfd16e6312454a8c2900861664786880710ce2a5c6258ac9188605245f08b81171e10ac22d8bbb008e06dc28a81770e1e)) (q (ReplayFast.packedGroup 6 0x540118313190e3d445e7805f08be2b228adc1e322b5454640387dd000216e41fa83f7026e13740b281e322a20c2c8adc015004604a407251518d0a1a5c8a851599702333a8a8c411000209743ff888f0ff6133c300860b0a2e333c5dd8cbea29b09bc5f583f907e6201c40288010fba231c3d4915117922e048a6866322b1453665190d5193e00042dc83f507ee17848a68ca5063e1a5c602830b007e008c00e8137008a0484051819902ba078c859515982420bca8a8cbeb22a22e04651515787ea0fe430a914ea2a300042dc808110021ea440288c717d645442f0866322ab04a487d51518baa09ac000827d229a329418982aea29b435464f86f50d0e31fc1868311191e301426f891aa29720043d488070f7a024c04a85e501e2090c0bd83670d9a044c1a4883b0f9d45267b0862ea28f18bc54a88daa28b024c7df85e2919b18042ff8c65221a32da43cc8791199450e8a1803700622faa8a1cbc9007a2eca89fcbe3221a2fba89ec5b70bc501c60388046a2772f2422e8c9aa2731a547e3513786c628b282cc363159d03d678690590855000607a829d00012e1e021803717712dae5b58367170d44be38385f6a25704dc888c3f507ee43541858697199142e609a8137185a435461c4fa9841a03927c3c0ab015a31748868c9c9e6b00dc2168f93012519e633c85f6800303d414a800090c700dc43488630f7e1ea404a83671f6932ae1b38be186d22b9a47cc45908be2f2a3d8c3f507ee0fe40fac2c117c20afa000d0b9000202de05b858d0b1630ca05bcca10b3230ea000d0b901ea1ec400080b7194223e40fa47c190761f0247cc29901e907d66448043188a32ac3b687771e1a1ffc403881710ce0a6c5e8806108b62b242168c1903ea1c442d186bd063e0cac6398c9520da190c632861307323eac65b41f587ea0fcc0038ccd09b6331486a83310eb244ba05bc0f5217200043d88c450eda0fdc3bb83f9016e1ba41c587110b461af447c8c9b1f0e07d422e8571179201c414948f980863c3463888010f5223e422f8f350bcd23e662283f707f245245e585e100e2198c149829f8ae218ea0c0c45f1f6902de07a90b900021ec405b81810822010c78687ff100e20043d287bd10ce1ea414f891309c2136c14c845f00861a9462283f707f223e42d885b705263024654801100b200747d490d5033243f6198820f02ed23e622f8fb50dea320c0308f4108920664274850e853f1ec400080431e1a20043d48c4507ee0fe48a488f900e20a7c14985670ae243f4331863ea1fb17842f186f508b2320a47cc6a5188a2f2c638829917f9060607a90b911f2060478648f981ea311485c8c9b0b6e20043d488f90bc2178c37a845d18fe0a7c5e448f990021ea407a8c452172326c2db83f707f2198c47c85e508ba2f2403884430525406619c8a7b066123e647c80f483eb311464d85b703ea18ec40086631f9b1ea42f040b781ea42e46229145016d3e1e07a8c452172326c2db81f510021ea42f18f358cc619020fac3f707f23c3401a8bc90c8601c489d40b781ea42e400080b703ea234205bc0f52172311405b8c9b0b6e178c07a90b90f6232943318b9f8ea611a253cc1410f4511a62d186c30af218ea0c0c035229902de07a90b90f62311405b8007196102de07a90b90002010c3d88f0d100e219c215842d0ffe1e94208825b07ee0fe42db8c710bc6198c05b815509ba29e41b0829f03020164030829317ae159c2b887530c7506063c484470892192436590cb1202227c44584f3043e060424c84690f5d29e63c4866301ea42e43d88623046a08a41fb83f908860a4c02c8071088e11240e086490d9619b447188df113a3e3c27990d7043e060c16b8a788887159c2b8863e816f03d485c87b1000231c42db80431e1a201c3de87ff0f4a188c05b829b088529ee1fa83f70c1b051c1854047808e06dc0514443800e2f5a05bc78900c23d040498447089206641218649016e110c1b48a7a888705f486584299e6a06aa05bd0e510462412000c7b1188a0fdc1f98c33187630d422c80b70002110c43987a50f7e21843068bfb085230fc1928c2f05362ee401b90fd1e820d9c1b48b6a8853311461a8429053230ba221c7b1186602dc61d8001188a30d422c85b7088630fc2d187530d8615e431d88cf8cc6178a221c7b1186602dc61d8001188a30d422c85b7085230bc14f8bb900c2112427483890a1d10a637a90fc8003311461a8c3b08b2233c433860d17f623240008c3f000f168c80c40018f4a311461a84590b6e10443b9822f07ee0fe42218913085a10a45dc8001007a001c038829f08922f7c1498c2f09d215cc7c386f51f9a30dc2988465173d110e3d2841109b630e486a8149185a098434487fb088610ac479802f007a2ee45ef90f3836e43b610681768887311461a83f707f243b414985731f9a3f4c27485230886119c61b50ed8bf2016400d8447092e119c2428c36a0331d4c361871d8af2190a306c041085a11ce26e84e1187230fc34a839b8b461d4c36140b7871602da15bc8c70d6102de3748c45186a30ec311876d0eee30bc38886b9227e11642db8411006e018479990fd034623244678bfb0f4a20b43de8867063e0cac2238449012610ac6168c3101e613a41308fcd18721a4c0a087fb06021e8c32682b708e61c741cd80cf016e) (ReplayFast.packedGroup 6 0x2d3e0a3830f062a240418e831b037e4354000825d169e2fac64f8c05191e448420b868717fa317447686010ff616e41528ca0969f000412e8411169e30545ee8c030d0e136c890873b17fe1acc30088ed0ff60a942dc8c18969f10443b686230ee61d6c1fb8777008213845d38c270d0e04dc6629121054a1c446328c950e762ff45ab88ed169e452c1b28af6998b04dc34384e1045208bc5f4821317fa23b444784cf0a2e14ea5abc3f707f20fcc5af911f16ad309e1528cc4974f1db431187730eb6000412e87770baa16e437a8711174e1a1c649873b169d2e9e27084110d6223b447a88ef0ff6219c3d48f450c4e17820a3c30f063a0c6c0df80b121aa051c6138cc9191a44ac26e82a5199a2e9c1518bd6974f068c79b4901863a24048ac8bf692030c6c0df90d507ea1db43bb83f30d4a24047a78c21198e010427081370d0e0a846458315192e0a943888ba719953d3e18d8b811e9e0a845f34fd790160a227a7c315045208bc5f4821306c21a941fa876d0eee0fcc1528bf30e221bd47ed4f3788be3f725d3c6f51fae1ac4803816492031a9411a876d04521ddc18d830f180a31fc15282a319421c445e481c10dea44920dfc0b1037e16242ca8ca1054a30ca0dfc0b1028e162c0df8c3f054a33320dfc58b0b22161434b831d18763cdc61e414798660c7465240b184d602c42c280b70b32165c2c98ca519461a5c79b40b1a1aa0fd41fb81bf028e240402191291e9e2fc45ee813709ba02c45fb869706260c2c5f38015003a3c3440387dd02c606640d180a3176502c64808147037e44a47a78bdd21aa2fc426e8137174e010c3438f0d0162201c40287dd118e453a7a7d0d51e9e43fc662916709ba04dc5d780431e1a02c440387dd02c605940cc81a303c62e3c5e85167a1aa331426e813700860fd41fb8ccd0d2e0c4c1858c89002a007478688070fba058c0cc81a301462f428b2c02301cd458e0218f0ca2c3028c8afc01b01cd45760f180e8971f01145c7515b802a008c0724f4f9832435460a8043229a300c7868805118e456c61384db0d0e246c7a78c20a2b70fd41fb869706164546011801501cd453610880e8a253051c894812917b944a600091290212240402181bf21aa3c3440388050fba1ef44638f51229a45448ad84dd02422f3a8adc0010086042478688070f7a3d443ee915aa25704c4895515b8086048486a83f507ee2f3c5eb81370d2e05948ad830aa2a343542708121179e04dc343914f82c61ac41fb83f306ce0da45b7514d8002010c0848f0d100e1ef47a88bf3055a2eca894c9010086051c0df90d502522e9c5f88bdd17ce02c41898bf69e6f1d4c38386c28cf3166c33c4901828e06fc86a8ca1175a2fac64f8c05007e44a48a7914d01633c3434384df026e105c000825d07d21ffc4038805111e1f7446384cd099e3d0c0b186b10d661b2c0be8717038e08ec3c086fb1e6e240402f885104421e8c0588520a29b042401f8beb229a00028a7c109007e0004652831318fe453678688070f7a3d440908bc89ea3017c0d1808e9e9f0fe41f9867b05e52ff626f86871e9d051e0df90d5063e29ec342857906220c5c0a38ca117d6327c6528c7f191e32a420b8c5d04de1ffc403880510061ef446388d7055a2f2401a8f51191e32941fc83f305e6198c33d8bfd19453d46000805f10160fd41fb8109011e3d448a5836306d22b941e286aca297000412e83f507ee0fcc5738af922230a0415a87fa9ea300041fc83f3050a0d8c5694bfd8e7619c6300862c828f010c0a38a9511ed051e53d856b0d0a15cc18f90d5028e2fcc5f88bf709b61ac43748c62828f051c5fe86708e3b15ac38e4ca987ea0fe48a74671862e0c4453d856b0af21a142b98147063e43547a88ca90ce2136c3568c930e661cec3218cc68ce30004654867100be010c78688070f7a012c666820d02ee0664047810921ff1a0425a4ca98d62333465485f521e704a425a4f69800209f41574f51862229ec2b585730dd232a6135800104fa0abc631c6810bed239602f80948ce32f3c26d8bd6837f435417a80010b72453402181bf063e29ec0a38685062209cc3ff88051016231c3388bfd11ca017c22f828b22960a225fec04b21e523965e78bd717fa136c358467197e22fdc5f384db08d71bd435841bfa29a09ac86a83f507ee11ac60a8bdd037e136c61386970616005401183130ce23d445da46718002175413e8081055d06fe0218411037e2ed487f8912837f0fd41fb8045037e309c34b830b00463d420dfd0d5182a1a1c022804304e6201c4028867118e10b435884590dea3024600812300e606fc051446ba29a010c20880010b72435412e83f507ee09cc3ff8807100a1f7443388c718c613847a28913085a11647b4846b179e32a4022812300e6028c0cc81bf02c6321c09886f506161a14358446b911e04dc3438f4302c61fec26684cf0d621acc11d817d08d61c5c47286f50ce206b27b4c88f000209745f88bb317da04dc34380730ff6133426784e908d6114c24e8bee98c7010c139880710ce1f7420890d507ea0fdc6318bf117ee04dc26e86971226058c1858bb30332005400e90f098c7010c139880710ce1f748889121082243541fa83f718c631a409b84dd0d2e0594489830b03c62efc00a80231ed14446021800104e643548a891111992)))) (q (q (ReplayFast.packedGroup 6 0x41fa83f907e62d645be8177158e0b2c11f8199071a16ea379c3f507e6083456383c916f90dbe1cc8689060220d4418882d11263c5c476836e8ddb012c26d8c39029206e4876436f8d661cec61e8fab186e2eec28b8523099e30e20a3cc31185e30b40aa813500820cdc0a381e30cf206641c6815d0fb20dbc4258733224230ac1cc83ce8cf31c2428a436f957e19e461e8591008204d4208800104ba0e64300836f0d86159c2b4859d187616e437686931872274461b8489016a3eac485881f092e1ebc02c806b08aa30d2376c301106e1fe21b7c041026a0dba33cc041026a455c2d18c2b0d860e641b7c6850d2a0c0461c883509ba31520a3cc31185e0dbc0a345bb80020fd41f483f30686088442d838915162a34239c78d08090dbe1fa912118560e64550815b071229a20a3cc31224230ac1cc83f515fd02be1e48b0880c702c46198007185e30b45ef814707ea0fcc190832317f630fc09a80410d1202bc47a87dd02ca078c03183e6815f16541fa83f30d661ccc1b74063987e1a242ca8041026a0f042088bdf175200041f487330d66448447688f511ee30ac41687dd05fe0c040b2816302f60e8411d80630f661fa40f9406384ba02bc031800e828f0c841918bfb09c230fa003cbdf028e11cc00383f507e60dba239cc2d00020cf41fa83f718624484615828387322b92003c007185a000419e836107ea0fdc1f9828318620cbc19886bd16ce2dc41e1820d15890a0e399828318720f942dd832b08e516ee0038c2d00020cf41b08c3f066a165434486ad0096052447b8177108606641b6428389b61d5c61f4007985a000419e8a430dd211cc0258007187a16446168001067a10445d48283187e1a2426d86f30dda30e40a4820d02ee06dc5dc8b8700be448461586010b76023c08480e88b77000419e825d0f6e1eec405882d0ff6210414282ff0b760dac09c82fd00020b2c1f483f707420e8c4618a9f047e0882141cc3d0cf230e4349814105fe20d44188833041a1ef446b8283065630c455c8399157f30ac65485690af21b0a55cc3f507ee0fcc5b08b6907922ae2141c5910822000412e83f507ee0fe439987571862448461586010732159453e8b51225a18cc14181b7084602545dc46798d2a052426c8c3d041a148c61b832b091230c41fa83f707e62afc5b683c316c511ce1b08bfb09c230fc2398757065d11ce1b083f507e60dbc19740078dd2001c2398bfa800f0d841fa83f3000e08347ad8330828f30b4000833d17be051c2ae85910b2a30f433c8c3e94870fdc1f98be08cf3455c61583f507e619e41cc8c310eaa0f9c19581e317f604d40208f9a8cf30fd41fb8b64828f30b4000833d17be0fd41fb83f3028e2fec33c819916de2d941b48b7914860cac35e8c31078a2dea521cc2d00020cf40258361187e0cc434486b1041623b40bb882d02620bfa33cc001067a2f7c5d48679027a04e409483e907ee0fe41f98b5516de290c0788249216919e65fd8bdf0252000419e83f507ee0fe41f98679187e1a2417f882d11da1acc5aa8a4316de2d94542c0f112230924488467987ea0fdc1f98b6f150a2d94195817118620f0c5604147985a000419e836117be055409a8041028e30e4094867902c61f5c3ed882d10ca0bfc2178685170230f42448c370a4613648ad8211065d19e60208001067a2f7c0d18bb9008a19e4000805900e630d42df82ad18761164216828b0f6b1ed443441bf850e158417f4147808204d4000833d0d260bfc41a87dd02ca058c0f1819903462ee40918b8e81630fd41fb80b1028e2f7c0df8c3f0d2e0c2c38ec01500463d9233cc1990346028c5dc41bf8162051c5ef81bf061f448461541bf816243540a38c390d0e06fc5ef8c3309b60c3c53d8bfb07ea0fdc18580150262008c020802b04d219e45a78c3d1776145c26788950fa21c725a7c0b121aa051c61c8687037e2f7c61984db061e29ec5fd83f507ee0c2c00a813100462d3c359873307e62ff45ab46799872136c3438b4f0d621ba41588411000209743b9877b186e182c60a8565174e16c42dc86210cf230ea60ac0410fb61c725d3c4110002097443285651e8a16c42dc84890b0630ec2cd8c3c969f010426d88f50fba1c760b281e301d50c3e86a8c3909b61a1c20885790ad632a4615830f187a2e9c38e86b311da223c26785171f0230dc3058b4e974f0c3c61e90d521722fec2bc856b1872136c3438411174e1acc38ec7330e392e9e476804b195230ac5a7860b186e02fc10680ea969f000412e87fb0b7230ec478c67b0c7d0c3e2bc8ca9185615ac2b990d51872136c343841100020974300830f000a42e45fd831718621cec3598b4f11da23c443387fb11ae10bc2df862d091230d43318c370252240624e84ae861f15e46548c2b0c0215ac2b990d51872136c343890117f60c5c618873b0d662d3c478889311ae133c1878f9e920315e486a8c3909b61a1c48088f50d661ccc5d349018d0e24025d3c3f507e61cec5abc36f18612d3e208800104ba236447a87f70c5a1aac2dc86630dd217dc61d490189ba224c43384cf1e8a0c3e28b84891f0230da0a3c901063606fc86a800104ba0c541878147169e31fc6008c8717ce31f420884e10d0e04dc8908bfd18b223b447a8601111e1fec43384cd0b6216fc7a284e919061224228849d1909) (q (ReplayFast.packedGroup 6 0x13a426485170a7b14d41f28536899f1a1c7868805118e1ffc44784870a2e1324274850b0dd21ac2265c5b708ba1fec7a68b9686df02b42ff8564861b15a42c28cfb19d233f4669868720361ffc4038805111e1f2446386b30d62246c39986f519de33b41868ceb06de145c243853d19ea078c056848d01b5021e01780870d0e04dc2c284cb0fba224c7a181e3099d1f5e2db845d00c2111a265c8f50d0e1ac4374881b0fae223c265481b91ea1a1c56244cf899e145c29b47d183321452265c687026e242c26641638b7242c2043c585005e021c0b18ce688db16dc22e85e482c704dc6b98c291b2e3c3440387dd02c606640b2c38b0a29057e0978238810f04dc2c2802f082e021c718825b08da355a043c1370ad615a42c2802f002a004c0438d0920361ffc4038803111e1f7446b816503c6057c68d836f0a2e121c29e8d4d0e6617fc246863282bf04dc684901b100e1f740b281eb1a72206c1868d2b02be0c2c5ed8bd71656123406982af1a9a28dc1a8812f023a425c243415f86060f4c576836316210346056848d0f46035c0428b96810f04dc2b485850ace00bc0098011082e212c043848d1c56121c24287ed0a2e125c71285b708ba018422389d510e621bc3e8800f0f5a0344265815f09d206642864087826e105c5cb89e108ba389422a849d092e38ac05685ff08ea21fc3e8800f010e058a425c137005e105c12d846d88da3c322b2c48d08e911b640387dd02c611b40438b1e88db312c595443f8b0a212c21f8f051c5e36d46aa901b189204dc017901b100e1f740b181650332068c0f58eb91da2143427484cd0d260c34747443f8ad216142b3802f0026004421f8e2d1aa636cc44a8687026e00bc0098011099a133c274851708ae121c7778efb00c202b455f443f8d0e04dc2b485850ace105c5458f1519c6096c54a8abf112a133426784e90a2e115c2438da71b5a11b45cb843f0a161ba42ff82b70ac92a5609b80611b4e115c27490e0912b2a5444a4abf84b61a1c09b84170f46003c3eb88ed112a058c35884cd148706645214a8b9516341c3438137157e133444a888f0fa223b4562cf430d662b060f18aba957f2a2c3438137082e13a422b8e2300c22afc5cb89e1087e2b042678517090e389c05685ff1f192b0644a888f0fa223b40b1911b0d612afe09b848d1c4e121c28b850d099e066455cc895151b1f440b14a8b8d0e04dc12d88c1117206643ff8805111e231c26686b1148713a488b484b9bfa37fc6e08d650d0e406c40288c70d62212c374890b89d2142a425c6872036210e3ff8805111e231c26486b30a2e20c639985349037206c80d480d8dca43323f6c5690ace127422a801b09091eee05685ff091a3c8c23a428782820c041438f0c8eab00fc1cc8135057a207440b88330ffe0c042ae8f0c87972f941e5832b17d10f2e19280430b323c343ff8817105a0f2c5f1913f10d6202c0008be7067a1d5417f85610d0a1a4c1458bf100d643e45f6475584ce0004006800b02820a2c5f8855f0b6216e420f86951fa62fcc28b859d08ee160c244861517e90f2e000839907960cf41928be688d3148c7e943cb85fa0bec2b1800d057904f600380b1027a1eec6368beb180a00fc09a83cb0dda32943f687ff1e1a164c05b8ca30e0e1d5433d84688fdb0004405882d05fe158434286930516327c02f806b1792326c022812109ee45947e346ed8b2e1a2478682ff050f20b43ff41bf837e1ffc786855d0ab20bfc4068286837f202c41681be8797001c1e58beb016231b43768001067a31fc10883f9153a056c1c48a648ddb02c46368001067a31fc5f5912118ba04d4003803f078209741fa83f304fe0c8c65285970d123c343ff8803042220b446b83e706021ccc3ac83a105660ad465187a30c5a253c3f6896c879702c4636813500021bb419e8c7f07961a2441843cb879620c61918ca4879700fc2cb83ca8f7704f400380b10002010c2cc881f17ca2f7409a87bb17c620c45f3833d1e1a1ffc405882d05fe1584342869305162fc402c806b17da0fd41fc84f708ae3f1c2b88023058d20c641884e1108520c6418884386462fda418c0b117ca04d42cc80430d120f2e1e58f0c8fb312245fa47bb826a166402184110782000412e83f907e620c44218be706462fdc34487bb0b72313c78687ff100e201441687fb0fba231c18081650d660ad411d87d916b9210e000833d0dd920de81e87b310a520c609a8599008613742708bf117ee1a54418832317cd20c6000833d1e1a1ffc405882d10d60bfc17d85630ac20a1c14582b300b201ac5f684f708a6134c24b85170a4611e45f7481f84221fe609480e88fdb08fc3c8908a87970fd41f98807100a1f74463816507961aca3ecc2ff06020cf41d081f3211223fa3ddc599008600047868689026a1ffc4038805105a1f7446382ff060222b40b186b30d620cf41a283a104761e040f986fb11fa1fb2379c67b1efd1bb61fb8aec8b7744040b2436f82820dba1c6c59922c50dbe34984ce861f12242ff86328503000412e83f507f20a0413f87f90f4617e405282c6827b02c409e4147867a0db209ec32f066e1c24031c3890a29001e0588c3317be001c0318c2d028e2fec1878c2f064a30fc37686890b2a012c618839906de04c409e86f30d6623b441682fd041a30c41cc8c2f1752) (ReplayFast.packedGroup 6 0x1b2c36386c909a21fec2ff852081a30b2416c8f9d1cc9033e2b480d11bfa37fc6e08cf91aca096c80d87ff100e200c43587bd0f92235c0d98df7090e121429585290a2e125c6b2886b036637dc44787a50d0e306c60b8c19183a161420b87ed0942127c0de8df10cc601841a38199011e042c08686830efa1b1409f813b0f46134406784ed0ab618bc11087370e6a17ec461413b8d8a359460d8c17183230740a0813b097a375411087e7089620f445d855f0b7e15443178dc7069a133c0698353158504fe20b813f01521e8a1a3c51509921e6c3be41bd9832307425a87ed093e04246f88061011e066428684c909d21df4268800d098106ce056848d06de146406b40d1882e034467d8ce919fa334c12d868720361ffc40388051006200443587c9118e235c3d481b30cc612ac24b836f037a33d20d9c5690b0a0d1c2468cf5090e121429581b2837b1e942c286630fda12d467981090b6e1fec313862501ae1ab400485df088d06ce5db8bb50b0a1fb42508cf30b6e178437486f50a2a33b40de81b304710d1e2ad862f0d524422068c56b0ad216142b380d1068e10fc2808dc51bf6121478684970ffe1e943eb849d1be914062b485850ace14046df8485092e159424b88c90f4a1f5c24e8dbc8acb16143f68dbd08ba01843eb846d10e61ba43df8f670a29140612d8f0d0ffe201c40188010f7a1f2446b87a90a02303c609888f0f4a1a1c20b851b1bde115422b84a3094a13a427f84fd0aca16d433184b5025e08e42f386b10a6e078c06e80d50c4e00243fd85d901251ac628b872509a21df4006800b0981179e29a81d50a7d16d66078c13096e16d43be877f0bce18b439986ab8a6a181e29f860383aa14c22f3cc0f1826304460686870abe17ec2fe85e10dd21bd42f345b5981e304c6088c0d0d0e1c4c2da862d0abe17ec2f086e90dea1bc42f3c6eb0a2a37744618199037a214404782390016070c29084d08acb303c60981090216043425a86630d061df438985b50c5a157c2f085e3010a15922dacc0f18261ccc39d85350a7e379c29685b3841208e22b2cc0f182630446068687082e1ba437a86f10dd6176c35485151bba1fec2ad81bd0bf6033c11c88c30f46070c09d82208a37117403087d70126146624b81090959140678688010f52201446388070f921ffc4478687090e121428b85010012002c26884e90a161ba428c853f03c603540848085096a198c2f345198dd21ccc35645019e1a1ffc28b888f04b61a1c20b85010f4613442748f0d10021ea440188d7100e1ef4285850d0dd206640478109019e12d4331910a8a033c343ff87a5092e1f5c2a488010f52200c46b88070f921ef4006813b027e12f424e8c090a5614a4250849f0a02023c260819909921df2280cc071812302c084810b021a12d43d982210cc61a0c457877d0aa21b1426484cf0a7e1ccc316855f0bf617f42f086f11185133e12782390a022cfa264c5150db21432260c0d5011e078c0cc853f0f2a145221fcdc31bf2437c24287ff092e1e943eb849d1be50d1e20b8463015a10fc7008dc30d0e096c86f87ff105a13042af86030c0e182c6e583471bae050418087a3072e017c16382d91b910d1e7008dc321be20043d48805118e1ffc405825b0d0e308c60f8417096e0bd41a3805f02c61e8c19d817f06160ea41d883af067214c41b084c90de21bac85344c990621ab21a3ce01184a3084264834708da17846f9866308aa115c27f84a50a6a12d429f825121250d1e6e482f51846307c37a86f10dd61aa46f08765069e20fc1a38af68993380439986ad0dd21bd40318de08983437c402884d118e201c3e487ff10d6096c3438c23183e02b420b87fb0b6a16cc2db8df308aa125c23c85170982146c28c87a300ba016c29a85370e66078c29e8de907a21ab406a82490f1a3e0a21fc43f099221fc43587cb11aa12342ff80ad0c662b0406d44c9891a17fc056841706de11dc24b84b9098211546de85b708ba018422489d30f4d10fe24685ff015a3c343ff8807100621ac3e488d706de035c186cc4d0c5d03462c28567082e359c6ac8d6904b61a1c13987ff100a200c46388d701a235842db87fb0bfe3f12068c45508ae13a4068849d1ac5034624b888f10d61a1c12d84170bfe1fec068851708f2003426840d18a6a1ccc793862c810f15a42c28567005e004c0088417087e021c18680d11ace35646b4825b0d0e09cc3ff88050f4a223c463891b1aba13246b185ff0ff616dc2b28d608993121c2428517092e13243eb84e908ae3582265c5b900be0a22068c5690b0a159c20b80d11c02370c343825b099637cc22e8b971e8e16dc3d287fb0fae119c24b84851bf1132e22b84e90d0e210c13940d18ad216142b3841701a2371434384cb1b7a115422b87ed092e13a46df85ff091a0dbc5cb89e110f621f446387ad0fee13242ed851710621aaa265c687082e16dc22e89d5172e12346df8487090a145c24b87d710de20bc46387ad0ffa132431484e90d561ba428540d19e1a1ffc3d284cb01a237ec242849d092e1f5c6fa40d19e1a200c46b88070f921ffc435825b082e02b42ff848d01a2206c263847689973c3440087a91006235c3ff825b082e1a1c267881b09961ac240dc5ff091a1fec31785d9172d1ac63438f0d100a231c48d87ff111e379c6f7856588ae))) (q (q (ReplayFast.packedGroup 6 0x10d60218434833f1e040cf49158b1631c2489c785215123e612190bc91cf09248234519807a1462068c3f501a10c3e2c8830e91ab0f845c648b991f244ea44ac1cb209d206e124906e8aa715042a941918322206a067c189019d224e1e390da911f0f7c85d488d847e40f243dc411122921be208891290c7097c473485f84b622e2428c79310bd212e3cc8f288ccf162c33348438156180415d483f8a46121a2e0c5c10b861df21a4c6cd0691049e0118015024e081c072483180f6114a417c0770471206e147835c83a3074404743cb87962faa2a6c54d01fe08e23f9c24503551eee279900d20cd1eb632d85828f4f03cc324849a8eff031c29584868def094c20646f1922e42342a841f3848207ca375c68905fd176e09b91028b7700fc2dd4559807e3c3221ac559086a15642b085db21dd1b2617484b28d8f1efc43946b3806a017c48346b184be161c7de4691a1423ed2347c05f1e0d1a2e0f185368ccf117c479462788be218a312c6cd117917ee1268793080a3de480f45b58fe60452263c7a3098e1fea2d9c88d0931169607990548b3f1e3c81045659fe219b2223c06b0b7e111a2b1c68709d63d0a2a4c4ad05de12aa29ecfe30df5146e804842e8a33122c2174501951a21a2276c3e50eb513ae80386b289a30d6c1ae83070522160a16ac0f905a9133e0b88536897f0ec42ab444988920bbc25f44c1841a03a225fc54d095911262a684aa88830db4202443f8f1e40741d8cff10cdd0db6815885886d71a547e8435380e6114a1a6d05b21150b16365817d0f1a0da420288570fc2227447e81ad09ea117437d42898e62077c1de41e58d221c6418041d580fa40ea0cfc5410d52154c7f186f882cb0f6c7e540d18f2e3d8a067c37d06b9029e85085e2812f05347e3408580d60a22034c7c91e950196449883480bb002421840558c2a18fa029c6130909012630f84868013013c024805500a600bc00a8013002210842c285690b5216942cf8087019e137c09b80d100b6355c7b88bd917b6339c5ea8bd720361ffc40388030f4a21ac3ee87c911ae01742b185610d1612ec347813b1a9a121c2428529093a127c24b8d47089600240348065010a078c0f481e50a7e0884399834c810b057406a819902120d1c25a405da03620043d4880311ae201c3e487dd0ffe223c435825b17aa2f6409b8417027635342438485093a145c6a384d10b6e13b427584e90ff6142c28685fb0bfa1ba40cc815d03d207942f285e10882199c3d188c3014e088202dc0110026005401780cf09be034402d8db7096e137c2c28d730ad23c343ff87a5100e1ef428d8da90ace115c27f845510d601742b184bf0d26362424b8bf917ee15a43f684a51b5e11e405a8d81058a0ea41d883af0a6208e429b824f02ca0ce202ecf0d0ffe1e9440387bd0a3636a422b84e91006235c402884d0fba223c12d8137082e134428b84871b5e17fc3fd853d0a6a14dc6ce873303c60f44316815d0cce17640d189191641016e0088013002a00bc06784df01a2016c71885690b0a01747158485092e16143f68e250b6e117403087d710e61e943df88c90126178c084830c80bb17fc246805d0f861f2c43588db06de18bc24b86630955017624680ad0366036c08481e3095a14fc24b87330f75016e0088013002a00bc06784df01a215a42c2856700b6017477f8485092e3c343ff87a50fae1274779405d815a137c12d8137005e004420b8f0d0ffe201c400886b111e1e8c3ee87bd0f921ea40308ef308aa115c27484fd00ba025c24b80611de602b46678cd1010a035425181e30a6e14fc28b86b10ac611e204bc497015a025c08484b50cc6178c2af847501a6057202ec15b0106035202dc0110026005401780cf09be03442c285671e1a1ffc40388010f4a1ef43d4805b00ba16dc22e806108da3d04521844880bb00bc786880311ae201c3e487dd0ffe21ac09b80110276330c65e8cc1197e3bb422a8457094a13a427f805d033e3b2c0ff85b2833f078c78688010f52200c46b8805109a201c3e487dd0ffe223c09b815d0332066c0d1819f0a2a1ba40ea85350e660f441a991090c590d4e3318667096a1014084885b01aa029c054822083ab145c0ea84d10472158409785e1061b198c25a405d805e004402e85370a7e0f040f587250eb605743ca87d0827717fc246836f061a06ca02eccc3197e3bb4765845508ae128c29b853f09fa1d44392877c80b700bc2c28f0d1006235c40387bd0fba1ffc44787a5026e137c2b48013090e121424b87d700b6042409d84b50cc605740f180d30a7e1ccc2ad405b8ad2004c2428487026e137c017813b02ba023c0f181eb03d2079402f805d00b600042a485170b0a1fb424f8cb3195e3b1c3f382210a52228429f87330ea21df436284f509a2158c347834d8c5a199c33288c2827715240cc81a30fda127c6588ead0a521454264813a837b125c1b740d18ad216142b38f051c5e36d40688d54836702b424680d682771c343be40d18022406c3ff888f1016096c09b802f0026105c0688e4b00be1e8c05580ad1cca3bf4243851702760b2414485610b7e134477884e908ad04ee00982c281a3004480d88051082201c3ee87ff111e096c09b802f082e0344149833b05323ae40d1836b02ba0db411f878d03d60794201885710b623f442886f70ebe) (ReplayFast.packedGroup 6 0x2bf2530c14d09a9297e6b08ab081d7005c01280ea92073fcc59043b18aaa177c1d848eb8bbe19ba46fc90314d91de613c863e8cd71e4420240f58b3203d2334c36506d22a0a2a6cba71fe219aa097c76b0eea0e2c6b3409d825a04bc17782e705d6183c31186470c7e09e4200859b0a9a0e2404e82af04fa2c543348b93159a1e3c12090208cd32c5c3c590210cda086412088df156e3e3c16b454d85de183c31f84010a290d4622d8da682db099413182ae825f0bbc173860f025e04b4031863f013b0f9412885670ada15bc13c86c10b360ce4157833102da07e404e83510ef1018e1c58062825f35c4096812f05de0b9c175860f0ef61dd431f856b04f233bc200859b055e128c3348a510382153428585070a4e3f4a334c6230c8e1dd46ae8a630f1a2a0466888eb20621e34202840306d2297c33448eb8f1a2d1433688eb10ba1014201836914be2982540c62314c635743238a81151135c617782eb06c20e2c1c48a899aba188c3238a630f1a101442d8859116e237433685571689298e6ae86470eea2a245314b6196c22aba6b4c76b0eea359e35e87109ac30f0c5824b6187862c0a268c37316c21342540c36906ca2a02531cd5d14c60d846b08cd11fb640bc81a8ba29ac3306c53a4a8990b6216445b88dd20022e8c543c7910cd9298e20287911695297e1e18a688cd3297c530866914c52a065408a870cd22a226aec191048a08fc5304a53944e294a6abc22b0466032c7884d558c2e127c2404a498496292207dc6a901f529260699028945301ac1454a27944e28a41e38a489a9b3a4c74c84891d29289e1e283c9144d297612685568e7b234c39e47798ef61de452e900b0525351e08785569a73054c26c4cc99a56116c752407780ee141a528c18914b929160b88fce94830c0c66483ba944301140514a1b9442286c1b48367148128865288a2106c62912684c44f00fd302e3b88775181533fe22c913c83e707140f94cfb829205da669c62b1f592e463c5878d172103f607e807e94bb01e46694191849a09041238a5c831b06440c64cf58b921142677c56719dd2b2e549823b159533be2b4866099db16445614cd38ef61dc43bc876b19a533ae30b848499cf02ec05c823880ef01dc22a46198c320b0a66bc0c50471334e2e5829298e33c44638802c99a30c0c0b28cc984560d6a662c02302ed330e3c0855699830da44624cbd803611521afc17906bd32ce30c82c0989f1aa46274ac187b20c245604349869220f641e88b70aa532be4b989710b0532a621e85572156413200fc01f08a931c60b581c0860f0dd41834c55851214da47fc5730af21982452c547112a1c7c45248c582b609141e488ff10ae216c3f087ef1189313e0bd86cd0851067e123819e989b183c31e4c4b83a60f6418183ba96c309941348358918b2d840d544ed8ee21dac27648a5914a231204ec77b0ef207e40ba809d0471212644983c7038a21223d6c65d0f59312655883c9169930a63c086a90df1309e1b18af6984b107c20d8981101a258a611c04b02ed307e3b5877507161ae43884c1d96160d8c5744c1b9956448a60bc93b127e160a4cbc993132e160a4c4c9871312160a06cc36501b10c1e1839048982b388c22d8e1c98271e142a74c11878a1c64354873e820f041c11c41f383e61542607c0c1058530367e38530981714c411585068fe3091c0bd8bf8893703e40c1849a83e31cfc3f881f0958f0da4563449b887a1b4c24d45bb826e16ea604c3c9155d1256211849488030e2c2004c0786e62f8a214c4290df12ff60698aa497f3404c2a84be386063d225f0c19506bd2f760c184f283e73e2c0f946c780c244143638092910f1dac3ba83910e21126e443849a97b70d945a54bd9879221425dbc17d176d2f561818164977705ec1a44bb7887a13d636584f4975305ec0d54ba78f1e153a334c5df0cd12e5e22f845d1c312e3636683670df519a63c786690aad2df67588d951b1a12246c847358e6a22f25bdcad306d229925bcc03521be11740308f6a96e306541ae4b6f99ae35f422e8d7e96d33f5c3ff4b679aa63b9422d8eee81eb010c07a4b65a266200a087cf13021d02162df808496c73bec6d9848b1dc901a601d80692281000e01d806900050ea61d4833496c3086c0f84b5d89c22a5a5acceb71a52117c7514b579c3e35c42458e288a7b1e2c29e4b5583be0efa5a8c6cd033d1eae6a38d5508b2350a0e6c1cd0f552d3e03d84ff08ad2cfe366817b1f052cae3c58b1f848e155a47dce1111f633fa521c01314852c2670c84891c41240e5928369161523ee22d8e1290730d9453344018ed61dd435f85f30e210d2e0198d00842f23ec481883910ba0d2c10b8400958f09145634aed88ba117c76c4851a03e3de44284ac78f2640c44284ac59f7e024a29ec53d0aad1f1e14680ce81bb1f1c40740d98d9a1bea001c0dd00060362561c037012623ce7c988f29583074c1dd4abf814a035a471c8fd11c519a645a88dd0cd12a5654a8e1b091a35aa54ac48f091235b205ec0bd01cd2a365998a8b95fa0f145864a438036028a4f0cee91dfe122c6db49d584a2084a4e9c07308a9029e053842a8f6b1ed421547e3826a1baa0e8c03503a1158e26f856286d7164c3f142878d260a1a04bc36b012d246e1238f3c922f090c82b446b8b1211aa1e5c0b10795)) (q (ReplayFast.packedGroup 6 0x9fc13687ff0f4604d409b8c6d1e3e327a57ccaf5186635f401d8f8700023de41fc83f515a209fc1f98af912ce09741fb826d0ffe1e8c725833d06c60d946368a69160e3c7c64f8aff0a1212f45804e4b9ef200041fc83f515a209fc6be8f8704ba2bd4619803b12ce09b43ff87a302fe0fcc57c815518fe0e241c58a69160e09143c68e4a9afb3de40008af518662fac0588c6d067a31fc15582a9016e2f2401a8287193e0e246be4f7987ea0fdc5724af580023de463682a505460a846508bc918fe16e402f833d051620444198af505f60bf409a8689180a0cb46524af59efe448462e8001054a32842dc8f7918da0a8463f833d05462f2402f828b102220cc57a8399191e0ca43758ca49eff00041528ca10b723de463682a118fe0cf41518bc900be0a2c409825d07ee2fac8a18f8715ea25843d74af580020a946508f7918da0a8463f833d0eda0fdc3bb8135180a0cb465287110dea2bd27bccf79054231fa7bcc00107ea0fdc78f80b1063a0c6c64f8f87194a301420b813709be00e47bb82a317913dde12e805f034643727b8c5932292406a7b5c3f51f6e448464e848d17d53d9e1b18a7295d72bac5868365166120e61fd8838943f09141248a1e9d4b1e2c752449b8ca2126a7b1c6010c653d6e2dc833d0bca2324405882d0516002c17f4e8d84be02ac3d14d9184ba3642478c59b0c2a23c26e9ce8d1bb2136c6e94e8d89c213747464f518b1a437c83a846c96d32da47864f4fa03a3de43354f15870e3c520eec5c508a107660ee81d89e9b168c31d4c2991fa30a27a5c1df0e620eea7a3c39304ae10327a1c56f0b021b0a79ec5a908613ce61c18e2083b3076401648ad915a160a79bc3e107061032794c2330a0d3c9e11685309e471c942984f1783be412a78ac3e108191ca6394872d0b0500a600b802902ed33160098cc48dbb170c36e85829e130bbc0744ef3803a05da3aec6010eb93bc605f80e69ddf20fc291802309b13bb627081608167205c05982bd03921e8a76cc69305fd11de2ff84769da300c40494ecd90e6202486f46278b72017c4308627101642c272dc73b0b1e18b22edc0f90bb534361fb86db0ef9012606480489a0701f46814d078db21c42680cf090525305672d8e5f08ba34325cbcd01172e3052681c5d108a934066838d0108b2340a765c59721dd3b1e34e86990ef93ad607c8fba9d4b216c45b907c9d2b166c2fb49198f222462732c6d70daa160a70dc405043e215c3f08e1a9cab09241b1909b11f1392e84d81aa9c5f1e741c38e209c5b1e6c80286d50d6e1c42712c2491c4938ae1c0904290ef06cc43b836e9c4b40cc08a4e2382fa1b2c3c6840510ae1f8444e88fd0fe6435c26f86f889eb05f427a4e2187be1bda70dc243215d0736811866a815302a40e64e1985d212d26ffc47d094d37d63b1866e9be70da47bb48ad804a121a275c595115a1a242754cf588a233d46f7c5cd0ef917062e085f6999333247564de984ca0b8a6f3cfb705c5209614c88249bc7192c47548238492100a336c64b0cda208c16b48eb8f1223aa2edc65120ee176c16b4de1a066044a6efc189038134ce75f8ecd08be34ca623c03f1e1a3ce40ae4971855a0aac0e0488b84ca15dc2b78263214521f62b985f6803f15dc00f484792e225cc016429f8ace0a7a240c61b09010ec63c483b0904b0a6c0e047f786fa41222f7c5f30bda03b22f4c78d12310e9e2f785e901d908564128f8f108e214c1d382152069176e445882882cf166426e85da82c3059c00281608987096c02f8c4704d911d620b847510fe21f400784c30fed377609b81351ce9375e3c787851729372e0198f509a8716646a14d7d841a35f2541c72715052e463c48b9097770d9c5dd4dc98ca24132183c6df060d2b063958ac096e31b945b844c7882e131a2d9c5470b65371e5028a0b097227f2531cb0d14c62a9a2b2c78f0aca2e9a6e2c9cb0786255a6cecd9d0cd5370e2ff86011ca9370658585fb164119862e484a30cc12fe61238bf896c32d8458a4dbf9b3a40d26deccd908be36326dbc6bd0a29337e66f845919c536be22f845b1de10b1612282c49b532c442fd8b389b3b40945434c53816a314a52fca5f162d365e5888aab07862bfa6cac25907c23f226c8c06b1f1936067888fee9aff0e342cc8043210935466ed8de309b6377a1a7c339069e0cda6a1c5910b1638b269ec58d0b2616647724cfd99fa138426e8eb499fb3a9426f8e9e99ef34f46788cf709b633f269ecd3d09c213746a84d3d9a86137c69e4d7d809633ea0b2c1df02c935ce2c6868e9ae3017c0e84d618a2a142c0c5850685c30b8430c4d5d8d0e1ab269cc6a11a7133be01f8cf0972716640344afd8c0202ac83d80d695970d942fd4a898d8216ba276cacb161506466ae8190825f306c535409d825a027409784ed0d7a14541f28251071205c47ea8129042504be17782eb013a191c54486bd025e17545c98aa3162a090457e4b938ed61dc45c941f395f209040f94b938eb60f043238ff3155e0db45a24afd962e12fe3c784be86db1e441b6903695130bbc54484aa959b0d9454f4acb954a0f0c57d4a898a2a095407f849f09462a2255bc26304ee00b2544c5370a161dec7228527181529d60e0818b0a1520e660d883914e92a0e1ed83bc950309141b4866a832306445654a638786) (ReplayFast.packedGroup 6 0x1704738827d01aa0a5414d8e071a2a406c24188068c3f1dfc11c448390e216dc2098587091e00242468e73006201843eb9105092e176c31884831c9a148c12f80ab104239d426287ae81ab123c0048e7701aa0a7471945ef8c3614a424345c1893a340a06ac009091e39dc2468e7301aa3934340848105ce12d2240c0c90c3e0b0a06ac48f001239dc340848f001239dc2408dcd0072170473880ab091a39cc06a806b082609743d187b7055a345415584b51cd204246e540d59bba148c15680d50969170e76384d881ab345401c81090d1603543e287b91b960aac73445c18012123c73b848d188239ca240c48f001239dc58384808b43030c250848289030024247806718de123473984810a5217bc31a848f001212347398e330902148c294806718de170c5d58497093a39c42df806b1216112c43988090d0217042d0901b1c0d17be339849f0955170e3b4867f0dfa12aa240c48f0012123473985ef09021da433f84ab093a170c73a8469167f15cc2b585f68b8712dc6b044818bde0024247848d1ce614dc10785351aaa019c6378b3f0b861df424086fd893a35822e1c6230ede170c3ad859d18c517be29b820f0a6a188c3ca85ef0ede1bf43ad45ef891e00242468e7318de019c6aa85350f2a10743be861b090e00942f74b3f9d8e11a2583c48f00120a7473b4af98a5607e429b4009a02e002457c90e91ba92be62468af90012449c58390171b722de476681090fae125c2564b07801212345838455202e373a583d0171ba111563f6849d1e3600440098c5108a9021e24e845480b7034c0b04009801200542194009975a2c1c040912702aa12342478623019a016c8748bc908623cf4219808700123a0a02dcbad160e12345e48b0702aa123431180cd21d2016c21880098ad2449c3f68433002600242428e8b092e2cfa02dc081224e3a0c2188f3d00b610ca5e4d1271f8e13dc5e48b0121d23a125e4cfc709d22c047048e7d1d9a44125d6c56b08612cfe7058e7f1d9a1f5a583c48d15f12c0629184d895f310c484e84330ad2345c0098009107e346257bc6db1c551f060bd87c117752bd63ce8f4695df0d8c8404895817e3d92444c2a106651a6e09884d881ef03dc88a454b8a9641e2290c69b06150866232871f0396225429088a70432222424c41178d0e04dc88e41118222086408b4a678f12215c42c88fd11ba37d437d499587de05ec3f3496184560eea44bc55709ce225c458495b88ca14862ab908d0a4125162c5845f1e69030615f80c119ad250e1b88b70927b192c21f48c18a4a134a450cd5b09ba363241cccfd1aa11fa669c880c8fcb25144a1802c8ecb0a6c5b8471b82823b6231dc58d04dd16f62f685f30b050f2e1e58bde88ef1dbc28343fd9a72439c198412f907204ba1b7c5990b1a3a8217cc5910b161654782428180763c3488980d4842b15ec2b6863a83db0f047d241e98ae215a42fb41a184ce37a209cc6db06b503de40b87ff2035019e57c8af518662eb400083e907ee0fe41f988c118da0a045678ae700ce2fac09e912102aa31741cc83a10596323c195820b194a2a7c2cb8689047e09bc0f687ff0fd220b43d9813905fd019e57a8c33007609b47c383f307ee0a0457383f9159e23046368af915ea30cc1fa87ff1006202c43588d700ce002c0e48139026a050460280f718ba3edc83682c1193a328c2fc8f6b0b260dbc3f284770c5e0b541e28717042903de64f83f307ee0a04573896107f22b3c4608c6d15f22bd46198bad00020fa41cc83a3059a0b2c15a8c8f06420cac63f8ca50b2e0a2c2de85bf193613dc57784f3114222743f383fd117d019e3ff882d15ea30cc01d8f8707e60fdc1408ae712c20fe456788c118da2be4000825d175a0fa417f84c30f461bac2ae85610e361a345e4806b01ee019c6528c9b05520ab463f8ca103d231741cc81a1191e0cac60241e98ffe21ac1fa83f91f6e41b41608c9d194615c41b7849713a5068640087a9100a21041d082cd03d2051c2f081a10f223e0a0f4c78d19561d9462381e90fcd0a064608c6d15f22bd46198bad00020fa41fc82f7067a31fc1408c8f06420c8c602813d194a00fc7c3885f0ffe0be4533841512b632748868c5d07120e2c1d083a3059a0b2c49e8995048a1e3459f4a6795ea30cc00084c305522f2217cc00104ba0fe41f9896d15a609fc3d1428195f20be417b8af518660fd41fc83f3073231747db906d22420b0464e8ca317d617e420a8f6b0b26406c01d87e50ffe20241e2828115a5230657c8af51866000412e83f507ee0fe41f98f1f0162327c01d841711823014188831714f60c7c63f8c8f0d0a15e465282c10b2e09b462e87ff100a231c5338af722222b4a57bc3c506ca1ab2533c3f707e62b9c1e183c5153e1ab40b88cab14cd23061fb83f51e3e327c20b8af5186602c401d8f8700020fcc09b84c317920ab415480b718fe2bdc60d8c47118207ac8a98ca495ef0fdc1fa8f1f193e105c57a8c33000202c401d8f87026e130c5e48b0105520ab41f98ae715f21db43bb871106321af464783c515ed2c061fb83f51e3e327c20b8af518660004058803b1f0e04dc2618bc904ba0fe41f9826d0ffe1e8c13f8ad3055a0aa405b8c7f06c6311c0f58ff315b92be657a8c33000209741fa83f707f23de457c8c05027a00fc7c38ad112ce))))) (q (q (q (ReplayFast.packedGroup 6 0x107c20e894687bb0f7429a8215121608b453080270af6181c07d89688c0f0b0c54143dd87ba25e2258c6cd06ca1be21eec465130908564c880fb083a107c10a89470a6d085610a80fb07ba2984013857b183625a21eec21501f6009c2bd84b112d242541ee421592fa11c42bf856d0832107420f86c3042a181c354862b0c4a3ba478184dd1c021c7e0948c8e8c0f03ec20e841f139e11be78b853487db0f6c4b440fb81f625f210cc41d175a3bfa07dc47107da181c07d896f043214d429f846f0ece3ce207dc0fb14021e0407d8c11137a243c1b28c288c4b27847ef8ee1091a3692303c41b083e2034285419f86ce067a263c607194a268a07dc719049a03ea1f6c99b043308641f6857f0ada15ec2ba82eb12de0f0c7f9898884330864299895087db08642998951004e086400c8c0503860fb4238802b004218944f489310f1609047f089a111761c7c3f2884b098d1c7e2a0841b083e246c4ca462584323014116839708e21c7c312878b1422242c3fa462584323014111862512de1e6479b47f5926a034c3fa471f88e21c7c3c68c4114211c7e425896f0c4b0f0c10c8c05038624a42bf856d0af615d452489888a9f09143354219930a335c10c8c4112fa11c444d85fb06ca30922a3c4b917b9138e324864b126629844954219843212d2263cfff12dd086626384e30a8e153c10c86078c9219444d64219942208622a3c54714220fb4238841b083e278c4f489eb18ba279c44d871f13ca181c5d3454f898e138c2a38a1107da11c420d841f160e153c4f189e913d631744f3889b049a1c7c4f285530c0f203445786251369153e58384c709c628442a78219930a08641f68471140222922a7c7610c92283c505824d0396256a271ca1107da11c44f789f513ee27cc2a0889b0e3e27c42a786cd116e230c32589a315962c1a263c41b083e03fc3ba8d6088e315fc2b6857b0aea265a237c41d083e181a229c24d0cd62a1c84380f30f4e42b421f81150b6e11bc23885870062117403085e51e66114c46481a3098e138a4d9c9b3011a24b207fc41b083a03fa68cc36106d236544b74d17a022154a4cfc3ed07e2267a661c9ad137e27dc24d89da9953091c6614a038ca232a23cfc79f1c41280620d841f0d961b3450145458a8a150c50043c7878e3fea4f8c41b083e26dc40689f089eb1f5c27a49a78836107c4ce880d134d1cf639e88b09a2b1e4c3c38a1281ff03fc2534ceb8f0e38924d0c0f301e2268266bc57f0ada15ec2ba89889957071c7fa4ca58c9627da38bc7170f0e1cfa28cc5990a3108c6118877c99471b6c1ac4ca187320c0478c8faa993f074c1db487f826e311a007c00f10fe11e264ec25b007602b4838410f8496043c2a84c9b8cc6125c2594c8f804e00647d44c7f806a31be2c9914698db17fc244862e92c30c0c1ac83570ede2582631c0270056008400c88468c4f189c3334c5d8c9619244d0c9a114c2277a479c8f3012928a62df8a2898a30924628811501de242a628c8a91ef6268a620c2ed12dd30ce175896e98370b0c1ee4c05883a107c7914bfd8496044a5f5c5f50e212f8612590b70aad2f26325859e975b19f410a49c98a1a132428349479e2e25a23fac23d13ea27244a389fb0a8e03cc1f681c5175a1fd48474bad8836107c0bd817d140726f44068a02932b27944ca880d13692eae111840c942b1e2c2a74a11975628443c78a1497571e243c58a0e96af094c1f18fc8960f0b944b74a9586060cc2530c65f0836107408284a69217106c20e8657094d233e3b884a690e704a4013801901cd20860828f2c82730c0c09c47af8c56167a1d4c3a906711d3612790c08dfb2a545ab40fb878a03ea2e1c37717c514be3be852f0b851b1e3a687450ef9014e24e80528d77332c2478bf28c23123c2458cba8c1f183c308877c820f339c08346a38ece1a8a35bc6bf0b5d1a6e34a84d88d2334f46a18e1f0b0e3872345c6b70d76160a33fc0ad01ad19ce2ca858b1d71029e2c585b9014d18c63a98f4c80bb0174219461f81e6409c855901c8a57092c2a944c58d123d6a241c6e517c1114e22f86910ccd112e0a6852314c22c0427d85790c3d057e29581e08257174414c8f49052503565fe8a328013123c004848d1ce60354229844b0186031c00d801300ce31bc0af8d15025608e40d890f0825704ac0dd8a4288a716e42db8e330b8239c20afc031091e00242468e730896006c06a858702be143428581990dd23ccc738849d08a5057e247800901aa161c01884e90ce6123c004848d1ce6112c06180c700ce31bc24e84ff02be12b2225c0d50b0e123c004806718de123473985ef090638cc2dc844b1a2a00c402f84c509d218c4339ce7108ba441436387a50212232446784b48c6317bc24e84fd19d612ac341877c898b019c63784c508ba39c424e8cf50d0612aa262c50d0a1606643748fc2889704b4256848f0012123473980d5090638cc3188e4d015616e412e8497093a39c4035844b0989134e37f850a8897104c291883f0af23f4c6e68039089621cc34d800e8897112c27484d2898b002424784831c661234739849d1ce201ac209849701aa18c472680ab0b72097473a82a31c0e00ec80d87ff0f4a1e8c35884c5089518c63188a91092e39c424082c90ce634540968e188ce71f5c79584ca89070024247848d1ce6) (q (ReplayFast.packedGroup 6 0x283a153c0910bea276c383838b014600ac20c8019083e114c232883907aa0a9c0db90fc87ab028c20c841b1992136c1ea446f838e26fc05187f088cb02442fa89fc88a702442fa89fd012217d438087070146106420d841f19fa114c2848507141e25240bc8bf888a7107c20e81c7005615fc1858f1705ea26fc0518a051b8e1b4c0c187ba8603028c20c841b1a3e348422c86811a4d071e18081c6884f028c2fd442593d219f45be43ed9a42116469343eb8146106c1eec45b08be3aa2180c09120062bdc0c483dd060202441c086db05c2400c57b829b05de0c7c6ef8227121612b21eec09112de0f5e57a8257062e2092180c9db060202441c0841b083e20341eb80a30122106420d841f036e27f46e388391d4e3a7c38384591d650f5e20e841f1e2e272c5078ff3078a0f0c50b853312ad0c060518a0f060221421eac0a30832106c20f8ea71d3e116c6924301831202441c08139148a371210ac6d30a8d028e05183010afe15b42bd8575083a107c4c4899b1fe60f142378968814708544c880a305de24a21a4c67d0969028e08480a3096a0204180857f0ada15ec2ba82e918a2191445a90d91311028e08480a306c212d4256890b045a089c1198c05127e133c0e04215842a0d221e7c4a709650856084866306020fec10a82f286930c043c88973014602442bf856d0af615d44948c1713121424173824d130225745018979013a03fa180c96f05d624a40488301083e14246208b0712e615fc2b6857b083215d420d841d12ba264448f89810c9603c44be8989127a092c80e859f0c3e17642ee88af116a3e3c32289051f4e0454089805f0c0202ac045845f08ba3b54769848d08e90c06051857f0ada15ec2ba8c1685a71d4c32140a381460c0417582d2860306640e3c41b038d0b863cd8bea85ab341c28642d392de0d8c4b142238f2a359a051c0a314c21b22051c41b0332028c0e3c41f101a14320cfc8a920a6241207cc45f1cc5028e494895d048603e40cf896f12c605ec0108575052600ac2bf830b0032066405181c7011a25ca0e3c0910f3a267c1b08e2112d203c44a881c5038e2ef42da41c781e20cf45e185b4833f0d8c4d9892d133a22a432288b521b226f207cc41d083e3c5c111836301f226ec0cf892d038e26744de8793136641f40f6cf131151071e53089b7038e0ba44df41c7925a248c04886e90f2219244de907d215a22cc45788b51176119444c88850c8a237442e84531371067e111836301f20e5c173899d033e0bbc4df419f833e26dc12289bd0aaa22bc7c788851d6a0b546e49077145220647d5419f895203fc4df8647013a26d44de89c10c56159207cc361044603e4048830319460a3409c822b0db6334420f841d1e2e071c5068a09033e3f644a941c781221b6c668830319460a3409c822b02f2107c20e8f17083620342a2824503da284c0cf81c712a9067e013857b033d07b604886db19a2345452e80910606328c1468139045622ec42e80270af60b0c1db83c1205d071e1f581c7106d03e6111824506c60d8404880f914c20b4c07981ed136d0b4e1118363048a03e416982e712590b4e1118363048a03e41b0809103db0c0c1468ca281f30d8404883010db607b466880f883db03bc04880270af6106c20e80f101e6268c09c8303079d03e618080ef06c20b840f6890b05de24ac07c893283db0c0407783610122009c2bd841b083a0d240f6892b126e138c09c830305a60f3e11584a70ee241020f6c30103da131c4d582d38f0e024410e841f083a3c5c07c89f313e204e4181822b194627bc13e84b91f62229c455882710ba0b4c20182b107820eda0f6c0910db6107c20e8f1701fe191c3b889e91412283c0f68a4085c3024401389af127203e409c830313f208ac1708ca286930c041b08091004e0f3c1a489ad02720c0c07c822b194627dc170c0ff0ee20b841df43cf81221b6c077841b083a24ac7f980f9078224cc4678a4086930c0410e841f083a3c5c1b083491352269c80f88af11463ec425c89a4869303e432580910db61ebc7f989df078203fc3b88a408603267407880f9125a26dc25480ff137e191c04e89b51a2a26f4810862b1381088e1b0896f01221e7411183d50ded088e1b08223083e107478b8538844702444b7879d160e009c2bd872707ae088a143c24702f60d22111c40d04460b0c1de4219806e23ca10aca61096502460488976833f0f6416183b681f71b340cf409187ba25f407d84710afe15b420c841d083e024436185350a7e3c5c4e786a904323be47708fdf09ba08346fd409192fa00ac0108027003202442118846812303ec10a83dd01220fb43cb84710afe15b42bd8575131225a450a872711621d6c440862309210246352873307ba25f407d84710832107420f875701223b7475e82871b42335c50a88b31132139c09b81eb00720f3c42787dd0fa20572143c3dd08e215fc2b6857b0aea03342498883116a28544c440918ea60f7420e841f01223bdc24788731b5502464be875307ba107426e80911bf2123c4398d62812325f421384250ea60f7407d841d063e0c9419680911d0e0a1c7144091891e0f74048841d0e3e361a048c48f12fa109c211842507ba03ec2388419083610740a08693050e0c045848d6d1c2a20d464781230f7a042468c8d0500c202421eec3dd01f6) (ReplayFast.packedGroup 6 0x71415981a107e2098c13280251c06381416682cb01d626343c7841b12be0d6415a40eb84d2099c07f8fed12ca098c70283a30342099470182cb059a03ac4af83ff0a8206841f8826904ca1e4c817885b10a608841af88bc81d7068416582cd0a820fc42074025930e2534120826904ce03fc7f68965038a0acc012827f05ee0bc42b7857d04ca005c07589750c7e3c6c6bb8e41091e38fa17bcff312d509fe084854104d2099c07f8fed12ca06841f885810ade15f42bb82cd05960bdc4af827f05d625ac3c9902f0836216c110817b0682305c73380a10556344c737858d03a10bde0d082cb05d60ad61348265090625fc2a081a107e216042b7857d0aee25ac817885b044205e40be835706fa305a012c987129a0904134826701fe3fb44b281c50566009400b892501c60ad41a1837905ee360a1bcc1a1059a2494078854107e20e8c1bc895f081f106c3c983ff85da25aa1bcc54103420fc41348265090625fc176896b0f2640bc21a8853084e264a1a1c017004a038c492894d04ca35dc17bc0d312e90ad60d0892501e2261c2a0824104d2099c07f8fed12ca071415a873305922634179878f06b229244af82f7068640e4336434386b2257c07f878f0342192c078854104d2099c7f6896507e216042b7857d0aee106c1a1817b0682305c1c78e66868715043d988af20390bde0d080f107e209a41328d771b060d0c85a42b38566068417582ed124a261c4c68fa7105222dc80e42b3930e09a413380ff1fda25ac1f58ff283e3068416482f2834f069442b40ff86f209a4131896b13321e1c20781a7129a08fc446885511a60acc197833102aa1a9438b898301fe259438c81c503e10ace4468857047e1e1c1b0826306e60e241c5895f127606944c941a786f22664207896b0f0e098c0d3836107fe215c1b983890716257c49d8993048a06920d3c44112ca0de44cc840f12d61e1c49081a104d2098c1328267065e0cc40aa817112763d0c1228ca30806257c42b836302f61f847338e0f1c6e39440d382f7056600d4261444184d2099c64f440f92d609a4133840f07920edc0e9894c886b09a4132837f1945103e207896a86bf1b141af44278d9622f2212c03d22310de61c1826304d20cc420e8f4286b309a4132837906b20d5c3b4841f844a10320d0c95905ce068220ece2f04d2098c1c38af500520cba0d0c95903421b2220dc3a306860d147c1441981e63892207c3c512c90fae4a683c312c90f561e288228343041432f81a0877705c41c4832e86df2d5c425802881ff077c07f430584d2099c1ed8fec86031e3471242fd86e238820f6c76f0ed20f4c5d583ba839307b486c41a58d9a05ec3f0883b11fa06ac5dd86f902aa0c120cec68908b616fc2ca80370822017c12e833d1452204c4088f2110e21ef443388330ffa111c7a0809308561bac17e864d08ce03cc0d2819d039216ca153c4f703a90a5e37f87050ef9073636b85d2838f090411f823d149d03fe13482670e620efa051c24101a6351a048c5310e4a14fa042c791088100860108d2d08ba3b02010c45b08b234d200cccd7004225cc00c8427160d01ae12281cd0fe500ae3c781ce80330064213896f0146024420c841b12ba24a4078893d203a092c2ea88b50c8a0e4408a83eb004f117474d4021884e30ca00cc02b0042009c00c884700d602144fe842313d5021604880850e660e2c2b6857b0c8603fc17780a3004e106400c841d01ce2df449840ff8af60214399856d0c860a9c035809107160fac05180270832006420e810901ce2df44d082ed19d625ba042c06b0122021435e89dd13fe108c4f64085810a276c176896f084e275a042c085054e02441c581c701fe26bc50b89c10f360a5c68389f90936281a07fc41b01220e2c1538085038e10743ca8d691a0e0c045028cc3094e03fc1138f1505e50c0662080a3083202441c582a700d60fac010841f084e0c041778047107227ea14bc0a30832009c00c841d0952039c176896f084e1092042c06b054e02441c580a30dd2107c14b83d51d660dbc3398eb9010a35721b7c0910d7a0dba042c2c9014623b447b880b101202148b18e3d052a385a1eac29700d6116417489da852f01ac15380910716028c374841b083e3aa4753858b06de1af4756868709b61ab447a88ef10ce1ea44378d210bc2106c051841f1d4e136c2dc84351c760a5c709436f85d2285a035c06b05d22642035c0270af60b0c048838b01461064010841b1d360a9c750801900d6318c22e8d1f036e43c2035cc63083202441c580a3083e3a7c6ed81371ca60dbc0e380210aea0a4c20d8e9b054e3a8400c845d1a3e01ac15190f10cfa38440cc8691220501ae048838b0146106420d8e9b1c7201ac05184191bb6107c74f8ea108363a6c22e8d1f026e107474e840f054619f44398e110d223274450436f814602441c5841d08323a7430580b5038e00842ba82931c72106c74d82a71d4216dc20f8e9f081e00644ed845d1a3e04b415190f1008e38442848ddb06de00fc50289fd026e12ec6c842a7812217d44fe841901220e2c051841f054e3a7c20d8e9b0e0e32040e385f5137e0fbc4ed8021004e15ec2ba841d107233f41ea850902e228146e38a0f12ae060c21e8f17048227dc4e5855114c2071445789ad05260b1c3d98e390596394a1eac94908de))) (q (q (ReplayFast.packedGroup 6 0x46408f80450132037c3d643ab8756030240cc4f114851cc630980ca8c7b16f431e45cf8b9e1c4436d8292875b18741d643bf8c421b7a102c73116a9065e102819683af0c541df81db03ae0eea3a3c01b0e8d0eb61d682c08aff15fc7e3481187221c9a224c44908ad1fc62b6857a8ea31d243a8437786ee0bdc38843518fe2337c22f83508ffb1b6c1bb82228feb1e542bb47f19b3e368c22e8cdc8a97152c37083568fcb0b5428a47e3809a02f23eac2471439006600c84668fa31cbc1ab47c189fa142a3ddc14d1f8d1d463a885448c87190c1b38b6c8dc71b8c6f68cf908b637c2371c6e308be116467946e399e211746f546df8dc61b7c1ab47ad86b208e20cbd15101ce065c2c0474f8c3615123a3c023032d0eae1d582388e1b1d1c3a785448e071c0c38685448d5b366c3568d988def005c07686f68efb33646c6845b1b1d141604e8c4c80f701ec282475f8b7a18f404e869c8ebb093c109474d80ce2f1c22f8c948e532d9c5768d4108b2351207ccc150e5203e4687472988b2116c6884727881e1c42364c1af036a08e2010c0210d923aea38fcdbd1b25131637a858909891c5e37b876f04451a7634e863c8dff024429b46f78d7a1e543ad46eb8ede1d9c38846dd840e07f411c46d381a23dcc29a46c99d8a117c69746c7849e3912356c45f19b51a76207835e8a3f017c2dc914489e306c40dd823889df16040734125883a08e208dc125023608e210dc8b3115e227445184ef09e21d7c10d851e8d1728c4516836514791a1e04e835e867f0cfc136467f807619fa339c3c5154119b60ed802c8c9b076c0eb802c8a0b141484c464386c60da45bb4635844e4142307c3f7031208e2303c2891a71177623d872d1e4e129a0f6c30307a607b22ecc2d90901172e03c8075047116b602685ac8b932dc426b45c78b2a403a0fbc1f7047116fe0628238831b0dcc0c6449190fa1b0a224c4490921114e224845288cb1124232429788920a5a083c449020d16f6224860e8a5f112429745b588921d322d9c4490d8d160e224863481831124060452188921482225c449089516062248ce68aff1124763457d889233d22bdc4491a0115de2248d0c81a31124068434788920d1a0a6c449029915d62248f908adf1124486456d8892172a1afc44906bd151e2248f308a8b11243be438f871e2d5a2a1c7970bea1af4111876f0dae106c3ad4005801a001406b450183d60a02273d01b007644c2271c8010f5244f2235c689067a1f8c797846a89a3123c07a44cf806a239215bcf4510c220b409a86890fc616547a284c710ca0d9c15b44cd867a1c6a263cf4500821402261c5790ad618fa20fc01122bd0d6e219843100223d621a1c78520c10c163698bdc83db0dc40f68a4106b61d9c20f42f78d7e1ae41ab41f1826e137426641a1924a005c17b83e5129a068417b81f1060a25940e28017078216042b7857d0aee26243c98a4912e90bde0d0899883e3005c1a1896a834324940d082ed05ed06864c68017034225341ef81f0834306843ea897489771e0c31590e4896700243ae901a89530bdc176898c89370f047f942f7930e005c1e082f6892301ec4174483849e3f541094475820600b2238c5770b8e171403fc07f005911be392875a842f1e3401283650d9a085a233c7750ed61c42232c357121a17da229c5c91bdd006600c868a888f00642de444180321ca2213c0190db9076600c81d8883b006484143a780320e9a20dc0191c59103e00c8e6487ff00646c043eb8032355a1eac01909a10eee00c8ab6831b00640c643a3803231c21cfc0190f59026600c809886f30064834436f80323faa1afc0191f3103b600c80ec86b30064788418f8032063a016c01900590d5e00c858286870f844cc4341800208e62248238846308bc11842f18492101215ac78707a904ae03e812a84cb09347a7413986ee04e2120c69d1181072e1268a1e834f1e4c6eb40978d2a025a06cc36711f100963c680d8802f072c012801701ff25ac7f98986804b0bac1784017834e04a400c826904ce03fc7f6896504ca0e644ba857d0ade0904331863f004a16042bb80170a663c6c4bd88ad195e108c6bd8e61091a3972132c9750afa15bc12086630c7e09a42c08577002e099478d897b195e108c73c80091b09099609481a6848326340e5c2ef034f069c49283410686150c0e58249034203c41f8826904ca090415a893b13261e341b4840510b608840bd817d12be120c4bf434381fe0094299898286830d044b541a784d2099c07f8fed034e0ad44e641a784d2099c07f8fed034e09044a0434185da0bc20d3c2f104d2099c07f8fed034e1e3417689c2834f0d0c134826701fe3fb449782f1034e0d044d84343804a09a413380ff1fda0d841b48b5713850d06134826701fe3fb41328483138e090c3cb802505fa270c71189c4834f09a413380ff1fda24bc12182f104c60d9c17689c3034e1012178c0ff004a223c0f842cf86d217ea15ac0ff04d2098c35e82b387160cc213fcb2b06ce06944594241804a09a413183ba81d7192c6df40258566261c0128541129a0904134826701fe3fb44b281c503420fc413183eb07320e7c4b5884b083a24ec4c9878b01d60d841b8895f0d9a06943e082cf117d03ae07f826904c60dbc1974025930e15044a6824104d2099c07f8fed12ca) (ReplayFast.packedGroup 6 0x1abc7848197095a195c3e0897986a225064a988ac8f830abc4c287c0909f14fc0cb894116e2410c3b784d3109d250634082af13060bb4357853f0f2e3c244a0897906a2008437181eb130e2aca4bcc1970d020abc29f8797128220d433b89790e4a14da4c3cacd15452616193883493071a0435782ef004e3c2438f82ed095a1274758892c8f831f043a846af8d020abc0cb86af1fd20c5433e86810a7e065c3578fe920861dbc3a3884e8d5f0bb448f86ae92a7254c4c046af9e121a040cb80d583320bbc33180d51b26363466c8d750b1600dc02f85b90d5d260651c80d3155d25fe7ec8b0c92fb3c4c295497b88f61b7a4bcc797109e151427e84d292ef2c545a3836515e125ae076875a92d317ec5574963804a2a7a102c3e7062e08124a3c1710905112660783aa87db06bc1eec5812089035606a8b1c83c3115c224801b03c1009e01383dd07d914be27c852e8c43128411c401985de0684329865500310b56375884e832f258c28a879b032e328c36d87470e21065e0cb89630a2a1db43bb82230d721afc17781a111820abc13b8329065a19f429f8773045208bc17782130a6a44840739151017e3034310860309ee07320f9c1ff0a7d065e16a819705da0bbc1e0894707ca0f6c4b58969115a3fcc46a894903e5251e16a819705da0ba417783c112ca25ac4b48ff3163625dc58541978cfa258c28a879b05aa0bb44bc8d0705de0abc13b8327032e14544b1879b12f21c4436a8d0712a22df47cb8946832f03a4073801b032d25e64b18329055d25de5358ad3162a25d6121808d01e23e8c60949739636309c53b496f94b60d8c54f496592ca2862389cb1b0bf62d2216ac9630a2a1e6c38982d4922725a453847138cfa1c4a3a3c31d055d1c4e4b1851505de068446086bf05da23dc17482af04ee0c743a38713122625944b482430aa222d43228831011a0454078905915a5244e4798f4b0a691c4e28a86a512d625a47f98b1b12261c4c14b496b94e23fcc5354969962a0d8c5784965a26e28c2418cc1d14d9114636b84508e8f145429f8747052e24b445e8b7c8e8f258c28a82ef03420a5c07380bb0172081c29a823908821d1c27f81cc8d6b0bbc33186b503273a5c7498d1d08be20c2081c1930205258e2fa851492bf2f1c5eb873b17a525763008c6e844b0894527495b8912256a081c1031a11256e757845f1a45256651885fb1471009e75080271a3d255e5188a3d06d228624aacd1f00be38e24a9cff3129125461e088ac83af075c1f349499546034c5184947907236a24a0c32d08dd24c675f8de51a5a38fc20b8137126120c674b8d1d1d2638dc01b80a68d6b3534778887c8d5f3f042f1460d8662183419c4619811a07221f5c01d0a6e15fc048407f81960fac03f435d9a060d72228c76f0daa1882205c6011ee10a7e3ca829e8813171422441058cbe20840828de6875b03c47d1435d96e2114441885cd06b90b8e32f810505c50d560088ef285bf308c66281450286046c82241f5881610241d681f519660b7c2a283550755157635a855d0d5d0b6e16d8618881b1914787425984b21e7420645278472053429344058cd610145c88ba292572e6c2fd8b84844b295c1e28a4a841308ac11241ff841207fc11c43bf8eea0efa3efc0410fbd052e0a5892a92730bbc49c86408edb1ddc3b68710907f20fc2bc8b008e9f1e54388470d82122afa30bc6170e9d0d7e1af870d002d24fe5f3848f191524de021893692771d8483548e591ca2c2a0b2c30302c924e604e85b2856f138415b45278a4e1362370c03d0dc124de01d803f1abd23e647c8a6a809312ac25380491e96441a49ac229042524be04e870c844b089410945438716150a143c367050d1e063c0892e8a0b0bbc28249338b263d8a258c78d096113ae27084ea8bbb196c2ee44878f163f821d9c69f0765008e2918569090e008c2b584d88adb18e431b82ef03420d5a20ac27d0ad9003e20a800e926300cc7bb492f86ce313a08bc4df022d02ce12f80b2925b2cb42fd8b0c8c430bbc0d086209257053c11c49298f361c42237c46f0a6d18861b78620924b0e9c4274923924233842448ce49243123c2458d4a8e7b1e1439e8556923f2c94585836515d1246e5388b4706d22c522a5c54b0a8923ce4798a6a921f2a945938b2117b22c2a477c8ef162924362928534815f0f0c057490b8bf62d1a47cc5fb14e123de20d871691e729dc1e28a6891df30245a448ed878a2c0a472cb2707922a9244dc0ab09cd107620e889a919f2d9478648cb92062c2a20dc41b0dae088a460c6530caa0bdc233456d800215b245fc453089122f62948534915b2cb47f98b0c8a3f162428f43b38766053c18543cb879604f2455c8cb04e5229e44e8f6c914b11442be86d90b7a0bda3fbc3030fed1b860208d588ba71b842e948a18846377244dc64d07cd1b0e2b385730d85187630e82c08afb1bac683857c911f34dc22f8ece9107342c72b845f1cb121f674c8d8b091e3a4a439c2c1057e15c465e484f8f2e1d6a423cb6b06c60da45ba466984c60e2413b83a28c872a643218669151d190e3218b8a906f0e2419a44c789c2131a310c62106ad20d61148235038120be2cd863e8df71e2437d4829817e129a413c17307451eb60d181668e571cac3978446877f1dbc1df411f9d4634a422d8eaa8133)) (q (ReplayFast.packedGroup 6 0x7a45b985d50a16055412a8199021210ec2e284f709fa19841ab858508c21b243f680cb0746113c23f897704f23fcc10e8b171f122c3a23fc001102230bc6b8862888c308bc14fc751040a14e2144c44f0955085e28582ef0712222c0eb81af05ce0bac08e82550212085c1449127052a2dc414f80fd104e0d04010802706a2064c394873b08c21b240339143091e21f2230c1db018e3f6c37a81970fed0d0648f8dc0853f142c5b881af05120c6c893815504aa10ec230829f03861b241a0806718fa2fa464b8bc7192a123c31344618a7e0bbc7f68d971fb613b452f8b61142a177c459887508c2108c3fb429f853e09e613c8976853f34747498e9708be3702144c17302d60bbc445825506620abc13e800104720a2414781d90a6d0a2613e80011886079c1d985070ed21dd43ad8521051214e210bc15505d6047412a82ef07820c9c18b82af1e9209f400082390386085c13ccff316323fdc551421795e22c545a3821716422d142ef8b4683af0b9c08e838904aa0bbc6ef81c11faa20d453a818703ae226c13c82a50b361c04385863d125e0ce213cc467053e0abc0e682630b4e19a4398869c83af0e2412a8a7503ae0ce415287170a7d075e1c4825514ea20d417382eb023a075c15285f30bda1c0441b82690d0e14fa0ebc2550382061c53a8fd50dd6238c131866904f2075c0658223081e11fc29b48e384aa29d40e08187055e173c452c7950a7d0a7e2e7829f0af50896112850691370bbc2218b4e912317ec551488f972e03e41a8889b0e51065e0cb848d1dbd21f639481930b1e1ca41a88afd01f121e639d87288fab10240ea82ae8b1316342c485871c611abe2ef8a6680ab190426180550d5d1cd633287348397072c3ea4865839621941218a4e90cb072c3ea8a9290a3350469d848d19b913be074820709dd1f5612587d4909f14d42f386ab09ee303241cc4c31f8d20a60b8853e90232c444288b388fef298c4564415882a0a4a21ac40f12510dde21a83768a87005c2a144518cba11423edc1a105de276200fc01f11491d7e177875e834b0d9c0d244b38b2612ca3d5c79d10210dde36d83768e83005c47b433f80760cfa39ccad30bf62b72132caa3155e2ac41328a248e3f2b9c2fd8af08df73c9410e8be08dbf0a3417946b5851a2dc2112c76904491abe541830a8c5334ac68f84db1a490f5636f83d48c43294c5138a4d078628aa30ed0bf18a909be3448b5304dd181e07883008ba705d40c781f884ff091c13f45cb8f161be215cc399057115f601b804119d1153e3a08b7e81bb037488c4501845a089c109449591c61bea23ac10108e9052e0a5852088a311342e943eb8efe18820dcc1b90eb9080e744848b1b1107e610181f904710f7605581090a010ef6533854e876f0d445cb819301f202ac2cb828085ab034c08842418c261dfa112c76f0eea1ddc2a541e78c0e3c7a0cbc48b091e3bea083c3030fee1dbc1dc40d584fa000410381fd0b96081c0fe810680f719f40cb86af111e24c403d80d5064e05c416a853e822f1db424e857c81ab223c357807b05da0bbc0d088c1032e14247ea80d50782045c8a681e712f2232a0f3c79b0e221b5c3b6857d08ae12741f541179262035418a83c1032e18d47ea86af111e1e6c03d87110daa1bac3b682ed05de068446085090dd206640f1824f0f7622fc0f388cb06a21ca437181930072163c08b822502c21f6c3ee886511ea21ec8758e74844b33dc7fc84e11e663b520f3c04d01ce20a425640d581aa065c357888f0f3601ec3b682ef0342230457b82d5066614840c28fcf0a7d035606a83db07b214fa0c9c7ab1b5e3b6c22e8ee681ab065c7ea86af111e01ec375893105de0b5406a83bc80f724c4176888f0d5e0bbc0d088c1032e142403d86e90b561af41968329063a18d441a829703260ba413b861d0a7e2914241824106b203342568535014a02fc24b85170882129c2d8843b03ce2a341db83dd044a2d245718b1b147e206c789901e844b0bbc33184511826089456e8b03150a2c52228c423116622c443a888108c2125424985870bc218a443c847887bb2b6459e8a3715fe2a1458843b795aa2c9c5198afb150a2c2a0f3c8ad1196213c2118e3f1a5a3b0c6f288911d7a377412e805f0066003a0c9c6af05de065c498832d1faa0c7419486bd076e03563f184830a7d01ee33e807a81171104298407b9262064c19381970d5e223c49881930a120bb43cd883501163f3c0c286770afe0ca4388883900f6009c495408b85de0bb444781930782022c06a89410e3d03560cb888f011603520c9c6630116223c0c981970d5e24c417482ed15ee0bbc1ee832d0a120b540b881e687bb223c331808b0326065c35782e905da2bdc17784830a121c5c0f3c90f11de2d6438f85fb16262b4c5518ae714622c6c1f880f103ce060c39c8f3e832721f40c9408b8116223c49886af032e0bbc196876d036a06bc52283dc81173c241088f09032e223c498804d0d6a0bbc0d08fcf06b202fc05280bd030a0bb43578509106a1e6c46082790e2e15fc2288535095a1b4c28b8497151a37045ac8dc312b6256468f8e3912aa376c74f8e9d0116097409b800e92630abc447c5f50d5d213e498888f091234c422f8ec88d5f1abc0cb8171032e1abc3e0c24f14e91abe33e884f0a7e0f0434082ef05da) (ReplayFast.packedGroup 6 0xb9454e41ab848e345c0d5426f8c020af2133c9370dc1098e1208b1684bf18443ec8bee84ab019c5f38c2f17263162120c00f05de3d9c579423187ee019c097893e8447167424841119e260442043c5c5010d051e0008c8d028e31e210ec035120d085e14a807a83cf17240f342058cfa43ea0fdcacf15ce072451641ef9042129c1168227046611dc3f841e18f1241fa0edc4510881076604688f883af08f406981ee8387179c4ea41a58ed21a8a0b9c78b02e5061600782de82e71e3c5a5416d8ec614f204cc09905d60a841c5814b86c20dcc0a5416b955e3fcc551409985ce0bac1c583c106c20dcc04c414b801e0bbc38f811f172223e413f814b048a2c520a5c11f172209fc0d28b1510ae10120a0c00f0a29026639c871f01320d04325811f0bbe23ac3668494823f242c58c411998922c5a08bc0330a3d040e27d87ba81c30e7458d40df92f60efa050c5030b9a1a643734099801e0bbc5398b4516962b1c58b4051958a1792007c1030142003c028823507123f3a028c00f02e2047c007805101be038408b801701320ffa08bc051001e07ec08b811909e1045e0078051023e045c06f80e105de0ffc131826911161c1c19a411f8556045a028c00f02e2045c15582a504aa0284173800f05de25c431a8815090606140c5850b0e161c1c86183e5106e01441858f1f0a421a7c24f86aa822f0284094800f02e2045c0078141023e0954173814b224e10c4157856700b1052e08f816d04aa0bbc7ea84ab0382061c0c28635022e14240a587570a6a1ae435f8329073e1f5402b8dff0059052e08f816d05de003c25582550382061c0c28635022e142423386eb02960f9429a86ab08fa0e8c1dd80568297112c3dd84a70ae62d3a0a0c3950905047e1ca811784aa0e2453a410382e2003a07ec45308ad03de00b85af12d503264918850818b14b429b400f8142003a060c7e91e91003e094800e812f1d2c3a1823081232ae479d40519bbe070419a8185029623fc1854049983e10041cf400f8092003c08e825505de0144048850905ce120404b877b07ea0afc00d90f52189025e0d786c9018203141da82db0b05024617781e905ce0b0416183f5018a1b22028c049001e099c08e838904aa0bbc0e08fd5106a29d40c584090e0e0a9487484ab00ae0ffc0648821094e0ea46594049801e04741c4825505de0b9c240804900a214242558091065a3f5441a80970dfd0246240876d08ce1bac2538091035e1b2406081df0a6d02462848fd5114a22fa028c049052a003c173811d071209541778481095629d4285805102060244117877b094e13dc37f40cb973a3fcc5c44091835e099c2a386c90cda030203fc2f90b0e163c7734049801e0b9c240811d0712095417782af0f62012428481d50956129c52885bf05b501261c4811d001e0b9c15782ef04aa1ec453a850b035e1b2406083ab075e076c09582db0091016613e80011bbe3f542bd405596e22bdc285400f801e01543a9909080ab0e2400780550a7e005c17382eb023a095417787330d7a02743608a750a160c7c0d7816b02e63c741968f49068212ac02c81e90bee109c2e284711ac2129c23e90e680b30abc62180210e522e5c07c835101ee12ca02ac2550a7e0cac35e8a74801f0e2417781d700fe024400782a5053a166c2f687010e162bdc0b5801f002e0cc43af822f00a9007e1778f5c801f0244284807f03ae06bc08e838904aa0bbc233876d0472151c07e82630b4e449c14a831b064e032c37583b915ee1db431182e705d60954177843b2122088c3ca88390dae103c00f811708ae07842fc849700b2145c3fb811f001e232a08fcb6114be15945d3864b11662b6c4538ace801f34cc356888304be02ac07f84231cda3af469681410062003a07fcb391fe62c4207ec1d7035e047412a838901221db411c84670a1201fc17782af03aa032e12090c4812301fc177809108863a52048c25500fe142c81f82ef0712188c0eb81af05d6047406585a7052a0c9c2828b710682024407e8021004e064c334897701fe0fd445c854d14bd03fe177823903b63f6c52f86f50a99024628584f701fe08bc04840ff89fa169c2d980fe812314dc3bc84ab08f6024207fc7a10c79032e12a807f0a1640fc17783891116075c0d782e705d60474157827d000208e42a381c302e603fc198811f0196079c1d985070ed21dd430e8520823f0abc13e80010a1613f449c40ff82aa0f0418b8f49025609e4013834081970a3c40681d907f901fe0eb82eb023a0e24065811f054a0a742f985ed00fe1bdc29f407f82e605ac3808b730a1206bc12a82ef0782081407e80ff104e085c117807f0a6e11f4255421784721a1c20e42058782066408481dd21ea12742518059115a1bf43128597053e074403389211765047e06581d705d60e2408f83270409047e28482af03aa047c102c7171051047e08486e902aa0bbc1e083171196405c34883b7172e0d440c98729111e002413787330c561cdc10290d119562d0a065c1d7035e0b9c175811d07120954177888b0a16085c152829d167e2dc40b980cb2032183411c81db07460a2407e40cb82e605ac2858b7105de2cfc5b981af02aa095408483c1019603f44138341023e1b2403f877708d2358208fc0a50386031c13c877d023e23ec5be84e681970f040b982ef167e)))) (q (q (q (ReplayFast.packedGroup 6 0x4a414a817f01d20a84260833307be0bcc3f182e3095d060e150821682ff0a841518295224e01ea00fc17f1b120a8400f8333098205fc0948d88803f05fc6c4801f229905fe06685a7054239ac33e827705460a9414a8d1b1d1e38d40bf84391cf505fe3138f7d040505ae80d8f711002157c7e640c7818e20620a1c12d0969046e00b87950bda17cc4b5411382262ff44324107845e24d2079c593119d037e14c81cc81bb050c08d40db807620ac13a40cf87222d5a054c10505e5020e15580828113003c25a4083853a01ea00ccaaf0032296c0078a25049615044a7894b01062ac40448ab50f0a3dd445988af116a22ec44e864510ba033c54f80db153a03c41768aa311520bc440d82b506ca2acc555827f00620fbc0c183051eda08543d984bd00c202a206dc08301b5033e0678aa30032296c0078a250496022455a8f75117621744578f8f01062ac41be80dd05d22a7407882b51542041c4b082b104fa0b4206ec3c102d5033e04181ce8113020c55882ed02d60f0404485431565022600c8a5b001e2894125808315620bb4551901f116a1914132808105d22a742fd836102d60f044578f8f0f2e25343748365153e0fdc0c483070112033c06e86c108dd03763cb894d0032296c0c480cf07ee003c51280f107aa15c42b7896b01ba09f475a82d115520ac406f853681bb1d1c7f440cf8c6e18e41ea40898f2e17542f585f108ca15b44b586c50d4a3f92041c01914b6003c1864019955e091c00c8ab50f0a03cc55882d7144a020c55980cf06fe155404488bb05ca0a3442e8aa310460ad41e0828e819f2abc0cc80cf154625bc2fd40cf85ca0226557824701e62ac416b8a250aaa22d446e8645115e3e3c45d808300322ad43c2894f12962a74325817f1279020e55780f31562006455a87850a822cac45988af116a22ec47e88dd10ba2a045518083153e0fbc1b386cd171a1be4172873521ca2a72041caaf01e62ac416b8a25165622ec42e8a811546020c45a8645115e3e3c123833b05ca2a74067864b1f4e2414078893d0112058c06e811285af03cc5588019156a2abc1238aa70f5e192c1738a9c853f1cac1bb428f92c22a82143c78505ae0d0a132c2ef04ca2892079caaf01e60bb444840f3955e006455a8785048e155c45d885d01e5099617480ce81e70d841328ab30f360bbc5128019156a2abc123819905da2a8c079896e84cb0bb4551836912d102ce45a821f2059006655781990032253414780b31546407c45d885d050e2ac41328a8112de2acc14f87f4850f0a3c55780b31546407c45d885d0f2628941438ab30bea0bc40b5836107821d02143caaf01660b3c55140b385da0a3c5128aaf0e66091c4a7894b15621e3c80e88af116a22ec7c7864511ba0a1c1728a9d019e192c8728905127a3e9c2c3816301661804407808322690a1e557828f144a407445a88dd0c8a22bc7c788bb0f1e0fec1238541129e252c1f7817b11aa0b9454e864b21ca1b3c078893d1f4e2a843d980b307420a1a16bc21f20a90a3e1758aaf05de2ac43c78b1f117621740cc8019129a2a8c1478ab30f2a24644b78577053f1c8439184470ff90a3e5518df3155d03ce3c380190aee253420182b507822a844b0872b0e5e0a441bb40db85d22ac206cc3690779033e7878a9c810b090c046878d06d2386c71240198c8e2a9400c8ab3010a2ac417786570cb228945548a9d01e6033c52d808d04863dec3e787cd0fc222747c780d9176e241454f8aad04fa2dc41b0830112862a8a067caaf010a2ac432c8a9d0cae2aa41778a2500322acc55286470eea1e2c83e85a5116622bc47e8f8f110a24146e482ed04fa117455180cf12c5021600c8ab3154a191c47588e9116e0214512901d155d021600c8ab3154a177c323800f14b60bac551824506d2021200ccaaf01b6296c0078a25154a1dac3238775129a0064558843f0baa0e543888509155a187c554865d0cb60bda00cc0db14b60a7c55a828f0f262a8c1c9867500310a3e06d8a5b001e289432b8aa90cb22a74125828f15490a7e06d8a5b001e289432b8aa90cb22a741258aa50f0a0a3e501827f8a122ab20bfc0b321c9036e557817f01b62aca0bfcaaf02fe09fc558417f848e191c0bf428992fa2ff20bfc3b11549036e4a680db1562194c32a82f70511036e37480db144a0bbc558824703321e3c3b886470eea15542cf88b50c46237433785d502fe2acc1758aa302d617ec1e0836112de1c5c5208673156905fe16782eb1545036e123878f0c8e253c4a5901d0b3e22bc45a88bb1f1e221432288dd0cde161c0598a9d0cbe2aa42d290ad0f4e421c044848d015a11b483180da8167161c123854107e203c44828fa717fa045402f85b90c0200c4055808d0bca232440587a3016642c40bf87e685131dd42fa82e1110e0d84448427f859e0bb455142799d4a37ca041c083039f0bb45584083810609fc52d408387061e2c59588b3107623f4041817b06ce1b345dd81cf0b960bd417581550d4a09e419983e11569020e1c182e5153a020c1758a2481072cac45a8645048e03c408a808317fa2a7c46e88af110a3e3c459889d0f164394325893d091a126416b85d704fa0a2c5b88813155a21c427a427f8f16003c512824b0aae22d446e82ed15620b9454e8de3154909e651287850496155c45a88dd0976) (ReplayFast.packedGroup 6 0x4ce2228f6f092e392416e80d4821f417476f82111d92078c094813b1bee01042c880cd196e32d465c84e10e76158c2758ef51d0a054c35084d909ae040c29984f701de295454d8ba11dd6090c2a8810f08b622bc0cd87df02661eca0a2ccb709c2137477e8ef50d2a0894293413b996e04ea06ec20d05a205dc0a280dd22b50b4610682cb801e03a2081c20702061b72073c0e709de02e40814267801e0bbc8634261882e098209fc121027d08062c58cfe81070ab404141f78842099a080c1011bfd01fe311807e8397072c43240e38096038c100812103ed0ad6297857e8563005c4b5429d8bea0e2c4604299848e3dd2059c0b320bd0a3e39486e301f22e5c7a98f610ab10a3611d823d047e2872140c61520da11220ecc1d912b105365868ad703922cb2093c9d10a4615e42d084d9024e053213fc49d0a9109de24e89d284db0bbc20f401f867a007a132c657068d098e6058603094e1dbc79441db83b6152a037ca21171e01b403786dc844b1a54081418f831e0892130c26114f108863cd85ce843b08343fc4121a2aa000413e812105560ab45b9807a82430bbc10e800104fa453409082a30b5a01ea090c00104fa0334157812114f602c42b5843682430484198421da2420bbc3318121019a0a8418882a917020c84110901700ce2e1c003838d04c6085c665821d01e5098e2c480010b72200c40088d70f52178c22f8bd3177e257c3384221800209741fa83f3193230c464a8c6b192e316c5e390df006a16342dc86890c02017c3ff8b6901e61fec165896d12ce2444493421d999a1cec6654121865a04a40908b7304370ab404190fa8243000413e804b064a0abc0db812122c1085e4668cca841732b448a8cca83a71c1c28a416f85de098a0b4c7830f220f3202cc00f034201640b481d307ea1b240b78475095901661ca824f07ea074c2a4805909e204047aa90c280b3003c25a8059040701ec89390e9055d01662a4800f096a195c12780590f361b5c369405985d201620fac4b90436407a0e7c0170d7a24920c2c6bd07161d3a0abc4470dd504ee106813f05bd043627085c6821717142ce912e812b07ac00c403b85e6101c157401f807639ec00f8e0d012a3a442c98185100e1f243de810b021204b40948d1b1b1204ac0048e81021a01a45488e4e8217007c706803b1cf6010c04a8e910b26061440188d7100e1f243ff886b02163624268813b1d12055c68d81cf1d0211641568e8e839f06143ff886b0216362400f8e0d007639ec02188070f92200c46b80951d22164c09d8e8900122a4424e8e4f095e198c7a9415788be116c7478e810d022402085c10b0022004c00a80450096346c0e781571d11073e00f8e0d007639ec02180951d22164c0c2880710ce073c216883f1ba5073e22f845b1d1e021c7404157830a00ec73d801f1c1a025474885931006235c1868c6c821700ec73d801f1c1a02547488593030a200c46b87ff10d602f47278ef11d1212246368c9b18a500ee01d905d1b1100ee01d909d1a3500ee00f8e0d030a1ffc435803b100e1f2440188d7012a3a442c9813b1d1211540858e80812b40fc04a410b803e383463d8c77021643a4747410b8216082a04ac67d012a43cc6c440959cf602540848348812b025474782ad1a3603340c288070f921ef4095810d1d02014c00d8086812b073c727867d030a20043d4880710ce1ef43ff80951c6a007c70681570286346a0abc5b900861664208880b08be017c267816310de060476885e31d1a090c366817b0f120d9c0ab8428839f03340c2880710ce1ffc40580951c6a23c474781cf1cd60aa468d86670996080c1648480839f19f400f83611eba0cc20c2c01f1c1a06146c4803b04d906160c28e8f003e383480a838d1cf5061600f863b1c1904ae030845b1da104366c4801f1c1a3a24101867e812b025414e8e8e812b04ac16c8e4f0592007c7068c7b18ee163414d8d1b053239ac04a8d89042e09d43ff8801102e1ea40e7886305763a242af86090c0a04342f185e50f121bbc83f409582560a6c68d82991cd60b9c04a8dd9003e061419840958346457404a413f836a09da086c45f08ba39ec22a8e808217437c3ff87a5006a163412d84130b6e01845bc8f5103ea1f5c882810d02161e2432486cb02fa04fc47488c321a617f400487fb0e2a40e209fc89f044204fc279420b8b1a437c22e84e283eb163422e8061043904ae095801f05320cc41328d89042e383414e8e8f0b1a078c1ef829b0502346c084827f05e504ae105829d1d1e007c7068299066209fc0fa810916f204ac74041f583ea0bca13fc29d1d1e007c70690df1006235c1328d890b1a198c13f867d1d2109fe004862f1eae3d4c2fc8e89213e393a0fac3c1053a3a3c00f8e0d21be200c46b87ff102e09946c48217007609f463c83d307c20bb400c81f51c9e190474880090c0224cc637826f09ce3e7433281c50e320e94852890484cb007c13282990661025600f8e0d007e163486f8c47100e002c3de809508be417473d42658532099213bc00f07d9099600f8185066904ae2e8807d0256115a105c29b1a35061610580e9041631e40c241cf85920b640e74217815a02ac74485d91c9d073e4218e4e83070a8c0c1401f854a3a3c1508e6b0546346c00f8e91039e362400482951c6a189c8938e7a839f)) (q (ReplayFast.packedGroup 6 0x3542cc80431e1a1ffc435882d10160c5c7ae800118ea2f4c645845b067a32b4858871b0abe158466382ff029213dc26a800d03ba145c24b849d08f232ea06ac0f51eba0ab41558599062e00041fb8bf518ea2f4c49f868f041e0cf40698abc811f0ab402d82a500ce022c5ef80d5011e0366084821a81ab123c61e86811eb9023e00082a51772017c01e83f507f2023c8369107187a30dc676887708b6125c4398c34811f00041528bb900be00f461580d5228216543e287cb15861ee4434845b011e10bc61a819909b6143427b8c3881ab00f40008bb9185630fc02f80ab22820c7c3e187c5185a1ee4130812b187230d434a90f880b7016c152813d055a020c155806700022fec5dc90b9185e017c0d180d5187a16442478219098e116c61f810b1869035600082ad054a2ee402f82ab185e2fec85c813d0116450c0338411046a08a41fc8281043630ac0848e8d0f6e372a02dc0831eba019c2cc82a5027a09d440387c90f7a1f7404582ad228608a411a897105560f042ea83f507f2016c06a80bd057e1c3410d40d5952e166413a880311ae201c3e487ff102e10441f98069084a036420588431f6624cc325878301aa19bc5ae88e90fde042414683c681b30364000405b8b32000449f848f17a6308402f81a31592372c211805a81ab166413a880311ae201c3e487ff102e10440008a97084a035406ccbd31842017c0ac8e8c81ab102c4218fb31266192c38c87830cde23847d740bd80ce319c24781d3016b2ffc5ae8c68812f019c49f82548117033409082a5027901fe79e827f0a92128c252808b09a6142c28681d500fe1c14384808900f61b4c48e81b709e2159c2b882d300ce0a8c09e80cd0c2202441f983c1020e298a048c3f31159022e2a484a5094609fc79e84f709fe13f4226807f0dfe024428a8707012e07fc14b80170e8614d404585ab0b461ada04bc7731b6e1aaa048c27f09ee152425184fd00fe1bfc22784a51e7a003c25a86c70ee631143558757012201ec19281b9019a0a8409e4091801e011c3ae80cd054604f203fc0970bcd01be22f80a6809b04dc048404584a6084a005c6ed00160a2a011c0231e36004c00a883e806700b402e8431004636c2016c10f091212340168da3006617fc02290171ac90116218909d1e7a10cc02e85490ad215ac6718db5002600546d8849709b23f1c42f851709d213dc3ff8da710421e94435806108f2111405a82c316dd00b6094802d005e00cc2c9810f09124174786880311ae011477385ff229a3b041868e5a808b41740878489009a3b8c019802d009637b40228d3f005e164c2ff812900de14fc399830d01e501be0f1807f10fd0136087848920ba00b40258045002a04a4033869b2272149427b84b50a92195c13284a7071218d2016c10f091200cc82e804d1dce019c2c985ff01aa048c0d080bd1cbe02d48a68ec101b2078c10681fd040e37b42ba803f0eaa01bc7868e7703321ffc4038697102e1f74137815d072e04c4185802d0172183a06cc12300ce42cc05d80b909e201be091806700dd02f609180bc81ab03540198593021e122482e8d3f006a3c3440188d70ffe21ac09480e5014a039a06ac0330b26043c244905d1a7e00d478688070fba1ffc40b804d1dce019c2ff81e3041a08446f680171d8204a405e8e5f016a0aec3aa82c91cee1a5c03f815d026204dc771831309ae040c0f384fb08ea035203fc199034619e4750404d821e122482e80330bfe01346f6807f1a7e03743fc81e304223b047d0873b100e201440187dd118e213446b81610aba0f4406c8e5a81cf17fc29f85370e66145c3168c9b08f103763fc820704223b040948ff900ce02f40738e5f0d42054c73b407f80ce048c03781b109dd0136087848920ba019c06e4033821e1234244813b1c3a368c019821d1bd900ce0878489091a368c40f8ec1028a1f8c72f82a11d4200cc18e8e77026a0e647d5881d10660bec19e886c8067043c244848d1b46207c76081450fc6397c0268ee700fe1cec0a98e7700660a8c69f403381d2081c0f180670066158c77186a101cd054e09a868919410516244848d0252368a09dc10f091a41748938d6e821f188c0878dad032e04ec8938e2682770514757810f1b5a188c0cb8cb70b26405c218909d1bee1524219805d0ad635240d180151dea13647e3852509ee13e4775806103a2042425a8657027505160a2810f1b5a188c0cb8cb700ba3bd42188549086615ac00a84d90a4a099404c84b4828b003c0878dad0c46065c65b8431086601742a484b50ad6005477a86571f8e136427c852502771a0c2a2410f821e066482e8edf027637dc020814503c6054c713838d0ffe201c3d287dd1dda05840ae8efd0846137400581311dea1a6c34a91390a66149442784e91dd6111424b854882a7003c0c184b4828b0b2c08741338cee12d2087c12901d2417476f820703c604a409d8df70082164465b810f1dfa01bc6a48153084613740a28ef50d2a05dc713838d0ffe201c3d287dd0266143c7e3870902623abc0d1815c826732dc0378d49046613a427b8eeb00c204ca0bbc695040e32dc02680e682a732dc0378d4903c614340a986dd09f613fc77a8eeb026e116c3ef41538466010465b81531dea19e475787ad09de0134713415389d208cc27b8eeb00c2116c21688610f4a) (ReplayFast.packedGroup 6 0x204000827d07f200ea037c00108be16e401b866300de178c24788d11012437c33e8c3c80a730ec02980cd21f6081433186bb1996085c7b8405387820fcc17788ad003703347ae86ba800b000c000827d003600140408063055d00160028053010602560438bc4811f04f40908be6810f04b410240838006001483680530106006c311806700020fd41f483f705522e1c5e38bb9174a2efc13987ff100a205c426808702420c445d98bc101560e6415c8ae5057a0b3433e83450c122c140b4907e810f006c5dc8bc7000a41b45df8003016e04f45da83dd0409020e5e882a91911014e0298109040a0012029c01b00060d84000827d07ea0fdc0418053010e1db434b830b002a007487882ae810f0fdc1f9805b1435014e001801b00a603341b08067045208bc1fb83f30332003c04581b704261a2c86a83f507e61db435e86211862300c0b38c928107006c00183610106021c04581b7065d022e0018f68810f0fdc1f9896481070d84000827d025a0aba02dc00f07ee0fcc097405386c20034058833080370014001806705460a840c190fb0212003c00d405180be00dc2c585b908be014200dd06d0b4e00041fa83f707e6006c0298c9518ca3224097876d065a0c7460c8c7303460cf41cc8a7c80a7000402f8037082209741fb83f30b1616e422f894501261edc3df863f098623442fc85e50ff61ba4353812f0736323200dc00107ea0fdc1f98bc7178a2efc097876d063a2f0419e8282800b000c114822f07ee0fcc002801b05460a840c190fb001e014c5e38bc5025e016c3b680cd065a084c04a8bb480b7014c0948bb280a7003c08480010b72019c2c583f3006e017c22f8ac301261efc46885e50dd204a4118401b800200142dc80670822006c058800d000e04f4021827302421ffc4018bf717d22f945fa88d70e761a2418786b1227d006e03380050b16000c1fa83f9007a006c64b8c31091e09cc26888030e9a235c09690fb0cc63d4c7ab8c5b220e324200dc067007a0334002858b003630f413988010f52014c22f845917a632b4041812d00e6097c023805a80a7019c002858b000216e4208825d007a09cc3ff880b10021ea404387fb01ea17942f18d7f0c221ba435386630106333c87d8053021235ca043cbb1000200142dc80670b160fd41f483f90bf20b0463386050c12182c65d808317a6117c0b181810bc61b340f0408380ce001409690fb0cc601a6100827f1959006e002806707ea0fe400d85f90c0217fc1608c611856134422c827f18bd006e033848f007a0334002858b045208bc03488d911b6219c4048667085609cc5dc812d0036084c04a8bfa80d3019c002858b091e0fd41f98a8b0c6500160018067192a332c10b859100d230ec0218f0d1006235c0028f9f0c5e33343318083025a43ea002cccb00ce1aec24780048107000c034800104fa0abc0338c3b07e600342478f710cc61c240a590fa80d3000c64a8229045e0fdc1f982a10306322487d800f02522fcc097876d065a084c04a8c1880b730f465d8c2103d6036a00dc459186a01cc023400d87960016090813c80070a9400181410435000e001808305560014033800d007a1c1c80c801b091e130c61e401b8dd230fc15990190b2a43543428c3909b6146a006c003054a001a001c005011609ac00183cb01620aac1984003855600342ce800300ce000413e82ad00f62f141c687ff100e202c433801b0e0e2cfc2fb85c5179628a419e8bc121aa29ec5e784dd1769014e2688b9f17a5006e43d851917a62f343098630801b0ab400282ab0006019c006848f09162f4c3798bcc801b09ac5eb8a9709b62f3c86a833080070aac03380010102166413e83f707e601ec001800d0b3a006c64587070bee1714656845b108e1aca00dc00d000209f4040807b0e0e07a4318400d80ce0004002826b071a201c433827d010201ec021800d1afe146422d90190d0a2cfc3748ecb196209fc65f400d800209f4040807b00ce166400684230d1e042425a400d800a09ac80c800104fa020403d80670af20fd41c688070f92000c1fc80f508b60034163801b015602b46338c5f00a6318200dc067071a201c3e4804301b2035a006c26b0672029483981e301123312001c00104fa020403d8067008609ac00283f507f2123c80d84d1100e2014401845b0f92210446b8003220e021c19c9019001a15e4084808d058e016c00d907300d2078c66240878b3a1c1c2fb82230b8a1ccc1878ca680d31dec11b90190ae62cfc2848457079d016e1fc83f5220e029405682c7192217e42bc81e91f3e29ec3748707028d003613583f507f2035c05282c70af207a438390188007406c40387c900ce123c268845b0c461664021821b0212003c0d98069000602f46308c5f03c60d5404340058116175403383f507f20f0402d8155054a0c5c04780430b320aac15680d51e1a188c3ff8807101620b43e4821b0212003c072848f09a201a406b80a5057e025c0068005177d0036247859900863c3440387c918ae0374212823d22810016000805f07ee0fcc19e90b1050a157c2b0864f1ee20bfc0068005067e02341b68a7e81cb0c5c033800107d20f2c5fb8bb317ca2f9c266819d17e22fb487b820f06a903762cc80431e1a201c24787c90ffe205c62b84b31f66212421240d580ce022c02d808f0106))) (q (q (ReplayFast.packedGroup 6 0xfe020803f0695049e5bd8ae081b3049c1ad84310ace10cc008845709fa2d3c25284a3015a0362093cf3d224e405c0318338817f14247e3404f817e013c7b2411181261a041b081110a2904961f287410cf6073a049c3e50a2a0d8435e8795022217cc380811b012618fa088c6bd0f2a1f9207fc3610bf503de1d3809081d3298c7f940e18ed61dd4049882e81bf2d147f98b168197127c2a4408f89f61432043cff3168901d6088852a80b70bbc066879b0cfa021c34082e901d2454405c905d03c6037c0cc850900b60bb41ca8059026601ec07080b5221e023c0c180750d7a1a4419783c101ee032c5cb86e3188e228407f40df85de021c82e80b904da19f417486810f36068433b818301c61dbc09280df0d6e027e04f85488197032c5858ff30f0e2b744738a38824b0bbc8a640f78d22198c1478b831fe62e6206fc1830d0219f43cd86bd05c2037c07b40e38aee025c20a82ae813f14d4396809f0a190386177841f01ca02e403d40878d021e6c1368087071601fc38840878ede1b64070406d80da129a01ac03519dd019e28384a500cd01d60d781b5010e068409f80e300ea0de2091c5490bba14da090c3ad0a55043e05380a500ad043633b80768217003c1c782f2810b021458a410787161c5a072c2e9044102ee5938a3f011a29da05ccf55017202ec07240f588be045206ec981165902be03187e4813f02bc07a8529088214942e8809e818f11f40c740c38186031a04fc80d01b9026e1248de0803f003c0d0809f0136007a081c08d048622cc45a87e10c8a06b410f806481fb071c00c401b8a921dfc00d40018002049a07ac00103b5039e000826481cb000440c40c78002031a070c00101f9037600081ee81b700042e940d9800207ca06bc00103f1035600082b4817b00041f540b780021b7205ac0010afd02c6000835e815f00042a540ad80021d42053c0010d91029600084f0812f0004381409580020a5a049c0010b7902460008582811f0004290408b8002112a043c0010b01020e000834680ef00042a24069800208e2006c2f50d4a05540064067846601da032c24320c9017e35e83950e9d016e0c48af720060f5c36d90030702017c02d831d05c1016e57b82910002016c28486db00be2bdc032834f0e0e1e6c00781a1060e1afc1b7818906ee185c034806680df093c412406783aa019a034c2271049019e253854880cb1b6c1c0805f20060c7c170405f95ee003c36f405ba0060c6436d8af70702003c17086de80a709145774051803202bc0704021832621e4010403d84762ea201dc3b10bbe05b200fc001049e049200dc133094d00364448336801719f40a14007802e1b6c4b08a9514820a4435f86b90fa1001604d81c08007026c04f864c8003000413e800500c6001c157909d0005001e8938002800b43a4001c0030036001c5e882a3000a04f40908bf2800b000c002801b000e2f441518c3b00ce03340058c190552322400686bb1996085c1b5866321f60cac3b6805a801b000c00d8007010e2f42005c0070006006c5e8808700ce00f406680070006001400d8bd1054630ec5d783c100021aec665821716ba333418c8c73026a0e3463790390ffe1e0c416832303ca32247d7833d121206fc17f82fb0c961a348714007800e0aa4006800b000e007c00d800500ce2ee45da8f5f17a6123c5ae832317ad003600383210009002e003801f003604f409082a91765001e00f8007011e007c0038c2f00362f1403380cd001624fc64584d120362a5c22c87ff190621ac0968073008e300426e8c8709ee09fc1a981bd1909002e003801b0129001e00f808b010e007c003800b001e022c002806721f6198c1fa83f9001a00ec2478611220e319c13888010f5201a201dc03d0cc600040538459036e00ec6108cad152e138403f8cce8077000401e80a708b2162c1fa83f920363dc40b5840b100617e42ff86e911ae0b04630855b18be02d413b87330d8500361e08c3d091e0242005c01f0006000413e82af010e019c00f8003000e0fdc1f98051001a002c033801f000e00f4000800300a2162c002832b06322fec616833d0076014c61a84590f6a28a2029c06700a6144201dc01f000a0c64616832b17f600042dc80670dd200ec22c8c350a1a014e27484f718721c6c349806503e10036033801f0006001c01e80010b7209f4157858b04e620043d485150dd21784096866321f5002e3b68642800f00042dc806701620034003813d008609cc09087ff17ee2f94405833d001501462478611187a09fc28a86e9041500ee2c58fb8803f006c002806705460a845e28327176a0004194831517ae2f04270846a803700140018067000200dc02f803b0542060c87d810900a6006c22f805101261edc3df880b10d2058c18a801e803743ec08482a10002322400d83271832372c03787bf18e621a418e8f45199901be15b83291999014e002803b030643ec00180670162014c0948bf280a70424150800100be00dc22f805101261edc3df880b10d2058c00fc00106520c9c029801f1919014e08686f5180100ee03380050006000401d80b1001a04f40908bf317ee2f9422f84c506422f9a01dc003016e000402f8067006e0204002827d00a6117c01d810901261efc43482af06420c8c7838bfb021a30fa01dc067000602dc002805300de) (ReplayFast.packedGroup 6 0x11405882b104d200a419a40878f2a1af400780990fc900ae08e802b0a9101a60068069115901ae0168b62805705c40aa80d702f20bac043853502220bbc00688f9005601aa043c0d702e2143427f820f002e023c131847d01b501d60b8811080d33e543158ff3163500ee08f8dc100762c5402fc66b0d5e047a02cc00f04ce29ba029c5dd018d00fe01f8dba808b1c8c3908156807b12d43ca86bd0d0202bc1ca812480530f940144033806636ca006c00d03c62d1402982eb168a2cbc0068b3b00b229cc0ad823b03c628ec0738551116222d43f586451f0a075a006c019001a2d2c0838059003204640888b4d095200345a5836114e60d8c5798025160a0f14043402587b225841818c4b05223c2c397829e801b00645a28045169a00345798025162e1e6417e402580b201145a681110bf5003601e8b4100b229cc0068b1704f20b146f988570fc220ec47e8024801b01640228b4d02221e2c5398247007a2d040be83e3022606ac0068092808b01645398ca9117621746f98b170e662cec022812c80a72c5c01e80531681016659d800f147600f45a084a900be00640b8824f168a092c0678b17203e17ec45988b506c222743228059169a14cc5a186f1042a2c14579818900d1016602f8019168a033c58b80df049e05c40078a3b078a2c1402c90c316960334565807515e6020440a40cf801e28ec5a28b3b1096011202fcb3b001e28ec5a2805f008a212c02fc03d16822d140f18b1700a7037c07d85fa807b2d14029805f0032033c07a8b170bf60d8401e8b4b15963ffc5798cd1160900f601e850914e503d6029803d109629ca067c053007a29cc37286d915e62d2c565884b162d017e029803d14e6212c58b805f0bf61b9436c8bdb15e5017e01e8a7300a6042c127817103162c5c4b887c700be2bcc5658b4a80a72cec5a68053019e0d8402980190f0a00f4539800f1476092c0c584a9131e262c5918557115e22d445d88450c8a21744468b1704ae1b4408d812b160a2bd45798b4b0d9a1aa47f3806905ca055456f889701e203d2067c019169a00f45398bd9162e2cec1c28785007a29cc0078a3b0496155c4578509108a2d2c5a8812b15e5014e01e8a73001e28ec125805306c217ec58b839306f62d2c5798b511675014e01e8a7302e2003c51d824b03163f3c0408f75003f22d4322811501de007a01ec05314762d1401e81731696091c591808d020641f40a88361116a2bcc32286b5022a03c456f4053819e0bac58b402586d205ec01284b100a6433c08b87f2819f2d1401e82cf169500f60cc803d168a033c1758b17023204441208b4d032a042458283c51fe504662fd8b44819f2c8c51d808d168a00f408c85fb050e2c5c0678b4c823328ec5a28b23048e00f40cc836102222d343c28f75116a19147178065162e03c472a8af30d6a2b7a083ce2f162d00f600c8107169a00f458b811915e60d8c4628b3a823304e45a58107169a006401e8b17111a21544698853108a216c3f785c3023104e60838b4d003200f458b8cc1167500f65a2803d167504b61758a3a825704ac7a4403d8032041c5a6823b0532056c45988b10fc21fac1e38b050032056c0838b4d047607b41e98af302f600f43c081a906c22d2c12c8a3b011a2c8a083c019025a04e458b838707c20386070810682732d1459d85fb1ffa0d841b18b0517c62bca096cb451696006459d815b090e22cc45888bb0fc21fac42e8df3162e04b4579837103da36545828a3b038a075c597412d86ce00f208cc019169a2c5c3c38119047e2c141f38719078e224c006873e82570bd418188931609046e4c7898b0da20f4c5824113907a419a07dca5f01f60462084c369022503ee58b80191646042411580fb14e60b14089c363169604e4579410997aa05bc25a40fb962e1e4c591822d03be2d0c7f085fb116622bc1b0889d114603ec5a08b3b03ea147410a843b08c62bcc6688775087a129c59b40fb86c22f8c57983650a122d2a034c1c10102000c08a80ef00d101165a6878504962cbc29f85350bce155c45988b51132191408d8a731c5e2d2c07d86a915e60f7c0f682fd160a1da43b387190e7a042402280cd02262f82084c24b021206840aa8175112e139424784b7210e14c40c6847d166d046e0b8824b0f0a155c45a864507be1d740668bfd022703c41728ade81cf04ac59740a98396256408f873901e2044c32288b510b214ac2398b148127432c7f18552800b061c002404385de024a01ac043006901ce17781a1012a10d2038c91d00db075403d404d89be0132023c93b1b7d00e602380390a2901260a6811a808f405c01c80d905d2427421984310a16080c31a8011002a159c149880d0cee1a0c2a480d5094d00e6874909d1e7a449c80b8433002200e43ce8951067100e63f2808901ca080a005c12d034200e40db8047055a0124036800b0c36039c25a400b80160ab401c812d008e068402490170d6e01cc03881cd055206dc01782f70f5610d41ab872701522b041848cfb034901ae0358b14807333540fb909d126e35ac01c8dba82770b9c5694135962e0bbc5184103820641f208dcb2f05de28d2083c6bd0236041a050c7750142129a036c07300d904ae069801881c319f425a800f0a2a03843ac80170ea61d3c20d8089099103863a2867b01c20242020c0430af9)) (q (ReplayFast.packedGroup 6 0x15c57c810e802310c4004c681004e00b42b4856b1dde009c340802d019a00442198681004e00b400182030b82123c33180711dc61a042478ed7082634fc03080310cfa00b40bf85d91c3a16bc72f825b203602ac3ff87a304c204dc004831f0dc500462b485670006080c2e086810cfa0044009827b090a0ba432b84a105261a0c406801f0b5e015c00d85ef012a011200fc56700220a4c40685a90b9e142a001c01f0ff2009c340867d0006427403540038a92128403482ed0076007c040829b00aa3fa405280bd029e000c0af4027804a00e403d800b02fe0bb41748b0d15ae009c03c827d0d0219f43318d0316521ca45cb85db0ca217fc63f819e804f0bb458682e90016009c01aca6f15ae2cb430c8078804f0bb458682e902fe002c013802f8cae1a0401c867d0cc61ca45cb802f02e200d431a84a712ba120407c402f80321fe41a8901b10062cb446b8fd90ab5009e340817f00f600e4014807d0ba2115c02186e5014e19f429f8a8901450006331807102fe1fe400f81e30e3a1a0433e905d0d222e5c3948027005a1a0c33b8895005e012c78686e3100e1f7400081a310fe058421180d51dc500060168d3f084616ec0008d4e80f700e403d400d81220f8400680ad0992022404883c11196031c028803d0e9202b404b80830db2003c03688ad007602c41a8400d8122191c3ba803d00320f8406283c10182061400685d5097e0db458a409187160382039c09100e5005e3ba801680e7025c039401b845a006a033c23300cd029e341810c80ef0aa40344045814e143a020c483022100fe1ba801c806b010401a803e800f001c0224049800e0122029c07700a500f6003803c818f01dc07b40bb800e02ea00dc0070035031600380fc8187001c06e400380ee000a060c077053902fe00381d8817b001c06140b9800e072a05ac007129102ce00389568163001c4a940af800e1a2a054c007038d028e03b80ec813f01dc1ac409d800e28fa04cc0071471024e0038a30811f001c517408b800e288a043c007148d02160038a5880f3001c51a4077800e0682038c00b001901b601d806c80a33c24028836105d2016c17680cd07120bbc054405180b2016c106820705de29d403840458396047c4ac88f903b202140598b2a803b062400f8a4480172c8400e800b07f601142fd401d85da2c2a005c2ed16160e2c33187db05da1a0403b805100b619dc00e800b12060f044a386bf00f220c46e0407980b61a0400583c1128e1e6c04f857680ef1af41c5801d8d021e6c3f2867d0e22198c3ed817f0daa119c3758d0705d2002c10180e303aa004400e8079086602fc52285af024610d2038c03d0a2901be45e809480bf001c25a40598552007a02ac2ef05d203f400c805500b22bac58685e9166101661778059147a2c64570879301e2028a02cc2ef0cc61e2c2ab88b50c8a0b5409a868b0bd1015651c8977162a2b743038b46803f00ec14d879f003e01a402c805512ed016601d879f0536007c0348b47162a1e341778a390cfa020484e805f1c4a06c407780f101722cb42da8add16fa09fc082401f80d20bbc01d801f0cc61e7c09a829b0bf60154345401f80761e7c00f806f05de0204174824b00b207ec2958365116a1034569406f80760a6c5b8850a803f00ec034879f0362092c040811f003e14aa034c03b0a2901260e5891b024e255c090805880771a04005d09d00160096331808105d20bb4024400b80d20bbc2a481b10a1206ec00584a1014a1524250849d011602f4091803d0bcd002e02d86e90cfa198c03582a300161bf401285b10b7216dc038829b0076391c2478d7880d30a8c3cd82ef0266068433e86b70fca02546db809e80bf2c5451c84191669016658c8a3d168e0724570404786060f6c19740458a16237c585804506c2247c02186e50d0619dc03b804706ba0162023c6770dca1a0c03b8043008e0166060872500a3239448140478dca127427b84a5008e3f5437f404780ee0314053404586c21d9448f404396e206540b8806e807716dc2dc8e42805705c43e0402985d2310a012c58d1155003e1ca90e9224e003c84e84331e7a004425a80e5055d005e3b484f90169001e0a0802905d6005c01288ef000e003c0c88b1505ce02ba012c017000e0114012800f032200ac2cf864b05ce2b8a015c0190792011a012c00f0322167c325813a800f0bbc006801700320094003862b12fd001e02c8017004a003c58d8b33059e43247f985fb07160f040288973000e0a544b0402585de434200bc0990076003c0218129002e00ac0e14017802e0f04175800f0076010c034401785d6003c01d804305de017c00b81a7048e155c45d885d05ce021c01283c10806024c12385571176217420188b111a60bbc047854e804b003c01d80430bce04a401589d4802f0b9c02f82eb162a0bac007803b0086091405783c1013a005c48d8025122502be177800d01d62b7204ec8ed1691024e5af8bc91729023e123859f0ec2192c6698b5a80bf0bac00782ef001a29ac53882e7049a2f24532403b85d60b9c177800d001e23e439c8dc100be091c5e4803b00521c4c315892c80bf0bbc006864b001e23e458a824500be367401490d0810f04a4128802b218501a61778068805300a4043404585de0032014c6bd0f2a1c3c04e80910e02003c15285ed0be6) (ReplayFast.packedGroup 5 0x2f854905d20bb400580030012000458d8ad301262c5400680f116320a2400280b48003000c0078b490002006400582ed001a001602c80050222001a002c05105d21a0c1c48171049e00744a38203000a1d2420a400f8022000400185fb1fe6407c45d885d001e014402d87f9010a37cc1b2808b007e021a007c3c10006006404e8059001d004624d8001003201643c9800300160ba4176801115c603c42fd8361039202ec5f080cd128d0046028803d001e001c1c48946801f0d8403a804080030024001800b05d205fc33b82ed0002078c054800f0f263fcc2fd855707820f0c1b088b1116a2204322801101a6206c5fe82d5122e1bec5718a6515a203bc040845f02aa003406884931faa011c23180a10dfd004604e808f012202bc0b28536801f02640018b49001a003c3c68b46801f0bb400681e301860ba40078b6115ba03c404d853702ca25da007c1e301860bb4054834c80132cb41768b0d00062ccc07f800f05da0ba40058009004a2c340bf8677040600bc0ea80290dca0344074400f85da0ba40058009004a2c340bf8389003a080c621802e801300d4586400380160ba41768003161a00d41c48003004a0bb4586800b05d205fc101802f0052007400c8fd91659000e399800300b214fa001cabb0e660024007800300560e24007400382fe19dc02d8509072a01b429a853f020205c40018057013d003e004873300161a04174867705da19f403b80110782004c010800f012a14fc03785350a1a2434131401380220ba403b80090e66002c340868305da19f424e800f00b6032405f807f06c2341c036400f800e144c02480b3025e023460388f280132aec02c80090782405c008800f07121f02008c00b05d20bb405c801115a6024c58a897514d500463c38ff30806026456e8a7110b603c43e9806480132aec80b805920ba19dc10485010006036425380231391000e1c48a448003018c340867d0cc6000c10180710012000475b8d531b66014482e8ee50e5200dc03e85d108ae0a9c5a784fd00ce3c0405b807f043a14ec7828dfd0a2e068c02640018012198c03880030406009c340802d0022170400083508023002401386810cfa013c01940098d02000c33e8009004e198c03880cd00221a0433e8431086601742b580151e02136400b8525014d0046035827f0e5100260bf8681004e00b433180030406170400480111e3615242478ed7082634fc03080310196387434185d92036397c3ff86011d1a03cc098873301aa14d42ee852900a601cc285401180061a04013802d019a004c00880cb0a9217bc250808302fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29275 : (runProg 6 (evenMask 217) (s29275,get4 s29275 0) p29275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 34] [30] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 51] [30] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h84 h86 h88 h90 h100 h102 h104 h106 h108 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u108 (R u104 Z2491 104) 108) 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29275 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z708,Z4676,Z708,Z708⟩,⟨Z1629,Z6122,Z1629,Z1629⟩,⟨(R u49 Z2707 49),Z7172,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z141,Z3672,Z141,Z141⟩,⟨Z935,(R Z4981 u100 100),Z935,Z935⟩,⟨(R Z1918 u102 102),Z6455,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7604,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3863,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),(R (R Z5357 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2225 108),Z6754,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3105 108),Z7840,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4292 u22 22) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1430,Z5661,Z1430,Z1430⟩,⟨(R u113 Z2538 113),Z6945,(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3265 63)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3525,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z741 15),Z4749,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,Z6162,Z1712,Z1712⟩,⟨Z2750,Z7257,Z2750,Z2750⟩⟩,⟨⟨(R u84 Z184 84),Z3724,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5076 u22 22) u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 Z2007 104),Z6558,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2958 113),Z7649,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z3911 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u90 Z1326 90),(R (R (R (R Z5378 u22 22) u86 86) u100 100) u112 112),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2319 u46 46),Z6820,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u127 Z3151 127)⟩,⟨⟨Z577,(R Z4336 u102 102),Z577,Z577⟩,⟨Z1464,(R (R Z5849 u106 106) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2571 113),Z6993,(R u113 Z2571 113),(R u113 Z2571 113)⟩,(R Z3316 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z762 15),Z4827,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1774,Z6234,Z1774,Z1774⟩,⟨(R (R Z2803 u86 86) u102 102),Z7351,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3769,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),(R Z5120 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2090,Z6627,Z2090,Z2090⟩,⟨(R u90 Z3009 90),Z7694,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4074,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1349,(R (R Z5405 u22 22) u86 86),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6846,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R Z3201 u46 46)⟩,⟨⟨Z612,Z4468,Z612,Z612⟩,⟨Z1500,Z5978,Z1500,Z1500⟩,⟨(R u113 Z2621 113),Z7050,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3370⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4917 u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1839 u40 40) u44 44),Z6318,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2855,Z7451,Z2855,Z2855⟩⟩,⟨⟨Z284,Z3827,Z284,Z284⟩,⟨Z1168,(R (R Z5325 u22 22) u86 86),Z1168,Z1168⟩,⟨Z2156,Z6723,Z2156,Z2156⟩,⟨(R u127 Z3061 127),Z7747,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4263 u22 22) u86 86),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1394,Z5587,Z1394,Z1394⟩,⟨(R u49 Z2515 49),Z6892,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3238 63)⟩,⟨⟨Z669,(R (R Z4593 u102 102) u106 106),Z669,Z669⟩,⟨(R u90 Z1539 90),Z6038,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2669 u20 20),Z7116,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3496,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u110 Z713 110),(R Z4696 u112 112),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u88 Z1646 88),Z6134,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2718 49),Z7219,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z152,Z3684,Z152,Z152⟩,⟨(R Z940 u20 20),Z4988,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1930,Z6482,Z1930,Z1930⟩,⟨(R u49 Z2921 49),Z7611,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z3873,Z353,Z353⟩,⟨(R u90 Z1268 90),(R (R Z5362 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 Z2278 108),Z6763,(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u108 Z3113 108)⟩,⟨⟨(R u79 Z544 79),(R (R (R Z4300 u22 22) u86 86) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5716 u100 100),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u49 Z2543 49),Z6970,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z745 79),Z4757,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1733,Z6170,Z1733,Z1733⟩,⟨Z2761,Z7270,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z199 1),Z3739,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5080 u22 22) u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2066 104),Z6578,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2977,Z7657,Z2977,Z2977⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z3988 u22 22) u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u90 Z1332 90),(R (R (R Z5382 u22 22) u86 86) u102 102),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u110 Z2329 110),Z6827,(R u110 Z2329 110),(R u110 Z2329 110)⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z587 u44 44),Z4352,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1478,Z5887,Z1478,Z1478⟩,⟨(R u113 Z2575 113),Z7008,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3595,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z766 15),Z4838,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1789,Z6254,Z1789,Z1789⟩,⟨(R u63 Z2814 63),Z7374,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R Z5141 u106 106),Z1129,Z1129⟩,⟨Z2104,Z6670,Z2104,Z2104⟩,⟨(R u63 Z3023 63),Z7709,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4112,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,(R (R (R Z5414 u22 22) u86 86) u112 112),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6860,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u110 Z3213 110)⟩,⟨⟨(R u15 Z630 15),(R Z4500 u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1516,Z5990,Z1516,Z1516⟩,⟨(R u113 Z2632 113),Z7066,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4940 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1875,Z6346,Z1875,Z1875⟩,⟨(R Z2880 u40 40),Z7568,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3831,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5342 u22 22) u86 86) u100 100),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2189,Z6731,Z2189,Z2189⟩,⟨Z3071,Z7768,Z3071,Z3071⟩⟩,⟨⟨Z486,(R (R Z4268 u22 22) u86 86),Z486,Z486⟩,⟨Z1413,Z5597,Z1413,Z1413⟩,⟨(R u113 Z2526 113),Z6900,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3249 127)⟩,⟨⟨Z682,(R (R Z4608 u102 102) u112 112),Z682,Z682⟩,⟨Z1553,Z6058,Z1553,Z1553⟩,⟨Z2678,Z7126,Z2678,Z2678⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u110 Z717 110),(R Z4716 u112 112),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6139,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),Z7228,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z163,Z3703,Z163,Z163⟩,⟨(R u84 Z952 84),(R Z5005 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6502,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u49 Z2930 49),Z7632,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3879,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1317 90),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),Z6790,(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,Z3119⟩,⟨⟨(R u79 Z555 79),(R (R Z4304 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u84 Z1438 84),(R Z5747 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2547 49),Z6974,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3557,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z750 79),(R (R Z4788 u22 22) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6190,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R Z2777 u22 22),Z7292,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z207 1),Z3759,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1023,(R (R Z5085 u22 22) u86 86),Z1023,Z1023⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6598,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R Z2989 u26 26),Z7665,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z406,(R Z4016 u102 102),Z406,Z406⟩,⟨(R u90 Z1336 90),(R (R (R Z5388 u22 22) u86 86) u102 102),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2347,Z6831,Z2347,Z2347⟩,(R u127 Z3166 127)⟩,⟨⟨(R u108 Z600 108),Z4422,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1491,Z5947,Z1491,Z1491⟩,⟨Z2594,Z7024,Z2594,Z2594⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u79 Z786 79),Z4857,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1812 u100 100),Z6282,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2826 63),Z7423,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z256,Z3800,Z256,Z256⟩,⟨(R Z1150 u24 24),(R (R Z5315 u22 22) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2109,Z6712,Z2109,Z2109⟩,⟨(R u63 Z3036 63),Z7731,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4128 u22 22) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1381,Z5431,Z1381,Z1381⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6873,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,(R u110 Z3219 110)⟩,⟨⟨(R u79 Z646 79),(R Z4527 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6018,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2636 113),Z7099,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z4948 u22 22) u86 86) u112 112),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1886,Z6414,Z1886,Z1886⟩,⟨(R (R Z2885 u24 24) u40 40),Z7588,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3845,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1228 88),(R (R (R Z5348 u22 22) u86 86) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2211 u44 44),Z6738,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3082,Z7795,Z3082,Z3082⟩⟩,⟨⟨(R u90 Z497 90),(R (R (R Z4274 u22 22) u86 86) u100 100),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1421 90),Z5606,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2530 113),Z6915,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z694 u46 46),Z4628,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6078,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2686 84),Z7142,(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z728 15),(R (R Z4735 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6158,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2739 113),Z7248,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z172,Z3710,Z172,Z172⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5027 u102 102),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2001 u40 40),Z6530,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),Z7641,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z380,Z3883,Z380,Z380⟩,⟨(R u90 Z1321 90),(R (R Z5371 u22 22) u86 86),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2312,Z6812,Z2312,Z2312⟩,(R u63 Z3128 63)⟩,⟨⟨Z565,(R (R Z4310 u22 22) u86 86),Z565,Z565⟩,⟨Z1452,(R (R (R Z5757 u100 100) u102 102) u112 112),Z1452,Z1452⟩,⟨(R u49 Z2551 49),Z6982,(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3572,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z757 79),(R (R (R Z4795 u22 22) u86 86) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6210,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2790,Z7333,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1044 u22 22),Z5115,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2084,Z6619,Z2084,Z2084⟩,⟨(R u90 Z2995 90),Z7686,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z420 1),Z4048,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1340 90),(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R u110 (R Z2397 u106 106) 110) u112 112),Z6838,(R (R u110 (R Z2397 u106 106) 110) u112 112),(R (R u110 (R Z2397 u106 106) 110) u112 112)⟩,Z3192⟩,⟨⟨(R u108 Z607 108),(R Z4444 u106 106),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1495,Z5962,Z1495,Z1495⟩,⟨(R u49 Z2598 49),Z7040,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3352⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,⟨(R u79 Z792 79),Z4903,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1821,Z6302,Z1821,Z1821⟩,⟨(R u127 Z2841 127),Z7441,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z271 u22 22),Z3816,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u88 Z1156 88),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2134 u106 106),Z6719,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3050 127),Z7739,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z466,(R (R Z4254 u22 22) u86 86),Z466,Z466⟩,⟨Z1389,(R Z5447 u106 106),Z1389,Z1389⟩,⟨(R u49 Z2509 49),Z6884,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u110 Z3223 110)⟩,⟨⟨(R u79 Z657 79),(R Z4578 u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1532 90),Z6027,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2653,Z7106,Z2653,Z2653⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 (R u84 Z905 84) 90),Z4953,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨Z1897,Z6446,Z1897,Z1897⟩,⟨(R u104 Z2897 104),Z7595,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1248,(R (R Z5352 u22 22) u86 86),Z1248,Z1248⟩,⟨(R u108 Z2218 108),Z6745,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3094 u44 44),Z7807,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z512,(R (R Z4284 u22 22) u86 86),Z512,Z512⟩,⟨(R u84 Z1425 84),(R Z5636 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2534 113),Z6923,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u110 Z704 110),Z4648,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6100,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,Z7150,Z2700,Z2700⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u110 Z710 110),(R Z4680 u112 112),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1630 u24 24),Z6126,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2712 49),Z7177,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z146,Z3675,Z146,Z146⟩,⟨Z936,(R Z4982 u102 102),Z936,Z936⟩,⟨(R Z1919 u102 102),Z6458,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7606,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3864,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1262 90),(R (R (R Z5359 u22 22) u86 86) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2229,Z6755,Z2229,Z2229⟩,⟨(R u108 Z3107 108),Z7842,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4294 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z5708 u100 100) u102 102),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u113 Z2540 113),Z6960,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3266 63)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z742 79),Z4750,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1723,Z6163,Z1723,Z1723⟩,⟨Z2753,Z7262,Z2753,Z2753⟩⟩,⟨⟨(R Z189 u100 100),Z3733,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5077 u22 22) u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2009 104),Z6562,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2961,Z7650,Z2961,Z2961⟩⟩,⟨⟨(R u104 Z392 104),Z3922,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1327 90),(R (R (R Z5379 u22 22) u86 86) u100 100),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u110 Z2326 110),Z6821,(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R u127 Z3152 127)⟩,⟨⟨Z579,Z4340,Z579,Z579⟩,⟨Z1465,(R Z5869 u112 112),Z1465,Z1465⟩,⟨(R u113 Z2572 113),Z6998,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3587,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z763 15),(R Z4831 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1786,Z6242,Z1786,Z1786⟩,⟨(R (R Z2804 u86 86) u102 102),Z7353,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3771,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1072 u86 86),(R Z5123 u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2093,Z6628,Z2093,Z2093⟩,⟨(R Z3012 u106 106),Z7695,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4086 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R (R Z5409 u22 22) u86 86),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6847,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u110 Z3209 110)⟩,⟨⟨Z618,Z4470,Z618,Z618⟩,⟨Z1503,Z5979,Z1503,Z1503⟩,⟨(R u113 Z2622 113),Z7051,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4918,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,Z6326,Z1871,Z1871⟩,⟨Z2859,Z7458,Z2859,Z2859⟩⟩,⟨⟨(R Z294 u86 86),Z3828,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1181,(R (R Z5326 u22 22) u86 86),Z1181,Z1181⟩,⟨(R (R Z2158 u44 44) u46 46),Z6728,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u127 Z3062 127),Z7756,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4264 u22 22) u86 86),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1400,(R Z5589 u102 102),Z1400,Z1400⟩,⟨(R u49 Z2518 49),Z6893,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3241 63)⟩,⟨⟨Z671,(R (R Z4596 u102 102) u106 106),Z671,Z671⟩,⟨Z1542,Z6042,Z1542,Z1542⟩,⟨(R Z2670 u20 20),Z7117,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z714,Z4700,Z714,Z714⟩,⟨(R u88 Z1647 88),Z6135,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2719 49),Z7221,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z154,Z3686,Z154,Z154⟩,⟨(R Z941 u20 20),Z4991,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1931,Z6486,Z1931,Z1931⟩,⟨(R u49 Z2926 49),Z7620,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z354,Z3874,Z354,Z354⟩,⟨Z1287,(R (R (R Z5363 u22 22) u86 86) u100 100),Z1287,Z1287⟩,⟨(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),Z6782,(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u79 Z545 79),(R (R Z4301 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5723 u102 102),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u49 Z2544 49),Z6971,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z747 79),Z4767,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1735,Z6174,Z1735,Z1735⟩,⟨Z2767,Z7271,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z200 1),Z3741,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),Z6590,(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,⟨Z2986,Z7658,Z2986,Z2986⟩⟩,⟨⟨(R u104 Z397 104),Z3992,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1333 90),(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u110 Z2330 110),Z6828,(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z588 u44 44),(R Z4356 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1481,Z5891,Z1481,Z1481⟩,⟨(R u113 Z2576 113),Z7010,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3601,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z767 15),(R Z4845 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1791,Z6258,Z1791,Z1791⟩,⟨(R u63 Z2815 63),Z7396,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z244,Z3794,Z244,Z244⟩,⟨Z1141,(R Z5144 u112 112),Z1141,Z1141⟩,⟨Z2105,Z6702,Z2105,Z2105⟩,⟨(R u63 Z3024 63),Z7711,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4125 u22 22) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,(R (R Z5415 u22 22) u86 86),Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6861,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u110 Z3215 110)⟩,⟨⟨(R u15 Z634 15),Z4504,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5994,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2633 113),Z7080,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z864,(R (R Z4941 u22 22) u86 86),Z864,Z864⟩,⟨Z1879,Z6406,Z1879,Z1879⟩,⟨(R (R Z2882 u24 24) u40 40),Z7577,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3832,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5343 u22 22) u86 86) u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2203,Z6735,Z2203,Z2203⟩,⟨Z3073,Z7773,Z3073,Z3073⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4270 u22 22) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5598 u100 100),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2527 113),Z6907,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3250 127)⟩,⟨⟨Z688,(R Z4612 u102 102),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6062,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2680 84),Z7128,(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z718,(R Z4720 u112 112),Z718,Z718⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6140,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),Z7229,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3704,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z969,(R Z5008 u112 112),Z969,Z969⟩,⟨(R (R Z1946 u40 40) u46 46),Z6510,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u49 Z2932 49),Z7633,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3880,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1318 90),(R (R Z5367 u22 22) u86 86),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6807,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,Z3124⟩,⟨⟨(R u79 Z556 79),(R (R Z4306 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1439,Z5750,Z1439,Z1439⟩,⟨(R u49 Z2548 49),Z6979,(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z751 79),(R (R (R Z4789 u22 22) u86 86) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6194,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R Z2778 u22 22),Z7322,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z211 1),Z3760,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1037,(R (R Z5086 u22 22) u86 86),Z1037,Z1037⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z6599,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R Z2990 u26 26),Z7675,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z411 1),Z4020,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1337 90),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u110 Z2384 110),Z6833,(R u110 Z2384 110),(R u110 Z2384 110)⟩,Z3177⟩,⟨⟨(R u108 Z601 108),(R Z4432 u100 100),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1492,Z5954,Z1492,Z1492⟩,⟨(R u49 Z2595 49),Z7034,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z787 79),Z4858,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1813 u100 100),Z6286,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2834 127),Z7424,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z262,Z3809,Z262,Z262⟩,⟨(R Z1151 u24 24),(R (R Z5316 u22 22) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2130 u106 106),Z6713,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3037 63),Z7733,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4172,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1382,Z5432,Z1382,Z1382⟩,⟨(R (R Z2477 u44 44) u46 46),Z6881,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,(R u110 Z3220 110)⟩,⟨⟨(R u79 Z647 79),(R (R Z4553 u100 100) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1527 90),Z6022,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2645,Z7101,Z2645,Z2645⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4949 u22 22) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1887,Z6438,Z1887,Z1887⟩,⟨(R u104 Z2891 104),Z7589,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z309 15),Z3847,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5349 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2212 u44 44),Z6739,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3084,Z7796,Z3084,Z3084⟩⟩,⟨⟨(R u90 Z499 90),(R (R (R Z4276 u22 22) u86 86) u100 100),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5607,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2531 113),Z6916,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z695 u46 46),Z4632,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6090,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u84 Z2688 84),Z7143,(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3521,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z731 15),Z4738,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6159,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),Z7249,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u84 Z175 84),Z3718,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5041 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2002 u40 40),Z6534,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2953 113),Z7643,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3885,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1322 90),(R (R Z5372 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2313,Z6817,Z2313,Z2313⟩,(R u63 Z3137 63)⟩,⟨⟨Z567,(R (R Z4312 u22 22) u86 86),Z567,Z567⟩,⟨Z1453,(R (R (R Z5770 u100 100) u106 106) u112 112),Z1453,Z1453⟩,⟨(R u113 Z2568 113),Z6989,(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z759 15),(R (R Z4796 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,Z6222,Z1765,Z1765⟩,⟨(R Z2800 u102 102),Z7334,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3764,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1046 u22 22),Z5116,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2086,Z6622,Z2086,Z2086⟩,⟨Z3002,Z7688,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4058 u22 22) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1341,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1341,Z1341⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),Z6840,(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,Z3195⟩,⟨⟨(R u108 Z609 108),Z4452,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1496,Z5966,Z1496,Z1496⟩,⟨(R u49 Z2607 49),Z7043,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4905 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1822,Z6306,Z1822,Z1822⟩,⟨(R u127 Z2846 127),Z7444,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3817,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u88 Z1159 88),(R (R Z5321 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2144,Z6720,Z2144,Z2144⟩,⟨(R u127 Z3051 127),Z7740,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z472,(R (R Z4255 u22 22) u86 86),Z472,Z472⟩,⟨Z1390,(R Z5455 u102 102),Z1390,Z1390⟩,⟨(R u49 Z2510 49),Z6889,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3225⟩,⟨⟨(R u79 Z658 79),(R Z4580 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1533 90),Z6028,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2655,Z7108,Z2655,Z2655⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z906 84),Z4955,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1911,Z6447,Z1911,Z1911⟩,⟨(R u88 Z2898 88),Z7596,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3858,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1256 u26 26),(R (R (R Z5353 u22 22) u86 86) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2219 108),Z6746,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3096 u44 44),Z7815,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1426,(R Z5637 u106 106),Z1426,Z1426⟩,⟨(R u113 Z2535 113),Z6936,(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3261 127)⟩,⟨⟨Z705,(R (R Z4660 u106 106) u112 112),Z705,Z705⟩,⟨Z1606,Z6102,Z1606,Z1606⟩,⟨(R u49 Z2701 49),Z7151,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3493,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z711,Z4684,Z711,Z711⟩,⟨(R Z1631 u24 24),Z6130,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2713 49),Z7216,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z148,Z3680,Z148,Z148⟩,⟨(R Z938 u20 20),(R Z4984 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1920 u102 102),Z6462,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,Z7609,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z3866,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1264 90),(R (R Z5360 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2235,Z6756,Z2235,Z2235⟩,⟨(R u108 Z3109 108),Z7852,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4296 u22 22) u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1432 90),(R (R Z5710 u100 100) u106 106),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2541,Z6961,Z2541,Z2541⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z743 79),(R (R Z4752 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1729,Z6164,Z1729,Z1729⟩,⟨Z2755,Z7264,Z2755,Z2755⟩⟩,⟨⟨Z194,Z3735,Z194,Z194⟩,⟨(R u88 (R u84 Z1009 84) 88),(R (R (R Z5078 u22 22) u86 86) u100 100),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2010 104),Z6566,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2965,Z7651,Z2965,Z2965⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z3986 u22 22) u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 Z1330 90),(R (R (R Z5380 u22 22) u86 86) u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u110 Z2327 110),Z6823,(R u110 Z2327 110),(R u110 Z2327 110)⟩,(R u127 Z3153 127)⟩,⟨⟨Z582,(R Z4344 u106 106),Z582,Z582⟩,⟨Z1470,Z5875,Z1470,Z1470⟩,⟨(R u113 Z2573 113),Z7000,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z764 15),Z4836,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1787,Z6246,Z1787,Z1787⟩,⟨(R (R Z2805 u86 86) u102 102),Z7359,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3773,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),Z5125,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2099,Z6662,Z2099,Z2099⟩,⟨Z3018,Z7702,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),(R Z4088 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,(R (R (R Z5412 u22 22) u86 86) u112 112),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6854,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u110 Z3211 110)⟩,⟨⟨(R u15 Z621 15),(R Z4486 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1504,Z5982,Z1504,Z1504⟩,⟨(R u113 Z2623 113),Z7052,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4937 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,Z6338,Z1873,Z1873⟩,⟨Z2860,Z7487,Z2860,Z2860⟩⟩,⟨⟨(R Z295 u102 102),Z3829,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5340 u22 22) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6729,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u127 Z3063 127),Z7766,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4266 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1401,(R Z5591 u106 106),Z1401,Z1401⟩,⟨(R u49 Z2524 49),Z6898,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3247 63)⟩,⟨⟨Z676,(R Z4600 u102 102),Z676,Z676⟩,⟨(R u90 Z1545 90),Z6050,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R Z2671 u20 20),Z7118,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u110 Z715 110),Z4708,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1655,Z6137,Z1655,Z1655⟩,⟨Z2724,Z7226,Z2724,Z2724⟩⟩,⟨⟨Z159,Z3688,Z159,Z159⟩,⟨(R u84 Z948 84),Z5000,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1934,Z6490,Z1934,Z1934⟩,⟨(R u49 Z2927 49),Z7622,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z364,Z3875,Z364,Z364⟩,⟨(R u90 Z1315 90),(R (R (R Z5364 u22 22) u86 86) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R u108 (R (R Z2290 u100 100) u106 106) 108) u112 112),Z6783,(R (R u108 (R (R Z2290 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2290 u100 100) u106 106) 108) u112 112)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u79 Z550 79),(R (R Z4302 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1436 90),(R Z5736 u106 106),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2545 49),Z6972,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z748 79),(R (R Z4786 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1736,Z6182,Z1736,Z1736⟩,⟨(R Z2775 u22 22),Z7290,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3756,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5082 u22 22) u86 86),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),Z6594,(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,⟨(R Z2987 u26 26),Z7659,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4000,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u90 Z1334 90),(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u110 Z2331 110),Z6829,(R u110 Z2331 110),(R u110 Z2331 110)⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z590 u44 44),Z4360,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1482,Z5915,Z1482,Z1482⟩,⟨(R u113 Z2577 113),Z7013,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u15 Z768 15),Z4848,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1808,Z6262,Z1808,Z1808⟩,⟨(R u63 Z2820 63),Z7413,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z247,Z3795,Z247,Z247⟩,⟨Z1142,Z5146,Z1142,Z1142⟩,⟨Z2107,Z6706,Z2107,Z2107⟩,⟨(R u63 Z3025 63),Z7720,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4126 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1367,(R (R Z5416 u22 22) u86 86),Z1367,Z1367⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6862,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u110 Z3217 110)⟩,⟨⟨Z643,Z4506,Z643,Z643⟩,⟨(R (R Z1522 u22 22) u26 26),Z5998,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2634 113),Z7097,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z4942 u22 22) u86 86) u100 100),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1880,Z6410,Z1880,Z1880⟩,⟨(R (R Z2883 u24 24) u40 40),Z7578,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3842,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2204,Z6736,Z2204,Z2204⟩,⟨Z3075,Z7775,Z3075,Z3075⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4271 u22 22) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5599 u102 102),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2528 113),Z6909,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3252 127)⟩,⟨⟨Z692,(R Z4620 u102 102),Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6066,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u84 Z2682 84),Z7134,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z726 15),Z4724,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6146,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),Z7230,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3706,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z997 84) 88),Z5010,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6522,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u113 Z2946 113),Z7635,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3881,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1319 90),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R u108 (R (R Z2294 u100 100) u106 106) 108) u112 112),Z6808,(R (R u108 (R (R Z2294 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2294 u100 100) u106 106) 108) u112 112)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z557 79),(R (R Z4307 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1440 84),Z5751,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2549 49),Z6980,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z752 79),(R (R (R Z4790 u22 22) u86 86) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6198,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2779 u22 22),Z7331,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3761,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1038,(R (R Z5087 u22 22) u86 86),Z1038,Z1038⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),Z6617,(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,⟨(R Z2991 u26 26),Z7677,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4036 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1338 90),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R u110 (R (R Z2395 u102 102) u106 106) 110) u112 112),Z6836,(R (R u110 (R (R Z2395 u102 102) u106 106) 110) u112 112),(R (R u110 (R (R Z2395 u102 102) u106 106) 110) u112 112)⟩,Z3182⟩,⟨⟨(R u108 Z604 108),(R Z4436 u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1493,Z5958,Z1493,Z1493⟩,⟨(R u49 Z2596 49),Z7035,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u79 Z789 79),(R Z4888 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1814 u100 100),Z6290,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2837 127),Z7426,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3810,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1153 u24 24),(R (R (R Z5317 u22 22) u86 86) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),Z6714,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3045 127),Z7735,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,(R Z4176 u112 112),Z459,Z459⟩,⟨Z1387,(R Z5436 u106 106),Z1387,Z1387⟩,⟨(R (R Z2478 u40 40) u46 46),Z6882,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3221⟩,⟨⟨(R u79 Z648 79),(R (R Z4561 u100 100) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1529,Z6025,Z1529,Z1529⟩,⟨Z2647,Z7104,Z2647,Z2647⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4950 u22 22) u86 86),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1894,Z6442,Z1894,Z1894⟩,⟨(R u88 Z2892 88),Z7591,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z314 15),Z3848,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1235,(R (R Z5350 u22 22) u86 86),Z1235,Z1235⟩,⟨(R Z2214 u44 44),Z6740,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3086,Z7805,Z3086,Z3086⟩⟩,⟨⟨(R u90 Z502 90),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1423 90),(R Z5615 u100 100),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2532 113),Z6920,(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z696 u46 46),(R Z4636 u112 112),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6094,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2691 84),Z7144,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z732 15),Z4740,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6160,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z7254,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z178,Z3719,Z178,Z178⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5073 u22 22) u86 86),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2004 104),Z6538,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2955 113),Z7644,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3886,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u90 Z1323 90),(R (R (R (R Z5373 u22 22) u86 86) u100 100) u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2317 u46 46),Z6818,(R Z2317 u46 46),(R Z2317 u46 46)⟩,(R u63 Z3139 63)⟩,⟨⟨Z573,Z4320,Z573,Z573⟩,⟨Z1454,(R (R Z5785 u100 100) u112 112),Z1454,Z1454⟩,⟨(R u113 Z2569 113),Z6991,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z760 15),(R (R Z4797 u22 22) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1770,Z6226,Z1770,Z1770⟩,⟨(R Z2801 u86 86),Z7340,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1048 u22 22),(R Z5117 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2087,Z6625,Z2087,Z2087⟩,⟨(R u90 Z3004 90),Z7689,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4059 u22 22) u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1343,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1343,Z1343⟩,⟨(R u110 (R (R Z2399 u102 102) u106 106) 110),Z6842,(R u110 (R (R Z2399 u102 102) u106 106) 110),(R u110 (R (R Z2399 u102 102) u106 106) 110)⟩,(R Z3198 u46 46)⟩,⟨⟨(R u108 Z610 108),(R Z4456 u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1497,Z5967,Z1497,Z1497⟩,⟨(R u49 Z2609 49),Z7044,(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3619,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4910,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1828,Z6310,Z1828,Z1828⟩,⟨(R u127 Z2849 127),Z7445,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z273 u22 22),Z3823,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u88 Z1161 88),(R (R (R Z5323 u22 22) u86 86) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2145,Z6721,Z2145,Z2145⟩,⟨(R u127 Z3056 127),Z7742,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4256 u22 22) u86 86),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1392,(R Z5457 u106 106),Z1392,Z1392⟩,⟨(R u49 Z2511 49),Z6890,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z659 79),(R Z4588 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,Z6030,Z1536,Z1536⟩,⟨Z2659,Z7110,Z2659,Z2659⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3668,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z917,Z4979,Z917,Z917⟩,⟨Z1912,Z6450,Z1912,Z1912⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7597,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z331 79),Z3860,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1257 u26 26),(R (R (R Z5354 u22 22) u86 86) u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2223 108),Z6747,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3099,Z7816,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1428 84),(R Z5656 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2536 113),Z6937,(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u110 Z706 110),(R Z4664 u106 106),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1625,Z6106,Z1625,Z1625⟩,⟨(R u49 Z2705 49),Z7170,(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3495,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u110 Z712 110),Z4692,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u88 Z1643 88),Z6133,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2717 49),Z7217,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z150,Z3683,Z150,Z150⟩,⟨(R Z939 u20 20),(R Z4987 u112 112),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R Z1922 u102 102),Z6470,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2920 49),Z7610,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z3868,Z349,Z349⟩,⟨(R u90 Z1265 90),(R (R Z5361 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2241,Z6761,Z2241,Z2241⟩,(R u108 Z3111 108)⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4298 u22 22) u86 86) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1433 90),(R Z5715 u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2542 49),Z6963,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z744 79),Z4756,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1730,Z6166,Z1730,Z1730⟩,⟨Z2756,Z7269,Z2756,Z2756⟩⟩,⟨⟨(R u1 Z195 1),Z3738,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1012 84),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2029,Z6570,Z2029,Z2029⟩,⟨Z2968,Z7654,Z2968,Z2968⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z3987 u22 22) u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1331 90),(R (R (R Z5381 u22 22) u86 86) u100 100),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u110 Z2328 110),Z6826,(R u110 Z2328 110),(R u110 Z2328 110)⟩,(R u127 Z3154 127)⟩,⟨⟨Z586,Z4348,Z586,Z586⟩,⟨Z1471,Z5879,Z1471,Z1471⟩,⟨(R u113 Z2574 113),Z7006,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z765 15),Z4837,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1788,Z6250,Z1788,Z1788⟩,⟨Z2806,Z7368,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z238 65),Z3774,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1075,(R Z5131 u106 106),Z1075,Z1075⟩,⟨Z2102,Z6666,Z2102,Z2102⟩,⟨(R u63 Z3019 63),Z7704,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4108 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1363,(R (R (R Z5413 u22 22) u86 86) u112 112),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6855,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3212⟩,⟨⟨(R u15 Z622 15),Z4490,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1510,Z5986,Z1510,Z1510⟩,⟨(R u113 Z2624 113),Z7065,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4939 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1874,Z6342,Z1874,Z1874⟩,⟨Z2870,Z7567,Z2870,Z2870⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3830,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5341 u22 22) u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6730,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3068,Z7767,Z3068,Z3068⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4267 u22 22) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1404,Z5596,Z1404,Z1404⟩,⟨(R u113 Z2525 113),Z6899,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3248 127)⟩,⟨⟨Z679,(R Z4604 u102 102),Z679,Z679⟩,⟨(R Z1550 u86 86),Z6054,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2673 u20 20),Z7120,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u110 Z716 110),(R Z4712 u112 112),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1659,Z6138,Z1659,Z1659⟩,⟨(R u113 Z2727 113),Z7227,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3697,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z951 84),(R Z5003 u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1943,Z6494,Z1943,Z1943⟩,⟨(R u49 Z2929 49),Z7631,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3876,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u90 Z1316 90),(R (R Z5365 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),Z6784,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u79 Z551 79),(R (R Z4303 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u84 Z1437 84),(R Z5737 u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2546 49),Z6973,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨Z35,Z3555,Z35,Z35⟩,⟨(R u79 Z749 79),(R (R Z4787 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1737,Z6186,Z1737,Z1737⟩,⟨(R Z2776 u22 22),Z7291,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1020 84),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6597,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R Z2988 u26 26),Z7664,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4002,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u90 Z1335 90),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2338,Z6830,Z2338,Z2338⟩,(R u127 Z3165 127)⟩,⟨⟨(R u108 Z595 108),Z4368,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1490,Z5943,Z1490,Z1490⟩,⟨Z2593,Z7015,Z2593,Z2593⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3603,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z785 79),(R Z4855 u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1809,Z6270,Z1809,Z1809⟩,⟨(R u63 Z2824 63),Z7422,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z251,Z3799,Z251,Z251⟩,⟨Z1145,(R (R Z5314 u22 22) u86 86),Z1145,Z1145⟩,⟨Z2108,Z6710,Z2108,Z2108⟩,⟨(R u63 Z3031 63),Z7730,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4127 u22 22) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R (R Z5417 u22 22) u86 86),Z1369,Z1369⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z6871,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,Z3218⟩,⟨⟨(R u79 Z645 79),Z4512,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6006,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2635 113),Z7098,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z4943 u22 22) u86 86) u102 102),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1885,Z6412,Z1885,Z1885⟩,⟨(R (R Z2884 u24 24) u40 40),Z7585,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3843,Z300,Z300⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5346 u22 22) u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2210 u44 44),Z6737,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3080,Z7794,Z3080,Z3080⟩⟩,⟨⟨Z496,(R (R Z4272 u22 22) u86 86),Z496,Z496⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5601 u106 106),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2529 113),Z6914,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z693 u46 46),(R Z4624 u106 106),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6070,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2684,Z7137,Z2684,Z2684⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z727 15),Z4728,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6157,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2738 113),Z7235,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3708,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z999 84),Z5011,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1977,Z6526,Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z7640,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3882,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1320 90),(R (R Z5370 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2295,Z6810,Z2295,Z2295⟩,(R u63 Z3127 63)⟩,⟨⟨Z562,(R (R Z4308 u22 22) u86 86),Z562,Z562⟩,⟨Z1447,(R (R (R Z5754 u100 100) u102 102) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2550 49),Z6981,(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z754 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6202,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2781,Z7332,Z2781,Z2781⟩⟩,⟨⟨Z218,Z3762,Z218,Z218⟩,⟨Z1043,Z5091,Z1043,Z1043⟩,⟨Z2083,Z6618,Z2083,Z2083⟩,⟨Z2992,Z7685,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),Z4040,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1339 90),(R (R Z5394 u22 22) u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R (R u110 (R (R Z2396 u102 102) u106 106) 110) u112 112),Z6837,(R (R u110 (R (R Z2396 u102 102) u106 106) 110) u112 112),(R (R u110 (R (R Z2396 u102 102) u106 106) 110) u112 112)⟩,Z3188⟩,⟨⟨(R u108 Z606 108),Z4440,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1494,Z5960,Z1494,Z1494⟩,⟨(R u49 Z2597 49),Z7036,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3351⟩⟩,⟨⟨⟨Z87,Z3616,Z87,Z87⟩,⟨(R u79 Z790 79),(R Z4900 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1815 u100 100),Z6298,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2840 127),Z7434,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z270 u22 22),Z3813,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1154 u24 24),(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),Z6716,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3049 127),Z7738,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z463,Z4180,Z463,Z463⟩,⟨Z1388,Z5442,Z1388,Z1388⟩,⟨(R (R Z2479 u40 40) u44 44),Z6883,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u110 Z3222 110)⟩,⟨⟨(R u79 Z656 79),(R (R Z4576 u100 100) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1530,Z6026,Z1530,Z1530⟩,⟨Z2652,Z7105,Z2652,Z2652⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R (R Z4951 u22 22) u86 86),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨Z1896,Z6445,Z1896,Z1896⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7594,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u15 Z317 15),Z3849,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1247,(R (R Z5351 u22 22) u86 86),Z1247,Z1247⟩,⟨(R u108 Z2217 108),Z6742,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3092 u44 44),Z7806,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z507 u106 106),(R (R (R Z4280 u22 22) u86 86) u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 Z1424 90),(R Z5623 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2533 113),Z6921,(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3259 127)⟩,⟨⟨Z702,Z4640,Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6098,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2694 u100 100),Z7149,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u15 Z735 15),(R Z4747 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6161,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z7255,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3722,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1004 84),(R (R Z5075 u22 22) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2006 104),Z6546,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2956 113),Z7646,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z390,(R (R Z3910 u22 22) u86 86),Z390,Z390⟩,⟨(R u90 Z1324 90),(R (R (R (R Z5375 u22 22) u86 86) u100 100) u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2318 u46 46),Z6819,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u63 Z3140 63)⟩,⟨⟨Z576,Z4324,Z576,Z576⟩,⟨Z1456,(R Z5845 u106 106),Z1456,Z1456⟩,⟨(R u113 Z2570 113),Z6992,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z761 15),(R (R Z4798 u22 22) u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1773,Z6230,Z1773,Z1773⟩,⟨(R (R Z2802 u86 86) u102 102),Z7343,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),(R Z5118 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2089,Z6626,Z2089,Z2089⟩,⟨(R u90 Z3006 90),Z7691,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4060 u22 22) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1345,(R (R (R Z5404 u22 22) u86 86) u112 112),Z1345,Z1345⟩,⟨(R (R u110 (R (R Z2400 u102 102) u106 106) 110) u112 112),Z6845,(R (R u110 (R (R Z2400 u102 102) u106 106) 110) u112 112),(R (R u110 (R (R Z2400 u102 102) u106 106) 110) u112 112)⟩,(R Z3200 u46 46)⟩,⟨⟨(R u108 Z611 108),Z4460,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1499,Z5970,Z1499,Z1499⟩,⟨(R u49 Z2610 49),Z7045,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4911 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1834,Z6314,Z1834,Z1834⟩,⟨(R u127 Z2852 127),Z7450,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z275,Z3826,Z275,Z275⟩,⟨Z1167,(R (R Z5324 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2146,Z6722,Z2146,Z2146⟩,⟨(R u127 Z3057 127),Z7745,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z481,(R (R Z4262 u22 22) u86 86),Z481,Z481⟩,⟨Z1393,Z5463,Z1393,Z1393⟩,⟨(R u49 Z2514 49),Z6891,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z660 79),(R Z4592 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1538 90),Z6034,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2664,Z7112,Z2664,Z2664⟩,Z3420⟩⟩,⟨⟨⟨Z139,Z3670,Z139,Z139⟩,⟨Z934,Z4980,Z934,Z934⟩,⟨Z1917,Z6454,Z1917,Z1917⟩,⟨(R u104 Z2902 104),Z7599,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3861,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1259 u26 26),(R (R (R Z5356 u22 22) u86 86) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2224 108),Z6752,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3100 108),Z7817,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4290 u22 22) u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u84 Z1429 84),Z5660,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2537 113),Z6943,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3264⟩,⟨⟨(R u110 Z707 110),(R Z4672 u106 106),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1628 u24 24),Z6110,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),Z7171,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29275 ok29275)
