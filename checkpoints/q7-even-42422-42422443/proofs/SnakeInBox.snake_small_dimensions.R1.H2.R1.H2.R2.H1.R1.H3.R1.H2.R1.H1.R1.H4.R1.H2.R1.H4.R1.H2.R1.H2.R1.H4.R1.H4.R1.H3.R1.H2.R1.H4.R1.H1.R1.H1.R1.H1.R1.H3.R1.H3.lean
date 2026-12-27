import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s37210 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8658067521) (lf 7305649318299359805448) (lf 90117)) (node (lf 88521223348365) (lf 107214598045750) (lf 1044926380263669798) (lf 88521223348365)) (node (lf 103916399648939) (lf 15033172008) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977997) (lf 1004393985495842824) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 22541666230281) (lf 3408175) (lf 6567707499954620760076) (lf 22541666230281)) (node (lf 1351843) (lf 8043483056850111528976) (lf 101160975990840) (lf 1351843)) (node (lf 15369543813) (lf 131953475846196) (lf 15369543813) (lf 15369543813)) (node (lf 7315693605) (lf 105013293285396) (lf 7315693605) (lf 7315693605))) (node (node (lf 13892706439) (lf 3375457) (lf 1044912086343942156) (lf 13892706439)) (node (lf 11142328850567594852390) (lf 1080947480969150488) (lf 111057922818122) (lf 11142328850567594852390)) (node (lf 51132727140421) (lf 7896026217641687826484) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855513644349823500462) (lf 882810542271004722) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282159251) (lf 963859940656201752) (lf 7231952429390097743908) (lf 12282159251)) (node (lf 12416622757) (lf 100066027552796) (lf 12416622757) (lf 12416622757)) (node (lf 14832787653) (lf 1135026961187029056) (lf 14832787653) (lf 14832787653)) (node (lf 17249018041) (lf 122608700719172) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1597575) (lf 3227907) (lf 765686708812726280) (lf 1597575)) (node (lf 270363) (lf 136352529055808) (lf 7231952437086679138354) (lf 270363)) (node (lf 35738222026781) (lf 102258876825640) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353181) (lf 1004423672310235144) (lf 16980353181) (lf 16980353181))) (node (node (lf 2885804043) (lf 3440955) (lf 6789149493632830849036) (lf 2885804043)) (node (lf 1026919682161262724) (lf 119856431841296) (lf 891816085681651772) (lf 1026919682161262724)) (node (lf 7047094343) (lf 131953878499386) (lf 7047094343) (lf 7047094343)) (node (lf 15638257831) (lf 1004406082002976804) (lf 15638257831) (lf 15638257831))) (node (node (lf 720655664502898824) (lf 3441009) (lf 801722103438393364) (lf 720655664502898824)) (node (lf 16107552912) (lf 810731500105793560) (lf 1044956067077619804) (lf 16107552912)) (node (lf 112713499443340) (lf 7600977391653600460852) (lf 112713499443340) (lf 112713499443340)) (node (lf 1990867) (lf 1004410481391730744) (lf 1990867) (lf 1990867))) (node (node (lf 84628054252200188107210772) (lf 918841536836894748) (lf 7748515306650433257508) (lf 84628054252200188107210772)) (node (lf 135802102669479) (lf 8043591149838238384156) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951430) (lf 8855419052257054507084) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 111057922941002) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630814725) (lf 3178773) (lf 7231970428395444469768) (lf 4630814725)) (node (lf 1269911) (lf 1080977171206242382) (lf 7453376416366379712562) (lf 1269911)) (node (lf 103916332548252) (lf 1080977167783411752) (lf 103916332548252) (lf 103916332548252)) (node (lf 106390194929471084095471648) (lf 1004410478438940684) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 9887797105876965343236) (lf 3293509) (lf 7231970430594467725324) (lf 9887797105876965343236)) (node (lf 1035927981531652258) (lf 1134986279256588304) (lf 891820483728162884) (lf 1035927981531652258)) (node (lf 12101532535098593296392) (lf 136353133035596) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 131957033582820) (lf 1004396186532397094) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 29139004497941) (lf 3391869) (lf 7305793440084505690132) (lf 29139004497941)) (node (lf 102816619585683) (lf 8043699234030272217112) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 1080963973643763766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16711983285) (lf 105015977574460) (lf 16711983285) (lf 16711983285))) (node (node (lf 828750302635262088) (lf 123158389325864) (lf 1044925280483475492) (lf 828750302635262088)) (node (lf 35737953558553) (lf 7896125283639350624284) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398278219) (lf 8855446074954330406990) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606779068) (lf 122609640079442) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 2617368583) (lf 3473695) (lf 8560181037701221892104) (lf 2617368583)) (node (lf 4362346521) (lf 1117015865977405536) (lf 846777890921480248) (lf 4362346521)) (node (lf 96718788228421268288241696) (lf 100067235512366) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876163) (lf 860280997248581652) (lf 1876163) (lf 1876163))) (node (node (lf 918820095555379332) (lf 3227987) (lf 7453376395475658784780) (lf 918820095555379332)) (node (lf 58827831894059) (lf 9298167898639304491024) (lf 990899676335767620) (lf 58827831894059)) (node (lf 8634058124478226456770) (lf 136354475212896) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429734148749317144652) (lf 990896932522786854) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 99516071190661) (lf 918841536031588368) (lf 7231871364596804927524) (lf 99516071190661)) (node (lf 31339638464533) (lf 9150593950447406153752) (lf 31339638464533) (lf 31339638464533)) (node (lf 7584096337) (lf 9298167921729048674362) (lf 7584096337) (lf 7584096337)) (node (lf 16577781975) (lf 1004413780731969604) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 14631067738) (lf 846767994779959334) (lf 15944730714125)) (node (lf 101717107974297) (lf 9298140883638609985564) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956382669815962) (lf 9150666044325327929434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 6124949611188743929864) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 548871) (lf 8657969249) (lf 8560027915313891016712) (lf 548871)) (node (lf 121506840682637) (lf 1008906383028650038) (lf 828755795293700138) (lf 121506840682637)) (node (lf 138001394393259) (lf 819754091852234792) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853149) (lf 1004406080123928584) (lf 14832853149) (lf 14832853149))) (node (node (lf 79790579942186610048679940) (lf 3227955) (lf 7748299120674179547148) (lf 79790579942186610048679940)) (node (lf 1351717) (lf 79169132494864) (lf 945857082723811384) (lf 1351717)) (node (lf 127008023109831) (lf 12214337590) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241445) (lf 1004423673115541524) (lf 15638241445) (lf 15638241445))) (node (node (lf 82209907356971112272592904) (lf 3490145) (lf 1044912086612508684) (lf 82209907356971112272592904)) (node (lf 11745452175) (lf 100065759117336) (lf 1044946171472969802) (lf 11745452175)) (node (lf 51132727140365) (lf 7600896326860307644468) (lf 51132727140365) (lf 51132727140365)) (node (lf 13577312605488510992464) (lf 122607492530226) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14429905047) (lf 1008913529116033048) (lf 8117396144929766834212) (lf 14429905047)) (node (lf 12685058197) (lf 113260167282716) (lf 12685058197) (lf 12685058197)) (node (lf 14161584277) (lf 1117024657037197376) (lf 14161584277) (lf 14161584277)) (node (lf 2056315) (lf 1004418178912763974) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335443) (lf 3318163) (lf 801715505831755784) (lf 1335443)) (node (lf 778273) (lf 927853686511222860) (lf 828760193877082162) (lf 778273)) (node (lf 68723570860061) (lf 123151745286184) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 860277698176778252) (lf 794719) (lf 794719))) (node (node (lf 10403029131) (lf 3277117) (lf 6789203536828359393292) (lf 10403029131)) (node (lf 56628003282983) (lf 6715425569931664982032) (lf 8560199080687033729084) (lf 56628003282983)) (node (lf 7047012361) (lf 13825065024) (lf 7047012361) (lf 7047012361)) (node (lf 16577781927) (lf 1004413778584485924) (lf 16577781927) (lf 16577781927))) (node (node (lf 3422740499) (lf 3539313) (lf 828743700665794580) (lf 3422740499)) (node (lf 32439150206995) (lf 8264952076524132401176) (lf 32439150206995) (lf 32439150206995)) (node (lf 1695823) (lf 8855355988668131672116) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 122607895183416) (lf 16846315731) (lf 16846315731))) (node (node (lf 84122774184073) (lf 1116999920441557020) (lf 891802891542118436) (lf 84122774184073)) (node (lf 135801968418967) (lf 7527091322972686172188) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 9150593979034708475980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727732019261) (lf 12818514000) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13221568645) (lf 3326229) (lf 8117414143935113560072) (lf 13221568645)) (node (lf 1237135) (lf 1008923977362178134) (lf 990889780731052082) (lf 1237135)) (node (lf 1135011022429913244) (lf 1135024762163740712) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1153045214564941984) (lf 122604942393356) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 86321394720907) (lf 3162443) (lf 7748479264659274694668) (lf 86321394720907)) (node (lf 31338833174565) (lf 8043708236831480463376) (lf 891820485607211076) (lf 31338833174565)) (node (lf 50033081278475) (lf 131955220676686) (lf 50033081278475) (lf 50033081278475)) (node (lf 1925227) (lf 1004403883113906214) (lf 1925227) (lf 1925227))) (node (node (lf 10182836929063844724740) (lf 3539325) (lf 7453376399873705295892) (lf 10182836929063844724740)) (node (lf 8929043885775664726162) (lf 9298077831044803428376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223439) (lf 8043744286519220420662) (lf 6510223439) (lf 6510223439)) (node (lf 1876149) (lf 105015977639996) (lf 1876149) (lf 1876149))) (node (node (lf 6107389979) (lf 12080144436) (lf 6936741474914936373286) (lf 6107389979)) (node (lf 66524279136281) (lf 9150503880653881835548) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 8265123247394833252438) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 122610311200856) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 8560199052099731406856) (lf 10134560903)) (node (lf 6510092321) (lf 1135043458626453624) (lf 7305793459875714990136) (lf 6510092321)) (node (lf 565315) (lf 117659421818926) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 860288693830090772) (lf 1892547) (lf 1892547))) (node (node (lf 3154239499) (lf 3424599) (lf 909804095912099852) (lf 3154239499)) (node (lf 102816082649227) (lf 8043483061248158040088) (lf 990899677409542212) (lf 102816082649227)) (node (lf 8634058124478159274122) (lf 138555109113976) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 882810541734133802) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537312389) (lf 1008913528579162128) (lf 8560036937906308562980) (lf 10537312389)) (node (lf 101716973740197) (lf 810733698323644444) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1008918473160097856) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 945863686705791044) (lf 2039929) (lf 2039929))) (node (node (lf 51129237020685) (lf 16644333688) (lf 882796791798988838) (lf 51129237020685)) (node (lf 101717040857240) (lf 9150666010240467468316) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332555816989) (lf 9298240000213807661152) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 630578719991365640) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1106053) (lf 17249050865) (lf 7231871349203642138632) (lf 1106053)) (node (lf 121508719730837) (lf 1135014320695902262) (lf 846770194340085802) (lf 121508719730837)) (node (lf 138001260044443) (lf 1008905279020367912) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101305037) (lf 1004411577682149384) (lf 15101305037) (lf 15101305037))) (node (node (lf 684626317392527492) (lf 3359031) (lf 6789140486433576091660) (lf 684626317392527492)) (node (lf 10773348927599102173218) (lf 1080943082922639376) (lf 990893080339775544) (lf 10773348927599102173218)) (node (lf 1035941177349128326) (lf 123157516910646) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 122605479493652) (lf 1892455) (lf 1892455))) (node (node (lf 10035389081661512712200) (lf 3309923) (lf 747678907372978196) (lf 10035389081661512712200)) (node (lf 16040452239) (lf 113259898847256) (lf 7248478288) (lf 16040452239)) (node (lf 59928551661581) (lf 918833285130879028) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194345) (lf 122607492595762) (lf 16175194345) (lf 16175194345))) (node (node (lf 31337759301653) (lf 1135014318682636312) (lf 7453331372673524531236) (lf 31337759301653)) (node (lf 31339772796967) (lf 131951865233436) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810581) (lf 8265069198701746569292) (lf 1810581) (lf 1810581)) (node (lf 8255135803) (lf 1044943972181205062) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1409359877) (lf 3178765) (lf 7305739390291907379208) (lf 1409359877)) (node (lf 188431) (lf 1008918479804039244) (lf 846774591849726002) (lf 188431)) (node (lf 68723570810909) (lf 963882476215304232) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 860280996711710732) (lf 1843423) (lf 1843423))) (node (node (lf 13624270987) (lf 3440961) (lf 6936804511016068513804) (lf 13624270987)) (node (lf 56628540137479) (lf 9297969740255699828752) (lf 945859281747066940) (lf 56628540137479)) (node (lf 7047159877) (lf 16107044928) (lf 7047159877) (lf 7047159877)) (node (lf 8121098345) (lf 1004418176631062564) (lf 8121098345) (lf 8121098345))) (node (node (lf 12013707411) (lf 3424633) (lf 828743702544842772) (lf 12013707411)) (node (lf 92484965266054652776169490) (lf 9150404799263056248856) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929432590) (lf 8265105214304626065460) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2040051) (lf 101161445818424) (lf 2040051) (lf 2040051))) (node (node (lf 101715631349909) (lf 98966985670696) (lf 909817291930681380) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 8855274910680699322396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 9298276018015710412876) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025499227422780) (lf 120952655151184) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 11074183301) (lf 3473689) (lf 882780299124572168) (lf 11074183301)) (node (lf 1826959) (lf 1135024766928781398) (lf 1044932977064869938) (lf 1826959)) (node (lf 516155) (lf 1135026961187029032) (lf 516155) (lf 516155)) (node (lf 876645) (lf 990896930777956364) (lf 876645) (lf 876645))) (node (node (lf 112709673787525) (lf 3342667) (lf 7305793435686459179020) (lf 112709673787525)) (node (lf 57728185999399) (lf 9298086833846011674640) (lf 8560199085085080240196) (lf 57728185999399)) (node (lf 120410416455883) (lf 131955757547606) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 1004411579695415334) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516071190675) (lf 3441023) (lf 1044916484390387732) (lf 99516071190675)) (node (lf 33538930286643) (lf 8855364980474223640600) (lf 33538930286643) (lf 33538930286643)) (node (lf 53331750412305) (lf 1080966172667019322) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 990895278490615868) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 12483584058) (lf 7231952430489609371686) (lf 14698127515)) (node (lf 31339638497305) (lf 8855364982673246896156) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733373595) (lf 8855446079352376918102) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 12818677848) (lf 974959) (lf 974959)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 1044909887320621064) (lf 13355835527)) (node (lf 10805780625) (lf 7526956208386795044880) (lf 8560172056890246201400) (lf 10805780625)) (node (lf 1614019) (lf 100067638165556) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 882810540257738772) (lf 1925283) (lf 1925283))) (node (node (lf 5301985295) (lf 3391835) (lf 909804097791148044) (lf 5301985295)) (node (lf 837765199679471754) (lf 10200875032) (lf 990900775847329862) (lf 837765199679471754)) (node (lf 59928820162635) (lf 819750793988456494) (lf 59928820162635) (lf 59928820162635)) (node (lf 16175194343) (lf 105014769680426) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 13087473688) (lf 765702102512386084) (lf 1237015)) (node (lf 103915996995733) (lf 918820090991149084) (lf 103915996995733) (lf 103915996995733)) (node (lf 12470512453668770955282) (lf 981897974504865856) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13872528070710259286072) (lf 122608700555332) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85837127663781805736280084) (lf 963877534318641198) (lf 91265371340838) (lf 85837127663781805736280084)) (node (lf 136351858458776) (lf 12080021544) (lf 136351858458776) (lf 136351858458776)) (node (lf 68725987057741) (lf 107764958093380) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958111) (lf 630578721870413832) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1597573) (lf 17248952545) (lf 8560036922513145774088) (lf 1597573)) (node (lf 8117414157133615939732) (lf 1008913531397734458) (lf 909820588586516522) (lf 8117414157133615939732)) (node (lf 9224227824150619963546) (lf 918834384642424872) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890863261) (lf 945860934235734024) (lf 123709890863261) (lf 123709890863261))) (node (node (lf 83572548509828) (lf 3522871) (lf 738667310071709708) (lf 83572548509828)) (node (lf 98967120789636) (lf 100065222246416) (lf 7748515319844572790844) (lf 98967120789636)) (node (lf 5973270597) (lf 12482773050) (lf 5973270597) (lf 5973270597)) (node (lf 6912794663) (lf 1004400584444756004) (lf 6912794663) (lf 6912794663))) (node (node (lf 88520417976457) (lf 3309933) (lf 7231925398996240449556) (lf 88520417976457)) (node (lf 1425552) (lf 131951596797976) (lf 990907372917162066) (lf 1425552)) (node (lf 121509793849485) (lf 1008905279020466228) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255332403) (lf 122607492759602) (lf 8255332403) (lf 8255332403))) (node (node (lf 48929945329673) (lf 878300893853155356) (lf 8560136017098110894116) (lf 48929945329673)) (node (lf 101717107957927) (lf 6715425576528734748700) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587207) (lf 8855401037858544992332) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980598971) (lf 122609103142986) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483134469) (lf 3326221) (lf 828737104132898824) (lf 2483134469)) (node (lf 1319063) (lf 1135019269370642508) (lf 7305793456577180106802) (lf 1319063)) (node (lf 103916399665309) (lf 1117004865827602472) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843297) (lf 1004403881369075724) (lf 1843297) (lf 1843297))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 828739303156154380) (lf 7453250302387237781643)) (node (lf 100617059360903) (lf 9297996761853464100880) (lf 8560280145480326545468) (lf 100617059360903)) (node (lf 5973352457) (lf 117661435084876) (lf 5973352457) (lf 5973352457)) (node (lf 136905372803303) (lf 1044940127917113380) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161240211) (lf 3539321) (lf 7748479269057321205780) (lf 14161240211)) (node (lf 102816619602099) (lf 1080947480969347096) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978770998051014) (lf 9298167918430513791028) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980582629) (lf 882810542942093372) (lf 16980582629) (lf 16980582629))) (node (node (lf 720660063086346376) (lf 117658683621416) (lf 1044925280483409956) (lf 720660063086346376)) (node (lf 31339772813353) (lf 1080949679992602652) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288921) (lf 8265123242996786741326) (lf 6510288921) (lf 6510288921)) (node (lf 17249050845) (lf 127558314950736) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1105927) (lf 3440925) (lf 882780301003620360) (lf 1105927)) (node (lf 2214830097) (lf 1135026965952036954) (lf 7305757431078695960632) (lf 2214830097)) (node (lf 1564855) (lf 1117024657037197352) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 860277698713649172) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7526974222789667537028) (lf 3457359) (lf 882782498684698636) (lf 7526974222789667537028)) (node (lf 57727112224777) (lf 9150566924451595370512) (lf 990899676335702084) (lf 57727112224777)) (node (lf 120410282221707) (lf 131956025983066) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772246187) (lf 945860936248999974) (lf 15772246187) (lf 15772246187))) (node (node (lf 12147925139) (lf 878285499884830736) (lf 81371108933652) (lf 12147925139)) (node (lf 33538661834773) (lf 8265123213309972791320) (lf 33538661834773) (lf 33538661834773)) (node (lf 5436448785) (lf 8043744288718243676218) (lf 5436448785) (lf 5436448785)) (node (lf 16712130775) (lf 891820484734795844) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698111115) (lf 13691805772) (lf 8560118003799113007142) (lf 14698111115)) (node (lf 66524816023593) (lf 9150548916650155622428) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 9298276023513268551766) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 1044957723861254236) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 74774039166984) (lf 7305658333200028598407)) (node (lf 303139) (lf 6641530507245635469328) (lf 891813887195267128) (lf 303139)) (node (lf 1613893) (lf 113261777895476) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 105013293219860) (lf 7315726437) (lf 7315726437))) (node (node (lf 13892722831) (lf 3178845) (lf 76973062357004) (lf 13892722831)) (node (lf 8633913991695749628042) (lf 918817891967893528) (lf 8560280150977884684358) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 837765192497971246) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 860288695843356722) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268893331) (lf 107212584779800) (lf 801730898994544676) (lf 10268893331)) (node (lf 103916265447589) (lf 1080949679992406044) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309248211) (lf 1117010363385823296) (lf 16309248211) (lf 16309248211)) (node (lf 16712130793) (lf 1044942872669577284) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506572230805) (lf 963877534721294388) (lf 990883183661350950) (lf 121506572230805)) (node (lf 32439015923739) (lf 13690830888) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839366271999406604316) (lf 1004384089891045384) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105473) (lf 6125057697579801018376) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 155653) (lf 8658034801) (lf 738665111048454152) (lf 155653)) (node (lf 103914654638229) (lf 918841538581725238) (lf 6936804527508742930474) (lf 103914654638229)) (node (lf 103916399648923) (lf 16107044904) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 1004396184519131144) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 1677860873) (lf 3506479) (lf 6789068428839538032652) (lf 1677860873)) (node (lf 1368227) (lf 8264843985735028801552) (lf 990893079265935416) (lf 1368227)) (node (lf 1026932878448541828) (lf 136351522422836) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6778560549) (lf 81370236518420) (lf 6778560549) (lf 6778560549))) (node (node (lf 13892968591) (lf 3408225) (lf 76973062422540) (lf 13892968591)) (node (lf 11142328850567594852366) (lf 1116976278524985368) (lf 945866979670638666) (lf 11142328850567594852366)) (node (lf 59928820162629) (lf 8264961099116549947444) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974385) (lf 1004410480989077554) (lf 1974385) (lf 1974385))) (node (node (lf 14429642899) (lf 963877532842246168) (lf 7305739405685070168100) (lf 14429642899)) (node (lf 12416622741) (lf 102265050841116) (lf 12416622741) (lf 12416622741)) (node (lf 1810643) (lf 1080987063388209216) (lf 1810643) (lf 1810643)) (node (lf 16712016057) (lf 1004413780866187334) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1204363) (lf 3260675) (lf 765686709349597192) (lf 1204363)) (node (lf 270359) (lf 138549404860480) (lf 7305739413381651562546) (lf 270359)) (node (lf 68723839311931) (lf 918836583665713192) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053652125) (lf 1044940126038065160) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 2885902347) (lf 3506491) (lf 747674509863337996) (lf 2885902347)) (node (lf 1368103) (lf 123154966773776) (lf 891816086218522684) (lf 1368103)) (node (lf 5436399625) (lf 136351925076026) (lf 5436399625) (lf 5436399625)) (node (lf 16040911047) (lf 882810541331480612) (lf 16040911047) (lf 16040911047))) (node (node (lf 1204243) (lf 3457393) (lf 8560090972305744085012) (lf 1204243)) (node (lf 1966224) (lf 7527082313574408159256) (lf 1966224) (lf 1966224)) (node (lf 120960038027404) (lf 7896125296833490157620) (lf 120960038027404) (lf 120960038027404)) (node (lf 1990835) (lf 1004411580903374904) (lf 1990835) (lf 1990835))) (node (node (lf 84628054252196339615170568) (lf 963877533110681628) (lf 882795692824231972) (lf 84628054252196339615170568)) (node (lf 135802102669463) (lf 8264952078723155656732) (lf 135802102669463) (lf 135802102669463)) (node (lf 999917328870719638) (lf 9150566957436944203852) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 122609103372362) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9463472261) (lf 3227925) (lf 7305757404690416893960) (lf 9463472261)) (node (lf 1269903) (lf 1117005970372755534) (lf 7748524321546269409330) (lf 1269903)) (node (lf 138551150198964) (lf 981902372551442472) (lf 138551150198964) (lf 138551150198964)) (node (lf 106390194929471083827036192) (lf 1004411577950584844) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 9887797112474236461066) (lf 3342661) (lf 7305757406889440149516) (lf 9887797112474236461066)) (node (lf 1035923583015338118) (lf 7600977371862391160848) (lf 891820484265033796) (lf 1035923583015338118)) (node (lf 12101532535098593280008) (lf 138552156323916) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 136355080093924) (lf 860285396503117862) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 882786896194338836) (lf 83417800140907063963435012)) (node (lf 133603213631667) (lf 8265060162915189489688) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465229) (lf 1116992771199598646) (lf 5436465229) (lf 5436465229)) (node (lf 2039989) (lf 103360469008444) (lf 2039989) (lf 2039989))) (node (node (lf 1269787) (lf 138549404860456) (lf 90167201955876) (lf 1269787)) (node (lf 66524816023607) (lf 8043699236229295472668) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626206978131) (lf 9150593980134220103758) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056891) (lf 1044957723190165586) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2617434119) (lf 3490079) (lf 909801896888844296) (lf 2617434119)) (node (lf 6509830169) (lf 1135030262339436640) (lf 8117414170323392626744) (lf 6509830169)) (node (lf 11806492703664705601568) (lf 102266258800686) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876131) (lf 1004396185324437524) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 3277139) (lf 891789697402585100) (lf 1171471)) (node (lf 10994736881380318601250) (lf 702645107438092312) (lf 1044942872669519940) (lf 10994736881380318601250)) (node (lf 8043708269824413548682) (lf 138553498501216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429788193594314408012) (lf 1044940128051331110) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 10268876933) (lf 927831143100301328) (lf 747687703466000420) (lf 10268876933)) (node (lf 33538661720085) (lf 9298167903037351002136) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510223377) (lf 9298239979323086733370) (lf 6510223377) (lf 6510223377)) (node (lf 16577781943) (lf 107757508788287) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 15033720928) (lf 846767995316830246) (lf 18143888187405)) (node (lf 136901614297269) (lf 8855446047466539712540) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810525) (lf 9298239996915272777818) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 6789032397843495747592) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 155659) (lf 8657969217) (lf 738665112927502344) (lf 155659)) (node (lf 121508719763613) (lf 1008913531129298998) (lf 828755795830571050) (lf 121508719763613)) (node (lf 102816351084699) (lf 837768490630152232) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766861) (lf 882810539452432392) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 84122371432583) (lf 3309875) (lf 666609716570521612) (lf 84122371432583)) (node (lf 29139809902597) (lf 918813493921382416) (lf 1044936275599753272) (lf 29139809902597)) (node (lf 118211393151111) (lf 112162400469046) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876165) (lf 1044940126843371540) (lf 1876165) (lf 1876165))) (node (node (lf 10035389073414974177288) (lf 3514795) (lf 6567779561946705330196) (lf 10035389073414974177288)) (node (lf 16040452267) (lf 102264782405656) (lf 1044950569250865232) (lf 16040452267)) (node (lf 59928820162573) (lf 7896044232040197341236) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577380161132323242064) (lf 945860937054306354) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7896026202252887867526) (lf 1080971123154092056) (lf 8560118002699601379364) (lf 7896026202252887867526)) (node (lf 12148056213) (lf 117658213859356) (lf 12148056213) (lf 12148056213)) (node (lf 1728661) (lf 1135039055815114816) (lf 1728661) (lf 1728661)) (node (lf 8389615707) (lf 108858027212870) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1597587) (lf 3326211) (lf 801715506368626696) (lf 1597587)) (node (lf 221207) (lf 963882483530252364) (lf 8117396152626348228658) (lf 221207)) (node (lf 35738221977629) (lf 131948912050216) (lf 35738221977629) (lf 35738221977629)) (node (lf 778331) (lf 1004392886252634124) (lf 778331) (lf 778331))) (node (node (lf 11476770955) (lf 3350935) (lf 7231925394598193938444) (lf 11476770955)) (node (lf 30239724199943) (lf 810727102059282448) (lf 103359999246396) (lf 30239724199943)) (node (lf 5973352517) (lf 14362001472) (lf 5973352517) (lf 5973352517)) (node (lf 15503777959) (lf 105014366961700) (lf 15503777959) (lf 15503777959))) (node (node (lf 5570453523) (lf 3252619) (lf 828743701202665492) (lf 5570453523)) (node (lf 63225878454323) (lf 9150395792063801491480) (lf 63225878454323) (lf 63225878454323)) (node (lf 44535523139655) (lf 7896134304032744914996) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 945860937456959544) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094462613) (lf 1134996726765027356) (lf 891802892078989348) (lf 101715094462613)) (node (lf 7010591510958326464662) (lf 9150404801462079504412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288983) (lf 9298167931624653324364) (lf 6510288983) (lf 6510288983)) (node (lf 70926889492541) (lf 6376063056) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 10000375941) (lf 3375385) (lf 8560136001704948105224) (lf 10000375941)) (node (lf 1564823) (lf 1080981571400237142) (lf 1044932977064804402) (lf 1564823)) (node (lf 138551150149788) (lf 1008926169741606952) (lf 138551150149788) (lf 138551150149788)) (node (lf 1153045214564941984) (lf 945860934504169484) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 112709673787531) (lf 3244363) (lf 846753701665669132) (lf 112709673787531)) (node (lf 22542605918217) (lf 8265069165716397735952) (lf 909834882237677636) (lf 22542605918217)) (node (lf 99740291233317385855918146) (lf 136353267253326) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7315742795) (lf 860290894061338662) (lf 7315742795) (lf 7315742795))) (node (node (lf 10182836931262867980292) (lf 3359103) (lf 7748542319452104507412) (lf 10182836931262867980292)) (node (lf 8929061900174174208146) (lf 7896134288639582126104) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7583965263) (lf 8265123229802647207990) (lf 7583965263) (lf 7583965263)) (node (lf 1135043461781422260) (lf 103360469073980) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 10537361555) (lf 13087703092) (lf 6936777503711955402790) (lf 10537361555)) (node (lf 35737953542185) (lf 9298077833243826683932) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357895706) (lf 8855419057754612645974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 127556167467096) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 909801898767892488) (lf 11208302727)) (node (lf 10805813401) (lf 684626310882066448) (lf 882806687403638840) (lf 10805813401)) (node (lf 581699) (lf 123156980039726) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 1004403881905946644) (lf 1892515) (lf 1892515))) (node (node (lf 5301723147) (lf 3473751) (lf 7748542315054057996300) (lf 5301723147)) (node (lf 129205167055019) (lf 8264843990133075312664) (lf 1044942872938086468) (lf 129205167055019)) (node (lf 1679437) (lf 6862999539014284247086) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 1004410480452206634) (lf 7584210991) (lf 7584210991))) (node (node (lf 12147990677) (lf 878287699444989976) (lf 747687705345048612) (lf 12147990677)) (node (lf 101716973740181) (lf 819740897712603164) (lf 101716973740181) (lf 101716973740181)) (node (lf 63228026216531) (lf 1080976068271767616) (lf 63228026216531) (lf 63228026216531)) (node (lf 66527500640313) (lf 1004418178778546244) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51131384569877) (lf 16644595832) (lf 8560172046994641551398) (lf 51131384569877)) (node (lf 136351858475188) (lf 9298239962830412316700) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725718605901) (lf 9298276029010826690656) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023663) (lf 630578720528236552) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1138821) (lf 17249050849) (lf 747672310303211528) (lf 1138821)) (node (lf 121508719730829) (lf 102265520652346) (lf 882798990822244394) (lf 121508719730829)) (node (lf 7010609527555859234970) (lf 1080962874132037672) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980386013) (lf 1004413776705437704) (lf 16980386013) (lf 16980386013))) (node (node (lf 79174032212100) (lf 3408183) (lf 7231862344203410636812) (lf 79174032212100)) (node (lf 10773348921001831055364) (lf 1116971880478474256) (lf 1044936275868319800) (lf 10773348921001831055364)) (node (lf 1035945575395639430) (lf 131953610063926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 860278799299035172) (lf 7047274567) (lf 7047274567))) (node (node (lf 79724190736521) (lf 3342691) (lf 7305676346494193844244) (lf 79724190736521)) (node (lf 131403384938639) (lf 117657945423896) (lf 1044956066809086032) (lf 131403384938639)) (node (lf 59929625468941) (lf 927840484519837748) (lf 59929625468941) (lf 59929625468941)) (node (lf 17248952553) (lf 990896933328093234) (lf 17248952553) (lf 17248952553))) (node (node (lf 31337759301641) (lf 89620666974236) (lf 846766895268331556) (lf 31337759301641)) (node (lf 65424767508531) (lf 136349911810076) (lf 65424767508531) (lf 65424767508531)) (node (lf 1613973) (lf 8855365009061525962828) (lf 1613973) (lf 1613973)) (node (lf 16980599027) (lf 1044957722384859206) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2483101701) (lf 3244301) (lf 7453313342881852227592) (lf 2483101701)) (node (lf 778263) (lf 1080976071694614604) (lf 846774592386596914) (lf 778263)) (node (lf 11658630518499585720348) (lf 981896874993221672) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1827035) (lf 860285394758287372) (lf 1827035) (lf 1827035))) (node (node (lf 11476885643) (lf 3473729) (lf 7231952416195958210572) (lf 11476885643)) (node (lf 88859811120685952419553314) (lf 819734301314039824) (lf 990895278289256508) (lf 88859811120685952419553314)) (node (lf 5973254153) (lf 16643981376) (lf 5973254153) (lf 5973254153)) (node (lf 66528037642281) (lf 105014367027236) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013723795) (lf 3449251) (lf 7231970434992514236436) (lf 12013723795)) (node (lf 92487031319406406334308386) (lf 918817891968090136) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532717255) (lf 9298122882434240004148) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712097973) (lf 122607895248952) (lf 16712097973) (lf 16712097973))) (node (node (lf 101715094446217) (lf 100066497314856) (lf 945846087204864036) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 9297996768450533867548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401625) (lf 8043744299713359953998) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672121417788) (lf 122610311200848) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 882780299661443080) (lf 13221666949)) (node (lf 8191210140627507527822) (lf 1008926174237950042) (lf 97863783350322) (lf 8191210140627507527822)) (node (lf 516151) (lf 1080987063388209192) (lf 516151) (lf 516151)) (node (lf 942181) (lf 1044957718492545036) (lf 942181) (lf 942181))) (node (node (lf 112710479126669) (lf 3359055) (lf 7453367388276404027404) (lf 112710479126669)) (node (lf 57727112241161) (lf 8043744265628499492880) (lf 909834884116725828) (lf 57727112241161)) (node (lf 129206509478091) (lf 136353804124246) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943787) (lf 909832139229970470) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876947) (lf 3506559) (lf 81371108868116) (lf 10268876947)) (node (lf 31339638579237) (lf 8043744270026546003992) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434513) (lf 1135009369000771642) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 1004423675799896124) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 1335360) (lf 828753596270444582) (lf 12550627475)) (node (lf 66524279119913) (lf 9298086840443081441308) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003407855819) (lf 9150593984532266614870) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 7248535640) (lf 974943) (lf 974943)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 74774039101448) (lf 11208417415)) (node (lf 15100813465) (lf 9150269686876188377104) (lf 882806689282687032) (lf 15100813465)) (node (lf 1630403) (lf 102266661453876) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1004410478975811604) (lf 1990851) (lf 1990851))) (node (node (lf 9731956875) (lf 3473755) (lf 76971720179724) (lf 9731956875)) (node (lf 1053944579064422562) (lf 810731499300388888) (lf 1044943972181082182) (lf 1053944579064422562)) (node (lf 44535388921869) (lf 7527091332868290822190) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194319) (lf 122606955724842) (lf 16175194319) (lf 16175194319))) (node (node (lf 3691192343) (lf 878297595049787416) (lf 6936777502612443775012) (lf 3691192343)) (node (lf 12685058227) (lf 963856087935942684) (lf 12685058227) (lf 12685058227)) (node (lf 14698602707) (lf 1008919572671742016) (lf 14698602707) (lf 14698602707)) (node (lf 13872496543862660726840) (lf 990899682979577924) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 85837127663781805736280076) (lf 1008913530592428078) (lf 990883183661285414) (lf 85837127663781805736280076)) (node (lf 1531963) (lf 12214255656) (lf 1531963) (lf 1531963)) (node (lf 53332555702301) (lf 12818571352) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958079) (lf 6789068426640514777096) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1138823) (lf 1157563659344281824) (lf 747672312182259720) (lf 1138823)) (node (lf 8117414157133615939724) (lf 1116999922454822970) (lf 93464394596394) (lf 8117414157133615939724)) (node (lf 9224227823600260169882) (lf 1080963973643681832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218653) (lf 105012487979016) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 1138699) (lf 3277113) (lf 738667310608580620) (lf 1138699)) (node (lf 125356406513826) (lf 9664200720) (lf 882808886963765308) (lf 125356406513826)) (node (lf 7047012421) (lf 112162668904506) (lf 7047012421) (lf 7047012421)) (node (lf 16040927463) (lf 860288694903832612) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731940489) (lf 3342701) (lf 7305712375291212873748) (lf 9731940489)) (node (lf 1966254) (lf 136349643374616) (lf 1044950569250914386) (lf 1966254)) (node (lf 121509793800333) (lf 1080962874132135988) (lf 121509793800333) (lf 121509793800333)) (node (lf 7718199347) (lf 860290895269298232) (lf 7718199347) (lf 7718199347))) (node (node (lf 48932092846101) (lf 878301993364799516) (lf 7305793448880598712356) (lf 48932092846101)) (node (lf 101717107957911) (lf 6862999529118679597084) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151126) (lf 9150548943038434689100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 111063492919370) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 8117396129536604045320) (lf 4630618117)) (node (lf 1319055) (lf 963883583041880142) (lf 882803388868755506) (lf 1319055)) (node (lf 139100906021045) (lf 1135019264605519912) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555800657) (lf 860290892316508172) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1155085) (lf 3178821) (lf 8117396131735627300876) (lf 1155085)) (node (lf 127005875364007) (lf 927820693310537744) (lf 990895279363031100) (lf 127005875364007)) (node (lf 7047094281) (lf 119860458373196) (lf 7047094281) (lf 7047094281)) (node (lf 136905372803301) (lf 105014367191076) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14161436819) (lf 3187075) (lf 846758099712180244) (lf 14161436819)) (node (lf 100617462112403) (lf 1116976278525181976) (lf 100617462112403) (lf 100617462112403)) (node (lf 999912930287337614) (lf 837769590544482358) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2072825) (lf 882808887433527356) (lf 2072825) (lf 2072825))) (node (node (lf 828750302635278484) (lf 117660831105064) (lf 90167201890340) (lf 828750302635278484)) (node (lf 31339772813337) (lf 1116978477548437532) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769369) (lf 8855419053356566134862) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249050813) (lf 7248535632) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1543577607) (lf 3490077) (lf 891787498379329544) (lf 1543577607)) (node (lf 4362346525) (lf 1080987066810892384) (lf 7453331383668640809016) (lf 4362346525)) (node (lf 1564847) (lf 1135039055815114792) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 1004392886789505044) (lf 1892581) (lf 1892581))) (node (node (lf 918813498284261508) (lf 3490127) (lf 8117450174931155845132) (lf 918813498284261508)) (node (lf 57728185999369) (lf 9298140877041540218896) (lf 1044942872669454404) (lf 57728185999369)) (node (lf 129206375243915) (lf 136354072559706) (lf 129206375243915) (lf 129206375243915)) (node (lf 1126030764498567338) (lf 1004418176765280294) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 86321931657349) (lf 10939924496) (lf 8560280123490093989908) (lf 86321931657349)) (node (lf 29140480991253) (lf 9150566928849641881624) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192781) (lf 9150548933142830039098) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130743) (lf 1004411581708681284) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698373275) (lf 13825761358) (lf 828753598149492774) (lf 14698373275)) (node (lf 66524816023577) (lf 8265123215508996046876) (lf 66524816023577) (lf 66524816023577)) (node (lf 8191345281055680184474) (lf 8855446081551400173658) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 120953527591004) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1122313) (lf 3309867) (lf 8560280116893024223240) (lf 1122313)) (node (lf 319523) (lf 6862891436130552741904) (lf 8560181064089500958776) (lf 319523)) (node (lf 11953940561512599404548) (lf 117659824472116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 81370236452884) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745222795) (lf 3244381) (lf 945832893468000268) (lf 11745222795)) (node (lf 1433647) (lf 963853888912687128) (lf 1044943972449714246) (lf 1433647)) (node (lf 59929625469003) (lf 1135002771931004974) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911055) (lf 1004403883919212594) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893319) (lf 918823944382414872) (lf 7748434241857140441124) (lf 10268893319)) (node (lf 103916265447573) (lf 1116978477548240924) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 1135024762163740736) (lf 14698569875) (lf 14698569875)) (node (lf 16712130745) (lf 1044957722250641476) (lf 16712130745) (lf 16712130745))) (node (node (lf 103914386186381) (lf 1008913530995081268) (lf 1044926379995103270) (lf 103914386186381)) (node (lf 67623924949035) (lf 13825065000) (lf 67623924949035) (lf 67623924949035)) (node (lf 105181121531399715726917660) (lf 860277697908342792) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8658067577) (lf 6789140484234552836104) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 286725) (lf 8658034785) (lf 738665111585325064) (lf 286725)) (node (lf 121506840682645) (lf 963877534855512118) (lf 7231952432688632627242) (lf 121506840682645)) (node (lf 138001394393267) (lf 16643981352) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853197) (lf 860288693024784392) (lf 14832853197) (lf 14832853197))) (node (node (lf 2751602697) (lf 3522863) (lf 7305577262904345001996) (lf 2751602697)) (node (lf 1400995) (lf 9297861653864642740240) (lf 1044936275599687736) (lf 1400995)) (node (lf 1630279) (lf 138550545711156) (lf 1630279) (lf 1630279)) (node (lf 1908965) (lf 122605479329812) (lf 1908965) (lf 1908965))) (node (node (lf 7600842263877932630150) (lf 3440993) (lf 8560280119092047478796) (lf 7600842263877932630150)) (node (lf 11142328850567594819598) (lf 1134990677302902808) (lf 111057922883658) (lf 11142328850567594819598)) (node (lf 44535388872717) (lf 9150404814656219037748) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722695761) (lf 1004411580500721714) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159239) (lf 981891931351760920) (lf 828752496758816804) (lf 12282159239)) (node (lf 103915996881045) (lf 10469507100) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832787605) (lf 1117015860944044096) (lf 14832787605) (lf 14832787605)) (node (lf 141303956185273) (lf 108858027147334) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1335435) (lf 3285391) (lf 8560054936911655288840) (lf 1335435)) (node (lf 270351) (lf 138546787147840) (lf 828760193340211250) (lf 270351)) (node (lf 33539064504349) (lf 1135009369000722472) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811278492) (lf 1044957718224109576) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 5033517067) (lf 3178813) (lf 8560036924712169029644) (lf 5033517067)) (node (lf 30239724216359) (lf 131951059927056) (lf 8560181066288524214332) (lf 30239724216359)) (node (lf 7047159879) (lf 138550948364346) (lf 7047159879) (lf 7047159879)) (node (lf 16040911015) (lf 1004410480049553444) (lf 16040911015) (lf 16040911015))) (node (node (lf 3422724115) (lf 3482023) (lf 6936804515414115024916) (lf 3422724115)) (node (lf 1466419) (lf 7896017195049270280216) (lf 1466419) (lf 1466419)) (node (lf 990904631520952460) (lf 8043699249423435006004) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 1004413779926663224) (lf 16577880275) (lf 16577880275))) (node (node (lf 84628054252200188107210760) (lf 981891931620196380) (lf 8560172045895129923620) (lf 84628054252200188107210760)) (node (lf 100617327796375) (lf 9297969746852769595420) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108007568553951382) (lf 9298140910026889052236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 115455096930384) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 10000343173) (lf 3277077) (lf 846751502105542664) (lf 10000343173)) (node (lf 1564827) (lf 981902379597906006) (lf 945853783786258482) (lf 1564827)) (node (lf 1135011022429913244) (lf 1008923970718318632) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 140752589668572) (lf 909832137485139980) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9887797112474035109892) (lf 3424585) (lf 7453331359479384997900) (lf 9887797112474035109892)) (node (lf 1035927981061849222) (lf 8265060158517142978576) (lf 8117459212916736180292) (lf 1035927981061849222)) (node (lf 1663051) (lf 117661569302606) (lf 1663051) (lf 1663051)) (node (lf 136355549880550) (lf 1004400584578973734) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 10182728842672787832836) (lf 3441021) (lf 7748515297854340235284) (lf 10182728842672787832836)) (node (lf 6863008549520194945170) (lf 8855355973274968883224) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412365) (lf 1135007169977516086) (lf 53331750412365) (lf 53331750412365)) (node (lf 2072805) (lf 122608163618876) (lf 2072805) (lf 2072805))) (node (node (lf 3959660571) (lf 11678277678) (lf 8560280132286187012132) (lf 3959660571)) (node (lf 31339772715033) (lf 8265060165114212745244) (lf 31339772715033) (lf 31339772715033)) (node (lf 67626072694811) (lf 9298167932724164952142) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056887) (lf 122609640243282) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 909801897425715208) (lf 4765048839)) (node (lf 4362346513) (lf 1135030264486920288) (lf 8560136028093227171896) (lf 4362346513)) (node (lf 11806492703664705568800) (lf 11677466670) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1925351) (lf 860285395295158292) (lf 1925351) (lf 1925351))) (node (node (lf 3154255887) (lf 3342675) (lf 891789697939456012) (lf 3154255887)) (node (lf 10994736874783047434250) (lf 85772107743256) (lf 107759388000324) (lf 10994736874783047434250)) (node (lf 8634004080183119200394) (lf 136355548954736) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788191944845590604) (lf 105014501408806) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 12147957909) (lf 963877532305375248) (lf 747687704002871332) (lf 12147957909)) (node (lf 11363464596172608782356) (lf 9150666008041444212760) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 7583965201) (lf 963882476215304256) (lf 7583965201) (lf 7583965201)) (node (lf 16577650871) (lf 107758515519556) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129505521685) (lf 15033983072) (lf 8117414160427787976742) (lf 51129505521685)) (node (lf 136901614297241) (lf 9150593952646429409308) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555817037) (lf 9298276025712291807322) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056431) (lf 7231754255613330292744) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 548875) (lf 8657838145) (lf 6789149491433807593480) (lf 548875)) (node (lf 103914386137229) (lf 1080971125167358006) (lf 8560118005998136262698) (lf 103914386137229)) (node (lf 138001260109995) (lf 98960341893160) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733389981) (lf 882780300131205128) (lf 121510733389981) (lf 121510733389981))) (node (node (lf 84122371432581) (lf 3326259) (lf 6125057699778824273932) (lf 84122371432581)) (node (lf 55528894308389) (lf 927820693310341136) (lf 101162318233656) (lf 55528894308389)) (node (lf 1035945575865442498) (lf 113261912113206) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876133) (lf 1044957719029415956) (lf 1876133) (lf 1876133))) (node (node (lf 10035389081661512728588) (lf 3539297) (lf 738671708118220820) (lf 10035389081661512728588)) (node (lf 11745419407) (lf 10201071640) (lf 120952453791824) (lf 11745419407)) (node (lf 59929625468997) (lf 8264979113515059462196) (lf 59929625468997) (lf 59929625468997)) (node (lf 13577380161132323209296) (lf 1004418177570586674) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1253401) (lf 1116982327987077144) (lf 828752498637864996) (lf 1253401)) (node (lf 6936804533563976614036) (lf 119857237147676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810629) (lf 1135043453861691456) (lf 1810629) (lf 1810629)) (node (lf 8389615675) (lf 122608834773062) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 6936804508817045258248) (lf 7158066364012550996100)) (node (lf 221199) (lf 981896882039767116) (lf 8560118010396182773810) (lf 221199)) (node (lf 68723839311925) (lf 136347495432232) (lf 68723839311925) (lf 68723839311925)) (node (lf 778327) (lf 860278797688422412) (lf 778327) (lf 778327))) (node (node (lf 13624254603) (lf 3375425) (lf 7305712370893166362636) (lf 13624254603)) (node (lf 56628540203047) (lf 7600869285471334072336) (lf 990895278289190972) (lf 56628540203047)) (node (lf 7047094341) (lf 14630469696) (lf 7047094341) (lf 7047094341)) (node (lf 9076870068535266164902) (lf 90166329475108) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3375481) (lf 8117396136133673811988) (lf 10134659219)) (node (lf 32439284424723) (lf 9297969744653746339864) (lf 32439284424723) (lf 32439284424723)) (node (lf 100949364644900102929465414) (lf 8265069185507607035956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16309182643) (lf 1004418177973239864) (lf 16309182643) (lf 16309182643))) (node (node (lf 101715094462601) (lf 1135014318951071772) (lf 891802893421166628) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 837755296893321244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 9150666036628746534988) (lf 66526963769431) (lf 66526963769431)) (node (lf 68726792364093) (lf 14965997648) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11074117765) (lf 3408153) (lf 7305793433487435923464) (lf 11074117765)) (node (lf 1826967) (lf 1117010366271782998) (lf 945853784188928050) (lf 1826967)) (node (lf 1564735) (lf 1080983764853276712) (lf 1564735) (lf 1564735)) (node (lf 140752589668512) (lf 105012756414476) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 112710479093899) (lf 3260747) (lf 8117414146134136815628) (lf 112710479093899)) (node (lf 57727112241189) (lf 8855364976076177129488) (lf 7748542345840383574084) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 138552290541646) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742763) (lf 882810541465698342) (lf 7315742763) (lf 7315742763))) (node (node (lf 10182836931263069331460) (lf 3383707) (lf 81369766690836) (lf 10182836931263069331460)) (node (lf 8929061901273685835922) (lf 8043708241229526974488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5436465169) (lf 9150593966940080570422) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 122608163684412) (lf 2023543) (lf 2023543))) (node (node (lf 10537361547) (lf 12215148598) (lf 801731998506172454) (lf 10537361547)) (node (lf 35737953542169) (lf 8043708243428550230044) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733439179) (lf 9150566962934502342742) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 127550328922200) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 74772696924168) (lf 13355786375)) (node (lf 10805813393) (lf 83572547584016) (lf 7748515317645549535288) (lf 10805813393)) (node (lf 614467) (lf 136351119769646) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 860290892853379092) (lf 1990891) (lf 1990891))) (node (node (lf 3154239495) (lf 3490135) (lf 909804096448970764) (lf 3154239495)) (node (lf 129204361715851) (lf 9150287705672744402968) (lf 909835983628353606) (lf 129204361715851)) (node (lf 44535388921925) (lf 810743594733699118) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449731119) (lf 93464864358442) (lf 7449731119) (lf 7449731119))) (node (node (lf 12147925125) (lf 107212584583192) (lf 7305676355290286866468) (lf 12147925125)) (node (lf 12416622771) (lf 837755296490520604) (lf 12416622771) (lf 12416622771)) (node (lf 12470404365078690807826) (lf 1117004865827602496) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872528070710259417176) (lf 107764958036036) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 51131384569869) (lf 16912769148) (lf 891803991053746214) (lf 51131384569869)) (node (lf 1116994424628740248) (lf 9298275991627431346204) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 51133398229021) (lf 9298276037806919712880) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023647) (lf 8117197971152999383048) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 1204357) (lf 17249018097) (lf 747672310840082440) (lf 1204357)) (node (lf 6936696433977169445004) (lf 918841538850160698) (lf 8560172049193664806954) (lf 6936696433977169445004)) (node (lf 9224227824150620029098) (lf 1135006070465789992) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101304989) (lf 74773166686216) (lf 15101304989) (lf 15101304989))) (node (node (lf 83572078723204) (lf 3424567) (lf 7305649320498383061004) (lf 83572078723204)) (node (lf 88255274414891845003001860) (lf 1134986279256391696) (lf 7305793462074738245692) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 136351656640566) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 1004393987374891044) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956877) (lf 3178861) (lf 7748398204264028389396) (lf 9731956877)) (node (lf 8781505959233624260750) (lf 119856968712216) (lf 120953527566416) (lf 8781505959233624260750)) (node (lf 121509793849541) (lf 963869282075672628) (lf 121509793849541) (lf 121509793849541)) (node (lf 140753663541480) (lf 1044940128856637490) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 31338296188949) (lf 10940022812) (lf 846766895805202468) (lf 31338296188949)) (node (lf 93696104730989123407855638) (lf 138548935098396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 120960373522580) (lf 8043744298613848326220) (lf 120960373522580) (lf 120960373522580)) (node (lf 16980599019) (lf 122608834936902) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630585349) (lf 3260685) (lf 828737103596027912) (lf 4630585349)) (node (lf 86441664369572614215221262) (lf 1080976073842098252) (lf 8117414167024857743410) (lf 86441664369572614215221262)) (node (lf 11658900736126696767540) (lf 1008918473160097832) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1827031) (lf 1004400582834143244) (lf 1827031) (lf 1827031))) (node (node (lf 13624369291) (lf 3506497) (lf 7305739392490930634764) (lf 13624369291)) (node (lf 88859811084653856798556166) (lf 9150404794865009737744) (lf 1044938474623008828) (lf 88859811084653856798556166)) (node (lf 7046995977) (lf 16912449600) (lf 7046995977) (lf 7046995977)) (node (lf 7584161833) (lf 122606553071652) (lf 7584161833) (lf 7584161833))) (node (node (lf 14161207443) (lf 3473785) (lf 7305757411287486660628) (lf 14161207443)) (node (lf 92487031301390908245950482) (lf 963853888912883736) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813078204559) (lf 8265123228703135580212) (lf 113813078204559) (lf 113813078204559)) (node (lf 2072819) (lf 1044940129259290680) (lf 2072819) (lf 2072819))) (node (node (lf 101715631349897) (lf 10939269160) (lf 90165859713060) (lf 101715631349897)) (node (lf 1515577) (lf 981870486714056732) (lf 1515577) (lf 1515577)) (node (lf 66526426882073) (lf 8265105228598277226574) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599005) (lf 127556167467088) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13221798021) (lf 3375389) (lf 8117450172732132589576) (lf 13221798021)) (node (lf 1318945) (lf 1008926176385433690) (lf 8560280139982768406578) (lf 1318945)) (node (lf 516143) (lf 1117015860944044072) (lf 516143) (lf 516143)) (node (lf 942183) (lf 105012756578316) (lf 942183) (lf 942183))) (node (node (lf 112710479093893) (lf 3408207) (lf 882782498147827724) (lf 112710479093893)) (node (lf 31338833158153) (lf 9150548910053085855760) (lf 945863679390908484) (lf 31338833158153)) (node (lf 113813212455051) (lf 138552827412566) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250187) (lf 105014501179430) (lf 16846250187) (lf 16846250187))) (node (node (lf 99516339626131) (lf 3539327) (lf 990873288056700948) (lf 99516339626131)) (node (lf 31339638579221) (lf 8265105198911463276568) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223437) (lf 8265060181606887161914) (lf 6510223437) (lf 6510223437)) (node (lf 16712130803) (lf 1044940129527726140) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111123) (lf 1597504) (lf 828753596807315494) (lf 14698111123)) (node (lf 66524279119897) (lf 8043744272225569259548) (lf 66524279119897) (lf 66524279119897)) (node (lf 120410684874907) (lf 9298167937122211463254) (lf 120410684874907) (lf 120410684874907)) (node (lf 909407) (lf 14966161496) (lf 909407) (lf 909407)))) (node (node (node (lf 13355901063) (lf 3424553) (lf 990866690986934280) (lf 13355901063)) (node (lf 15100813457) (lf 702640709391581200) (lf 7453376419664914595896) (lf 15100813457)) (node (lf 1663171) (lf 12080119860) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1004411578487455764) (lf 1990819) (lf 1990819))) (node (node (lf 9731956871) (lf 3490139) (lf 990868890010124300) (lf 9731956871)) (node (lf 1053937981793255562) (lf 819738698689347608) (lf 1044943972181147718) (lf 1053937981793255562)) (node (lf 51132458688581) (lf 8264961095818015064110) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194287) (lf 1004423674591936554) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838675991) (lf 878300893584719896) (lf 7231925407792333471780) (lf 5838675991)) (node (lf 12148170917) (lf 981870486713860124) (lf 12148170917) (lf 12148170917)) (node (lf 16309215443) (lf 1080977167783411776) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445145505848) (lf 990899676537126980) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86322065875085) (lf 878304193998700596) (lf 1044926379995037734) (lf 86322065875085)) (node (lf 33539064487979) (lf 12482723880) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057693) (lf 12818677855) (lf 68725987057693) (lf 68725987057693)) (node (lf 1827007) (lf 6936642379230459625480) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 6789167505832317108232) (lf 1204359)) (node (lf 8117414155484147122316) (lf 1135009371618508858) (lf 1044928579018293290) (lf 8117414155484147122316)) (node (lf 1548349) (lf 1116992771199516712) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 74773166751752) (lf 16980353229) (lf 16980353229))) (node (node (lf 2885787659) (lf 3359035) (lf 8560027917512914272268) (lf 2885787659)) (node (lf 125355399856260) (lf 112159850332176) (lf 8560172059089269456956) (lf 125355399856260)) (node (lf 4765294601) (lf 113262180548666) (lf 4765294601) (lf 4765294601)) (node (lf 16577798375) (lf 1004403882979688484) (lf 16577798375) (lf 16577798375))) (node (node (lf 10805715085) (lf 3285391) (lf 801722102901522452) (lf 10805715085)) (node (lf 16107552912) (lf 138548666662936) (lf 1044956066809086040) (lf 16107552912)) (node (lf 120960038027460) (lf 1116991671687970868) (lf 120960038027460) (lf 120960038027460)) (node (lf 2023667) (lf 1004406083345154104) (lf 2023667) (lf 2023667))) (node (node (lf 31338296188937) (lf 837759151358033948) (lf 7453367401470543560740) (lf 31338296188937)) (node (lf 135802102669491) (lf 810733699129049116) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215052822) (lf 9298122895628379537484) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 122609103208522) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483200005) (lf 3490065) (lf 8560117987306438590472) (lf 2483200005)) (node (lf 1564833) (lf 1008919577168183374) (lf 7748515314347014651954) (lf 1564833)) (node (lf 139100906021021) (lf 981897974504865832) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555735073) (lf 882810539720867852) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 42333143965709) (lf 3227973) (lf 8560117989505461846028) (lf 42333143965709)) (node (lf 127005875298439) (lf 1008885487811166224) (lf 1044938474891575356) (lf 127005875298439)) (node (lf 7047159817) (lf 123158993305676) (lf 7047159817) (lf 7047159817)) (node (lf 1117024664621465828) (lf 122606553235492) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 8117414150532183326740) (lf 7748434236364146507923)) (node (lf 133602945179827) (lf 1134990677303099416) (lf 133602945179827) (lf 133602945179827)) (node (lf 1071978770998050958) (lf 918834384642506806) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980582581) (lf 1004410481660166204) (lf 16980582581) (lf 16980582581))) (node (node (lf 828746454143238280) (lf 119857706909736) (lf 945846087607533604) (lf 828746454143238280)) (node (lf 66524279136309) (lf 1134992876326354972) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120901657) (lf 9150566958536455831630) (lf 8120901657) (lf 8120901657)) (node (lf 141304224522429) (lf 14966161488) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 891787498916200456) (lf 2617319431)) (node (lf 6509830173) (lf 1080987068958376032) (lf 846777890384609336) (lf 6509830173)) (node (lf 11806208975238779568160) (lf 1135043453861691432) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 860278798225293332) (lf 1925349) (lf 1925349))) (node (node (lf 918820095555379338) (lf 3539279) (lf 8560172032700990390284) (lf 918820095555379338)) (node (lf 10920940896786378440712) (lf 8855446040869469945872) (lf 107759387934788) (lf 10920940896786378440712)) (node (lf 129207314800843) (lf 138553095848026) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930637) (lf 105014501244966) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516339658901) (lf 878301992559493136) (lf 6789149506826970382372) (lf 99516339658901)) (node (lf 33538930286629) (lf 9298140881439586730008) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750395921) (lf 9298122885732774887482) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880279) (lf 909834889686761540) (lf 16577880279) (lf 16577880279))) (node (node (lf 8043618171440365453450) (lf 14362632278) (lf 7231970444888118886438) (lf 8043618171440365453450)) (node (lf 66524279021593) (lf 8855419025868775440412) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675162) (lf 9150593986731289870426) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 122610311331932) (lf 2105583) (lf 2105583)))) (node (node (node (lf 22541129293831) (lf 3326251) (lf 990866692060708872) (lf 22541129293831)) (node (lf 352291) (lf 702640711002193936) (lf 8560199078488010473528) (lf 352291)) (node (lf 15369609413) (lf 119858847760436) (lf 15369609413) (lf 15369609413)) (node (lf 7047258149) (lf 122605479264276) (lf 7047258149) (lf 7047258149))) (node (node (lf 13892706443) (lf 3277149) (lf 945832894810177548) (lf 13892706443)) (node (lf 25841409253391) (lf 981868287690604568) (lf 111056580640842) (lf 25841409253391)) (node (lf 51132458688525) (lf 6863008549512073887796) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 860290894866645042) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282175639) (lf 918841536568459288) (lf 801730899531415588) (lf 12282175639)) (node (lf 12685090997) (lf 1134992876326158364) (lf 12685090997) (lf 12685090997)) (node (lf 133605361377491) (lf 1008926169741606976) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905775456441) (lf 107764958199876) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572230797) (lf 1135014320561684532) (lf 91266713583654) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 14362001448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788972978204) (lf 1004392885984198664) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658067569) (lf 6936714436824497684488) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 90119) (lf 8658034753) (lf 8117306057544056471560) (lf 90119)) (node (lf 103914654638221) (lf 981891933365026870) (lf 7305739408983605051434) (lf 103914654638221)) (node (lf 103916399583387) (lf 16912449576) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353243) (lf 1004403881100640264) (lf 16980353243) (lf 16980353243))) (node (node (lf 2751668233) (lf 3162419) (lf 666609716033650700) (lf 2751668233)) (node (lf 1466531) (lf 9664004112) (lf 101162318168120) (lf 1466531)) (node (lf 5839118407) (lf 102266795671606) (lf 5839118407) (lf 5839118407)) (node (lf 15638241477) (lf 990896931314827284) (lf 15638241477) (lf 15638241477))) (node (node (lf 1187857) (lf 3473761) (lf 990868891083964428) (lf 1187857)) (node (lf 11745452199) (lf 98966247473176) (lf 8560280153176907939914) (lf 11745452199)) (node (lf 59929625501773) (lf 9297978767246163886132) (lf 59929625501773) (lf 59929625501773)) (node (lf 13577380161132323242088) (lf 97862910869554) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14429642887) (lf 1008895936929988632) (lf 828752497295687716) (lf 14429642887)) (node (lf 12685058213) (lf 112160655638556) (lf 12685058213) (lf 12685058213)) (node (lf 1728709) (lf 1135030259721961536) (lf 1728709) (lf 1728709)) (node (lf 1153058410315186360) (lf 122608834707526) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 1597579) (lf 3293443) (lf 6789203534629336137736) (lf 1597579)) (node (lf 516129) (lf 927853684363739212) (lf 7748461271151486107698) (lf 516129)) (node (lf 68723570860085) (lf 112155286831144) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 860268902083624972) (lf 1826911) (lf 1826911))) (node (node (lf 9597722763) (lf 3244349) (lf 765688908372852748) (lf 9597722763)) (node (lf 25841275035655) (lf 136349106503696) (lf 7748542341442337062972) (lf 25841275035655)) (node (lf 5973270537) (lf 13690830912) (lf 5973270537) (lf 5973270537)) (node (lf 16577781959) (lf 1004411579561197604) (lf 16577781959) (lf 16577781959))) (node (node (lf 5570207763) (lf 3506545) (lf 7231952420594004721684) (lf 5570207763)) (node (lf 32439284441139) (lf 8043591147639215128600) (lf 32439284441139) (lf 32439284441139)) (node (lf 120960037978252) (lf 8265060178308352278580) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577880243) (lf 105015709139000) (lf 16577880243) (lf 16577880243))) (node (node (lf 84628054252200188107194376) (lf 1008913529384468508) (lf 882795694166409252) (lf 84628054252200188107194376)) (node (lf 135801968418983) (lf 819740898383806492) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 8855446073854818779212) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 122609640030288) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074084997) (lf 3293461) (lf 846751502642413576) (lf 11074084997)) (node (lf 1826971) (lf 1008923975214694486) (lf 97862441107506) (lf 1826971)) (node (lf 138551150198940) (lf 1117010363385823272) (lf 138551150198940) (lf 138551150198940)) (node (lf 123709958095008) (lf 76972189941772) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 9887797112474236461060) (lf 3457353) (lf 846753701128798220) (lf 9887797112474236461060)) (node (lf 8486322024707295297670) (lf 8855355968876922372112) (lf 8560181070686570725444) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 123159127523406) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355549880548) (lf 860288695038050342) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 10182836931263069331474) (lf 3506557) (lf 882786896731209748) (lf 10182836931263069331474)) (node (lf 8929061901273753084066) (lf 9150503878454858579992) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843434573) (lf 9150503894947532996662) (lf 62127843434573) (lf 62127843434573)) (node (lf 2072757) (lf 1004418178241675324) (lf 2072757) (lf 2072757))) (node (node (lf 6107144219) (lf 12080930868) (lf 1044925280752042020) (lf 6107144219)) (node (lf 66524279136297) (lf 8855355975473992138780) (lf 66524279136297) (lf 66524279136297)) (node (lf 104575551798932480008470554) (lf 9298239990318203011150) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056879) (lf 120959097602136) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 8117477194329896861704) (lf 9597689991)) (node (lf 6509830161) (lf 1117024662070427760) (lf 846777892263657528) (lf 6509830161)) (node (lf 1597507) (lf 112161863598126) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 1004400583371014164) (lf 1990887) (lf 1990887))) (node (node (lf 5301739535) (lf 3359063) (lf 891789699281633292) (lf 5301739535)) (node (lf 10994736881380117200906) (lf 702645109048705048) (lf 8560280149878373056580) (lf 10994736881380117200906)) (node (lf 8634058123378647646346) (lf 138554572243056) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429788193594314358860) (lf 1004403883382341674) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 99516339626117) (lf 1008895936393117712) (lf 8117315080136474017828) (lf 99516339626117)) (node (lf 103916265447603) (lf 10469310492) (lf 103916265447603) (lf 103916265447603)) (node (lf 62128917192721) (lf 981896874993221696) (lf 62128917192721) (lf 62128917192721)) (node (lf 9150697582724241866934) (lf 122608700489796) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 33537050976269) (lf 16107462768) (lf 8560136018197622521894) (lf 33537050976269)) (node (lf 136901614280857) (lf 9298167905236374257692) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725987057755) (lf 9150666047623862812768) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056415) (lf 7453115184498247565320) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249050873) (lf 6936723444023752441864) (lf 77978150488493595035746308)) (node (lf 121506572181645) (lf 1116999922186387510) (lf 846770193803214890) (lf 121506572181645)) (node (lf 138001260109979) (lf 918833285130780712) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103053766813) (lf 1004410478170505224) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 684626317392527492) (lf 3424565) (lf 6567779557548658819084) (lf 684626317392527492)) (node (lf 10773132748219717271556) (lf 1008885487810969616) (lf 8560280143281303289912) (lf 10773132748219717271556)) (node (lf 963883583311200390) (lf 117659958689846) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15369543845) (lf 105013293449236) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389081661512728584) (lf 3162467) (lf 738671708655091732) (lf 10035389081661512728584)) (node (lf 16040452263) (lf 112160387203096) (lf 127550328864848) (lf 16040452263)) (node (lf 51132458639373) (lf 9297996781644673400884) (lf 51132458639373) (lf 51132458639373)) (node (lf 13577380161132188991568) (lf 105015306551346) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 13745439023113) (lf 1116999920173121560) (lf 7231970443788607258660) (lf 13745439023113)) (node (lf 1499191) (lf 123155772080156) (lf 1499191) (lf 1499191)) (node (lf 14832672917) (lf 8043708269816829296716) (lf 14832672917) (lf 14832672917)) (node (lf 8255332443) (lf 1004423676470984774) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 872488965) (lf 3293449) (lf 7231952413996934955016) (lf 872488965)) (node (lf 778267) (lf 1008918477656555596) (lf 828760195219259442) (lf 778267)) (node (lf 68723839311901) (lf 138546787123240) (lf 68723839311901) (lf 68723839311901)) (node (lf 778319) (lf 1004393985764278284) (lf 778319) (lf 778319))) (node (node (lf 11476787339) (lf 3408193) (lf 801717705391882252) (lf 11476787339)) (node (lf 56628003266567) (lf 8264952072126085890064) (lf 1044938474622943292) (lf 56628003266567)) (node (lf 5436383241) (lf 15033172032) (lf 5436383241) (lf 5436383241)) (node (lf 1908841) (lf 122606553006116) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3408249) (lf 8560117993903508357140) (lf 10403094675)) (node (lf 63225878470707) (lf 819738699360550936) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644900102929465358) (lf 8855364995867386429492) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980582643) (lf 105015709204536) (lf 16980582643) (lf 16980582643))) (node (node (lf 88520954912905) (lf 1335336) (lf 909817290051633188) (lf 88520954912905)) (node (lf 9076653869361651925142) (lf 8264979100320919928860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348761) (lf 9298239989218691383372) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020102025499227553852) (lf 120959097602128) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 13221601413) (lf 3424537) (lf 7453367386077380771848) (lf 13221601413)) (node (lf 1564815) (lf 1117010368419266646) (lf 990889780731117618) (lf 1564815)) (node (lf 532543) (lf 1117012562409111592) (lf 532543) (lf 532543)) (node (lf 843877) (lf 122604942458892) (lf 843877) (lf 843877))) (node (node (lf 86321394720901) (lf 3293515) (lf 8560136003903971360780) (lf 86321394720901)) (node (lf 31338833174537) (lf 9150512881256066826256) (lf 909834882774548548) (lf 31338833174537)) (node (lf 99740291233316286277107722) (lf 123159664394326) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7181262891) (lf 1004410480183771174) (lf 7181262891) (lf 7181262891))) (node (node (lf 86321931657363) (lf 3408255) (lf 990873288056635412) (lf 86321931657363)) (node (lf 1482805) (lf 8265069170114444247064) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 1008908577555349562) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 990896933999181884) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 12214362166) (lf 6936804525309719674918) (lf 12550643867)) (node (lf 66524816023605) (lf 8265069172313467502620) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139083) (lf 9298140915524447191126) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 127558314950744) (lf 1007711) (lf 1007711)))) (node (node (node (lf 11208351879) (lf 3309861) (lf 990866690986868744) (lf 11208351879)) (node (lf 15100813469) (lf 684626312492679184) (lf 882806687940509752) (lf 15100813469)) (node (lf 680003) (lf 138550143057966) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1004406080929234964) (lf 1925315) (lf 1925315))) (node (node (lf 5301723143) (lf 3359067) (lf 8560199054298754662412) (lf 5301723143)) (node (lf 129205167022219) (lf 9297861658262689251352) (lf 108857557385286) (lf 129205167022219)) (node (lf 51132727140427) (lf 6863008546213539004462) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194347) (lf 122606955659306) (lf 16175194347) (lf 16175194347))) (node (node (lf 6641530511650192507012) (lf 10939990040) (lf 765702101975515172) (lf 6641530511650192507012)) (node (lf 103915996995749) (lf 85766202261532) (lf 103915996995749) (lf 103915996995749)) (node (lf 12470512451469747699730) (lf 1135019264605519936) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872528070710259417144) (lf 107758515585092) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85835946946058649289785356) (lf 918841538044854318) (lf 891803991590617126) (lf 85835946946058649289785356)) (node (lf 136351858475160) (lf 11677319208) (lf 136351858475160) (lf 136351858475160)) (node (lf 68725718605853) (lf 105014501302310) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 8559919828922833928200) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1335429) (lf 17249018081) (lf 8117315064743311228936) (lf 1335429)) (node (lf 8117288054694580748428) (lf 963877535123947578) (lf 891806190613872682) (lf 8117288054694580748428)) (node (lf 9224227824150620029082) (lf 100059853537320) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218701) (lf 122604673957896) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 83572548509830) (lf 3506487) (lf 7453223273088327909388) (lf 83572548509830)) (node (lf 10773348927598900822020) (lf 98965710602256) (lf 882808886426894396) (lf 10773348927598900822020)) (node (lf 5436399685) (lf 138550679928886) (lf 5436399685) (lf 5436399685)) (node (lf 7986798631) (lf 860280998322323492) (lf 7986798631) (lf 7986798631))) (node (node (lf 9731956873) (lf 3244397) (lf 6789203541226405904404) (lf 9731956873)) (node (lf 16174669969) (lf 123155503644696) (lf 127550597431376) (lf 16174669969)) (node (lf 112713566560397) (lf 981883680853590068) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896947) (lf 105015306715186) (lf 7986896947) (lf 7986896947))) (node (node (lf 31337759285257) (lf 13087506460) (lf 8117414159328276348964) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 7527055294175667142684) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 8265105227498765598796) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 111057050402890) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1409392645) (lf 3293453) (lf 7748461248061741924360) (lf 1409392645)) (node (lf 1319067) (lf 1117004870861127756) (lf 8560136024794692288562) (lf 1319067)) (node (lf 11658900734477227950108) (lf 1080976068271767592) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1827023) (lf 860288693293219852) (lf 1827023) (lf 1827023))) (node (node (lf 13624500363) (lf 3522881) (lf 828739302619283468) (lf 13624500363)) (node (lf 88859811120682653817520134) (lf 837748699823554576) (lf 103361341489212) (lf 88859811120682653817520134)) (node (lf 7047159889) (lf 113263388508236) (lf 7047159889) (lf 7047159889)) (node (lf 8121032745) (lf 990896932388569124) (lf 8121032745) (lf 8121032745))) (node (node (lf 12013756563) (lf 3506553) (lf 846758099175309332) (lf 12013756563)) (node (lf 92487031319405306755432466) (lf 1008889885857677336) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532717199) (lf 8855446060660679245876) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990837) (lf 1044936275599810616) (lf 1990837) (lf 1990837))) (node (node (lf 6789122479188201341064) (lf 113260637044776) (lf 990882084149657636) (lf 6789122479188201341064)) (node (lf 35737953558581) (lf 1008892084880932892) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967257) (lf 8855401038958056620110) (lf 8120967257) (lf 8120967257)) (node (lf 16980598973) (lf 127550328922192) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 8560172030501967134728) (lf 7231862348606289805445)) (node (lf 2214830105) (lf 1117012567442522202) (lf 7231970454783723536440) (lf 2214830105)) (node (lf 1564859) (lf 1135030259721961512) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 122604942622732) (lf 942187) (lf 942187))) (node (node (lf 702640716170477700) (lf 3440975) (lf 7748515293456293724172) (lf 702640716170477700)) (node (lf 57728185999397) (lf 8265123208911926280208) (lf 107758045757508) (lf 57728185999397)) (node (lf 129207314784459) (lf 123159932829786) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846250155) (lf 122606687223846) (lf 16846250155) (lf 16846250155))) (node (node (lf 10537312403) (lf 1335363) (lf 1044916484390453268) (lf 10537312403)) (node (lf 33538661834789) (lf 9150548914451132366872) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965261) (lf 8855355991966666555450) (lf 7583965261) (lf 7583965261)) (node (lf 16712130791) (lf 105015977803836) (lf 16712130791) (lf 16712130791))) (node (node (lf 12550627467) (lf 13691543628) (lf 8117396146029278461990) (lf 12550627467)) (node (lf 35737953443865) (lf 8265105201110486532124) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407790235) (lf 9150666042126304673878) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138689183988937637950) (lf 1044956072647655516) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13356032135) (lf 3162411) (lf 1044909887320686600) (lf 13356032135)) (node (lf 1008894837687255184) (lf 85771570872336) (lf 891813886658396216) (lf 1008894837687255184)) (node (lf 1728707) (lf 112162266251316) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1004413777510744084) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745239183) (lf 3539291) (lf 1044912086343876620) (lf 11745239183)) (node (lf 1053944578863022218) (lf 83567179005976) (lf 108858899628102) (lf 1053944578863022218)) (node (lf 59928551710789) (lf 9297978763947629002798) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 122606955888682) (lf 16040943823) (lf 16040943823))) (node (node (lf 5838921751) (lf 878301993096364056) (lf 7305712384087305895972) (lf 5838921751)) (node (lf 12148170901) (lf 1008892084880736284) (lf 12148170901) (lf 12148170901)) (node (lf 14430134419) (lf 981902372551442496) (lf 14430134419) (lf 14430134419)) (node (lf 13872528070709319761976) (lf 1004423676336767044) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 103914386186389) (lf 918841538447507508) (lf 91266713518118) (lf 103914386186389)) (node (lf 33539064422427) (lf 524328) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725718491165) (lf 860268901815189512) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445859000902036996286) (lf 666607517010395144) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 7231889363602151653384) (lf 1335431)) (node (lf 8117414157133615890572) (lf 123156241842240) (lf 6936804531906789441586) (lf 8117414157133615890572)) (node (lf 35738222026805) (lf 1135007169977434152) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832738461) (lf 122604674023432) (lf 14832738461) (lf 14832738461))) (node (node (lf 5033271307) (lf 3391803) (lf 738667311950757900) (lf 5033271307)) (node (lf 1026919682161262724) (lf 113259361976336) (lf 7453376421863937851452) (lf 1026919682161262724)) (node (lf 5973352519) (lf 123157785346106) (lf 5973352519) (lf 5973352519)) (node (lf 15638257863) (lf 860290893927120932) (lf 15638257863) (lf 15638257863))) (node (node (lf 10805715081) (lf 3375473) (lf 7748434233061047418900) (lf 10805715081)) (node (lf 16107552912) (lf 6715425574329711493144) (lf 120953527566424) (lf 16107552912)) (node (lf 990904631520952460) (lf 1135006070465888308) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056435) (lf 882810542673657912) (lf 2056435) (lf 2056435))) (node (node (lf 48932092846089) (lf 89620667170844) (lf 882795692287361060) (lf 48932092846089)) (node (lf 101717107859607) (lf 7527082315773431414812) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 8265123241897275113548) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 1044957722653294666) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4630683653) (lf 3522833) (lf 828737105475076104) (lf 4630683653)) (node (lf 1826977) (lf 1008919579315667022) (lf 882803390747803698) (lf 1826977)) (node (lf 139100905971869) (lf 1008919572671741992) (lf 139100905971869) (lf 139100905971869)) (node (lf 106390194929471084095537184) (lf 882782499154460684) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 9887580933094851559428) (lf 3260741) (lf 828739304498331660) (lf 9887580933094851559428)) (node (lf 819750800901554310) (lf 1116971880478670864) (lf 7453376426261984362564) (lf 819750800901554310)) (node (lf 12101532535098593296452) (lf 131955086458956) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 1117024664621465828) (lf 860280998456541222) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1220629) (lf 3375485) (lf 8560136008302017871892) (lf 1220629)) (node (lf 133603213615283) (lf 7896125281440327368728) (lf 133603213615283) (lf 133603213615283)) (node (lf 1071978770998018190) (lf 1008906378532094006) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2040037) (lf 1004411581171810364) (lf 2040037) (lf 2040037))) (node (node (lf 828750302635278472) (lf 123156241842216) (lf 990882084149723172) (lf 828750302635278472)) (node (lf 35737953558569) (lf 7600977378459460927516) (lf 35737953558569) (lf 35737953558569)) (node (lf 1794139) (lf 9298140911126400680014) (lf 1794139) (lf 1794139)) (node (lf 16980353213) (lf 115461539430482) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 4764803079) (lf 3359007) (lf 8117459179931387346952) (lf 4764803079)) (node (lf 2214797329) (lf 1117015863829921888) (lf 7748479288848530505784) (lf 2214797329)) (node (lf 11806492703664705601592) (lf 98967723868206) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 1004393986301149204) (lf 1990885) (lf 1990885))) (node (node (lf 918820095354028164) (lf 3162451) (lf 882782500026875916) (lf 918820095354028164)) (node (lf 1400875) (lf 9150593946049359642640) (lf 945863681135755332) (lf 1400875)) (node (lf 120410416439435) (lf 131956428636256) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 122606687289382) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537345173) (lf 918823943845543952) (lf 6936723459416915230756) (lf 10537345173)) (node (lf 33538930286613) (lf 8855446045267516456984) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843418129) (lf 8265123232001670463546) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577880247) (lf 909834883244310596) (lf 16577880247) (lf 16577880247))) (node (node (lf 1286173) (lf 14362894422) (lf 7305757421183091310630) (lf 1286173)) (node (lf 94300641436780481776877608) (lf 9150566931048665137180) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 9224371956933029609626) (lf 9298167939321234718810) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 6051162634893771505672) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13745036271621) (lf 3359023) (lf 1044909887589253128) (lf 13745036271621)) (node (lf 417827) (lf 7600761199080276983824) (lf 945857082321141816) (lf 417827)) (node (lf 13758931077) (lf 123157382692916) (lf 13758931077) (lf 13758931077)) (node (lf 7315693637) (lf 1004418175557320724) (lf 7315693637) (lf 7315693637))) (node (node (lf 11745222791) (lf 3318163) (lf 990868890010189836) (lf 11745222791)) (node (lf 61026049810471) (lf 1008889885857480728) (lf 1044946171204337738) (lf 61026049810471)) (node (lf 59928551710733) (lf 819754092523339828) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040714415) (lf 1004406082942500914) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429659287) (lf 927848735823216664) (lf 6936804524210208047140) (lf 14429659287)) (node (lf 101716973625493) (lf 98966515908636) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929206034056095482002) (lf 1117012562409111616) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018089) (lf 107759388057668) (lf 17249018089) (lf 17249018089))) (node (node (lf 121508719730843) (lf 878304194132918326) (lf 8560280133385698639910) (lf 121508719730843)) (node (lf 94905178124558541550600218) (lf 14630469672) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305051) (lf 860278797419986952) (lf 15101305051) (lf 15101305051)) (node (lf 8658067553) (lf 7231862342004387381256) (lf 8658067553) (lf 8658067553)))))))
set_option maxRecDepth 524288 in
private def p37210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d2a43ac93310e9518e0bf943b037123b648588ec912b24cc44a546180de094aa2fc1cf04290c4e3fb831304a5517603b86ab0929516e07f80fb0059516600c86610539515e22c875b02fa0ebaa2ac629101a18fa324c6130c91514e2a78ccaa8a3096c21081c503e1513e0ec80f304a5217645c885ca87309a4a1c544d84e206daa25c7990829512617584148c8718a432154478d421b0aa22c6f10dde19daa21c45902fa0eaa57bc905126324cc4984af5a886511457b83c315e951161ed83c9182d510e1ee83c707b22cbaa20c6a10d7d50fe035943d808a023aa00c30f0e220c6a59dc68f28012cc659d8b30a86b50d45c9543b8c6a4c04a1687610b4d35e613981ba9ab735e42108d5aa76b20449da942b0ced50e6314880d0c7e4f1c231543788ea1b6433b5435996610846514d438096026220bc457082d30b611b8241036d3076139864890fb22ac43e4b3b96760f5c1e08c1c967730b41e28d4296632cc458183bf167550cea15942ca8630074047542f8fba1f02a16c06b058950ae35486a50fed0cd613f8334a85309ac0db54278f32105a9dac811276920be47f882ea84b09c40df5423876205f40c28094a8430a0c35082c0a83f0394182541b84da10f4311941a8833115c20c541d88ae1e6420c541b839e086aa0cc6d9016e0bda150c2810d1a0dd415054178dfa1be433b4d1d84fa0274173464d90321932682d35710612cae99b8b2b1a3a33fc1ed8d049a3b0f041e48d1c96574cdc5958b1f07862c82a0ac7e30fb21e1aa09c17f0b49504627e84f925d1503e01d847aa81b08dc12081b8a81709f405282e688f719fc23d481f8a2219fc366846904fa027401d881e918323fc4605409846e09040df429f8d1e015414f5407a6f60522423c8ff108d501638987110fed0a660268298a807230c424c8ab1091500602a829ca7ff199433387a4a6031aac980453d8c6203e429e53fd900211829f7c28107164fba9fdc6810d9a09f404e939d05ca4d5c43353f9910e21029fbc793101e1fda9fac4730c6e18d424a47858efa1e143fb53f3814a0b92443c93b110d4fc665e86dd19c50dfe140837f27df014414f53ed84e24fae07c81208383070416a82cf22c107068e882cb230106f60de823903814fa609d857e872b114c1ca53bf889e4efa9f3c39926014f9696b851121e54f8e05684e2a7c307440e684e2a7bf18d49a3802d0396094a9eec8ad10ff253443f53db847a093c09048579286215a9ecc17f037d1e4e3ca87930ced4f5e2f48cba81c31b4438040dd81ba004c07042c385060b0a99fc0ad09c94c06141933ea1d343a496e93d1259543a687484f909ee43e2874d3010a2243a29eac6850f061afa9e9c1c70b954f4627f84f721a94d7e31b810326bd4f3e05684e68af31e6c2bc85dca79b414483985111fd14f2e9e592dd0a1e43e29e5c50d0a26435298ad0f5262a144496c53c98c5209a49df8641278f22d4484c90b12114f1634493c3809a0a729e0c453077e4efe1348464a77b09c409081b9015a4eee025812d00594ee63c881c907f94ede22b87a1276b1bbc3fb53b38c62185432453b18c66115c3d187f6927b014c241421f8e5a04ec1a4421d843a08dc10f48698cfa0a52416c869127a20b243bc8770d0a4a2a9d7c7990fed4eb610980dea757245c43553a991ce253442553a785a647529d2c50325194e8e25a926ea7430b64149539f8cb2245449d890e852309e4148539d84f200e414b539b8d961b829ccc0430236036a9cbc1df02954e56234847aa7271b34370539184d606ea9c7c0d703ea0804129538d880e094a9c5c8bd122f24ac48b4119840e046406b53858cc6197417a48778d164e1240fc2e710ee207c45d847aa7131d940c483aea70f12b49455385a4de12b4940538383d20312464c8c91276219a9c0c1af0352094a9bfc765031216929bec14b26f721b4422c91d10894de6464893b10614dde3bc877f0fed4dd60278482a6e705d43a79371834a1dd49b7c853121624da9b6c45302e61d441cb877511222534496536b8f2e17729b4c6890535026605580d6812f02640088096a6cf18c4326536388ea4d8a373c6a1073e01cc16246e38dce194437153658d9613ec37253638db202dc27253618f421052097c16f004604b408e80d6825b04bc0968252a6bf1bfc29e535d80ea00b299ac28706ee4cd29adc6370a794d369a68876a6b324ec4645357927621da002c00500021b3417248e382fe094a412c82511c54d56140837f05314d4e465892b11c14d46344829c905320a443d534f91924d3649d8914919f0a0414c48299052233a14ec281053921ce49d88729113222443cc92b10f14d2e14082a0a693241c41dc92510754d1e0c1818700594d160c2818100594d0e0bd817900594d063cb81d10bb94cfe03b82c4a67b18cc268853c88c7113c231533b86d604c41a45339a6720f3c1db83cb18394ce699c8d43077230b299cc3bd07a6305a99bd33726720f541de8b2ea6734cdc6a183bb16754cde1e783b7079a2cc299ac1310e460d22999c2390482086a998cb471b5216bc6cd532f84d605f40df532d839a07442735325896e4a72149c27905250d46992932d06a20d748bc532da4620d4c8c9532b8fc21f640e78416a65315842a58d90a64f15542ac854315954c96912918506ae4972991c26908c1) (ReplayFast.packedGroup 6 0x542611694e8aa0f21c44615505849206daa81c791098e172aa80c46129ff214c0d254fda68a0ec2a7dc0f10a6153e63d185e0a9ef16ac243875329eb05dc2ce54f38f1a17d43ff94f1920624743d854ef8ace5282a76c17d075d53ae02580d8a9d3118ca54810ca97f1b743fe85f7038e1e2c26387b3297e172aa73c85d129153960e485caa93b52740dc54e3847609240dc54e182fa0ec2a6fc6a129bb01ac1615463a8c61902a46c8192919536e37a8714a9b31a8416154d782ea0692a6ac80108c5534e0e885dea9a3021408754cf8d56124aa66c26f0c8d532e1218120a993071c2f794c78f16172aa62c2d920e5530e2f18646a98309bc30a8646a97f22ac4a354bd89a2177aa5dc68129734e74a5bd3ab0dc952d6135815f042d52ce26a80b8a96313449af54af84ea1c3e308864a8e131c3c3e38708a95b202c23154ab84ea4d9aa54c83d1169529e30d9488a94b203423154a3808e4d2aa50c80d2936118aa4fc1bd293b05f41f5549ba78e1902a4cc83b021d525e07c946ca9172024374948b0e19525634286c2a92702b406f4929916e24a2a48c81d1175523e13a864aa893011ca24484d90ae2132a46c2750c91522ea418642a91309bc325485390a622d2a43d43b0125521632094839212249aa40c6ed060951fe350942ca8fb1a1c34f86c2907f043c41f870ca8f7209445f54798f161722a3bc703064551d60238051037951ce12481bea8c71ecc48e8902a89f034c10b54498d124d2aa1dc06700d2094a431c82710c550ce11a8912a8470434385883f907e24a2a0fc6f30a7d504600d808ea81f09aca3353fd819a00b29f9c6f30e294f4e3c5890aa7a3011c46753cb8ffe4f262fa863ea7830b7c1ff53bd82761cb41a553b588ea4ef29c7c283276904be025812e8627116c189537380964e3a9b6c28328c54c8e22c9422a62b0a0ca194b318b6a4dca57ac283287525561e4936c92a7113c9e44951a7964c52324c6310c91253e319944e929b116ca24494389fe50424a0c511281d24ee22a941e92672bd4598492b889e4ff223dc46908f5249636793f2921718ac9e9486984f221a247fc80d278123d627893d08233010c08c433184fe0cc2147c279051d119622784648607115418142e384fa0b8a173c27d05cd0b9613e82e48c8318a4320439788a60e5a15bc27b056d0ace13d82b2856b09ec15a430588aa0c12266c46d09990c0622a8300852b09e414a429784f20a5a19bc27f066d0cce13f83329173113c9914461889e118222fc44f08bd1176227845c8adf11bc2b7456d88de15b22e3c62b0b8d172e31585ca8a5f18bc297485f9172217a45bc8b9116d226645c8898910b22e4442483f917220fa11ac90b0469216e485885a91b7242c46d48ab921623d241ec90b1079214e4858852801f22ac0074871915621c241cc8ab10712236455888c904f23fc413483791fe20da491c9251245236649288d8918f2494463488f9266223a474c93311d1231649988c4923b250c4a048f1928623c244fc943113d243e4a6890e9057253441548ef929a23ba473c94d11cd234e4a688d2913b253444e4891929a224247ec91d11f922a648e88a89137247444d48fb925623ea465c92b1195229e49588a6906724ac41946599276196240ec93b1039237e49d88de8faf25543eb494b929e1f5a489c9530fad24464a887d6921f252c3eb4659921e1962432c9130cb1218e4888658846b218c11a486190c208d242fc865046920ae42f8234801f20ac0074827904e003a411c823001d2086410800e903b207400754718a4e139a1fec45107f90ffe22883fe8b9318ac2e4459b8c5a166a2cec62d0b3914b6317852c8a6318bc29853298aae4ca2267c46d099d132e23684ca8ae311bc2b8463f8c5218faa2ac26928a9512e22b944aa6d718cc9b5464d8c62193260ec631183950be3f2942ea85b0a0ca1654138c6a504aa1bc285286d509e22b9426a837034ca0d53e78d564f9a14cc28105314efe40693bea8171b3ca0553e188ea4f829f1c47527c54fa639693e8a79f11d49e7539d8d024e72a37c26f27654ee622893b8a6d30a049b4533f88ea4cfa49ec47112794dd623893748af318cc2bc536188ae4d829a0c60f26814d560289354862b116c18a429b85020a6a2a0c6370a810bc614282f085eb0a1417a42f3850a0bca241c4710905176631985d889d311d427444e388ea138a270c47509c14cee143933a8a7718dc29d45398c6e14e229fc6370a7d0eb622c83ac876311641d843b388b20eca20dc4570835105622b84148827115c20942c585060b12160c28305810b1e14182c685ef0a1417b4345850e0d121a4c287069115fe23b857e857f0a0c15f449388e6124a2d4c6350b51169e31a85a68b4b18d42d243ab88b20eaa1d7c459075d0d36143834c868f0a1c1a3434b850e0d2a17cc28505f112562398494892311cc248448d88e61232247c473091d139623a84e489cf11d427345a18c6a16822d1c6350b4551b6379933c8bc318cc2f045dd8c6617722edc6330bb5177e31985dea65b11d499646478c62191a322c6310c89192e318864aa8bb11cca2e545787ca515aa0cc28528314fbe34693ee853f0a0414f537f8c6a4dfa10fc287043d4e2622c93888dcf0a0c373546b808a50c40b75469920a213e499884ea8cf057c0dc54658cce)) (q (ReplayFast.packedGroup 6 0x247e48f870c86031bac18088850fad585e22b8c992c42585ab17d62f009a1a3414e563182360c62b10c45708b65882b17cc15070e38b4b178ec7182a115c11e824508b23b2c1c58e5d042a079c5c08b83170a0f0c21194350e7a2e52b17c381182958b63f987e108b64f14771562b841a1102687c4211a1d58a6288858f1d99589e04e80c4ac4b115c22d86c90d960be405b8ed2ac470fd468ec6cd1a392e76419886a97372e745cd84231749588605582f0ac3f05249bd8868ac3b00f40a4937b0529586e34f84928adf1c6c095856e965b066c0a44b2796522c9c2f38b2c982b3054b078ec2982b558c749845708b2116c60a835b06a60d5c72e8ec71d960fa40d98441041a4f6c18c4c1588b230546385619818a1e9c0ef8444ac2f0fd475f5615802a4d2ab08c6811dc9305660a96110fe61f8422d87831dc71c5418d4c159d8e3b8c3f0823d2c2a30541df8edd1daa4d9c68c863b0b223b8260acec72c2a3b8c57987e1047a305460885910c953056b088ee302be1cec2c88b69182a17d477056159dc63b1c579824b047a06ea579caf3077e0f145904af395e60f0460656119dc6116464183eb1d8e0f0c1e38c0c9dc73b8cb088e929dc7583c761845906a60d6c7638e5d07d20fac0d987831dba37fc25e8ee2ac271cec2225611ac1e3b0c125823d08b24fbc3468e5d26960d540238ec703720fa2b07c45708b258363918346ac1705940dd560988b2116cb03c06b057d57462da95d0ac0b10b4495445188a21e344875603912222b2a74c26529d1580645b87d6abff541c14955358e5654d2afec03d051d07ce05e825903e557ee3459374abf32064a4755f78e6a1d14a0b55f58e9e16c43b655f3a202079c8ab553781e254daaf8c17f037157be48488ab0c8208842e555ed8162029c29055eb81a609b410d48eb81ce23ac47388d9120214c43e395d4905b20b414a535d84a604d49ae55e983b61e8c2ee54f18ffe53c2af3c0f301ea00b2af2c6152913205ca4455e3839a072caf0c08d011600b230bc2731026185aaefd4a908c957760e2878d07f9576e3ff85e70c81576640b9366abaf2034aeac2670ac6190aae9c75302ee0e5aae8c1750e9e166a9ddc0ab050a4eea9f8d3f119bd2f462b0854917a1573e1e481730ea20e5a6e9c6b118a52d566e98b610b622d526e9c5b30b7a374aae6cce10b7a2c5a576c5b90b6e2bb2845c1eb03da422a476c74f2b8224dc48488ed0c86088c2cd55cb971a33742f48b94971b179c2fa8b8c9bb316dc2d58dcd0bce3762ae1c5b92b8557260c485a8a8d3098ca344aef8bce2bbaa31c78b28c5571e13181a4ab8b098ca6b55c38b6e2d5e2d58b56ab831d3c3b855bf83960852adec5bb266104d609c813504a556ee982910309f24b92adcc6b509812f862f885f30bca2f82adbc16b042956d60e78439042956ce130842d10020f3423055b188ae073c12955af839e1062acec61f01aa11fc293546784d64ff4a33558b8c3e5434ace802caadf0bd437b956ea9cb1bfc081853ea96703f4a5954a582ee562aa11c89f115d507621e941c9b8709a4a524adf8f225392567cacf15be15346e14acf8ac615245674ab5876e2ad2363c2590ffa02f4a1146c58d8a196c36341638cba004c274852482a7054c0b1802caa8f551c08655ad8086035aad5c5730b495686ad081d5068956a602e82b6ab4f020c0d255a1843e56841a355a58dae0bdaad1c14104ae07c2ad0c72b0bb9567e46c8906ab3b072c0ab8216ab3705d411a559982620d12acbc89d277156560c485a6ab2705fc2d354f1a9e218fa44cc8990fad518e3ff9462ab135624ac8c5730fc61772ac7c47708ea176aac6c1cf04314ff630f824102f605e4a5a950d27f9562e3a98394ab1315cc2ed85a509b24d1aac3c01d02dd56162689580909b21340f75513aa26235a46ec85f11b9560e0ea8252ab031f643ee85df2aff090c9ad557d8096035aabdc2430bbd55e62b9937eaaef209c43d555981a65562a8ec26f2a3953fea7f8464aaeb0114a1d802caae741248f282cb232d55c642788b108c955be36c935aaadb09d4326556b90321912ab4c4d10c8e191411b87d90bbd559e0be81baaacb09d4a9455638d1a0a6a9c2c8cf0536004c9c2556184ea191aaafc8e91209557640887c0aab741c480182cd2025185e30b864aaab308742c98526aaaf23c448153b384de20649d9555584de1864a8e555388c655460f9954f90b622d2aa6c61d0a4d508e36e94228e4f1c9c3b353df819e4f7aaa5c1cb039a00b2aa4c253074a0c52aa3c83b10c1235647888d4907f1ad4042883ea83b073ca0e55458396055c10c55438fb61f8c3e05541818a1b94a9fc839123554f6400842329d154ee3ae87f6aa73131ca9bc6ed0a5d54d639387f686071bb41815533916a2424321553180da0242a97c7a1083154b62b9952b8bba1f8c2d246038f2e180c3e0552990261922a11c0e50dd6508aa6ac42f29a9549e46284c0a9e710a4a7955258fd60c52a91c051036d54862fa951f8ffe1902a8ec8190c95238e31a88e2aa3720043d9c4630f66546648e88aeaa2f231c483551582b6053c016457ba8da134408080fd0bb615ec016551391d21672a53c813294d5446041810eaa1f057c0de54bd83a252f2a50c269294151a632194690349543606a8169042d542e4098617291d) (q (ReplayFast.packedGroup 6 0x3be4b2983ec9733115c11e824508b22e6467e8cff043218842118d06944b382c74b8df72c621a0c0208e37144a0d3cb2f8e68944b1a0c0208f2b10de23049ca8f15144a3a1a78ac0411e5621bc42384571e2a3be4b1f81df1c5338a4220563f829a066c7874f2b8d063c5e02082969e2b0494341804101d2219c4378887108e23040a58149272a58f41c883350e361f8411e84591e2a160c3258f170b7a16e46a687431a053c5e11e87e10c9611647e385f319213c56795819b1f7d38de0748e331c4e38dc092835b05920a5443788472c813a3eb2687709cd339a4747835b1e2d39a634180412c7e4e5446188711e2a39a4732563f9d0e3c561ad8f149d0f3a1c2868e8eac630df422b845908863dce39d83ea9c173a5c6fb8e3d1e0203a47388e0b07223c7c1ad803d1ee658fc14b4f739e0239c4092835b007a21bc4238149031a3afa705c0e908b63dcc16596311c153dce1ad803d1eda598c79c828f024a219c4378887108e0cd40a5871b03d63da42c18f72acc700f41ad812508b258fc14a886f108e05240cd8c7106fa3c7ab30c88710cd3a2e12d95528ae304ac2b84e698d0601040748459052e0a4c1a78353059a39a41f587831d153c56341804101d21164789850d272a230c438829705260d841668ef907d61e0c78a565f88ae084c72ac7bf088915c638d85709c630fd471884291caa597627b86cb0dc9596e074827b08ae116c15682ab10ca2074364809b05f1596622b965798e6595663a842116fd594e3c18f0f09623c52b28c00b066d593e2118c74ac9b22dc49c564b99d60a94605488d866e22344325643900e1192b08c42f19493a5e74b8ea2ac1f077c220553d871211125ccc45708b233f467f842117313aee132953c9d2f3aac2558eb29c531d1c2234df79bee590cb248ea31c52583c1a7837706e6584472c8e9f2c423a5c75d86cd2c9600fc22b9395118622f4424891702961b942179616ac97140c755564988ae11643918375068d591e43982b4ac8737dcb21867f08ae1164391834706ea3aeab21c3251d460dd476c4df79bee1a0cb1fc6811ef937de6fb8edcac73005401180daac67006c06d4d538086354ab17c0150046036270cd39527161b826fbd6332c5e38646fb8e269c3358fcb19964301d2010408382c906c20a54437882f2c7223044238e192729584609196109c3313ac1b08041023633e422b84591c32049c391814b069a077cb22c0150046037ab21c0e900820b241b0829510de211c67c8e4b024e59060a4819b1c9958feb19963b2c7b3c9c2558f2e9bef046c6fb84af1cf158ee22b84590e460db41a35633ac5e38f47388edd020e0c94b19803d01d23b641b68f1f05920a54437882f2c72046c705563980ba065c0445633869e3b62b17c459266958a62e084cea7570a44180d3ab0dc103a63f987e101d20c02722c0c50bde4d92718ce311da63912b12c919106e3b52b0fd62310f620dcb134def8f5a37bab08c45708b21c8c1a655bd813a027c7748ed31eb94cc60b281b69dcb4d5c1734ee387920f6c6444ee180220a7276ec45b063130269b781a095e72bcc60443458cda1d2a163c347068a199c00e82c69db3115c22c960d1e013b5604e80c09da7115c22d8ecd8db202dc17c4ecb8d9a196269dc5971b2e56f459f40e99a7603a2763c0110905165e2cb93310b5a16d45a14ebf88b23afa761c62f01e208d275fc3ef1d271d0c1f44e5d824a0d6cb0f4e2d904e21ba3f4c7e9048a161c2c685dc9bff1aac03b82c69a77116422d942081d303a472e8d3b0b263b326f7c681052e4eac9b24d538122351600d80d89a773b542558edc982b027c4378837018903b60368492814b029436784ce81d358bc749803d1a7630541a780ed1dc2354c43788470292052c433888701d23b740cd8ec706fa0db47658ec308420cdc38d85831db103b669d962f1d2600f460a834f01da37fc6a9886f108e052c0a481eb032e35126a9d62f1d2600f4b08962f1d2630541a782969a8b3b2c1be8ec681db58bc749803d182a0d3c0768ecd0d06351443782969a8b58bc7498683007a23049ca850d1dc903b62f18c1504961fa422b82450fde1a2c3a187470b0e3b7476c85dd0b4a35140ef80ec9a8b012469d962f1d2600f460a834f0296210c42288fb10da120c2758d451da617046ec85f89a8b58bc7498c15069e145c716939d1dc9289610984570f7e111a190c1df06410c0622d8ee281d358bc749961101d103b60f584471d9503a6b178e93060200f460a834f052e21bc75f8847182a0d3cb178e93007a34ec0a5814904ae09e46f78457089a116422d87430e8e36345128d531a8a33ecae781c502e6225c11a80ed01d2209a75fd62f1d2630541a78301007a0a5c43788471a76115c0a4814b1d7e3b2cb0bc42919313afe60a837d1d8e066c76e4d3b824e049476c8ec319f3115c22c87ab82761cb41a647a98092120a190c7a7088d0c0672e8c1507120c04761837718290c06765962f1d2630541a78def08ae113422c845b1dca1a04b0b8e2d00724e74b14886710d64d5c48b96250dca588c37087a90f563afc38183210706041c76396331a7633e41c98300ac4b1b34b128ebeac2f585c7655637922e1b7ab1acb9d018158ceb178e93182a0d3c340939d2c4a21bc4358837122e58a406384290dc958a628996291dc1) (ReplayFast.packedGroup 6 0x112a7eec4b1095a3eb27ecc6950d263f3e74a945d1d4d3f0e134880d08ca4f1ca2a4fb98a4218927cfc4b11d093e4e31a86370d2a1a4c72f945d1ce93e3e58a8e851f0712f42528df91a4a39d27c0c6310c6a18cc6ee8f7b8b5637327bbcf8d1e3312847d64e138b6e16c46e448dd9c2634947c1452f91ba14ba743c6350c6e1a543498ecf28ba3d6a73bc6350c6e3b7ca2e8f8c9c8b01140d98e2180d602524a1c131069523467108d251f1d21f605d823f048e250c7448e77042e21f474848cd8b8215c243ec09f09fa2c5433c86cb10fa39fc2c38e7300764e5445d88c3117a4d6441c89171c8921f63658b150b823a1c46888cd26b221f441289150ae2399c7bb8e630cf24d943d387ad1cde100478c4f77962a19e468e936507e61e9c3d68e6f1e330dcc2224e8d8e4604c41bb834a9287162c2c980bb0fbe18c431a87ed0c6614947468f191ee23dac7b08f770b82250c3658d951b3e3a1c2d785ad119a2d046d188250f0e0f942b893351e053c6658a8f1909623f2278cc469128222f448b88c3107222ec9ac851100762c5433c8f1909623e7278cc09f0d963916267809f1c893a3605d8525162a1f7c31886350fda18cc7d18fdd1faa3f147c084f90b8219ec01d8d951b3e4e542d785ad11762d046d188df0f0e0f942b893351e31394e1cc93349c4b06346d9c01528612c5658a8fce922324c44884b159ef62c543f887df0b1a161c2c98fd91f863f3c74681991c4a34947c985992c52394c28b8f9f0e2a3ee42e08db29ca7161c7e18fcf162a164c74681991c4a34947c985990b1a3f643188635047e091c729821703d216e45eb56298b0e3f0c7e78b150b263a340cc8e251a4a3e4c2cc858d1fb218c431a8fb90c76365cb1485091ca559ee28c93e2904720944115679900a59de31f966995ee1dd29fac4f70d96238441288cb117e133c000847a9b6f01b49fa4b15962a59a2265c6cb09f617042654d258c6a18dca3d4b9f9a4e2e7c2f48d24962b2c546db824d0c6a08fc31b85870b263f0c7e781b90b3251ec7c9567589f24e52b39c05526953c5e9ca95071e2d59c631a86330c6e138c27080230cda15fab37c6330c6e59b605b86d909d159ae1a787a7088959a67e78f7b9ef612ac7dc4b15962a3f3ab1ec01b01ad2c5658a858d1ef62c546db85831f8616647c986350c6e12cc247806d1c492d8e4988774962b2c54b1e8fd90c622d8c7e7863b1f712c5658a8fd8accf54643d7566586fa110ab31c40108852c563188b150bce2c5a58ac6331629594e0b58ae8964f18c43198b26ac9718d431993e8ac8318d43198637091a123c332801b09d157fe02095ff272958f66db8631162e1cecb1e8b1aac7f1c8c1a54b5d8a1e4e52574cae92c7e2d642fa8b5cac7f17a42f78b62ac7b16b47e75631962a179c58e430381e20c0ab14c6350c6618c46e486371b6a365c9f196289b6f58c46db5483a9061c32410c833104136de7dc86310c6a18dc6db8db50a9637426dbcfb90ac218d431b85491b6d36ce31886350c6618dc6e48dcb0a9e36cab18c7f10fbe1c52b14c4c71f3d5726134880d0f16179c21696052b5354643d855538b6216dc62255098b6a34c29f4c47727d1533e1c78334a9970de414d4e2f9c865174717547b80da123a9d7c5f70abe02f412c87fd085e5424aa9539f8e9e05d440383db08ca22c442788e9126206942ce84a90ee93ed63d181db08311ece400878b0f653ebe3658e198cfe386278ac077299d2bbe21d942695d32ba45778aea9e2720543c34f0b90224eba77ec23729953be613a95d89d2f1a847054e87813e13f4b144889866e222468e4e798d3e1242736c34b1cd319b417b4e658fd61c52730d39f1c6139563cb85d89ca30d8c0f38e4ba6fa0a5a71bc2f50cca0b0a719c6d909cd38c628587050dc1389e04f84ff0181388e200834a899b027c36584cc9c170e641624d8d8d2a56a2266c4ff099935eea03939c9abb1d94ae448a7852e10dc453886a9ab700e40198fe49a0f04ac1ab83372cc20a5a67dc0e908b20b3416583e907d606cc3c18e22973351ec9ca4aed8712115c1088e54944b3a5c6fb8e0b00821a0c5128aed1c66389c71d835b024a0a5c433886f10d6221c4238917029607ac7188e51066e160c38d8e4a95db2bb45cc835706b639b25cccb991e9212ac7a04b9995da1a0c02080e908b20a5c437884719f62e641c88d07024a05240c6963d07da1e0c6ad8fcb095a3ea26adc4b109563ed2683c0e908ae116cb108e6107ea592a67dc0410d060a5c437884710ce21c45768cfb1d0212ac73c4cfb88d204940a5814903d633ec7e384ab1f5d33ee3a38743110e092c3f7845b0b0616946838fbf0e360cdc19a83f508521084778965b19f5341e22b85bd0b66356a576c6830082092c3f78e651dfa0d8c14b886f10da211c46088a9272a341c3a187471aba2bb40f5842908423c4c6c685830b4a3c3c2d88d7a95db39943f0823d048a052c0a68127031a3c2c2c182191e1e192c57685bd17c9357677e8e6508ae1f8411e82451aba052c21b81271e16160c10c8f130c9617c45d74d5d8496115c3f781eb1e26160c64c8f0b0b4a3c3c21781271cd23572683c24b08ae1fbc68381eb1e26160c78585a51e1e049c71b8d0b1cd316cc0a44e378852108468f86130e7634642db8c829a0f11640a6963f031a)))) (q (q (ReplayFast.packedGroup 6 0x15842aa8ac6ad735ae456e855715895ae62b285591b4d5ade2a68d72a2435adc8908357221d5ade1b1835922f95ad613680f504a55ab6b5a96b72d5e12a4b5656b7ad6a5aac82884a120ad5ad6b5b96af2d6a5ab2b5bd6ab20995ad6b5784bb25815ab6b5692daad5f12bcb5756b3893612b48d456b1a0423fa483993fb20050ad634a82b4ad5f12d424e92f2ad5b12ec25192c6ad575aac838849b20b55aae256849720c13cd607482cd05923cd2a30d42b058a05eca3056a9848e0914b53d53506955a9631b80f904a55a8e13081a0930717a431f49819302260c33b45978ed2165c6cb85bb167d5a4e2d69692ad4329342d78a5ead3f107c2108ba2ad3b0c9c1b255698dee19da300c6012ad15a6e3f2935a92a720344a95699816a17442734f1780823c5ab4bc0ab05ed560e138894f2bc218ccac1569584da034c9f55693900a5702b48c90d116e4efab47c6350c6617cc2f48d949e3318c431a863317822f542f28bd69d0f3a1c2528f189693179c5a44f199e323a1ab46c5990add5a2e1b68348ad13049c0928f0cad0f18d431996858e4215fab39c7230e954df601e937d052959c61068d42aa131a341c3829aa99f239c496543f8d1a0e0414d4fdd86c20a5277ac0431de9398e32c86c91cc53f661be83f09f9f3f3c74c83631dfd3f3e1ad83591d413bd60358ef49f2b008c00a80d69f2717bc5eb4f838d1a0a727a2c6350c6e3f3a743ce871ced3b6e1cc83ea9d0f3f746928f871d0e1fc43ef86af0e2a18c431b8ecb99be3b262a48cc89d8b01ac43e4e879a4a1c147ca4e51807a39426dbc20d2af90a76023829c965b049c596488b87024f4243ec0430236024a327c6af0d221a54349887d1c0236dc74386950d2621f4700864f069e1a44768888b27a23d12445c35b06c23b144458ec890fb12f443e4e0b87320d2400e8e0a9d8b18d431b8ec48c9f1a4c34a864f1ced38be0248e2096af0e0414f488b80d6382a327c6930d2a193c76d85871f05193e5ab86930d2a193c32a86910d5e3e0c3458f931fb259cc7a28ecb031a2ca46418127007a06647008d251da250b41c783991e0a0cd4717888b108e052c0ef93658e76112a7eccf931f063f6434a86931fbb12f47004fd996ae1a4c34a86550d221abc6928ed1285a01ac705838f053e3c147a2812b066a222c4238ecb1f3f00f40a44f939f062d5c34986950c9e1954348838107060db41be8f451f2600f40938e2f02922104422888710da0a5416c8e011a4a3b4478294cf285938be01e818d0332380469280491da23cfc0358e51011e046c7174b578d2a1a4c3578b571d0f3e3c73b84b10b263a1a7c1c4b11d0d3b16782945d1d892d5e126823f027e06ec34986951cee3b240cd87ed0d5e1f7c3c3876b0c622d8431a8b569db718d431b8edb28ba3e227a9c0430129380631a86371c2251747004ec98c6a18dc791945d1d9138be31a86371c5d3d1631a86371fb13c2605582f49def08349b24ef58236023a594c6310c6a3bd4a848b289deb16b42dd8b249dcf16646e64ecb8b263e3a760c1b3023650fa744c399068d398e3198637015a13a2730c6330c6e145c9f14e45894a126c7b84e3184fa19e47654e0387220aca6f1cde317d52236095871b111915ae2b58e850ad63e0c58a456b8ad62c549f78cdd0b263a9266ec4b11d6921f634a86931ced15ae43e8b150ad659047ca84a51fa915ae7018b150cfa09e43668cdd1f2638c473f8e7d162a1fc43ef87150ad538c666e887d162a02ec3f887df047e091cb388f9f1ce6145473e8e89042e1c1438a9685172115ae23786350c661c147308cd10ad6336266ece0310fa3374319863709c2199427180230036004cb378b151c62144c28585111f66163c7b34e318d9a19f4722886b122e3f7471885931ecd391636680390cfa0a4c9ce93a105ae0b341a78e631fba3912731c09d122a24649ab883705ca589c17d81df058605bc70081b31d91391605d87e7047e091c71886e51c2e3ca476b8f670f4e06cc705858f02de106c221821a99bb380c3668039162a19f42758cdd03be589c41c8837123621bc37086b5052533762758e030d9a21f401c8b150cfa391466e9627106220e441b9357123621bc68e8e310dca4e741f987a7069e11147a24cdd90fa33747014de39bc617a46f44cdd9c8a2c5466e859109d61b3433e8ec11c621b947318fb29d83245448d935710e234749ce83f3069e110266ec7e70fbe18c43198ec10f823d4c7318ce30bd23372760c5151fba3cf2731c6310c6617bc5c68cd69c8b13acb3787e7048e107420c8039162a1fc43ef87151c8a2e44b0f87051d1a3c22722c6cd0cfa07b47228e310b223eca722c91512364d5c4388d1d084a4e72701c87d2cde398cb3780391dee2c547738ec11dea391433e87f10fbe1c5477787052d0e1b8c48d88711c055a1e31886330bde17d46ed4ec1962a59bc2c78ec09dcf144c2888ef50b1e3baa722c0390cfa59bc31986371dce21bc4358837122e031404d84e90d923912773c0390cfa380e14982d71c063b9a722d66f1c893b067ee8eea9c8b38c47774e03807219f414993a1059a380c7228ec0ad0b18c43198cdf0bd2336243ec87d2d0716447c756819a4a3a9ab3fd3ef1f1d59f634a805d05a60ad29d0c67d274158a633e8292969714ac2cc8b4aa86306cc047536586f6) (q (ReplayFast.packedGroup 6 0x240e1418287075908ae12b863f120a240c427885704560682478c8f112955f3634d86bcaad31becab457cb972210bc67357c99162223c1b257c7af7a19dabe2c619291d5f0e2188b84af834a34937851121715efe64f842319c5061e2d285a1030e1242bdec47708e61682396c28708ee1cb433b497192de25c433b49eb93d227ac33b49e593c6279433b57bb83fa037abdcc3c3018d5ede0be83e528495ed619e94ec99a75ecc67085ab19a55ece2db85b1199d5ec635886b718055ebe9a385a68eef15d4a0947738eee1f143b957ad84e61932bd5c0d303a2085abd4c25d14f95e9e2a48a9eaf4b02bc17a57a3a61e4b5c24d92eeaf4316f46d448d5aa062354a9c579f8bc209042d4567582e659d2298c1770a61539e3c581c70f62539c0f8579d82ea5402bcdc61f0a4d5c3e1ed970e8a63121c3a98530af3316e43ff9468af2f5e5c663854319795e5e2aa8549196d5e569429277093649aabc9d79307b60f3c5835793961a0f5463a5791824e4df2bc7c42f171d22663c68898af1b074430685de8c1f183ca69482190420312604cc090ee15e2e4028642af1315342ac8cb6af0f0ce49c45785a43a12d4909578383120ecabc0c5af188d21360ba884caeff01b429d489988a61d4c44c95d2aa2708dc2ee4531aa2614c29d4d3a903495df62fa842f28a95dee3088644aef3152c66356b3ad66467abbbc17328d15dd619c8aeeaee709041d9549b901a526c45c484d82822132bb8c74f0b395dbe4048642909b095c42681a0872f22541cb576d846214c2bb5d003233e12d48dc482d905a0222bb4c5b70a925c5abb3c041272935ce2a58d72aecb1d441e48774a71720349c55763826e094abb0c4a525915d7e2d98cd2aebb152c2b08cc6a6e31d440b99370918f20242b0938a8987231c261536f8b7620140d2936f0ee15d6e0c483b0aeb3121c97757578ac22a8abaac0410529591eb238866abab16e4aea5753887a1f02b1bd63710d5001648a891b26ae21c4002829282134d24084575184724d9a4aac5bd12a95d3e4488396ae9b455c1ad9250ae9704dcb96492b84b610bc495574991e222ba76ac61f2969232601c8ed5173a0a4a0d3c8c9099d068e0d38223034508ae11581f095672acc1de8aaa9a830f1c6a04c1b98560f0c60d5747900e5402ba2ca91151a5d0e2a78a8e96730f7459c574180e60b12711c3731c4554061309500adbb46d4b6e91c0ae3702a4b8d51b1a77a0eca84fd1a7213e13e48d856f7adee469c282909eae7f0de49e8573d900a5c12b9dd73b2e7a12e42558ffeae7b467c2599002ae7740148da84af23455ce66d685ad1b315cde0ed841aae6b01dc1614d759aea15246c1571980e65c62ae7c80704c2573ab99c2612e631184b97d64d0ee95cb6201834a90b3223c42c572b92621dc2b94c5bb19bd5c9e17a97258026006c04a57238ea205cca19570984c216e42a49708ae4301ac03483b2ae3f201413185bb0c8558f6008963cae3b0f345fb571b83f6035ab83c04b2e0d4e2e2dc946888f74e2c23d5719873e0b12b8bc2692e11549e05481fb01bd5046009941091af549c46b560382fa53b41b881b6ab9f573cb018460ae235c445fd5517aa2e190ab8ac92d1272224445b839704461182463c8c712695c4e20382f6ae23121c5fe570f84c216ecb84570d84260372b85c12d02dd5156a2a93c711715c26406953311715c1e106816f0046035ab82c5b72cd359a432140c78ea21dd2061c0c70002030ab81c06d1cf15c062dc8af0adff16e458656fd95ee190a652d6fd085a107c65256fd9932109c65a56fb97ee301c2118bf4adf35be48ce84ff21255be628884f7212d5bde281850b21255bd605580daade704cc1a456f18086036ab77cb672ddb09b410a56eb82ea51a2b74c06d09210cde0928336ad8b301c5b3842f17ed2236237888ca7571a049d54d078e36341a6bdc0391af523b62d688ecaab3188caac56af8da251c2b3ac5b92d89582601f9674a73f16c49cf4faf89ee3ebaa31c5e728c523ae2a688ea9cbb00f472e53fd84724ff2363c55f0d8d4c56b049314ad575abcb5556a9826e5aa24c1c25d13055b9e08d95acadcb00e41494fdd807a3f72b71c03b2ce93c2e22b8f0a99f70e0c67d4b5d80762d72b2ec67f2cb93b0e22a8ec2aa7303c4a9c55038392540aa86c61f2a1953be13394eea74300cc9d04d8d85a636326adc0411ab5577621495dca9ab096ca6a552184ba5482b70c27327b152f630694bc929b1e844a6494188d22502492c27d124922e640688b8a683011c9a84a23827e59fa50ec0f9283d26ae3199340933f267c4ce8a1d084226aa4cec423085e26724cfca13144610a44cf56df894212b48cd56dd896e12848d556db93b615244f156d9850e0a14b6bc4430896073c20d5493809e145ca494f178d063c5ab6ac09d0d9a0b92acac7652b295b4e34d869d0fed5b4634387a8ad9f1a1c9ba56cb8c125b2ab66c75107295b2e2b996c983a21772b63d6c70ac615346dc56c795ae152456456c5810e0f14ae356c38cd2198435e56c180ea123ab5ed6bd095e128c96156bda0ba125c8294add848208e410b4acbad7a2b2c2a685651b812b2eb5e8acb0a962b72b5fc6d109d15af62b185610a922b32b5dc6a309214c9e0388252958b4c9cb5d8ac50a9a3642b5dc5630a922b0ab5cd6b90ac6) (ReplayFast.packedGroup 6 0x30141e18bf2983330e461383c31831406e5fb8af107b63012805d01b231a624c805501bb12a624c164901ab12b40fc16591dab1270b54167916ab12341dc80a82cd2009623e9fd9022b11b142c27890eca2d345a490091c7059641fa8b4d16920160b3480d516985b245a2c24d281207212ec9454929b09232ba383c9290e0d622e1388120b11309a412e8b6eb10f021c0d2588597ee5c5c60058838a96158461f539f84c24e7a650cca11961405e80b9007059a41eac40d09d05964292431c06510c53f867f082cd1fdd61fe84e82d3211961f68e282d322cd61d69a1944ca3b32be461c83db184d45a68b582d3238d45761ec83c7191140662c687c09ff3457480c90091ff20b447fd5019a2d20b5c1649018a2d361d481e515da2ba0b6c16782d522d145768ec915d05a6462a8ecc2d905964762c3dc67f0cf6471ac3cc67d0d021a0c97558778d4a0b0ac3ac2cd20194fd69fa8570b0e761cc8258ffd059a403ac39d87323320b4c8af587385960b648f358718d6660f2c37d039230e0b2c8ea586d98363162c35d86b0aaa1584519586b945e155c52d5701ae023002aa9d06d236a0b2c8f84c47aaa6311ac33d01330cd61a6600943917ed404ec349013200561a616782d522c5619e8e99185059640d2aadd0252ab5404e1649012af0b49ac81a84b52509485690a85b70b722c0a90acaff0b7a31526d6c6b70d6a36b2812d02505a60b648b15025a3720b2c8fa501fa42a407c81284ad20414856bc284bb24296196c32904b208212b48225865b0ca12ec25a9296b0cb4a7425792aeb0c71a0433c91c0b0c34d0c0df4aeb8d020a5202fc05f00ba47b2573caeb15cd520e40494829b07360c2ab85611ad1617e43f8302b0bb1514a50585ba5464aac25092b4b0b35e5425684a124d1604e66085bb161d2b9e5739812b0af108464d583d900e60f423258558fba52aa6bac74f2e6132866508b9094435dbc358948292f325e45104d739aea15846b948f1941628fc4d38a31143229543a885ed11e1545e405846492f3545c1ed8978b0a754cc9df5215895e48526c1cd6b0aaa360ac28c269101a190c9e3d3c71b85613e42d81eeb09361245c7470790161c1ac26c5b91635612e268853a9943108465058498842327ac23c0cb01a24d12c22c23904920482c21c421161561062db95ccaf8f1ac43834aeb95ce098412d8aea9ac33584211842f175d35866b0842117cd17263c581c70bde1722510ca21131d5bf63bb97c6ad2720142d696fd2d252b0655b8ac0b07f090412480b926852ab62a48aacb07b59343b94aab958210c4555583b80ca0adac1ac16b04394f260b5894a977b1fec2dd93c8956f60d453e8429156d109e2128427177929ee215841f14f560e6bd78b54b06f010c06c5835884610bc53d5833890a3572c18c2730e1d2ed62f38bb4acd3449490f835b22fd2ad61348642821304243204ab3900a1d3c2d6966895532aa45598abe95532ad41e783c315512ad655a8c82b05f0574a1457fb86725fec20b582d8ea20f0cb984ab184ce20142b1970494f32ac4216842f14f12ac6542842b156160ae2a48ad0ad6f5adc55e5829a00a128c8d5579f8f5a10da6a2c0111a895d8e87284a922015cb63f287eb2f3d545e4bc83c312ed288651083c1141d2d3e2b0854b169d49563f987f10fd60ecc129972d0fe61fc40999762a2b7456c8e2835b24a91306a8b84c088c3201c2305827976e353c2148d86b04b1a8c24a48998c5a2262c11c7230691608607c853ab03f17a46bf5731900e5cc2b99c8072e6560762bb85a4b037606c82ed81d0976128482e581da0ee128c97a581ba0da4bbc254930e95cf09a412e826315cd5d36ba691c0974b2e845d185e717496066b5e906d25ae12749775817a0da4b5c25a930eb02b56545aa4d8b8bd237826a8c6a309192ee66c58bb90852354259ecb2115ce10c459e4d81977a17a46c057a1a356401425491c0ab875e845a14b55ab862d52bd7d7bd2f5d2ece20f842b085a2ecac09cb3704ae2edac08d80f30222982c07c5b7301d2f662d58bd8b02316ac527580f8b622922c06c5f70bde367aaa8c25b08565544bf352f98da21392973d2f9093a4b9ac05c0a9014e094abd2c04f01ad4e363f987f12e565e949c64a8d951e1524546580980e21242bb6c74f090e5db42ce5807888e0e32c02c6d305e9311e62a85ab188d600e0598252b00316dc2d58dd6afcb4d0cbf2802cafff07d406f57fd86722bbcbfdc241075d5fe6008801b01bd1cb60c4872d07655fde25a8feaafeb1fec2dd85f10c7d5fce30a95f88c37186cafc4c098282095c3fd8c08afe305c41d9572b8da60bca500c7512e5525e64bc83c914015fbea0e8bf4aba70a94ae957ed883e2fd2acfc549090e567c32157eb8d361b02acfd59f29f55fa62b197a68a6303c42a48530afcf096c2158460afcb05440db57b587c25ed2478c62f2a061e444784c0982e61d4460457e3879a320abf0c2390b4954e62a29538afaf5f845bf842118e54e3e3f987e50fe21faca22938f050a0a1cbeb57e18856107c5c157df875e0eb40c282c2afbb108c643422b8ffe05042fa822aafb71f943f583432faf5f5c1d94e8f87b63a3cad945758aea1692becc24126d5223613f888cafaf090420d57d5809605babe9c1cf08725f4619c8416af9f034c4a5c61f0439))) (q (ReplayFast.packedGroup 6 0x8bc40c8dcb1aee36542af8ad3298209d4c8e88570c8d546eaec87592fc1215e316862b29822f5421788191b961f3c11486111b2a1b74a8d422f8c5a18ac6bb8645295651bc2f18ad317aa10bc1178857115e5352117c62b0c5a08bc0f9977b1b29642640999089fa712ac7e94e3f9ede3dfc25c850b1c1a010c71f572d89a619daabfc5390a761fac12485a8aaf714e429d87e52af553e62ec85db0fca55fa7edc1db29f11e7eb9685388f371e6c3cf86769f231bcc9ad4f759eea140c7ed4f799f22125c7bc596381f214facb0c7eb0a6616a2cafc06d328d657634e875d0ced656e1839734b2b3145c24159578de6205438a595580da0252ca9c04931c5602629a9808b2a31b34a5b594f8a0e3dfaca6c0ad01b5652e25684ab1f9965267bc84b71edd651e0238094b28b02b40164fd38a063f4aca1c0a7015a4d6aca0c049012564fe16b8fdca6a74d4cc9ec62b0c5a049c2b6593b8d3e03b403686c3012a64e63ac9412b26f20649f959358e360cd2c99c08b284964c636584ceaabf5dbcaaf859cb25f205c60e492781e2249aa4dc269293564b622c875b0fed5d962de97649c6702dc719592580ee6492c95c2730c8d64a635d86b90ced649e00b802501b564963558490b2471d842d355a588125692c90c6650cba1b0ac8fd535068d6476c8e85f70bd62f52c8ecd951b3a17bc5e047258e521c943fb591b8d420b12c8cc71f0e3a1fdaa68c79908355206132854d29a13cce07894809e5f3ccc7978252b22f215c457845cb22b202c134856130a51d563ab87550ced644e23282311162213cad3485387ae214ac88c4850b39577e13295deb21f1d3c2da8774b21b0f9c362590b87ca5382c84c6130c894de671393790999641e13280812bbf577c08748538102571c42993beaee305d42da9770ab4f097cad359058f8a1192463c087118d1db64018567320a2414483893112461db4386c7d10e19641613385670c8517161ed93be8b371bb422a862b116222d445688e91d86243c2e2859ab2074d0409059018de6204438a8a1d0d3e1a1439d86c29f9703a475982cd1f9563fe3ac85a6b1fb0e1c14c58fb887256bac7cc8170c8935462468d5131ef1a9c3fb58f5a81a085a490c5b1124163ce40b864ab1e3056c0a7845b28b6094c0e6951498271ac460958ef85060c52bb6d52507655a16b4285949d0f099423149278dda54dc743830492431ba440186b10e1a248449388e92ed90436aef810cb1db05f40db4295807a0a549bdd37b02855db646d976cb1d7057c10c58e9ad8206e2c73c09300ce01b429f58e585ee0c52b27c49300e24d6a639cc732c9e3212c71c06d012561c61ec9870ae5f5cbc23258e1885a2004ad495b2aa671b5427049558d6e2552a56c7e50fb21c52510c8030ac228828d8c1892b2a4dfcb9a91b0913f201c13493bf0b6e54ca440c6bb0d721e4a1ffc17d07e10886440887f113e22b41ff822129593a1e46d8882829b3a1c58a414784e65762001c14d0006051ac6fc69f0d8138b6716828eb1bb049c092923cb1b7108c5b6582796de30bc2148c2097d7108c5f54d619ac2609ac6ccbb71b0e17bc6be58d79bb637a42f78be2b1ab1ad438458d3a686560ac68c27102ba578c10a58cf82fe582ac66d26b09624a12c3dc68330f515d63ae85748c9309cc32454fb8dda53eac2cc6812dc95ed63af97b48c1f1e5c30747778eba1ddabadc7652eb55cd63559734a6bb11cc9ae452f8c5e14baac4d58f2b1120fe2b2883eaa93116caa4457bab1e15eabcacd4730b25e52c65c6ff0de60c6a6a3d281251612b49374d3d87ae329a60ccc191a8e34f46b64d47877e0f646a34d3d878e34f2a41d4832edd6166c2c84ab24e163269459187059a4752c60c2c92e2149ce93982d705a24592939d1c1059247ea878d1d921d343a447ad0f10a0623d28ecd1d924e663046b6527387b20f7459950bfa50a474c1669184a16742fc93985030a1642ca939d0b70a2249aa85fd28724e6141485f58c7900a18fac62c1d12bd5630e8fa82c92371459e16882d722cd475e8eb928f059a4622c60c3d7168d5a8600a801d01292636c6096a113196306c6089870b6a291ac60c5bb0b5a2602bd9c69b0d0e1b02b00d7b319811e463c89600b15f19dc4b889e50b5e2772c2bc55b0a8e28f247ac8f50a16434a994c2dd10ea22c2969cca730ae2e1a878d0f109e6141496950f1a1be13b4878472d8e5a4dfa979d2f32582129496d52f3896212649794dc1b15e4ca46e085491b2562fe96b98bd8a1e43cac5dc017003e0252c5cd2b5095a4a6ab5dc06d2d7562de8da91f1059a4c3ac5ac1ad04a562ce24c84b109564bca622cc55188a16d457f521ba36a47c4879921b261e19f416688c8b1634ad48f182cd232962be9948dc11b4d62b62ab8c52b1534784c549192b157125c25692a4b1530b349574dc1a65215542a18dc0b14f0694429845cb14b01acc3b58a38482177247dc8fb1179628605a989f8baa0772c41d883180562768ee918f059a4a72c4dd19f23d20b3496d589996765e16c249785095612e4817587d8a9232a25b0c3d916c15e061b483b2a02f405cc3e82d9059647fa9d3d3a720711a9635282c08e0f1c1ca8b5485a3c6411c16591948e172024a42870a96075e0458185ad15f55e062dd9780b12f329c1df8c8ab12b05940de589397ee) (q (ReplayFast.packedGroup 6 0x1dbe308992a8e0f18a431585330e3a08cc7a58a530c5a37243b487db0e0e2d64ac994130912161cb7e992112bd1c1e314862b07ba312a119c7070e3a14cc31586290f5e08cc6ef88111afa1c7c6ed42338e3a1dbc49c88b7125a224438385330fb218ac11482330c5235f43cf84608f5f1c743b7893512461c1c29987d50f9e18ac11482330f9218a43d797c71bb51ebe4088ddf0f5e35f23b7c7d30f921dc425b876e8f5f1f64496892f1272224448e88b70f5e1e7eb02841d085e108c69a8bdb1abe4cacbe983252d9a352a383c71d0a661f5431582290c5a20643cf8d771b961c7c35887068f3f14cc40c871d0ed21f6c7a587211ede257c24486bc8e43161c2c699670b491c7e3e982290f921c147bf471d8a661c7c390871c8e3f14cc38f85a90fba18ac3148a5514a6377440a8ddb1e96155c2b28d9f15ae03e47bc972d26b51c861da871f0fb618ac40b8d7f0e422d6c1eb8c4e8e4305fc139992b03761614a09471f8c5618b43148dc9102e373238ec71d0a661f843ee87d90c56189c3148ddd26ee1e0479b84b71e611c76299862b102e20646f085570aca368c56c85cd8c2255822d4c5330b9a204c40c88170b521c8c3ed87cf0c5608a43e4862d0e3a373c6bb8dcd0e3e64ac2f1879f0e420ed41e194ed1a911e7e315862d083a10bc2118bd526563562390c7b12a32118238fc62d0c56197c3338b530c5a18ac6e58dcd0d7a16f43588fcc8e3b14cc2e68819102e1c843ed85a50472191c333865f0d7a16344af45cd8b521c8433a86730a661f743ed862b0c5a18a46e485cd0b4a4dfca098241047209246a58b5926b613549a387370e6a1cc4a868d351bbe37745ed83d50b7a30222e6c6290b5218ac29987dd0cbe19b46cf85590aae2b5c6ed80f926b6139c00984830e26257a2d4c7210a661f743ec853709a216a4af485dd2d9208dc12086470e6a1cdc31686290aea37546cb8bd71a6217dc21884451ea116a629987d90fba1c8429b84d109be19d433986290bfe16442c686090e6e1cc4cb687770aea4d1c71f8bc51686349cae181411d0514de29c95d926b514cecb5996f0a6e16a4390871d0a6617347e985a48b9b1c8432f86270b1a1cc43ae895f0d5e2b4a299c5a90e4265bc313875d0a6636522d4cf4b32de16a438f853732d6189c2e680170ae616343028d9530d64fccc9d8e0c8e3f11dc23a84730f3d1736ab499652fc21e6c33b84dd26b6093c7ba87f68b5314dccb7996b0c56189c3148a5514a6160c2c68d950912257c7a595690cee16a43ac99208b531694124824b26b61b543fb4537b2de65ac31586270c5214dc52a8a530b52173424485330eba3d2c33b86d509a6367c2ac85571bea2b5c6ed93750f524fcc9ed937732411736cb785cd0e4236522e6d96b32de14dc31586290b9a16a45298a552ad214fc12480f915ae15646cf84d31f15173634586851eb116a6cb586290c5614dc5298a5532de17342d4957f0a721c84ab445a9b2d614dc315862932de1f4c3e485a90e6e1cd439887771a6a377c6ee8b590b7a3a3c6be45a9b2d614dc2e686290c56294c52a95690b51173631586290d163d7c28e8d9e8b5318a429b996b0c5665bc24485a914a62954313935b049e03e43fb8ad70eb215946ed8fa10cee64849f945a9b2d618a4315853732de1f8c3f2935b049203e456b85591b3e14742c385a48a6f65bc29b857329f114decb7996b09a2173412185372b2216a22e6c4d109ba65bccb586291ef217343f187e50e3e55ec00b8663145e120c6f8557b88ea19dc7a5c68b1e951736313996f2af63de426e847532c219dc34585ccb2c3134400b866309061732abdc7210bba0904122996132311736cb785730bba0904cb085cd1e971a144af45cdb2de37d42e64f3b8c5618a43168dc91e7613442ab8d969e7718ac314862d1b9253e4abd85870d3e257a190c3210c5a18a43158dc91ea217dc6cb84d129f2161c7a584ab1e75501eafe803d024a501acb7d96b32db18a43168cceb2d719142c69367295609cc04b8e0cb29f18ac3168d7707b62d4aca5c1db0f46105a70ecf6f1c3a257aca4c69f01d93e8634287149eff1194b26876e9eeb1f8c2cf95d88b5303e412782490c4e1fdc2d48473091218a47ba879b0d0a1c54b5c45a98b52174c29c4f75945e15644b34df59efe3dd26f8c6271efe37c43fb85cf1ee937c66f885031be93dfe280994e9ef31bec244853e9eb33de425684a11eb1257eca599488ebb64643908f7e8b9b14fc245848926b6137426884750c4e18a42e6895f0cee1d747bfc71d049616924afc629002e257c517956d0c9a09cc0488e0c8b9b11d439085cd0cee19145174f5f8d163d7c7d084ed1efd257e5178a33295615944af475d8f361fdc9ad875d09ba19dacb4c7db32d13d7e27885031ebd65a62ff95ab32cf08e432359658cce19ac24497e095ab366c2af8ad504ea17fc323591d83aa00b22bec79b0afa19dc26b85d88afb15f43ae8186afc355a429c853f09ba09247c5d9230ced3dbebf08f6f092e3e2abf0c49f09563d62b4dc6f32fd5387634f80ed1c1b38347b784af1c39383625c84ab1c193f4e12082492d36178271fcfd31c7d576612185350bc136562d185a104921fac29f4ad38c5618a46ee862f1b7218b46e487eb0de6504cbe68b590b7a3f3242bc26d27d508be316862b1b9e) (ReplayFast.packedGroup 6 0x115c7668aed1d020494b108e4d083a3e6c27b847901d20ab43df8d4b19de0ac4157861899df116c22b8ecd1f36027c01d84f70cfe11a4074827b001e230c9ca46198bc6115c22c845b19e633bc67b8cf10c321e3467a826929e1352e22b8446855b3a0472680e9047a091422c845b0a4a085c7e381e9172e0ab45d44aed9f362bb47e3858b1f7e17049fa4d498a063ea264dc6670cbe1b0a647c6352a7531a66418b2b2c0922ce1f89388844b0c34161411184da0862085c10b044a0442386c803116222cc49889230e1a1dd2630c23d049606e262fc241082d313e40081c70bde3a2a19ec75f07620ecc19e83f098130b3c169877497af0bc4057980297ab0f649df4bcd8eb61e1a5e0c5b90c852556152895492fb1994336834b2fbd25ee4be897b00592e765ce97e3168d2e761e783db16452d960d18b5b84c255c25acc5090a0e437a5a9c12b32692d36095966132692cfe33e829096732ce42828511262d2ce6975850b25b52b663f598a507612b5694e929709424a52497c503125d298e6618a538846326a50fc5050a2246ea4e7c039052e2e7405f49c9a7ca142c28190d8926b0f6459c491396ca0f5c6c4486590ca623497e84ff21e52196988910309e64c1235fc66b0cc61afa3d5c6650cba1af234bc28531dd1a3e9bf930088db5654b9a975a87bf1d6c1d7433586760eaa094d54b0429015602a868f0905002601c828f10ce4d5cb6a82fd0d9a1a044358917110e21cc438827b11924e4c12c87fd02520adc004806314a62192094c6550d2e0cd4489812904690cbe40087fb07bd0cb61668e5c8443287c7518a6304420cbcade80390f5639c476c80e908b20d6c236832d18e11eae50f8ea3065e00e4ade822114c603a422b84592b323c04236832d18e20d4c78f8cfb17e50cb613d832d064e0a9415589c91c5911b622c845b18be0c9c630432f8442298c50f84571c7a37dc51296211e023ba41fa962b1e7108865318a1f0f563c041108e3d144a588477483f507123ce2110c34f143e3a8c110939d1ef90886ade8459065e322422d8c610f563c041a78a63143e3a8c22b886710d64d6448b846d024a39c44e78ee928320bcc7ae8f7d0d9224d434084cd297264c4370830308461e2c11049cf88b20cbc3d58f0114c6287c75180e907ea3ce41bd8f1f05922fca236c867143e3a8c01c95bd08b20cbc4e7845b18c203a413d881d054e2fca197c7ab1e020d3c07483911e3e0cbc1be8f38865f298c197832d143e3a8c22b845b07ea3ba4a0c962105e63d747be8e3d0d9211b449a8681273a00e4a5c886710e2108cb2d8c648f571eac1bb8e708f570d3c56a845908ae1eac7b481271bee287c751824b0fde116c18c831b1eda55b42d28c9115b2323a56ac45908ae1eac7b481271bee287c75180e904961fbc22d8ad5054a0c6418d8f6d2ada16946358c6915b33df42d78d7a95ab116422b87ab1ed211bc50f8ea301d237dc01c95bd024e09ec22d828f10ce20741558bee94c7298c074845708b6318c569c2a517e9298e22b8459190d294e38b9432943f1fcc12787e1047a116c18d8715278a640c18c499da78a640a4afc03703ce031249cc6810602616249ac457283258847ae84ff1c7924be23c89510a0a1404883492d8b7622d448495d691a305f422c87f711a2538247dc17d08b21d94bad87f711a30ecc1f0840f2d51088e2db88050d6e0f1c15280c72e0a24b4111974e8dcb1b343724863aa7e589a3eac05126a11f4e13e809d10391f3e13d88628f9318d431b822e8f5f1a84360479f8ace30fa390cfb31f9212e424f88d08e3f010401f910a8e3b145c02780d883ab075409e4707ac8e0a4a300c0e52a8d16a63ac85a08a671cfc398867688c3116c37e87f686430e241be81ba845f1a7c24642298a660c84114822f0c8e08dc2c385a8845f14cc2ff822986421634317822f0c5614cc6b887cf04521f24c9594cd0c8a2d345e688171032204c6de8dbb08c236fa2d4c5dd0fb219122bec1d9323914de02199448a670c84314822f0c5e3d2c51f8a3d0c5a36d43158db90ae616342998ac50f524dd4c228efd2a5514ce2b9847f0afa56243b082412b550c861178e0d12be5c0c7b7423391f617e2117cf4b0a661f6c19097bd046608bc2d487dd32ca1804383871d0a661f6c19097bd045e659411985a90fba1f641148629102a15ccb6595792b5614dca09824109ba50dc2ee86770b1a0a1c52f8a1f130e16f4504895f08362674357982c8e3b14cc3ed83212f7a08bccb282330b521f743ec86290e3a204453185730cee137429b471d8c0214cc3ed83212f7a08bccb282330b521f74383d86b0cee13749ad80f92d7118062998601045d0c8611785330c0218b431482331e96291c524822f0b5214cc383958109ba19dc79d8dd1102214cc119862d0c52365c383822f0fb20c8438e96c8864308cc31686291b2e1c1c11783210e3a57a2383c58d1c3918063029584864318a41198d610c5a2f5c1908dd4846708bc30085331026206431682330e0e1c846cc8d651b3a17fc3e782290f9218b4c9594cd167e2f04230c3db085e1c7cb3384608e4308bc29987d90bfe191c11b85dd0e3b161c6fa4707846608bc30085331032205c3168ad51bad08ce11799690a6508be29987db0e3a1da411987071032204c11787210d8a257a117d94f045e))))) (q (q (q (ReplayFast.packedGroup 6 0x38b623884751f713876c3f82d93101386e70d8a611012299a70dc803100a29726f0c6730cc211c423b8de10b2937de6fb8a649c1b00ac238801908ee16543a1816e9bef17a452c4df58b5e25aa6f9d4f32a4137c66f885ef0bea29526f8c9a70bce26926f0c16b0e9528862db8a209bb711cc23b8dd782fe168a6e7c7592f79373640986489b971bfc6e548eb890e53dc2d588ea9b9711cc23a81030a8136fe1208239043136f637985389b770744ac74db989524b126dac26b02ba08626d1c33907bd3676b1f93bd026e4daa6ccc3e52acd365613595b09aff5be484f4d0f885e0ab25d9c2ad1766343a6bed8b9255535de2dc8b069ae316dc1e797169acb357c1d84d6386720fc26afc6a70eca03b246bc8d729f5088e3a882229ab34e0410b4d4b811a634a6a4cd49212e00ec8ce4d49807201048694cfb816a13a267cc6a70eb203b267bc5491a6d305e37996ba87770f341dd8c168a031404c5f850921b12fae2dd81730792571a396c7650e592ee65788c0117ee2d9c6028c070b765df25d8cbb917d62ec42178d6297d710845f54cf5b02632f21a2c65d068933ce620855118a533c63a98175275253d2677c42702764dfa643c7593039318e3f587dd0f0d3116c3c987b234e19e48d24bad8e5e1ce433b4ba9ae522c625cdc26b31e206ea5cbc45b01f602d41294b0396ee2dec2dd8ae295db2c0c6224ad39672442459c8ad321ed226e281889a95a72ce428190dc913713c4968483fa74a4a0241cc0f901e61392280c501317920c61fa965105cd1e3e2da817527525dc238bc0f91f211b7e3ac85a48d1f09742f486408c331584bb78905118a1584adc453d84ce5e2a292c6ff02061a5c22d86370a7a539403b8f1511c605fc9b380b5276a1f6caf081390b49133e0be9740889b1134543808714d91136042808315e1109e3b2978286ff164488c432f8d1e517217ac68906fd0a9e36a85cf09cd093e05b86d905e907262e79532832b1d6cc8540c1a952042a031c6f3091614fa004c1c91f8e3f441538eb300123d240ca8e4d2c423bc434080630496115c127823d048a11647d4850701820834740803d08861e9c372891b10e20cbc14b933907d63cba197c0091e92018c158c457055f1cec221419588b60cbc778809d054e3acc01c8fd10562109c4378837017e041c22b806300123d24157868110d6245c18f8703032a1b7a213c2a71d663f4403180e90496093c11e824508b261641648fcb1e5e1e0c1f5432f9fa20a9c75980390d020abc15880091e92018c22b845b1d9a3e6c221809f09fe1e9caa042b180123d2403184572c1d0abe22b845b0d9a1b2c7788ecd1f3503060318457001211047a440098012088411e8245083a0304157858d04310abe15780632cb10abe0608e8106c60d6475996491e1d0ab65cd8bb3084e2eb2060c0090b260882031c0c11e1e018c1bb8e8080c7030478780632c923aca031c0c11e1e33e47df81c91f8e018c7a481eb024e0d3c074824b049e08f4122803d02962114436963b1e5e0b24afe40c181823acc153c009167608820e4c0090b1a0882060c0631e920d3c004822108ae116c0608ef11d9a58847e88f9b1c9a00e46f7858d1f8d03060318f4901d2115c22c845b07ea318c5698c8680c70e241be824b049e08f412284591e5e06ec3a1893280133f4423c845708b2002478796491bee1c8c7598511068e0d3c78b40098012018cb168eb280c7002405d80631de219fc23c828900822894060829710da22a40e481df041a083c7a48fc707ea5e7a0e4c0631de219fc02080c1052e21ac48b8009017611e41448a250392352437241c98f4e0a9c7a483f503910a9e22b953c8183002405d8479051228940318ef1008219fc1258457049e08f4122834f06ae0d4c7a48f2f041a597c2228cfb1f8e1e9c149850d32a100260318ef10d9a19fc23480e91c9a144401d809d054e3acc00481df2c4e20c441b935710de3474b6a82af052d00260318ef11c9a0a9c75982ab1e92027401d85110d9a19fc2348df301d2092c22b824f089a08f412282ad26ae3474b6a83f907f60bf417f82af273a52e4437886b0f4e20dc48b8445018a0304370837d04b21ff441f8f2f07220022157c27b06560ca432c82af10390ab622b8867122a0a5cb3586e48557588c1ab935710ce4e72153ce4d007614440318ef10cfe0a9c0ef82ab1e920fd440f42ab88ae0e1c22042a788ae589cb0f88391e92246c1c386e5032b1e9c221406380c600ecb108e4c80c7018c7a4845b08ae3b347cd84f70cfe0654b108e4d054e4fbc75942a7813e1b2c1ab939d297221bc41b80c5085207262c58d071f7d06560318f4908b6115c7668f9b1d0204941ac962109ee19fc23480e904f6393404f81e7018a20c441a8837103a2114437805900ba050c14b8e1b031a651c759406388b6115c7668f9b09ee19fc23c846901d209ec22c96211c9a00ec04f8aed1d0204940318d4b0f7e14947e381e9172e2ea4b7182ab2921018e22d84571d9a3e6c07496211c9a2bb474082ad083a13dc6f9824b049e113411e824503be085c3df82b11e5e0e4430c83550722049404f803b09ee1b2c33f846904f6031441888351072221c9ac8659103a211444d891b0662133c266878f0e2e018c03082a7028659740e486ed032a0cbca1942b18f7e115cb3242ad88b6) (ReplayFast.packedGroup 6 0x431452580bd2ada25924cdcdcb295637dc4f889650d8e292a4bcc9bb06c63d2238fc9791292184c38f89d492f325241bf83650056008401380190a5a22444ae84f90c22184c2ff8a37147228b42c8874313ee25e40a0897b04e627546cc8a03128b0edc4a2497988e611dc89a8599227125de9668599257d2576238847308ee4a642cc92949293172c1bf88d38b56277a44bc47308ea225cc108964912f53bc6fb8a4a912311cc23b90c30b32432238fc42f085629a43a189fc8b9719cc330866f0cd22792296c47308ea11dc94f8599254d0e561ca85ab14550e564ea8545098e09740e3880d0c822404477852d11a60e52296c73b149d0e562e585c70f9a1664296437f8bc611cc23a84771aba5ef42d18dcf1bb61d343f187eb02e2090412485e10a8225e43248395112e2244456871f14ae290c4a489a913aa24ac534861d0c2628dc53084c70a8a0dfa4a4cdcf08e611dc2d1824908ea5ef43f58541148609043f185e114ae376c4c7874d02e219241ca8897121208e43ed88b926ce298245cc2630c3e188451b8a690a8a576a38fc36508e611dc6ae8dcf1bb6168c11c8979048225242dd871f117225aa38fc47308ee168cbde874d02e219241ca8891115a097438f494986ca1ef4bde874d08e611dc6ae8dcf1bb6168c11c897902e219241ca8891115a09044c488b9134e095c38f48b98b2208523e1c6110c2a26823ded7bd0fb611cc23b97510b451c7eb2189d48c9311cc23b85a304725ef43ed8ddb1b9e35744bb8a0f0b76282c32694ab28de18443098a0d12ba266c5018a11275e27521bfc90911561f0a1b2c71f069e0d946e787bf0ce619843a543658e3e0d3c339866106ca1da43df874a86cb1c7c1a7841d0bc600ac00c847508ee0dfc1da8365027e08440b789d50f7a0f944d48649116a216ca2886cf14363f6c52b4649917224acbf38a6114d21fe432447bd869e0064108802b02de275409f83b5083a178c3de89a304b6645c449c47508ee51443678a171fb629123dec9d5083a178c23a84770f7a52944cd825b08ba22d442d94510d9e27fc7ed8a068f7b275420e85e3112e224442d88ad11721ef44a486cf135a200422f47bd883a178c3de86490c0e269c52a86cf84b6071c0f8436586fe0ed438f834f0ce619843df874b0d9e0d944498949883a27547a58a4514b2281ca528891115a22e44958a550c2a2692449c71f06fe1efc1a786730cc21d2c3678365076a10744ea8f59128a294444994a4928b178cae48859128a252444a88b7294a24ac524861513453d662f18a112b92216450589490c2a22dc495899a9127178c4498891123a22b445c885914ca18544d6825b08b921663c588010f610d961da834f083a178ca2b89d51e963b941b286151ea221644c885af14c93d464c285af14a93d2e23a84771fb6182422248598bc616fcae4878b06ca638430a89888d9f0d3c33986610f7e1d2c1da841d0bc600ac23a847706920d2c1f28fdb13aa3b941b2820b0c2a3d442d78a550d9e29921b2cf4b135a264452c8141038e0d9442c95a29e973d2c3c589a5130a0504be4892a9e972004c7087b112d6252445b892a9dcb19cc330866f0cd226045228a510d9f1e2cc70437f8e3e0d3c1bf8f4b0d9e4d9452746cf8ce60d3c015834b08020fcc23985911dca3d747ac8f5f1ed21b3c85a836121093da6239847522920d8493a4f5fa40e0d848894f5988e211cc934836122813b9623884770b323d64772849923413b96238847508ee0d84844914522964454367c09f09f200e434186cf272a3b9445d4f5d88e211cc8cd916d212a207c8d64f5988e211dc24c926c9e971c7c4ef85911e950dfe1bf871f069e19cc330866f0cd2084410586150c1218843a58f511e9629444c08a49148a366450289d5076e57227a8c673005619843378669069236644b84f4b88e611dc4dd8f4906c2488c2cc92269e9311cc23b917b0b3245da1bfc71f069e19cc33087bf0e9616cc1bf49bb88e611dc88f859922350dfe38f834f0bc619cc015847508ee0dfc1a5873b1fb62944522878b31c227521bfc71f08e226ec8ba922106c20dfa4ddc71f083a26ec4d195e50422187c3048a4914562914131862114a23d24854908106c2423a7a4c5050a22518a4ddc18d069e00ac00c81df028205bc88b83d11375272ea1195dc8e3f16444e5837d06e611c423b871f22ea42ac88c922131ba066c6bd923e8e3f3d2424c847108e611d4920923922ee446c85692230e3e1a0cb04940316593d26238847308ee48f424c924297330c5c04948cd80821a0c27a8b9911993cee08d95ad26e64e4279cc6832ea93cde3ad83ac9db35e8c24b84ad25e9276676c802108e2006423a80930236148477889d89e631a0caff4f1fa4f2125c9404d0f94ca17ac52a483f907e49ba5d9cd0f17653bc6add8ef1259e13fc86c4f0f885e2752778c4f71de13c06019868106020a4a34cc6990e0d3bc628890ec9dd31b2c27b86e09db311c4239981898bf0ce41d683ab0fc6317a759c47108ea1482751c7bf0b293a3e130983c93df1bac37489ef1b9628a2745c5c101493a0e34c983a91ab179446a47c392161f0c3474e81902e1844c188e0c9bef11cc23a8dbc9be337c46fb89ac8e17153c3854e719076241c3204e4d87420b1271fc47308ee18b4317897f1bae28ea71ec5af28d1)) (q (ReplayFast.packedGroup 6 0x8431c81f30b5e009c706873b0e8636ec4c889751ea22754ae483cb12d907ce01086730cc219bc33489810b76293c706873b0e8636ec52889f9148a179c49f40218042172c13f88d281df26242da8a60804f16b42d7898e80430084077956d004e0064308852e81df09fc4ef847308a6119cb6186130b62299c53486dd03e603bc24c92fa8a5f185406c445388a6119e30a86110042009c00c8ef901b1114e2298611146d114e13f85b113bd0e562178c4e84ff11cc23b85a304725ef43ed93670a5903ae12081ba80435164075827f00410dfe40095de86cb12dc96340219d66008407585ab146109fe238847308ee0e5413f836509fe0dfc86b439588e611dc0f989bb09f243f42cc90e6804303ac01088910b6218440a38a3686ff1664868436588e211cc23a847712ed09fe28884f704fd07ce238847308ee4b7c2cc92c881df11c423984b12ec10086239847501de37dcab686150c2217fc01085b312d626144bf8959090e131c05e90e081df07cc07788170c2a184c30885ff004216cc4c5896b1322261436e89bb098e25fc6e594ab12e61b1c4ac40218056008401380190b6625ea13fc47308ea11dc870859921d507ce0158021004e11c400c84750b6a1844874897a81df18444488a3681d707cc6e78ddb01d609fc3e1802b0042009c00c836501de25ea1b2c36506fe187c4b5437f8b76187c4d343658c3e26a213fc4732f7a11d423b85a304821f8c2f081df04fe38b46ed802b0042009c00c83650c2225ea1b2c6490c22095c23997bd0fd611d423b85a30492150412087e30bc2114c11c87db1b9e28dc5168a29147218ac0e387fb0f161934a558a3512c227bc073972284ff184c6ed802b0042009c00c827f0c3a25ea13fcdcf0c3a03be51885bb146d03ae23981f32f7a1fac23a84770b4609242a082410fc61784324845302e2376c6e78d5d06ca178c233847109d603bc13f8e1b0e3e208c0ef82570c4a0dfc5308a571486299c2ad868f098e24046a488ef01d50dfe12b81df09d611d423b85e1064a119c23885bb14aa28fc52e81c7098e151c3748d4901d623c447b841715de217420e95a313f509fe3de81f281df11cc0f997bd08ee168c11c87db26ce0d940f9837f08e65ef43f5847508ee168c124854104821f8c2f0864908a605c46ed8dcf0bc6119c238882304ae03bc5308a57148615142638d4901d623bc48083950c8103be0b8847108ea16ec52a8a3f098e352447a81c70c56095c229846701d623cc47b88d910be54dc07389f3062e25a2075c1c704fe242c2e387cd025615bc29788e501d603bc007482384fe119c23884751312263c4c2897f1c7e201412e81c70a8a131c3478d49120223bc41585c701d603bc09588230add0dfe1bf871f88e65ef43f5847508ee168c124854104821f8c2f086491bb6373c2f1871f131225ac4c7898512fe20143108545098e26443c595ef116a275413483c308c91c7e192871f0b76172a38fc4732f7a1fac23a84770b4609242a082410fc617846ed8dcf1aba178c53089a914ae290c1318621117229a4480890d11de22dca818a1b13aa105c21c8c688a5b373c29685b90b7a2982296cddb1b9e26242db898e86ff11cc23b85a3047219320f9c1f3129260420f9c37f0f7e294420e85e30a5a292430a88171d0217fc4d18a2b148a266c0e38a3b098e52fc9e98a4b11ee55b442e81f312c914b61b2837f0f7e1d0c4ea83250bc627e47a58a4514a23b94ae49457076e28121cac80d13a90dfe4ea89a506fe268c1ca8a4f0a5a294421783650bc61c7c52285ff1492225cc2e8a3a8e3f10bc12d8807064a1c7c49583b5079e539c4fc813f07191c7e3c5842f2b5114b61ca861330210e561bf89a306ca178c3b489d50a5a294430986070c3a292452283951476225c215874713f114b619286730cc219bc334842f0e8627e42968a0528ae26040a095b32a9e224a296c801085e11d423b8327076e285c4958fdb115e291448e878b0f610dfe1b285e30c42185430f860914a229245158a4530221d0c4fc89d508ea10b444b8a3b0a8a131ca4d835323210d961bf871f06ca268c30a98110c421d0c4fc860914a2178c296893f9dca2752296c5910e8627e43048a4504d636644ea8a05085a25121b2c71f0a5a0d9449f861f0c4228e249fc9a10c3a26b21b2c71f06ca26642968997127e25e44d3895d0b5a26a24bcc3650e3e26642968997127e1e9c0c6861f13fe28dc3a1897913ed265e0158021004e00644cb861f146216bc4bd49979bea269a49fc93f0b56269a49fc5e304d6187c304815f146228b410a87ff0f16073c3d88a152b2e24fa296c3650e3e2664296899713ca27fc2e585af13ea263c534815f04d608540e789f1143527d64f283650e3e14b44cb874312f225d44fe815f04d608544ea81cf084627d24bcc7430ce600ac4bc834913aa10b44c8815f04d636624bcc59112f127fe2da85ad131229940af826b042a073c50c89f1884627524f2c71f0c42265a4ddc47308ea11dc4dd49998c2218544cc49bba60616649764999912226824aec9d5085a1d0c4cc489188e211d4874471f8e3e16c44dd452d8a5a224427c895c93771c7c1bf8949301d26967598a2a929311c423a861121d228aa38fc37f06ca11d44a4871f149e205c30886130bfe28ac5288a451e1e266c51d84c7297e) (q (ReplayFast.packedGroup 6 0x114407491cb1e66276c50e80f923c225e421389cd077e0c9cb3a8555239e271c4b889d711c60f9c06988910d6e27a24bcc01f0cd6124a228c87f0a8e0a1c00f82830cd60a944e6842708a20c0c4ed84931439114600c82870506151c15289cd084e278c31486750cc619c433582ff08a21d341d983ad02e205f41da896f315e621a4bbc74d2fe1258e13598ea923b0a1c141846308be370c13083b5137e258c4c348af8f12077c4cf89ed115e274c4e889e3100253543c685f52b5122be4f6878903be267c2a382fb13a6274440094d50f1a22bc48e8973063257e42f187b092eb151c22a828705060a9417e89cd084e06544ee896f0c5a566a4b9c54705f60c6a4b6c8192ef51e264f68287050a104c0e78789132925a601d96268f131e2421789d28f131e244b4496b854a26ba4b4c96913991e2614382850826073c20a87890c7e274c4d789e1132a0efc2f7866e92d30a1c1418285082a104c3f1977292cf05d41ee874f26dd258e1df9443141123c693998c891df0b3c8b2470f8cea0a1c3318671050619ac213870f07c20f8c4c6470f850e0a0c21386750cc619c433594431e6e2632320c17f31fd151e2a389ae8c17085c0b584428a8f151c4f1896712c60a0c14289c50c161bd418a80e30502099c4e9880d0e1e254c3209013120e01eca4c470f85060a1437a831501c623bc478870f1b8622d44ed883d290123c62f18283050a1bd418a80e3101a23c412189690bc619d433186710cd625c44f685e713c218fca5a89d101763aea4b4c0e311e2090c33a82870cc619c4335828529a227444b8896929d202eca5a4969883a107c6da89c692cf2714305831712b5258e4e2860b062e151c477896912ce15244b14969938a151c47785630a9a28f24b2d4d10881257640887148c17182c4ae8547138a23bc4b28a2f144e153c51949658a8e271447789651482151452d49658a8e2714477985692bb271433888ef004a182c27282810cc60a0c00b832312ba556c08d89d7090643a24aec60b0ce22714477802509ca0c8c4ae866b27a92576140828330ce257408d96d121d2275a4aec95d05020a0c85f82810506630a4aec28105061abc85f82d105ae458a326c0e72bbd182e191864d0c16279c4e289650a8e23bc4ae89db13a626544f689e30a9e17d4a50495d938a03dc34b87f108b6034c136860d12b9259620e870f0c1a63124b0d1db25260b348c6460b8c9a182c4e280f70d2e1d1c31f87e50fe21f7422d87c10882034c136895d83a2048400f80171ab20252385c2690e1519364e2864d01a61c3c08d82870502198c141866b050a1b047fc987312b21d1c39d844107d624fca68495986fa112a326c9c5004a19c447784e90a46178c30f870f0a8e271447796db13a652844f14547938a151c32680f70d2e1f74a57470f883a1c3c4a4c9d3128b265421089d0927f0a1c14182850482090cbb6464d938a151c32683228e1f0a1c1428413082a090c3f286968c9b0a0c14286f510320c5411d870e8a8f2714141828513ae19342a348f79c3a3f847ef48f3a14242441658fe28a8f23cc477854691eb108c7434547b24e5304c8489e711ea151c87c895b017a26522a3c5470abe258a47ac6dd13d923ce07b98550d2d193637a831504761932478c3d7320d23be08186ff0d2d23962b1889e8c7f076c31f48db84ea530a46cc6f90629235640395de91a70064138815b2a2a579c064812091730064440940491430d0420d489780323bf4067954a9127201406348919dfa01ec16e488f8032046cc68485f856e1954199485d882e104c36b8f0890b30b4c16c916490ab643ca67977090470c1c18d47cd841e02b4a7547c39e2a1ef66af94e08e3f1d5c356466f900256a422f4669b03219bc33484ab0932416a367c80d2bbd1b1e00c879d0f4264a2347c44b082519ce33984a709724bc2339d06f093e417a337c669209a127c8284669894e12e425992c08cc3431c95681e9226d192612e825b04b22af231fc287050a1e8c20d4613820603e418c45318dda14c2238c80d08e1178646d95388b974f1caeb45c78eb60ec20f7c82b10aa07ba2b7c7ff0c7d15061518c5e8a5f1d441e187708a5b0984a8b44c98a8a235223bd05520be126c83d447587b2227a239c6b7078e2ac2238d6911569119e402898288a70f441ee8c828717098cbfa427f8dda567a0f9c3c3113d03be1ec977c805710e4ac640278d66643a010c4c9103900664ec847308ee008400c97bd0b461f6c11c864b0a590066010847108ee006401388d301de64bc4d385950e861cec09f89fb14ca10c40158df114aa07cc42d894710b227520f9c6cf13a900ae4698021003203bcc97873b14ca009c4d3874313f610c423b84710b2a04fc339802b08ea3f6c50c834b28ae282c19395dd1142223cb4e83b9138105be1dc95d281df0064c088477004211c42ca81650ce6198413998f32a521d2a013c019004211c423b815f0b290066010802701de292400c94a72912378200cc021004e03bc4ea866f0cd219843398981005611c400c847508ee268c2ca8e0d02de293c3a3838b07060e241bb83db14a210bc92b925b243e498c8bf88cd24bd03be01080ef1c1a16cc2d8898e81df00840f980ef294e37820f9c9d5004236ec23884752bca1d0c39d898914aa27ec532878b31c2343c28e8a30804f) (ReplayFast.packedGroup 6 0x3ccc4ee89db291a632c4f187f7101a260c3ac85b713d1005e0788287003e0a0c00b89cd0502271c1468991288625bc1e889730552256c047808085030a0c14389cd084e27743318453050227a2040c08120190a069cf89d281e325cc14080f10a8e0a9412c841d050e0a0c3318451139a26844e984530e1e0eac4f48171308a01ec30146638cea198c338866b139a267c4b8461784b205dc2234453850e0a0c1f18f36864f16b4c2842e1859a4c5a145c28b0b6e16ac526428b94be16c4523428181e2151c1528287003e0a041418017139a271c21389dd051a510c79b899112de27a422985b505160aa4047986e855305dc193428b8a8e0a944e6899113a20a0c1438f3713d2510c4b7842713ba255c1548281050a279c35f86b31006483491690bd23162154170809d05150c9e2208258851b096420e854705f60ed44cc83e506360c644e9817d13d205dc40383270882265422f863f04b622d44f08909291a278c14685e9318d03c62a382a504b2107417d8675050e00941418017139a109c4ee89a501e20ed44cc83e506360c644e9817d13d205dc1388115064e49543a7899501be185c4ae825b051a1abcb9840f185060a1c21389dd0a8e0bec33a8663004a19ac00b94431e6e5f7c4b789e90e9a16d44d1831d01ae03c43a549a585060a1c2a382a5139a109c4ee82fb0cd6267c4b789a11e6e5f7c4f4874d0b6a0c644d1c25913d21074140828302363fe4357860f13a5268614182870a8e0a944e6842713ba267c4b7817504b2107417d83b507c60c6c18c89d313d21c3c13086030e9e0b4cb98499f850e0a0c1f0944293371f6c9b3470faada1c3a4c8c54705f60a1c141866b050a26424ccc54705f60c642a382fb133205dc18d49998032151c17d8259063619d4143866305060fa41f8844108961d6c9c783b3049a3c2a4cbc261314d26461d597df04821f8c20d498f81d23ae41688e9a931b1d647894981a1420b3485e4327850e0a0c1f583271301262e331866b0d8526263b4984091eb200447a44738ea211ca4c3c26317811d7631a875c930b039ca4045318b5614c24c0d6d904b125fe40b977a9143074c450497b87c6368a4bcc80d1569018e080806292ef19f4c9f497582f664ca38ec0ad0e390cd60c08334845308a473d496b84523d924a4c2291c2925161148fb6927708a47d8491d84523bb2487c2291d5923b61148e46914708a47dd489184523e5a441c2291f4920ae1148f84902708a47d547cf80320bec2a3945a8213099c08447c7877a28022bdc6050af51d4e369938c8c1f0f6cb99427f8b5609fa115c4310455182eb6f96b28c070f6cba340058d0200121fdc80511d90e5e12b8bbc86570f04ae74329900e5ee2193c7e3076505de13680f104b210740bb89ed064e0ca44eb80d313a652842f185e713c218fc0e8860a865303c40bb832713da096420e85f12942274a0bbc177064f4ecc4f1417784da03c412c841d02ee27b41938dc313a50c9e2a382870506109c4e682a501d219d433186710cd622c445a88ad109e22ac43f8f3313b603e438b84c50aaa59d44eb8971292e238c4f081c30bce531a0bbc32704b210742a389dd139a0a940bb875313a6370c1df839711610c9e0788259083a0c9c4e982691b8622d4484863913da2744146856f0c7e179c4f0432793a60fcc31c80f1051a096420e94390bc609b412c89ed0886179c2f889e113ae05acbd540f184b210742a384510c3664044e989e313b609a46e1880d0dda03c445a83fb12120a944e6828d2db6190a146c019050e0a0c21389dd13c619d433186710cd662bc2d6889084b30c9c4b982593202114212cc32704b219c4301802509ca183c3e3854713ae276c4f084c9294e278a145c28d05160cac19487ce8f8f0a1c142832728962742301c259064e556422842fd81f24d6a12cc99505fa0c9c12c948d12e509664ad8287050a0c9ca2589d10c06274c48782fd038e18ac2a3825901ca0c9c22a891d105608d440988ad1106228c4e68e8708ba4ee43e38391127524761438283128a273421389dd02ea24724a2c173123b37344b7460385fa0c9c30189e09027151c0728455050e0a0c41588ad1d0e117440383b51e6e27a2301c8130c05243e487842113a5243e1438285064e512c4a28a12921708a478343fb9b864f7418242ff8e760fc217ec2fd050e0a14193944b12910bf64f1899504ba0a1c1428327289627440e2891d12160a1c142832728962744140917307f6151c141915f05fa0bfc4b589cd13a618a42a38455050e0a0c4068dc3116a22b411a8977121d25ae4b585469217278c4ca825d050e0a14193944b13a2071448e828308a225d48e583fb132a0c9c2a3828313a6370c45a88ad115621fc79989db01f225cc38b84c512162784a3689d70be6181c8f2490b8bd2242a4bac54712f20a1c141842713ba274c4d78dc305920b3445a897513d216b46ba497992d6273248ec287050a0c9ca25854705f60a0c4e989e3135e0c6418d8945101a472448e82a5115a273443f8427060625e450e89da915f08a47a14891832a27aa3c4c819295d11462a382fb06310c9e19388af0a8e0bec4ca83190a8e0becbf9831a864f22bc3c4854705f619d414386630ce20a0c33589d313da26bc4ca89d113c6200421182691b8622c4456884f10ea21fc4b9831904da)))) (q (q (ReplayFast.packedGroup 6 0x246c370463b80f6178c318823f048e39d446e8e61042e390c7c381e90c762e3a521ca3f148312dc25284bd1c2e34947c34a3f9f5a12ec25085fd1c3d28ee72286350c6e3dc47ad84bd28f6383a51cc7831fb128d651a8c7c946f06cc04b4a3598fe179c6424a339c3e28be24f8e16945b3d84b378eea94375d9ca838f3892232a1454085e7150522f634687232c2a0d22313c6b10d6a2dea14fc0031092246a0b1c381053e089c2f186330c6e0a6c467829902c517f66928f8c89df3cbc70f81971d090fee79c86832a0e5d9a193c1990336381a113c63109de32f419384ef0c66089c31383fb0bfa0f5c2e14627844e0c9c277859b8e8e1cec5ce8d6d16660f546884227844e28ea2cbcf9d0b823f02113c73b044e13bc6604227844e13bc5fc422789de089c193862704d218d43188597100a18cc31b8cb9196e32ec587874f02ea214c54e831718ce166c9df462789de329a193c627064d1fc602196330125189e2f1824702be52d411385e30fe209343ef8635047e18cc0dc811b2c725a14b6887148bfb359c2f38d6e8b8730ec2f38c32889f006c0494327889e0c9a113c4ef0c6232f4113844f89de18cc9eb422789de18cc1138a33089d089e193822702be1e9c11384ef0c6618dc2e185930b164fbc39d8eb51ee23f040208683272a22fc47e85fd0b823e74b3784e11faa22f477945c389de18c431a873b1a750fee5a48b40864f13bc5c3422789de178c11f82470c660c9c10b8a2d146a28bc51c8bc70dd2202431984ef1786286c51f86270e8e1cec51b8bc90b5a1d3c52083fb2d2657042e18227122129061e98b709473178c123823f064e085c51a863309de28b45178a3903d2392251fc4ef0c6218cc51e8dab1b3e17bc5e24a3d94622f2c2f38bc29473178c123823f064e085c51684ef0c6628e451ac4ef089f18c465e432789de18c465e8327146a113a51cca2f1cf928d62778e850e7628e2227c327146a3a42193c4ef0c6232f427785e3064e113c51dc63309de28ca518c5e90bea3692227d64b0fce1f7c31b87c131fa5a1c20e87470e76591421e844f14721e446888a3130a128e631a85ab0b6e366a3c8cf1106b63ad2227c6310c6a189c31986371b2e36446cf8da71b52349c6b48d5510061ba43a7844f079e1e4422f432789de18c465e83270c6618dc9f18a390c763e7251cc6330c6e4f8c7cc4327864e13bc31985c119750c9e27785e30fce1f7c31886350c6e3f1451a873b0f8263f420e8eb10e8e28e46918d271a2228c41938c82947318c41b08cbd0c6a18dc65c8cb7194e32fc66082690a9e5a4a51bc4ef0c6218cc5cf4a3589de18c431993f1146732ec2f38cc2946334a42a78d20945f153c5e385e91b4128b627786310c6618dc6c78d910bd22efa515c1eb1e8d28a631a86330b823b9a513ca031a711426008963289df1424277850709f63e62277cfa309de3ef2284c6330c6e4f8c5138e570a123ef2513c5070a26392250dd68f1e3128661d883b307c20d2a50bc5f112a5285637d86f70e65263e79a898e942703a47aa82cd1d3d15ee21194548a3f07442bd847f0a3d1d06009801b0166023c0da98b48e671d0439981769423098440393708e5b1cb4507d7352b2928361038098941703f4080815294131a143c19672940f1464b864a0583b61e8c7da8417049e087c7ed4a03974617bc69a4a01903260c21ffc3ff076527fe2da979c93fb09aca5a815f01d5071e2f781c693f7205c9ad823b26cd26be00b89ae93f3005c4df49b1802e26c24f5c2810371183630681d113d527de03a932693eb180c10b49f384da034c30f89f1934e085a4f7c7d90fca1b1c38a49eda93e503a4f5c26d289d27a648688b70b892796151942b0d4205324f0c1010059277e1f0956693bb033cb7649db84d6090410a89d98192033c140492b8c1207444b146078ae656ac30397d8838f071ca3c97491255275eb9a935f3249154e2a9974293ab1a1c4e9c04f32b122f634088c3117a21c448b8f2b0dca0d3c3d3834493a31aec363879b03b923ee12388fa939b201c19483c30ea25c524e3c0a92ffd27162ff864b047256aa469c14f11a51a8e35198f68a3f187c0e8857b09a2035428f40198032352a4e0c019173526ee00c8bac8a4b00642924533803214ca29bc0190a6d1e6e00c879a935b0064cae457d803215f2094c019025126a600c93de934f0064aa54881803222023aac0190ea9269600c98f093470064a7e49a1803264a24cfc01930c1266600c9874932b0064c234991803260fa4b9c0192fc925c600c956892b70064ac14957803257da44ac0192bc1216e00c95e28f270064af3470f8032519a33bc0192a29054e00c81528ce30064ac5466380324eea31fc019282d185e00c93fc8c070064aba44538032511221dc01927ed0aa600c8792851b00649a2428180324d0a0f8c019268d00b600c802c82ef006433b416f82ea203471e40f180324ddc36b8532810302744e740178a8e0bec18c80f1002e041c040854705f60c6c3a386168103096420e8547087210ec31f899513da27844e9825b29aa17bc1ca87b3038e22d4456885b115621fc0f894c91e6600dc9bc4017802e03c40748259083a151c17d8287050a271c1dc831b0632274c0bb84410896265431f88110f32534412d89e1048e117445888b5115a2254484887f02de) (q (ReplayFast.packedGroup 6 0xd8475a8eb11e8a0c9c2b5c59915f50d5672f83611d2906de1da834f001e1c8412687ed05460ec40b181b706c20d4c7c78e851cce1c8c1a4858d003a39cc27784991ce906de1da87ed049a0a8c1d88163001e1c841a78eb51cb60d5474c8723069200742c68ea50ad613bc0db456b82c60ed43f6824d1d6a08fc0dd87df0c6218d43c38aec836f12647534163801e1644390400f9456058c007818d162a18c431a81b688d3345c68c85e71a3d00fe51f8b14801f058c0078251049a1f7c3188635047e091c3f68597007e04fc113c78703762d54797403f8b2e003c3f6824d02c6053415183b1162a00fc33e82790c9e089c2758f8f0ad6164c2c593351c723c847968efb08d25d9c466871b1176398c7924597801e1fb41268163029a0a8c1d88b15007e0b342cb8f8f1456164c99a8a390ed618ec641835309623c0a31dc6310c661d1c0b296528b2f003c3f6824d02c6053415183b1162a00fc166867d1fba0d84b0e886f0246211cb4396890c761c8c3fa41b796aa28fa01fc59702c6003c126823f007e288c42481b702c6003c3ef86310c6a1fb43c38b551c3d21260b1803f14462c54007824d0fbe18c431a823f0fda34943c381bb16aa3dda01fc03f1d4a058c007824d0fbe18c431a823f0fda164c3c381bb16aa3ad201fc849007e058cb3f8cdd162921260b18b150b2e21246fe8d2509363a9a424c163029a0a8c00787ed049a0ec40b1967f162a19ec11384eb272a230c4248597145e07a40f588bd146604940a4849b06aa381c6928f2294673bfcc7e8e34917b003c3f6824d07620dd445e42a1869200541504a2f828a000c0918125024e0d3cb4398231e19165e0b185972cfe3e3c515807b02c62c54007824d0c6218d411f87ed029a0a8c16981bf07622d545244a2b82c6003c3ef87ed0f0d165e0b1800f0fbe1fb43c3813f0b2e28ac11f824d00f6003c0db8163162a18c431a8b55096a161c7b84a2b847e093403d800f036e058c3ef86310c6a1fb43c38b551f81165e11f824d00f6003c09f81b702c62c543ef87ed0ad205341698a2b0b2e1e1c11f824d00f6003c0db8163162a18c431a964116aa12a47c6459782c6003c3ef86310c6a1fb43c38b550b2d28ae007824d047e04fc0db863315f9280e50185f50bce2e823facf9f02465a241b9834886bf0d7c3fa8e6b06ba39ba3fac36106c63c721afce9d1cb60d7c750463b9f3e000c0938a2a89df18d431b827b8d3e12520b1c00f04a2093411f82470f92058c7978f23093e3ca20b1c00f0fda09343fa83b104f6058c9f784ef0c761d0c521463b84f613bc0b193ef001e1fb412687f5076218c431a8b5502ca290a277c16327de09ec3fa87c91da23a9c16484ef0c6218d462344ef801e1fb412683b10e86162c2c98a2e82c709ec3e48163033628cc24f8e7c82c71fb400786350c6209ec11f824d03762d5439d87f507621f242f182470c662ba410b93c509de058c75344ef8bc6091c11f8631001e18d412681bb16aa1cec3198ae9042e089c069950d0e862c9c398836106a639d47338349003a024431d427b8fea1f247c68edf148a291c5258eb51faa3a141b0803d0592019413d846b001e18d4319868115d6219c4378873108e3a0c1c88f1127d23f04093937d029220740ef81e909de026cb738e4e9497003c11f824d03761a142f18631048e18cc9e2821715d20a742774a478fda003c39d8a45047e09340dd87f507621d1c5234a45a7de1fd476f800f0fda09341d88eb505922912521c4990b16164c99a8a431d4929260078251049a08fc1238f2f148a3ad2523c251049a18c431a823f048e2d545958f2e948b164c99a8a38945f4cd45178a2994523a9a517c00f0fda09341d8822709d6290c7ad8a2f1e09290e31a84991d9e3c0c7b5839106a616646804a39844e13ac7b88a2f1e21286e3418361143528ce7c6819b1ce928be3418353143513be128824d047e091c27747f58d421a1436082a30f9228bc3f387f4945f003c2f1824d0c6a1fb4319806b285a53741d78b9927d20124022859491bb3ad41b08e848feb39dc7c384b91c011f9e51984a709463eb231dc4a7145d058e46e8eb4801f003c15187f50fce1f7c4f2814d0d0a1e0c361400f82c6003c31d8eb494531264752463b801e058c31d8d251d4e237624f8eae8c77058c007824d0c6218d411f8dfd1d6a18ec752859303722d543c18821897a2c5231dc163001e3ad42598dfc801f290c58a87c9001e18ec410849909563e1a410c7c91eb6127c7b3463b801e20842628a43162a089c2758edf1ee21a0cbb38041118621c446e85970c760a4a46ec22709d61a0cbb388c310920104b25858b2d0e3c44742812306b6052c0a481eb031a28e47a64821801e3dc47ce96411f1a125c7d6400f94862c5413c822709d6164c2c387c9001e3b7c7428fc11f1a019401e846f024e23747ce966f1cc23bcc727809d03d2208246ec7c91f1a13142e0863b0c6a18cc31b8c3d090e310a31dc2270bc618c431986370596387c2918fad02365b1a007ca43162a1f242c385930f0609343188635047e18cc5aa81b932421b14007863b1f1217047098f808c77127c7d386310c6a18cc2cc85c1145216dc6e4400f8e061f2411384eb0c76127c73e803d08d609e431986371f4e3e6476b81272cde13a40328eef1f7a026c00786810d9a) (ReplayFast.packedGroup 6 0x90c9f0932d0dee14fa511c11f04a528260fa825289eb13d474548dd808a23724fbc4e509c61b542ee49f58eca06248d88cef005a1e4c0eb8252939f1fac35382fd092127063408290801f003c4fb46a3801e1a8a3a0c00f0e81269600789f481e3003c07848b9801e22e2493c00f323d2376007970a91a3003c79d48cd801e2e5a461c00f1b2922f600789c090d3003c5eb4461801e1182424c00f11a1208600796a6903b003c4d247f7801e602a392c00f0e491fd600799188fdb003c6a847e7801e521a3efc00f32591f2600793808f23003ca304785801e5ad23b5c00f2da51c8600794048d1b003c7854663801e54d2327c00f2b6118de0078662826b003c09a4603801e180a31ac00f2a9118ce007943a8627003c1894631801e4dca2fec00f2629166600787848877003c21d4597801e4dda295c00f276d04b6007812c825f003c0974379801e1fda129c00f04a50d7e1358add037509460229430849b003c0fa970a848f003c4fb8490847f003c36980f0833f2f8451e403f801e506412786d9016e0a140278517279e524cb7a9363107257a40ed826d26ba5392007c00f033e00fc31a8637092e12aca3d8f8c844f1c8c711419f9f5a067c1af8a411629067e24c800e82c70a94493414d83ce273a0a4d39d007258d2010c6670cbe1b02007c021029a003c390824d047e16440dd4021829a063400787210b06089c7b5803f02c6222c0d98ea51ce6049c01e8f9f108a21b42fe8227007e3dc40a681b31ce6222c7528163031a003c39085831ed6049c7cf884111be00f413c81491c820de47b0846f0c6a18dcb818f5b0b325a342b68f0306da34ac1288020829b18d431882271ee22d540a68783033d053612382271e42003c39086310c6a14ac2c88e730336165c58a814d05a22bb22cbc227029239041bc8f61001e1c842c18f6b007e18d431b97031eb62d2c7b3452b8e86089c0a48e4106f23d8400787210b063dac01f81630fbe18d43f686371652320c3c397031eb61664695852b1ecd052600787210b06089c7b5803f02c618d431b8591048e39cc0a48597033e1d0cb8187831eb63c842cc819b1649165e31a8631048e2d540a4c00f0e42160c1138f6b0b2239cc09380370b2e11bc01f8163049a08fc0c681bb0292222c42088451d4a237c4368279103a09442fecb15029a0b34434425180b2091c00787210b06089c7b5803f0c6e5c0c7ad968d00ca09420cfc2271ee2067c58a4597813e027451644ef98ea515463f4379801e1c8431986372cf506de131874f2cf100fe0db803f0f921f9c7c641b786f2003c390858d1c1e12640db4379897a129c25c8b1506bf1f247c343278f4e112a150c379053109467818e971d9d06de0cf8b150f9238442598f5a833f12c451d416382c62c540cf8227147612c425a8e1e833f058c58a819f001e1c842c68a3a833f058c58a84791c8a12c42fe416382c6003c39087bf033e0d3c3274163801e1c840b181b704a20d8cb41425182c62c547a6822709623cf2113c00f0b1a1c820dbc1b71d6a058c3fa8b1482c706dc0b182511d69058e0078721036e0a842c6863702c65c0c5148363044e3cfa150c00f0e4216342c8863702c65c0c1934163836e003c39081631c1237f41b185911bf1058e0db800f0e42058c15085911e9a3ad41b18f8e854320840b1c1b7033e058c1a7800f0e4209343188635047e18cc31b878305423a64504861d0b22163475e8eb503723a9469d84f70a223aa49f18e2a8543067c3c1800f0e4209343188635047e09442c881b916a9094600787210b223d341b18e84848f003c390858d1ee1089e24c8f3c836f0d3cab1419f833e058c77d834f001e1c8412686350fda18dc39181b7162a053415183b1266a0d2400e822706be1efc123865b0d161254790849b1e45091e3ef87ed0f0e59ca113c19f02c63bec391834f0fda09340db814d05460ec415041b7833e091c128824d047e3cbc00787210c6e163479081b72e06126479141b78966381a0b1c34f02c60d641ab81b726d2003c2cb8720836f003cb41872082c70c940cf834f02c606dc78e8fcf111638249b48b15097a3d320dbc16306b6067c128824d047e091c0db8e9d044e2c54797819f069e512470384ef094e3c8a277c34f0d1a13bc008934a844f1abc0cf813f04a209343ef86310c6a08fc12387ed044d06de0b1835b064a06dc58a876b0f221fd62529681097a37f23b5c68d299506de1a7800f0ed61c820b1c19f069e003c39081b702c639ac7c7876b8f7e193e3c186850c77326c3a5456b8022561a0dbc1631cdd067e0cf81b7069e4da21aac011058506de0a683b50fda093415183b1033e288c3ef823f03761e1c99b419f82c623740b1800f0e42160c2b5819f0c7606dc1b086350c6e0d54a2e8e7f0b3239d231dc63705a20b3c1648b151d6237f42cc97031d4d15ae0cf83cb07a20ed41268635047e058c0dd8b34836f3ac42cc8f44833f06dc00787210b060ed41268635047e067c09f836103763ad47588f45033615aa2cbc5911cb5067e31a8637076a1fb4126819f0762517400787210b221634193ce851cea1264739419f836e053400787210b060ed41268635047e18dc0b181bb06aa5174a3f83271d0a39fc73a8df90b32067c57d4327836e05340b1835528fe003c39083b5047e09340dd85830c6a))) (q (ReplayFast.packedGroup 6 0x1d7c0bb4d3b85f6151c22d82e9080e0a041294d358afa177a37cc2fb0a8e1bf437c85329a631b541bc4d2f86b648ba695c77b0f020de20c5c023031534961bc841b0cc61d9a68fc72b0f4930fe61f8d1f2086125c8204d1f894612bc94a4d1788b60a045264bd397a615245f34d15a05a495c25992609a27407490484af2409343e135821495ab12b492b449b95aa62ac957849b25413426684904b1a1e4112684cd09254a128c9574d099a12343e25084bb2085342e932902d09764972684c4a92541340688097f721b133f69b190e899ef02ac42e82f0815302a406b4cef839e5f42676c6a91c9933ae05497ba99bb0b144d3828d04a53326b5b8549157532ee121823b043131a6bb58c691ffe12ec8d24c69895a12bc8044c4f841207f41294c438316094a620c26b11c530fe9509045093a4a5a61ec7550875306e14088c2867b0cf41f74be1a33212d47fe4bd7836a06b43fb4bcf836a2f2e0d68252978f269c1294bc3826200b25e0c11d022a094a5dfc0672efd2ef68c184a5230d2ece0698ba0976309b40e78216975b090c124813c97431d0c9b24b9f847e14ca5cec28127210ef61de8d3e97374ce46388c750786320a5a5ca9b15320f0c5534b4996962d225cbc57d0bb92dc6ac98cd285f3199417c4b4bafd215346634b49af4e2a8a5a0d0bb02924a4259ecc0117e62fec5fe853117dd2bf60f885a2955f032c0164aad8d9624e2540ca811905069e36581a68af315e427449f3955a2aba446c76b0d85202663f854918f10bde3318348855b53840ca869d0d85007e2c680198032007c00d970300920bdc045811f101218cc3f787e1291e0ab4c1c8008855b5c0c00c806931fe0bdc08f88090c661f84a47845708b2116c08d808b020e1a1c593801d003e5b442c987830e861cc439d8009042e51241a4844513e60ab44468f4093e7115c22287e1291e13ac38189a10d9227cc5d98d610b722cf24f9c0e91d3e3c6c7ab8e3b059224e2404c2f7023600643438b27003e006cb6882451682165c39888090a461b544d0488d96522234b3448098d82199457e8522855b10745d88d6117660ab44048d7306a227ca4e8c01d003e006c35c89d09683091436199210d8a1a742918afd0e412cd62a585491bd12cae2a58bce96532ca42a58cf6965334bc2b08d2c8baf175c4684b278e225faa468c6d509d10bde00c809711a206d419187110e261a1c02487830d86648434e82f706312c963c1837d07d52c563d686e285ef01ac033801b08b60c5423087e708220bda57dcedd0fcd234600c806b00921a1c57d86c30d3a4c8cc908c9b06461c44389806900ce007400d96d11dba4d043b5809711a227f429184e90bae1e5c9d887c90e960d34c034afd8bae13a257dc323012e0064035806900ce007c2c981bb047a0c6435c871101e20c52577c2a510020efc576d32908c92bae5758dc50a9a2b82575c56330552af622b86c706f12ad604f814881df32145bf8c7518fe03bc5f84a818b6e16c469849f39a3234546898ced04ba09fa348c44100cb1a34225401980ca2a04350866b3282012404a82712da21a1c2c9858d13e61a4436287830376092c0bc8019050129a6534836106a64472534d12906b64892517d1b703d24262446ca47079635ca26cc4d90bb50066065866b0cce148c00c8a2e911345348da835b248d1a4634e97032b26512434d86670cca09c408384eb0d720c5cab6874b10221a3408d81170a4611043e0879709d2026c01180b52c7e29441f58cd308821a4491990cb232a4adc930835302911a46890965514d10196ca080490e862a04b68809502ca1d1c2c3866b13e6046c9a086c52ada1a8434e80952e06564c348866b0cce13ac4448065035a2ad4669800880cb1b14ab6827113be564c1a7810703760e34125817905020d3404d872107e610346698abd111a2bac8d591bd22e24594887909b08d60194093827d1a3a00dcabb4aeb82924394c6090a291131b14ab682712b260d3c083837d06420dcc1258281088e026c39083f30812334c55e8889111b4bdc8fe98c12385222644691bd22e245f4887909b024e2222446c6810292429c87d90af0d9a223255ed0b9251a05248c348898e362222517ca2f06352ad634e866b04e2045c390825312b64ffc558c1d7151b074c0164a818092025451f99410d0e1b04b68827102362a0428a87430b261e0c39d877903760d7c225824b04b21c8436a853295036504b68811b0b1a148a534ccfd1a1a33ac68485311a15299e343969b00922922532ca8d0a9a158c61f4a3d89d6150c2ab97972ada332206cc04b035206bc3fb8a3d01b207d43194a61816a139a52fd26b0336450a52ed2f32f45296e3c297f88cef060409e411384d6022c42d825301e6044c33b821692f315844bc4a598ac611c20adc15b029e1e4c0904a5784da06e44ed82133089295611d950494a311640be825293d327a4b8f4a4f84da193a30cc263010e1862526c27101ee094a525c4af03812926cb198e68033047c08b80b72cda006404a863303b65062523ca470ac2152c5479963187d291e6298a910a92658c6204a4587c260ba521d4370a4129062b986052bd128fe34386c2947b11443fb804b0cee036251dcc1b07b2350251cc17f037528ce3419766945f18fc516c7cf062928ae183824e945301cc03782528def) (q (ReplayFast.packedGroup 6 0x41cb9f811b022e022c04681b3179638b44f887ef069e16942c085770442289444a803b013602fc41a8837108a21bc0018f2b1cb1295e15089af19a600245e5815b84e2276477b815a93b309c40dc8a5713b22b725e5c271022e216c5e54e49854226bc1f384431c92503c4ec984482c732f46358c011922331c0b18cd69d5f1a8c6cd4e4984e2045c0d6864e85430a844ac4bb19f863abc58b817319210a861508e4910af26bc6f042a19fb20a844ac46ed961a021c5fb45a79762110a150c26d054239241da89af062e3b4435d877d0d723b74b67893d2ada110c77e984527b6215c10b979707c6091c2d385e31dce1bb4a4d85ab19553baebcb955b31090a8615089589dcf0ed41f184390dda5c5c394ccab191231942988ca8854309b44d787290176045477b82a103f603240678a2504a60a34772c37d07d11ca672489af1dfa61149ed87850e523b4640a89af0e2a1bbc37885329c4739047114e499fb23b440248e65012a2874034801f102a045c08f89590e2a193c7244ed19da2046c293861f12b13b8638a93f32d7d3b467688edf8d161ea276ec8150e221df455e4ed9994e330465b976919793b5e60b87149da33f6440a87830e2a226660b83648ddb31ac66386ed11313af677e8ebd0a45283e50784269d9f3bf44328ebd849e106a307cb0f194e183c6604ebbaada2d5244ccce3195e31ac6008ccf1922327c40082a511313ae65878cb90b5e32f20dbcb55195e32ac65981b716193ace5878cb902ea3aca75ac0b500593ace5878997194d3abe7e18eae9d632c3c6538cb919821e3e130878e9d5f265c58b4ead997a50e46534ea9854603a408e8bc1132a365a753c5870dbd3a9613a81209d43473c16692649d3f103c1294e9d84b2086c10e8045134d3a663af8d629d2f465c82482d925713a562f285f316e9225e12c889704313a4606480cf14c12dde2f88b769d1761140dc4a6188b20a340168253026e0eca2bec57d14c113b627690ee93332664743d84528993a1681d928f05b246226f0c0d304da4f6cc228efd02421e146f04e8382e6265a740c1fb13b22f02621c633188539fe1528f329cfb112c2238e7b8672356273bd3d9188d39d64ca98449ce70b0c0088e6f1451378e22c8011030a39bc1d587851bc52dde2fb8b769cdf549c77e49c7938e3bf2735c49f096e49ea52ec4d50e2d0d9652e83651db24b0c25092e286cb62cc24f83649ccf01048484e6580926552731c4ab270d39868e89181059a49c272fc2d105ae45824c0c981212102e605c89a703ae111a72dc6f53149395e71a8a509c9f1d5455e467788ae094a19dc33b0ced393612c89ba9c93110c1be8c629c8f204438a87e5203120b6019882c9b47047408a8bc111c65b023f6d3f30fd92dee5bd8b6b07862dba3f9c20d1b46112a3f0c7e10fe61c52722d78107dd390e49997849c7f0a74023865b1c7d39063ed8e6486570a941954e3f80da045c08f96e901da02549f9871702fe1f6c3f08253016a225409a9412892b199424a4d638762358c1d94e3d851a0a041f74e3b86e659ca71cc0530f25368e1b88da290d30a1404581ad04a621a40598a8c9c4738847114e358116216c558cab1088d0d5614d88cf0cb60d52716c44308960fc40d688c29c5702d42be84e89be337c44cf4e1d9c3a46a48da84a720053496821849f208d22365e0841b075234921b3d921267e02b427480d306ce1edc3d1c68511190d9e225844706ce1e8a711d725051a35ba6a8c0110e531aec35c87130e2219a473c84930e2e1d6436f83791aa222e439485d30daa1e9270fc281005a04b40dd4e1db05212e424f90008b1f24f42c785229b9f373c24f84ab23351cb63b2872d0a5646c270dc01f28fa299a70bc45902ee1d7c33197de96c31b5c1bc4b3796c22cda70ad9212e4d131e9df964d1125058e26381629c271a2c2414db598ae61446174da5891a123c32d8ee080a301440b288ce85e70bcc22c8da5080e36d25a3c087168e2d0c44f8b329c23109cc9295949b532d54c0a9925084d0bce22c82f310d21b5c6d44c5da3820b6c80242c185820afc32d8ec6983f307c61783c318b9383ebed92549c1b0ae40164e0984924d6a1d7c75f075d381e3af94ec9c03092411d81ba9bfb2af422140ff8476092407f81bf037601140494df981665c4a6fbc401068e19b4b4b4df58db605da6e5c44b1b96111a6c8d4d9005a36444504df1809606f26f1cde30895266606880cb133137a620d879d0f4125ce0b08972938f012c4e34de38672111a6f0c0f30ce12f766f185f50bce2f726edc69f3245354622b83790a5635420acc1590059037eca180de9b771f8c6dd4dcfa346125c8d54dcb86ce106a5dac5f5176926a606489a89b4b1b5c6d24dbb8db61d7a17bc13305ed1e8e3d197368317006c0c54db584a636a61d183789b4b10241794da38836111a6d0c4d526b5367e32d97de9b37003c2494d9794520afa6cac26d042d36463f184050765363e33e82949aeb033c66e4d6f87620ecc1b383f09a2f0bec2a381fb019e345a6b4cc630e660fa2697d18d1a5e44c26b3c80f0fbd35661f094ec858b27941624d5587420de213bc27707de0e7c1294d518f3a05da647cc8f0ec205da1dec3bd1b09352e8cf84b723493526bb18fea8f431e840bb4d418426026269fd035250a12a493b475f8ec6) (ReplayFast.packedGroup 6 0x390c33782211cea0ec2337c713295d088626f82210cdd277eab6979686df1d0c0ad89af06de277c5a38c8d1c852d1e4ef836f0e86056c4d78c8d2ada137c81c9281095e49ba4efc36f0e860a74c90815b135e0c5c08f811b022e537c512852113be0cd4bad9949143a2d1c5d8ca51016a22525a3d7250c0a13a24efc74313be2ac68ae8cb3077e32524efc743053a0dbc512837102b60e162f1811f135e55b4111817f037605442c288950b462974b814223862e1abcca48cd3143a088c33743718bc60c5ca6f807b02b6390c18b956d09be2ec48ea8c89054a31921b7c29d0e86056c18b836f06e20e144ef8a3d82fa50924efd42113be28f460c4385a78a0e147434a3db0ce402c525850320220b247ff49dfa8421abc4e693c50382619c805850318ce329c6608c8b0956201c3a882a52e2a031a1b8c36f04e21d0c14e815b062e537c51e944306e2277a51ec31729be046c13886af139a3064c679949143a55b451e8cd313924c424e6d0b318ce329c6608c8b054a47448e984ab13990dbe14e874302b60c5c7218e57058211641b797350d4239cc50e8275023a5e5c8598b4720690dbe18b815b0e860a7472b82c11c861abc1b7975b0382619c8058ebb0a06183c660874f19710b06721942106562ac434482c09caf390c03d811b29be42cc711c32b19822c3cbad85bd1d650dbe9e2836f308a0eaa6f1c0e91c0a0b2c74d4ab19c860cac85993c30583619c805850303830704817429d8e86056c4d7831705821d1c14e8bf7180a378c5588e231cae2ff49cf8c8d15e1395ebc38de1088d2ac65fb89af156239d4b5697852e6a0f6c1d58af106e226626f1c743053a3014160874702b60c5c6f18e231cae2bc4138817d2661395e3a182c10e8e0c5c0ad829d180a378c7118bf70b7a0f6cc244de397ee2ac4b5697852e6a0f6cbad8de315e2124c0be8a450d4e39f2558cbf7100e26bc03d811f022e392457885bd07b65404bca81710f135cd46b2429d85821d1c3a1815b135e2ac414e8e23191a2cec72187891a7f137c434d18725160b6481c429d95621d0c0ad89af053a323472b429d95620b043a38743135e047c08b8e491c861e244d782c10e8e047c08b8e49062e056c14e84eb0e860d3c26f886895630b043a384590e86056c18b8ab11676388c72c8ff91c865cd4a568a1d13ca5e5c69f4e23935e047c08b80491c92388a558c2c10e86056c5588e571cb31d1c0be8a451c8239f272bce432f092ac61608747135e047c08b8e492ada2ac2724c08d1cad2ac608d807b05821d0c0ad831709be390c2368ab093cb0c5c13a881913ca39ca6cfd28121723acc285928c853b0a741b78e411b3d390e7218cb307ae2c6a721c3d907ba2c32665cc6d1e66332a6d1cff9131e0afc6cb80111cdd351e6008bf930d217c42f98c07087e2d9a558d0b31d6525ce40893f29133269c558432199662c6c7418c9485831d0c0ad89af2ada0c841608899191a24cc26f984891331d1c59d956d135e0c5c08f81172c0e01246a389751c6a25cc66980091c3e2974a3d889924e6624a6a3d56d1266137c7328899a4f24a04250928a85830c8459d956d0e86056c18b889905823fe46008bf7180a2fe45f9855503e52266024874909050c863a1815b135e0c8444c8c8d1c85226608b811f0e8e55b44d7889912ea023471a897319a6002470f8a5d131351ec1b249738fc2238a44cd56d1266351c26fc989309a5732190c7470e86056c19086f31132390c138897527b260941b243218e86056c4d783211c8609c44ba9425281206f4125984512e60d94ca18da2864355b43a1815b135e0c5c08f811b022e581ca8483890fc21c543fc8e4912ea023471a83211c3e238c0bc8cd306ca123c38b84df2d0a178c756986924e65f02724c317126642cc5fc8c671982322c4aa8b0e8657319c6538cc119160cac5874e3980f6046ca6e90e9032a5d6c5fc8ca7161e0f5c7594e2db08a5092707ca1d2f2d32364ba8271284a06f4c2280cb12e52f2e5fb8af107822fca434d1871e2e49ba41ac4ab093e49a23a9c4d30e2d1ca616a82c920290bce38a86ef0de21cca110c22105e519be6578c6b18023244670863d854a2732110c2210c7a15246548ccb305a32321b3c0e913c90bcea2a987c82b719bc138872902b620444d78317106a0df422083eb08ae1e643a98add0e221c841ce88691796187475e811505e61a141b38dba89df31fc63e8b7f0bd213ba6c8ccb31726336c40685e92aa12f2e38b84d30e8a1d7a434c17d08ae09c408b808b011a21a412981d71b212b764d78a5790221c544e3c7450e6a114a3d1c1211c72149a3a9c66f135e056c394883506fa11043cc845710221e8c33789af02b61ca441a837d07d605f4220845704e255b440883b5062e1c549f98e410de21d4c52b81b91ce64d544e38eeb048e2dc252bc117314a383a512c11b1c36149a4ecc7ef18c20024b818b70906b20441f384411dba1e2e39787150e72114a337c15b1fb226bc3378ee48e53056c21f878b0e520fc23c5c15b087e26bc33783e90e5309b44d787290236216c0d98621042d1ca64ec820d03ee234c0d593db0f0919be39787b70e72114c6b3415b82b62562150c78b0cdd088ea2a872882b755b40ad422188e232246598bf7044631920adc2a1135e392452b815b02fe077c138818d135e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fc45fb815b2ada30046e188ad10fe0b040ca8bf3076e0a740ed8471001215545fc82f71831076e2d58bfd02fe64e42c581ba8187054400c8bf117ee056c5788261079a117445888ad10fe0b040618c05100e0af43e3939f0cdd030e00c8bf702a22fc457883cd04c21174456887f0582056c18b881503b62fe40d080c302e205cc2e38bf28343088c57840c397e20f34130845d1162213c4d780c3034205046f08b6685830c5c5088bee857b16ec11041db95e2076c111c5b9044355b460041db97ee0f34ab68c0130d211c42a285f117f6640460340c397e20f3403d811f022e3a0c4cb8bf302e211641ef8ad904a6198cba5401982b626bc11080c3003238b4032c271019637c200cc0c302b605440329369044222e43898711003226bc7168e8108961104bfc868d0f321a7408a8271281206f49ec86371119030e11080650e221abc00c815102b626bc18b8e430446030c15e82c101763aa406981c308961104a85868d03b62b9c3a687651d7613bc19097311b223382190ccab161a21345c242c1862e01940ad81510032088411180c3057a53644d78e7526d222e43888efd0f0a112c220868d0f320e9c30e8ebc857b390c9b482bc8187088c0ad815100ca088400c83170186034c225950b09be5084721936930dd030e032815126d208840ad83172842402c11184eb0032390c3888703020e23cc16087a70dc6245448c9357106e030c0ef844107e61a3468e869d147e0c5c290824f1a250b060a8822112fa088e00c815b02a201949b4822111721c44357831704460b04a6c86a1002206147398e6f14b609b422584410d1a1e643a68765074e3aec767860e8583390c15ed75b1d7661ba111c01904420544032936902b60c5ca1082c130ce51f450e89de84430194357801902a2056c18b811f0236045c70d94df0442326c19082bd144a178c30e815b023e045c18b94df19360c845cd808d011626bc22584431132555422b88e304450c86528974b28850af65cd89cc8443019418b94df0032386c08d807b02b6390c8598073144a0dc422c87bf064101ce7218e2280cb05440ad89af062e0884138832b06aa263c7fc806500e626640be82bd12ba1facc3b87a329da28a471483432e950af6225844311a603d4461406586aa3fe44c78271135e0c5c6d18e7302fa63b432d86650cce1bc43b182bd11a60ebc032894286ab09c414c88cf308a548a195c221003205440ad831727a218f45cd960706560d544ae950b0fd6305c5b898c88c7b045c13889af062e05f4724836f95b225721aac15127a2046c00c815b062e2e6cb038981217e0d5476f8e6086ab14142558c67194e330464584ad0c790cae18b960717364f444c7808d0116045c13889af1132238cab68cd3319108860a88221065626bc52b897c80e70c5c15f86a500e625742258443039e1e12195c2210032390c0a8815b062e0dbc59d829906aa611472090b31ade0caa1b7c15b04423fe44c78019295a27947218d3e85632594225422182a2056c18b811b27a2263c1588221064225743f598a5188601249914321822e046c08f8151135e112c22181cf0c9e060430f972513490886158815127a201ec00c8e4302b60c5cb0390bf06de2044a8593f309be088435b832098871efc293436f82a24f440ad811b0562263c08f844b0886073c319979b00920252158c15127a2046c03d80191c86056c18b8c4310220dbc38a8ad9314a06244c090bf1d760ac47594c4382b6054408b811b023e01ec00c8e43062e112c221864f1886062475d8d9e98874f441b7ce432c0e0cac4c090bf0563142c4b0401982a2056c1b79369003222e41584c19935e26649b287a384e2034c108814f0f4522e60748de3059e0b246fd42b186de1c4440a8151135e0ac43ad88b91bf90ac61b7831728421cec0a8836f26d2056c00c9867056225f64d78de108950ac638889af18861ae43888815135e112c221826d039e2af43ac956d1b36383a00cc36f02b6054400c82b105ef1c444d78c43062e537c0ca808d0116045c08f86bb0e2220544d78e350886094c3638e4f1c3e0bdc17796d680331ae435d8711102a26bc18b96a100321d6c70b8abd12f9006608d8c8d1832115c22184410c46640400c8526991b4da460c845701d2110c220861b32025e5c79382c91d553066b508117023e1c444d78c19188722042cb4c19902a112c22181cf157a1d64621436f82b60a7640a8c630e2905460ad89af0e860a74357836f18322bc40a88e1b191a09c4602815b2ada4f646008d470b5a2ff20a8c36f02b61d0c14e86af18322bc41388c0517ee201c4d783851cae39641e18bf302fa2914c768b67027e05840a8825b0f26118c0908a51116a02ec0e1984e9cb3201c22f88b112621dd4194874d2c062fca72bc2712ada39da60ccc0517ee201c18b8bef07b6117c45888ad126221fcc878bfd2eca2fccbad8a1185465cd47998a1d17f50e166028bf70d5e26bc18b807b023e046c08b94df14222bc41c283c317e60cd45d88b47a1d214845fc43858d5e2fdc602807b062e537c5088af1022e046c08f89af21662fe45128521070a0cd45d8438597ee3014357807b062e537c508838515e128462de83db273e2844337cbfd2eb62fca1b7c29d0d5e1d0c0ad89af062e0dbc59d8e1b0d0e51f43619447143a1a74c3389df191a) (ReplayFast.packedGroup 6 0x1dd4194874d0e9e2fcc4248bfd08b205f452896a501ea39e4ac9401980e60ed45fb82f7180a2234456887f058222744588931100e0bcc357801915e20fbc1f8990f057a11645fe877503121d9421387cb1ac60c941b58bf507fa070c0e28bc12ddd0bde3c182f380e60bdc60282f3076a058400c9865044205840398bf7113e5da42aa8bfb17f21c5c28b93ec85ef0bcc039956d1802058400c9865048e16ac5fe817f1d4d0bce0b0807300322bc41798c05057a091a179c81500e62bc41da822100e62fdcb8493f317f5091e82392b509764aaa0b0c07317ee00640b082f3048e301470d832b070a2fc41e79260848f0c5c17994df00e6091c5fb819517e60bdc1db874317e10bde039956d18020bcc9a08161022e046c00c8317020e49748589267113245fc2aa96d1003e1a044648a5d2ade480a179c073048e058408b8bf7003226bc1798c050656201c93083cf07862fc45f9888f08b205f45b3895b04b62ffc23188b51212119c11042f382c20a72123c161023601cc5fb8019135e0c5c57882f3180a20540d082470e22537c35d86b92e4a49841e08bf30eb61f7c70b89a30daa01242908e3885e7058403d807317ee0f6c15e8807111a27fc74188ad17fa2fcc43f82c12eb5091e0398bf715e205844d788150342091c1e682f317e1091e03d8e83179a2fca0b0c11b023e01cc5fb8019135e091c0d9808b011a55b40948c0116ce62246e188b512120ebc3c18160848f058403d8783048d058608d811f00e62fdc00c89af02c206cc045808d2ada04a46008b673112370c45a890905ee0ebe60285b7318e44ec0f490ca85ef01cc5fb956d1802203418b8bef0a8a28743208bfb04fe2ff20b0c3b500f601cc5fb8af1048e05847328223132e3a0c0ba8bf32b2a2ff2123c07317ee0ed4578826108ba22b443f82c1180a0fbc1f8880713fe2ff41b6842682c301cc5fb83b515e2098422e88ad10fe0b0408b811f00f6006440a96a10936088c67c8c17132e3a0c0b88bf3076611641f187df1d3e2082039c247075e01cc2518161147a2ac20b0c24700e6128c17b816100320c5c816917f0596473c4ba94d8894701cc1d7824700320c5c721902d05ee345459d947d22fe0b2c8e784a328410bde17b8073875e091c00c831700e6163ca6f93411c36198c558817d0f121d72331c3af0b1e386c12380191131163e03981170236047c1d78247003226bc18b8663156211640be8a5112b61e2450e849b16760bd4a6e865b0cca33ec2c781ba8cc7091c00c831724ba4994256925716760bd4b9a84a124b101ce08d807b075e091c00c83170e06041c72190b10cc6537c9a08e1b24ce42cc039917f24ae19fc2908041049e480cb1293928cc7006412383af1c86497418b9265095a495c59d8e6505ea581c251d5951d7649820b0c27126d24d444ce816114a90ebe3318019062e0ebc59d84a3119e5cd41ef48cf919e0b54167915e8947198c1238019062e49748bf902d0596473cb9a84a324b10ebe33183af048e00644d7831711e64f149a893db308a3542479cd15187e5cd4c338a4b119f3ff4164900e8cc70ebc35c89af0cc65b4400f87530a65198e1d79341062e537c35c824700322264331975b01da1d72331c019075e4d041238899062e537c331875d86aa373c16491e323be12648ee46638032091c1d7811b11321c444d7970332921c5c40a875d13421b542698597312e3d5c3318f409133497492b84ab24c10ebe1d782f68c7b18f444c919905aa412a44cc2d705b63ff231ed26522fe0b6481643af848e205400c83171f060bd4a6e87570f0d0bd617a917f22be0b448cc42f59d420b5c16491e6848f0ebc00c83170c7a226447983af11321c4c38888cf0c7a006417a83e126d205f422c82712ada5214669959511f6376cb52824685eb226446782710c7a25949e282f51d1525961d783eb119e18f400c82712ada521466981652be1233e31e83af00320c5c44c88cf11e75cd4a238687187d233e1d788c31132648431e8019290a0fc41f789af278a1a24c22875f1c89230eab684de913318f417bc01905ee61cc59d9864911b201c22f40ef81de320a426c04f0a3633aa337c3f11c82391231ec3af0c7a213450e99211c36045c08d811f076a00644d78317020e55b433781ad036627644ad825319f643a42908ed88cdf4d0470a866e909b18f41d787c78d3e52523d1c45913e919be1f884df069e484495590cb232a4adc94d809d0a0a0522331c5030a16430231ec63d075e006418b956d0cc62cec24d46638cc65654669985a8cc7581cc54849f893e62c231ec9af1c7e55b418b9735022e047c1d78019135e284cc5498b109be334c471863d2dd21a9c25594130b0e627231ec717016a225409c8e412825183e82584a52085127e25b849f2549151640a8ed689df074c44a43df87be349425c84a325450f7e82292ab094e4a821d7c7831da10d5695592a109324a5a17bc019062e5cd4684415b902a054638a86ef0de235a2061d3d919a500660ad815100322fdc5f880c305ee301440383cf08be22c4456893110fe0b0419583550d5e031c3ba8bf30e9a53821aac15b0032030c17b8c0506562fdc0a88bf1079e201c22f88ad10fe0b041aa8bf306e33904a70435597ee0f3c403845f116224c4297432baada0c862db8c0085ef030c13881510032)) (q (ReplayFast.packedGroup 6 0x122c55e8a6301a63a74b4a407581f209b4ca484932d2a01d43278a6287fb1c4c3888019135e2c5c06f8789157a1d640d0436f9f862c5c7478ce085e70f5c238415b88e233820a8c1a10b66333a031d56d02a20c5c6328b0d00c626bc65796ff02b62e140ed8cb50f1632cc4028973058232a20edc263062e319400c841d0ffe4f2c21884290582241463a8c991952213c50e96752e6a317c644415b82a232bc03189af03b664043c58ca91c8632cc2a4815a83b705445868caf04c61bb418b8c6500c632d43ff82c1195228740ed9735196625544b38c892eb632aa160c2630a9209fc4c38cab12021f2c16041db82a232d465796ff0dda2c340318019083a0c5c50e898d090a5cd465581db07a21d0c63a41db82ea098cbcc8cf10aaa3224653875b0762187c12095ea82b71adc9424151aada018c00c841d062e1cb472188c302a2056c0ed89730fc20b4c6708c6b12522e3c40389550856324463f87652ff9076e0ad872d1186390c00c841d05a60bca0adc15115ce1cb44618e4300c6006418b832b07fa056c23288b1115a24c443f852f1c86018c18b8a1d2e6a62647fc41518e5a230c72180630032107418b815103b664043f082d319c231ac4038955010e1adc648903d03120dba169c2d31f851f8658b8b110a9211c20edc15104da1cb44618e4300c60064195878904c21194458884f02c207146708ce3010e1adc0ed811b2079071620e8fc308e2178c3f0416184c209b400c831701f22874b9a975b310e05c40b9864f2fba325a0a8c72d1186390c00c841d05e605447e185e302c228740e2416180c61cb472188c325160c5cb9a8161274d056e1d783d70b1e128c2d9808702b51e2e40a878a8fc35e5c06982f72bd64ccc1228544838b0714bcb807b05ed1e3e6718087085a20042118b6518fe327c09f802a8f13107458b80df1f86073c2f195eb0f1106de6558b0d195e098c65985bb062e3194c6381b7120a32a44748a1d090a5dc2169c5e30f1d06de5868cab02ea32bc1318cb30b76390cc6381b7120a2404427887f034a0b4c79947cb85460a94bad8c888f1f20444ae87e50f8114be236875d0a5e31bc6668e7f192d14be217852f17011e2658e85f1161d1d766368c95054a332a396c0630539198e63f842b171d054623882f280c755b40a8806319661adc586808711860fbc22c83f1076a32bc4028263166232ac3b281890e5a198c5c2472d995e32cc1da8019083a26bc243866f06d1121e1368bc104a6086c08b84868cdf098c35b81d1195a179c2b7890512621dca331c3690c830c5c6328b0d196600641cb84291202326443f8d6305465cd47998a1d19510da63a38cb480c755b403140df963a108c585406382a2230c06f83f100320c5c031874715ce0ed41fe83688b1f5e3c671436987de0da41f843fd875e0cac03d811f02362d942808fc303d62e4c35b983c80c705441f8874704da054446183ef01be062422c83f1076a006420e89af0656151424382f702d60ff401580632f2e11c4bdf4369ab2a283cb9a836907091516136841d00f6046c08b825303a214047e185e32c62087409f8b648a032c5c0ed8ce289472e2c2178cd481bf55b406f448788c6611477e8121042a1e14079815502ce00b2231c0c9019e07f471e8bc08657201c4008ce881bf054475d83b506560bcc2388fc30bc641740a88ebb07de006420e89af062e5cd41c293551b4a1bcc33798451cea36fc02680de85e73aec18b8ce118d62c5c66782f3100e09843a78465116222b4474893110fe5dc460484851e662874663445db0862b92207c26d1bc205ac0158a6287fb09b40b58896870b624442c91fb05964702195cebb00f6058450e81c505e7338458b8ccf100e09840ba94fe82b74efc458884f1f8620340ad416180f612140b0811b00da3aec7e185e31cca121408b807b0a025a84a3d80951d6251b4022968482c3338458b878f199d056e5b281612b8d05460a882f302b5076e216842f1002108c63f8b8f16ca0cac64f415185e60544c0d82f303b605441c243af963a10bc5724385943a55b46678cc706ca121c59d804925ea46ac71082cd23dd0bce0ed8151062e5cd42a282f2865704fcada42f3aada2c5c04382f2858321fc79941db8582076c0adc9af02b50b0616086ed02a20c5cb9a854505e741b483b9015059a12b48028b3b20a50b060a883b508e20b04179905c865309b4069812085ef57ac0698efc85e705441da8fc30bc611c40ed87590c72205400c841d135e0c5c39d873f0e861cc41f491b108a6283c9bf872d0fbe55e4207858b091228d4088842d08562f4a160c1db135e15140ad41db82a20ed40ed981b02a2002440a94ad0fd90af6216842b1729076e03d8545143a07146558ca90a925d620e2d3bf08e222c44278549162257146624151803255b40a88caf0e761d0c0e1cce3085a31fa0a8c1a1102a26bc3f081c32b2a05420e1c815135e52b438a86a30dde14ca0d0c5ab0b722c4a0add59502b505860ba81eb171501ce22c80e9054a324200cc0730032301419581c28033006403981a104e255b460081db02c1068603981a1038708840b0c16100e62fdc6e1880d30a222d42aa854912122fe45fd80f92d2a51b45b3898317fd00660398bf7076a0bcc35787110e260bdc6028807111a22c4456893110fe0b0400c82710656) (q (ReplayFast.packedGroup 6 0x301c0638459083a26bc088816117e2073cbf640df80c62fdc00c8af101be301c063806301be301c5fb831717de006430d990118022fec0ae8bf1083e0f345fa93bf283a070c456415d80c6037c3a38c0681bf01cc0318bf7062e006420e842d085e108c5f88b6717ea09b40e7833910ba56da039c0630442018c00c8bf700e6030c60380c700c600645fb80730186301c5f9831717de1074c808bfb05ee2fc420f83b717ea4efca0d8a05116a2fe42f08bfe818709c420e89af085a10bc2118bf116ce2fd40ae8457039e276c1b7407380c601cc061948d180d030e0318bf7003210bcbf98b6680e7018c5f98af102e62fdc1e08261003230049df88b5115a21fc03980c3018f2d9c215874717e1030e18b806317de0064c808bfb06063b0c16f83f72fdd01ce0318c0117e62bc40b98bf70782018c00c8bf7180e10bc5b3842d17e24efc45a89091162213c4068261135e088c4c38fc3034a15542f1807b081d018eab683170032018c06180df00e632bc6598805018e058c4088c7507a610744d78009038a06dc357871103b62e1412e842519321e6434687c10e9a178cb3b41db82c2216ca0681f51df906de03183170186037c03980c7038a05f46598c7507a609c400c89af0d6e4a2c0db8b8503b606e49aa91c1070a0d5c1cc925083b7046c0d995f2836f05f420e81b6838b32cc63a83d318ca32241f582a512ea0afc8ea4163996631d41e98c6504e210744d78cb5194a10c422b8b85039e058464483eb1b2e0a948ea416184e205f452887851782045c4698d0e822305f44478a44818f030c1b480c3195e01cc659880501be018c00c841d135e0c5c0e28b8504ba4f2c48289310d6e044465580c707c211b2063ccb31562031c644411199661adcafa40df818632bc03985b7196501ce0618063003210744d7874318ea01cc5c284310e7632d2061c019083a058406186af0e26058c0ed83af02220b743cc832905a6640406f432998fe107c64f42dd875e10743e085e31f86188433142d384d23f0c2f182dc82c7030c0b0806319a605fc6ed94948187058400c841d0222030c0ed83af02c60b4c331416382c2076c1d780c30222018c1388019083a0c5cc80816305a611640be8c7f083e327ca0e81cf2836193c9c287852f2e03cc08b8e372ab5076e3a3811083870b7cc2f40c382220584031827119a61d1c0e180c32be20fac2c5937e8387018c088816119a61d1c13889af062e022c04681c32b2a5cd43d141c382c204443a383af0032070c33193bf115a21fc18b89730b6e1d720e1c06300321074669817f02be1884a07811b043904460b080190656076c088858f058209a41ec8465116224c435b8772822305840318019083a0ca41d7815f125604447e181c2822310742f18a350222073c65243af87960f64641436f978256d2194c0630032107417bc9af0389076e0b0801903b6163c2db82c1972610bc674427f884258420edc16100c6006420e89af19a605fc0dbc15f036e503a0e2c271111e05744ed81b882c31cec00c81c5057a1d0c0b041c580c6006420e89af00e7057c03981b78236216c6874163b202006420e831702c60b4c1e583bf18e1058e20e8c7f083e327ca0d8a052f2e058a0b0cc8500eb10bc5bf407382be276ca074063aada018c38886af003226bc18b8073161a3194657826300ea32d4b7f86ed02c2390c659880512aa2cc46448cab0eca1a3464c81b7170a10943a38c74836f01cc03a8cb500c632bc4d78019083a1c44b7f81611966201418b8c65161a2554644845904c61bb472186af166232ac3b287210f2e32b43468c990312640465482c109920fc42438ca70486188c512832882c32204004859680eb01cc6578b0d00c600644d78075170a17d42148c992dfe076c76e83ef036e1d940c4864080eb01cc65787ff161a098c18b8c6500c65bfc3768161076a390c16080751951058603986ed195e5bfc13687ff161a098c18b8c6500c61abc0b08cb30cde25545988c89195611640c487852d4a39e4aca41618ffe098c18b8c650d5e01d4654854904fe235cbbb8cab090a565464440758d761ffc38987110d5e26bc38b8a1d098a12142608555194e1d4ca4b8e4f195a32642f38adf2aae15ba039c0630e261c443578019135e01cc0b0807515ce071446182dd0bc60dba16ec41d0f821e64c1e9434838b107435c88811c9a1de42cb852b001224a42dc845c82c3390c1eb83cb0e7a2c1a03ac0733202018c3898019083a1c4435789af00ea230c3f0826101be60f467040df9f8611c42f19797144a0bda03ac8810f82188c3c185972f2e3c9a039c01900e6163c1d780870b7220341eb8b651f8611c40f585490aaa2e545c38b89292e2e32039c063003210744d780731c860f5c1e583bf01be2c1c58486c719dd01ce13680630d5e006420e89af062e0ff4461832b0f12098423288b110ea24c403a8c6b00e6338c670878f010e5d9421684230a020b746488c7f193e118c2a0407587fa0cac00c88c30f12098423288b1109e09b403189af062e071423880f9143a1554b9a869f00ea058424583ef08b21d940c48e910a8a4faa1fec0630e261c443578019135e0c5c1fe82610a5e31ac671808708462bbc64f8c910d8e1f7a297c3fd0d7209b43898711003210744d7880d0b723f0c0e284710bc628742aa80750eb2) (ReplayFast.packedGroup 6 0x3884a72811f022e2d544d18a19136e1e7cc584111a8324d7a06fc73b1d260f8c04b8ef900320c6c08f811702365a84b9298bb076a01ec06f844b022209040c28189073e0e6c14686030ce22694024816f26be1bfc719831482df138c874816f1b823ae444440df9d260f8c3ad809700320c6c08f81173176037c52a817103121b7c129840d062a1e0435589d70da214ca206c823084e102c9de417181be01b404a804514aa399404b801906363a4c1f1875b1df2047c08b811b2e4a0ed4ca480ed1e2a244c332831528321e0446b93b108221034a3889dd04a6178c0b88073118d037e04b801906363a4c1f1875b1df2047c08b811b2d425c94c5d80df00921be40168e210c665c8418a840b1cd9037eaca94e5076a01ec06f858f1092173c290852f2d7e34aa424d7971d6621249884a19a792193c9f08a1894af29546af809700320c6c08b97252dd264943328d6331c9173e29385210b9e234252ad8cb2d75294e3cc8d66949f4b8c78b91c0949b492c1ad91b8918f025c00c8d7d0862448446346a38d46124a463cfc3164230344638d1a949762e42559324948b12c48dc479f9ae61e7c2178b351b8e64546e24a3da56e28f495a4a43a38645641ad9252933b26745304a3fa4620d6c89b4a1990ca286251ec705255525466ab8d6b084636ba170c2e123ed24be4a8892f16b24ba428590da946b1c549f992f89463108c6114a258f9e236250fd31323e60b348db4a1d8836228475a4a199986329c5298eb294271994a1688d8881310242214a11a2224544166910c941f0b3495c49db93b60c8a502c7a51a5527fe00c831a92ab0e6c201825282df25540b7499d8046267412944ed8a0a13b23d1c7a3233125ceb7b897293eb184429346a3a7fe1a8a4f2ce3326bd278e770852093bf00644edd4db06311e76120879c93b3082c0ff8252939b1554c5649c9840e07ec12949bf8fd636ea4dcc65b28c9132609984c88d5b1bc435649b7b16e268a4d9c1d1134b18246ca49a3ae223014bd892f493432684baf8b1a934316c42de8b12932f44bc8c5835b245925be4b78996933b0ecc0eb963e933331d458383d717e1265e59183d71a2119dec118723026e04cc33b8346931f320c35b8c12930f36b461b86b118710f461e883cb161925f61e883cb07722cba4b9d19f143e42624b7c3d107962cca368c6d11a61259e36886fb0a65259661b8561186915265a78b510a922d7a4aacd211a52153c6934935ae3a2bc227cd2db09f24bfa490ce650e15244ea3d80ed0df60bf2189c4612e320c4a481cd6707d124063ef82c491f71ce421d48f38dae1b4c69548d79d7e34aa30ac6153069234e95690f503ce453a467d4e50bc113e627c90f6919343fc0f39154854f4be4153837891872c3c69e8bf880c7018c5e548999962225e58c888f87ae300a446c6650cba19b45214875a8225eba3f6c87516021fb46154875926a244a42ec6650cba1b0242cd7251c421442031c06319120f145864849994e32f466187ad12a520d68a690f303ce4aaa414ccb11f86337a3cfcbd116562f8a313c62717d21adc5bc4553ae8a33ccba285530f3d20764b8853e8fdb0f6c62c47e18672105c3f18d628f13201c3c447cd9b6235b42178bc88f972ea467247a38f460d8c1ab91228f4748dc1ad913e814b249441480a482df34446918d2702de2c8a3cec23904291e3e31c8bdc8f17205455e403f9da600fa0a6c36302991e261ed89fe8f0b05f450c412984b204a23aec26b10391d4e0648d168c3316e430c47418d021b92396c5f314611cae12c89da8a4b09d429247178a96248219fc79d067d06de39581b68e17299c00f44d98e465a2a0ecc1d909b11ba628c87cc8307060c643466f803211421b3c2a306cd198e374870a8c831d948d8462384d663d22a8ccbd153a329c65b855108e1186e1ee8abe85830b0465944a3894632aa2f0c4eb19f9163e4e492e52206141498845799c86406a195c01908a20caa057c0af0e8115be05780b30f91150629084e90a5f1814293444f8026113a077cc8301de16dc63f44318a5e10c4216842f174514c62a085308a8b0f6c5b74541966e0f5c1ee8d848a6330a462a83db15fd10c668c8431176d14be5f38d87085634e2288c903134512769379039093a49e2280cad524c9132609b825288bb37c49ec845d0a8d0cfe19f841489833c7c93744879c4e54fc9cd446d8d721cca231c83524d6126493b43fd84b21e4a1e3cbbb078e2e9a1fbc3fd07ed11764df89b3136e14c44dc440f881e117468c84251a9d1176b4f842b1a19103e5db969f175d0ff6c13842f084230921fbcb7d31b62dba1c2d121227646541ad923286df1d14229436983e21692195c4531be90ca627f8ab4862f0c5c7f384f71fe10c5e28884f920d50c0e2ca81352d090bde2168c0685bf5e4c58d97e319650b76647837885a722042cc4075990a01d463a42bd994a31ca111c223162d0a9667484231945097615e97c31969088e5868b1d2efa2b92110c4cf04e228a452682c283b7163c65741c599a62dc43f18c8e83870f4c1d78cb2836f10141a341a1816a138a0b1ca29058505862bc817682bb0324067802c82a3465478b929a8223112c527844281bf565403940c793c616e44b740c39aee31fa039c1a102a22c5a031c3d7077e2c2200cc01900c62fdc03980df0186)))) (q (q (ReplayFast.packedGroup 6 0x640398c01180a2a1c5fb8bf30b6e158c1e1928080e7017ca8781850536017c0de807327de3fe418386df282a318c111940905da0c8cbdb8975284a4cd4480817f0836203c223863d125216ac25142ed830a0a6c02f81bd00e64fbc7fc8307282a318ca0488150fbe4cd420d82ed063b0e2422042ed9e261d6436f863d125216ac39d84a28537017c0de801700e6088ca04829b0d4250041108323059e01dc0de85930cd10b3e40a991b1202515c3638e8c8537017c0de80ff02be0a6a0e2c6b901e103fe07f801901de235a07fc185064603fc0e2429b80be06f4111807305361f540c283093116061418580170646205435d986716924d7c36c8e4f28310a6e0c2804b053600644ba827101ee03bc167429b830a0c8c07f8099038b1c4418a41c18d3e366a077c6852fd501ce02f81bd00a201cc36f81c100be06f40778cd30b1208fa077c0730dbe06140e0830f00be06f40e2817d265e50941918cd327121d943bb816512861a34077844b04ba18f20e2c1c100e64c0402f81bd02ca2e6cbca41c180be01cc17681bc80e701cc342944680e7017c0de87d5053601ccbad8cd280e71b14388805f044606f43ea898b05361c4cc9080730d0e51f40e2407380be06f43ea9867053601cc5cd81c085db01447fc41c3875e070c63a42cf8c6e235a0b6c2ed062901fe3b5870080e7625402fc0730e86266402f85792072186436f8b3b10d1017e4d7899900e601fc16786c5063a2cec34386c10d421a7c14d816d00be2bc218ec999135e01fc03982cf0d8a217418e906d089a05b434f8732863b0b3c3628999135e01fc039831d02da1a7c36088770d121a641eb88990ac232ba34ccc010ac2300a344cb170ac22c6218ec2cf133201fc039834f089a0c7483c905329ca140c34f86c10d123c5c80242cf933226bc03f800900e60d3c38180190e261c44226903920f241b4167869916761a1c80286e108da1b24336887105361b5440e94e500de5362438cc010aaa4eaa36ac07712021b544eb46e18d0e2cec64d947d0d86511c40e869d0536092460283b11dc51a6600c844d20da40e438189af069e414c33f85030af211b436486e11232246c46088711e5640149e289411fd50b3e58b856314d901fe3578699020e006416789a316761a1cbd986c10d421a7c14d8a471802300c03f8bfa93470b3c34c8019136e4a043349925134608ba4dbd8832d7a021cc92822f134640e2167c69900322bc42a4928120da0b5416791b523e22cecc9286688d3311342a9cb4920d901fe131948a80bf0c74543855305f641b48da931125de47c402f807f0d021a624d2d4e5030903460688aae93475d6c031499980e61d0c26f4553863a53942a9498d8ed605da14dc29b30dd25f610680dc891b5d6c24696c10d4e0ec2257c6ff12f912b6c0b84af20ee12b482944af897612bc9714869a0724e8c94546df90d2317416b86de92fb040c18a493594d62a4c1ed8a88922b0c1c0c24913a6be06120e0c4ab03810bae1758a2491df1d7c1d648d7830a0c8c07b8314918f658c45cd4e50639212636986d70b2d20a629c935f0d491e1e1218314869b13241a6475583ba003a0b6ca1532c505660b681588e534a1481a82d923091b7e16a9076825f045409745a9a82a318c3c387df0eae1d54ba082eb11b113d6175818489c702ac24ec30b30090f164be83c516420efc58f43c587ae0f1467f429b8e52138a0c3d3012e8263fa063c5ef15ad030e07b818480e713d4061807318020f4457885b92072113400c9039018e4a2c25a858d24dd031e43b86c10b1a1a7c24e407380e6031c00c844d07a240e2063c07307a221dc14d88690f5e61ba039c0c300e6031c3ac85a9102a3c4cab186850d721cc42c188b90a66061c22986df0da238222d4c0730186558c39f8583047e16a4c6f8ff88f3f3c4c1914671847e3c52061c0c309eb137c16f90390ce2186211fd37f260216842d186a92e81030e1e880c3309201cc4c69701047e1ad43cf903c847f2c642dc8cde81870f44ab1877f0ef220a438180190d7211442268ffb207240ec7028073018614cc0c186c90a5608fc368963f207e407481990270d0213ec1ad86e11fe624542c9858b26b240bc27a903690531a141e895630d821a8434f882930de01cc2d48587038212cc24c9030905330045788c030ac216e4940479f89724a12338c877053621a4a23986e8c33113460280192f621b1494546158d0e637a1ddc3bb15e1138e4779004884f13241a543d193320f4449a441192e214e218dc31b0829037e06f804726a22cecca3840d80da0d9218dc41705d22a3218cc125024e493206fc0df0447116c0c2c9ff063105c6b498caa82df493c8aa835b237d05463c087f51409037e04b98bb2e4a5a8400c8117023e0c6c06f83ef07e205443b281892b2a1694129857514aa295c9af8f790e9250dc0bb83150daa1b449f38fd9082a1d1c2c1989f299a206a0a8c0df1fb2037c1f8874701be0fc41a783ef012e006418d811f022e046cb509725076a05bc242806d1cca295407689131e2a025418a8665008a5064ada833932965a1427385e309d627d45aa8bb9044605440ed8619105105be04b80190d8a047c08d96a12e4a62ec1b28049005a3884146863302de1854ab094ab0bfe1f6c6b181dc82df01ec04b811b00320c6c36283650092) (q (ReplayFast.packedGroup 6 0x26de4db8d8894cf19845d24a63896e12e48254a03940634ca37dd35b0a761bec2494a6180d66502414d301105104069af973502012816ba58216838f15a40e34661940a198252eca0b0a7d27861f6937f16a9080e4f083ea83ef080c0fb863294af155c2a18559159904e609c802c94ab090c29f8e2a948b0e742028378947f03f429f4a318ac21e3a512c02d01fa3682393c6a70e4d2866228962f0a6d26b64d69592942b36ac2f68dde940b07ac0f6908693ff5ce46d3407980f200b24faca3f06c60d5c88e448d891a37aa3b8c8050ee10b1e1cc82c6883f107c5b649e18ebe0ffa080c53b0a720404c3b44ad848608ec10a4205895a08144ee84b1097a41424eec20525b612cc83849d788ae0af24dbc42f1bd9268e166901086b30d6488649a1a66a087c2ca49998ac61584548498b8912565207ec0fd13c10ffe1ff83ea92874c0480b493d901e1692102c4b9095612dc82b41f9840a07e412944f3a5a213cc86e49358d2a1c1a386c70d0a59246e16c9044920364e49bf83ea85bb1f6c16e478784b20cfc209863f0f0d0b763f187eb05b923ae99d834902f206e2300c1393141115622a8600913302f40854871948a352a434c03b2131203e3f187eb0fde0b723f9d4e5260212ba3eac3e101bd0f3e0af94288387070c1e747a58cb6199433389431c0d1d5616a82db23891cce6058b6908423032380c1f718590f1e1e38b7a8dc75a647c843c7878e0f641df8baa8dc31a8c00d801d0ea90ef61de8c831a320f0c68143cf97ee30141e78bf08dbf32bc67083c319210ef61de83b7079e353203cc28100f111ee23d86e28c6f10c42b186368daf15542ac8aa28dab035406682808d931fdcabe46c79a021b1c7f784b11fc91b1e25984bd21b90fde1fb893485ef2fc417b8bf688234d6c208810109251a5e600847117ed1a2636683008c7b083ca75463794f22aac53e4631ac422d84b4b461b9802158c5434619953611c455145cb8d9a38622d4cc27187656bc51844c9970a02f454d448d8bde3772236c7350e8a05da180c68106020a5a1fbc3f707ae186a1fbca6f07b229ca1d7c743075d01c6249822f00e20f16269935a875f0f141dd8af2837f593c1174065ac6e0a4a028c3af00a216a41d7846d00a206141fb801904ea03dc0df8c052f621234b709409037a29440328bfd127a05942d88b9b10ed1236602857915e216f494541bf80a20fdc13a83af167611b47fc848d037a06fc03284cf0cb624f2246c46d075e2cec36f8ff900a20fdc4d0823f0b0255821fbc18508da0fdc02843af80a213240de83af0b2264ba1d7c4c9075e5024028827314a212342d6cab131251236236978480cb0ebc4d7805100ca1232264c4c900a20c8c77c846d0af25e122c2c6b519c91326028807308db01442e5881708da1324191858d291d1326028858d2ad511b602885cb102e161426480510b96205c4d7822300325eb4af280dd0b5a018c46183d10eb643a4368846c8b5b113481c85ad2069132626485cb80a21b1400c88192f5a11349b38579207240d411c89a11bb61b0c34385ad895640ba2d4c58d31f11616a558322899325fc02844a39df20c8a246d7ad1d4a0c8a22ec6d70f49058e1b3816287ef017c1914371830a0bb607b8ea48537649424641f389920d220c3c0190d8903fe9d9832280e7061402fc81929b5014602f950f01fe0a6c631805f075e06f41769425030a1a5c02883890882112c40787390b51014607f829b18c6017c17681bd2f6e4cd44ba941500a2061c0399409082e07cc46b89012602203c1fb83de83e70bb402f83af04e203fc14d8c63030a1a5c0f9812085db014419142cf897a413214dc05100e6017c191942502fa05fc6008c0518062fdc5f98bfd078616b4c8a427b9a7611020f9c3af037a128c05582711be1014602f81bd02be014437980ff00be01cc0de940903e609eca0a88150fbe4cd420d859305360e24b09429b96ce2fdc5fa842130c909ee00c807304f610746008c05150e2fdc2db85ca84f707cc00c80ff00be01cca048c01150e2d9c2b182ce83e7014407f9957030a0c1c07f805f06e20a6a028c0ff053a017c0de8051030a1bd402f83af04f60c5417d992503e508f66008c0517ee16dcc2841f3847a006407f807303e630046028bf716925654669889f2f423524b889217079e4fec97b42cf803252b44ed841910222fd46f98c0684f70614183801901fe01cc02f8e4129c207ce6008c0517ee2fcc5a481f2847b017c0de815f0032017c0de957d015a0ebc25180ff00e65024a56818513b61bd440883150fe610641fb89d71a1103fe02f80ff047a0c8ca12817f04e2061c1d7940901de070429f423d847a017c1d78271024208f402f8975284a05fc13d827105da5edc039845d01965b3c33440f1850a03c211ec0ff0645061e11e824b037d03fe00c845105da017c0de82230e2203fc0ca82cf0572061207fc05f00e60ebc17681c50e2200640c380ff260214fc6008bf317fa2a1c4758bfa830f1ae40c380fe838b1c44111801908a20712251c285009602acb1082810c610bb6362805f037a0ebc03994090e220bb40c28315288e1a1c25182b90b0a3c54334458580321144388937f2b2a64942c28153328652cc4978bf88947511c34393010cd10bb648a82ec875f08eca3942ed80be0a6c34282ac8537) (ReplayFast.packedGroup 6 0x25d42c685870e861cec39893d1282a318cc1185dd0896096420b8281057a032c12c8a2502de07545948a6683ab0d441c284b70f4505be95681f316510386c6f870a801316342c980090c46002407083b50b1a164c34582710f52022c04680d30b9a18344a589f106fa27e400b89b1138626f4ae489b4801303842c6859304e200243c187430e620f94c9781e5035a0884234825903aa2d5c0b74319ab962a4a0f9cf4f227a07cc50c416f803205bc277838506320d664fa917906b2464a18cca31096e10c43d1416f863213bc0b784b722b50c66956914f06c646da110c1e5035a00242c6992f0b0e64e41f287430f0603841da8019136208840ea8319091d07562c685872bd256840ea448f936206b424744efac762b52247c271022e123c4eb82bd04a613660eb84ee891f4ae495984b7255908863a1844a83cb164c345827129c607949ba812083cb164c13881b902f60024398874307ca23ac5ab858d325e161cc9c87810f06038423f822108d209640f293ed091e0e1412e860f0f4511a6004874301c2112a110c27116ae0ed40c68019136227ac0ec844b0632088426c82f68633289c50184690f1e16acc8a40098b1a64ac00442219d2e465c91a913d1cba4ae2089d2a9257a466419490ce801308841be8259003264341c083e10e6e0db41a780e1076a16342c385930d16206c08987a9035a19ac00481d50236311c3b9831901d23adc1668fd68633045c3d48019103609c412981170116096400c8523016a22540e986a3103a175cb5f966d058a235a0eac5870b261fa40ea400984b200240ea831922aa4c648df931d2566049c33e8e51023643fa335d4131bae19ac49e41d584e2253c0ea8894863301ec00c881b08f2123418c811b001209c408b82530012022c12c818d0a4602d444a812303a61a8c6b096dd256e432c6bd913a822708841be82590b26044a307c4bd0c1d0886070868b0e961ddc2c6859304e208842e687a92939130e0be81b884432d5c00c868b13721af43a58675068a59cc1da847904e20fac101845902fa08840dc824300f6256c2618a81188e1dcc8ad8af314851dce2468dd90b6237547c98dc88987273c2468319144e5d3435b8dd28633130c3c7411384e2538c18c40e18b1a161c2c982710e761d1ca94811301c1188e31180d32bf5044e13883eb120205f40dc877308b20a2c0894773801226bc08943198242079613895fb009e032c4f540e181c20c6413895290e8e1cec2c685870b2600643628b5703ca0fac480817d0372022c046899d05162a04521877322b526761f58019133a273a521cc470d6a1a3a4e7c6c502de263c98e41e596ae006439d80e1063209c4a9487470b1a161c2c9868b07d624040be81b90f52022c04681e50516311c34786b50ee60fac54080190d8a2a143d187b7139e11020f2c3eb003207944ce8a1d80321b14ba68a1d18a61adc6f34a1d94865d343828888939f0234045817d08b209c408d8117030a094c2918d3b127e28720f2c6c5131e320c69b8c11174634648ab81e530e11a3e6e885b11bcd19ae3b096e900da134c4e740e184e254a43a3873b0b1a161c2c9868b0032041c3f4879726d617641208243281a256c3d494a31c360a1433582830a8e13ac268851705f65ba40708dd7002e0a2c523921a863309c4a9487470e7616342c385930d1e11fc18c4ad5822e07ca3c8c5b715bd0c663458271031a006456a81ad2946022c70d83eb12020e3c56b8791131e2a048ab931b2382494418c8f9f27f22d4a3c8c79102de456c6238af38d6a600256bc3eb133b0a1c3b9c399073a045c22c899c8987158435884c30ee51e4657783b50f222b5c56f991495df2bbc2db974d0d6e189c2f48c4c95df362c5f44adf9ef617a45ec4ad7b03e2eea3c8c5b70d8a1ac4ba6468f8d1609c49ba87a91d151366a718271281a29440dc817909b205ec6308017202e27ac2678791057e4ffc174868e95ab538c138940d14a20faa566cc070bea3002560c7ff0c852afe5ff8c010bce301a55ecbb51b01140e2818ff0934f405c47b851322d11d8e82c904f09fe3f921b4c0230aee0da20a5c1230295035e228802d134e035a27cc3830b2911863b1846089db13b427c432da29e4c4c8db91f3065a492255cd26323120d5c915410981ce0422337cb7715722df20cfc66f033e2f145f385eb17b52ae62f98c568adf15bc0a94a0fa3ca283c8cb44f385a246e2276c4ed09e51ca639482db20e20b5c80142db85b60b548dc47558eaa41ec16b9006956f0c545d68a2c94b702c440e4a19a32e0d6c91a49a7934e04f2126ca5b0a110916122824c942b203cb7e472d9a8a2862337c72d1429147e337851e82db03ec0b645d7816a175a55ac2871785279e228801913cd02e600d80b8956309b46ba4aaf85063372555c2711761093611b824c9527338c66b85ef171d12362468be517da179c5ef4a89951207b40f5908295230274b138d0505c92a367f482d921ed12766428b7f0bea31fa0b4c49d06f1055e0b481570059234e7ca97d4891b12342fa85e91bc9198633088d29513449493181e921612a165c7842b195d09be137812894fb17b45c74a79961a11c458b40bd817a2fe24f2c9e5095d29ce188831e94df28b418f480f8fb6203a536c2672f512856c068a1494d72b0455b8ab908422a12531ca63048d))) (q (ReplayFast.packedGroup 6 0x3d607a80f9092a20e2108d7d7070e595a0fcc009003215220ebd2b9256612f482441b9ac2e32d20bdc695056d05e610883fd03f104d634094b730b104ae25984b1201104a618b8762822727344b2411186524bfa065c1110fe502e61418077005902de3aa8e84816b32a45c48421193902ce1e583b9191102361878d54811702cc2058e69084d0026065811b135e02d4089815f136627f430f862104e206ec0658117011602340948a3900120064140817d02f2061405b827b01721d0c2218d3b05d60c6a089c0cb035a02d413881170446094c0c2811310b5032e05a815f067e088205ac0b50236032a079d2af1236464a065c0cb2f6e006407986bf016a03cc065817d04e211643fb8019030a130c0a982b9032a1b12079c0090409032e05a811b019503869b0824a8197032c028407584ba01d2065c0cb001205941f587830409032e00482712be206e40bd82052c3619a205ac0e1026a096405a824901e603d40a98117289902d60eb813504b2038413880cb08b205f40dd8165016a04ac9bf40b5826a096406580e104e205f40dd816503ae294426c87a501da04d4070827112ea075c04682590196116470f8a5102fa06ec0b280b509b200241ba90e90a42329c9698bf90796495c93084ab06a9032e0eb8f8303ae03844ba813504b209c400c80cb02fe2bd40dd858b28261fac3f7856f11ad032e0eb808d01c225d409a8259001209c400c8223030a387c05b80cb02ca1d0c10f81ba819703844ba81d7030a09c4046813504b2088c70f80b70046002400c9823019606a41ba859106a255842938dc081970384138897503ae023409a82590446387c0119823030a02dc004801903760f1ca5581470fb2032c18143c78046608ca3d8019078e5e5c13d83510e7631e463b8c75190231fc24e8c850dba198a1e3c24104b20064aa685210a5e59b426d8413043e14cc9ff86fd0b2e0d921bac25902a600241388185119a14848748c7686071b145cd830302a2265a181c6c5131e595c932421f8d8a5b041b2413583ae02340458135001209c400c8117044606143e48a5111c6094c17d81790a8e225410f80b70e8609ea05bc6fb016e1fca13dc6c51311087e528844b04f6087c75141f380320dd20ebc0e100a105460a881f282df0b248f54151af62161209ac0e1026a0904138960a826b3bf4220818509b2044e17d854681c30884445801901c2044c77c86c48227038409a811307ca09c4110952907c20d1412c85cd011a022c004811714a264ac9b384d90afa160c3ee82bd26b60ac424d41138446054411080e1026a1cdc1b68009003209c42e6874907ce0d3c12c808d011606b40d98117030a256c129992b26ce18fc26c85830fb6504c089942d1e2a14943328a5521d205ba089c019020e2adc4f293630bc2261c9698112826b09c4a94895881c3038400c83c681c3075c12c80e107c20f9422c8221035a06cc00482710032045c0c2825312b6136409a858312020c0c40d8625068a1b8429094e519f50c0e22c89570f721ed41bc8d5f06c904d622c800904e21654095830281c3088c0a881d704b200641f3874710361d2439b8221011a022c0d6800904e2045c0c2825312b618fc26c80e10b06189433586e10a4250645098a5481c306b408b895b04e2094c0d98009003213e4181813501c10546111822103ae3dcc1f58259035a09c408b818504a6256c37c84d902a223cc50940e1a6da038444a43c78f061b120ebc221011a06b413883c707c2116408b818504a624fc0eb43c786fa3dcc22541a18ba206821c3cc99084a2e121c2cfff097a46921bad3eb1b81075e220840703a6075c2018e0d2ed907560ea91d6856351ecb748761282509ee0c2827b05610d7e1118252867f09c40dc872b0ea60612196c22313910c6e270899081730a0426788230cca138405c428b99ae29f465e424b867e05da110c2710187030c09041f3af6230120f2c561261d05be65c8cc1197e1c5c65b412b811a09c42bb8793112a238c55581d7277a19049af8e1081c302cc46b40cb84b20c6c0c240098d16164c2c68009037a1ea406580d306bd032e00c868b0b2600240de80e10f5217342c6858702de04ac0f2874701963e0c1c640cb8d1606f43d4801901c20dd40de808d04e206ec12c828103b2032c04d817d02fe00640f98221091a092c36f83c70bea2af41ec8c1e84972a24313928a83e7006408381f30dbe0f1c12585610cc1092ec008a3b136e4aca0f9d26323124a3c89690bb0cfa05320f2c1bd011a09c40dd8259050207642e6817d02fe05e400c93d130462e6c0f9899715720e143c88a4283ab471416491fe825705bc00c868b0b2600240de80e10f5217342c6858703ca1d1c08d8271037606f4046868b0f52006407081e5069e0dcc1c381d5044205f40c685ad2172461c9449229225604ac6bd928c844305fc145877303b20a020eac4eb04e206ec0be817f037a02340c6801903aa0a0c140809b0196041c2d68b41231107560ea832d0dbe1584c00927330d9079613881bb02fa05fc0bc824b048206f44ba818d00324f44c118b9b08964dac3dd87b7058a3abc0ea81e503e7263c540928a83cb00644cb8d2f177a29a43828aef0d1e28720ead18924564a3c89691d71cb905be00c868b0b2600240de80e10f52173413881bb02fa05e41248241011a) (q (ReplayFast.packedGroup 6 0x6fa35ecaf100122a1a353cde1022e198c99e87e529791a8e069969532c63994293468f80720c0205ec027017a2a1a270c4e714b6138233ac00907d119aebae8eca8b4719942a044918b4a168c35384908cc7198cbbc801919bd198e00c85611d91198613589f08cb700cc01e8ff68b0b45342c291b4884332bc6718421193d05be0b791a4834f069c8dc867b233d069e33e868325b504d653585631ac1027e27f809f30b2069c36584ff054e17bc09a448789fe121a277c07f09dd192e021994c8a6f14dc028428b997a158c54e421f804e0a2c10f93d68c8327cc2a685631a5918d685b81e9225118963c798d6818f17d406346239bae05fc2d284910fd6650a27ac5f11e610c5619181850dea0c5221ac7fd101610d222bc4f502be073c22b826b00121e0c0de86230c6a56d2311c4f502be09ac3c181bb1b32092433b84f5039e002422886230d720c8a311c68508ae2e7c6f444f584d6057c6cc800908a218940dd94150492188c0d08f130eae13d42994623839e63ec311463580861f9a2e1c5c318ae17ac61a45c38bca170a312c1a10012114440a84570e7e1cc43bd845313de0de2301c00908a2180c4cf46238cee106a307ce5f1cc1183600483f08bc3198401340f9990631fc07c8c7a8baf2af4c6c45d192e60b5c569416d82ee18fc0b640ff801203fa2e0c80707b25cba2cfc23b0492122216ec2dd0b4116161b192aa85d3008c00982e9145915f60358049012515de03580928adf079c0134567876a01422a4c7d52859094e0d980de835b01fcc71413980fe0c8a06bc06b0506010c77a811b1d8206b40da84f901ae04e4129412f825e234a0a7c009029e3e52292c20d025e5c1a04ac711147d024e0498009012913e65eb941089df654c38544db8ad6019c0088245040218ca214c1171445031604e88791066245c68e80c508521b921ffc7db07fd13663dc87b50fea2632260c01907f912760418a8a80cb1a0403244958f325d4a247ca050439086e31f831e839b54fc4b44157843607340ab42a780723054b7240f9960e16ec13188050e9e05d41538c812f2603e4aaf96eb09522aca07cc5670ab6153c54b8c7718f203e43598bf081f303e43a785bb04c6201459888550eea01ec24289372d2a612c4848027130631f2153cb0700322a5c1538c74891301140dd41d5a3ae459c0ea44818856009a047c045011e06a43ae44698cbe196c705441780fe0f2e02398e280e3006422887130d0e1a7c39281770da2167c24980711d8d0eb600c84510efa0b4c3c5844284f716e44bc40e9854603a414188fa84bb3e0c02841a180120c8a013c02715ca002419181a104ba2d9a0d0c02715ca5eb40d0425d87962e141d6802715ca002453b8417171e203436789530c9a038c5c4825d172609ec5c3946d0e76572a13dcb85082e2e3c50b827a87972e141e58b7f0e860f645c94417804e5eb457243af8b2224ba1d6c02715ca00241d78a7684bb2e3c0d085b7170a09745c0802715ca002453b826708d22e54560890d116e23fc5b3425d804e2b940048a7704ce11a45ca8ac1121a22dc31c83ad17261d6c20b825c875b2e140138ae5001229dc1338469172a2b0448688b7075911a65c28b6708e20f6439d8b92882f2e140138ae5001229dc5ca807511ea39ec5c141a183422e3a013c027171e105c0d08b6705e62e1220bc0270b722e3a013c185004e29dc5c28261082e2e2c0ba8b6707ae16ccad3884b10a2213c473883b116226142328b890f8a6444a724027970a105c5c580191722202c5b383d70a5a22c44988ef9004e2e4a231c1750b66621a22dc3b507f9105e20b8b93102e19142c1951a882f105c22d8b91003225b453b8559170d116e2b2855714ee17345c3441788b6105c53b445b8b7a00645c886b1170a11661ed870c882f2e1412f80830b7a201c1ed99132bbd0ebe0428b66875b2f545b3427b8e762e520d0c27b0ac60682153c92d0b8908fe03d80508343006453b418b900a1ffc67440ef8012103404a407f80fe006434298de80ff03bc004892100fe10c423140ef80fe002449080df098101fe03f84170012230a03fc4170012248408f8117023624bc874818b030e03bc3bf8779001200640e483af08b21f7c368807e83171a14874892f076a002400c82fb08b6539446785470b06068411f825303161eac49997cd288218d4477418b83920bec2a3845b0d0a1de43bf8597054e0c3c31f818b0e460eb20b4d5a502d107e64b78c2715f20f346074167803200243e5816703f108fe11f95250b41105e00484171242046c23497250a8111a600c885c8863002406f44219396535220bc11701df14fc00c80ee880f4d2408543fd812e01421e3c5ff0ae6271432587e32a250ee61bc839d124d0e1e00a801d01250d46259835086eb122450a43518932418219fca2919d90ca609482d91afd0c6e654854f196104be004812e82f3197427241678b76514a05acca1016a24a2029c05305d5055e12c815682ab09b410d815502ce05e218bc3172116232218bd13b219607a495943038fa25cf2175c687090509ee2b08b9084e309ec1384111a1ee46e4088931684f715542ab8cde84e332f42b08cbe84bb2e3cc288b84849731fc63a8c77142e32120adc15b196502962e084fb01490886be58cb080af120402b40b58a9e02d210fc5f30515) (ReplayFast.packedGroup 6 0x11440a942278b1608a20f6c22703da25aa113c22303da25ac345822711c2232c0b789d30b1a24ec31788910996228a113c1ed327a07e411441ed8932204a0e6c3c70fb611ca0b7c1cd04521644451841708f224ec0b781cd045223b44a088bf11fa07b445782270b16220a113c41711da250445d88df0c5618b42b685710246242c278822707e6207c48e41cd899a220c2c18233128a23b420b84790c5618a40b7893b03d217e447e88bf1466243c0e6881284671334441841708f223b431586290cf6160c0b7893b03d208cc5ae44cd91da105cc9e8825117e2504451441792d623b42c68593045224ec45181e90a2618ac31485f9082e23e2239c7d90f41105e46f993d0447161c44141f98b2625aa0f6c62b0c5207b43d685fa83cb01a403386f8839b12cc24c8949082e20aa0b7c8ed1276143c4b54111899a4d3c38b406387220d4c42f405588e632ba023c1e500c600242b39725023601fc1da80470222015402484f30c1e0b44288850b0eb64762088c04703ca018c2b3811b04da00241da8111328e657c11180690dee171c8784111876a011c2b3807f09e602060b784ab24e5011e02381e50ace046c03f826d0012006408381df076a21440358e21328e01242e891d903f20d3cada808102220f5c77c8d828223002477c8b4281030ed42e8808105ae182c35a91bb2132467ccad81cd22dd011e0f280630ace046c03f826d0012006408381df076a16cc3ad8859008a011c02485d103f2166c1a795b50b92044432d45c98c72360c2b083d7168904461da85d101020b5c35a88711ad62544c284081822202041838ecc8b670ed43f691d90d6a158456980550092388432d41e580c6159c03f800900320ed42e487ed0d6a193cbad85b30a622d540f245b380125f143ed85b28c9f159c004959d1c4102060d390f7243a02048dc45c980c600242b383b50eb616ceace885880c70024031459d8c9e109a253d4e30a7d0d468a8931723721a041a1c03d26f60a5a086c26502190b3e02181fd15f508c611884b106a108c611884a7094a415a118c2cf258d0696041825f120a241c427883b034a08c41a144898ad21722231c17f04d61fdc24493d884c309840ba84630b66212c42788e7116264142ce48cf86b6501a466c681296e0a4a0f7c30f063d064e0c9819703dd196e27990be8c1f196c4c0416f9cc2183c0b744f389e60b2416b91f489e713cc8b142d185a20b2416b92008cb7196c16482d721490b468e382d122d5196e84e82d1211917462e890b28447088c32d48c984462f3a1a6c2230699180e111860289f3088c27c41f7844607da292c2230a4901c6111807089b3088c26c4429844610a216ec22305b90eb611183ac81af088c06b4169844605a20aac22302a90ee611183b89187088c4aa408b8446022a046c223011922f61118a44914f088c62741638446058a213c223084d070611181c081e3088c078484984462122452c22313b11b2611186c88da3088c36842d384460b4a13bc22304ed1b3e11186ce858b088c162489b844634aa44ac2231881222e1118c3c849b088c126487984462aba42ec2231781216e11188dc801f088c00740af844602ba410c22310411fd611187f48f93088c3e4476b84461daa390c2230e4118ce11186328b33088c2cc443b844610ea2cbc2230b2d04b6111812c86f3088c1bc4855861e6292428c0451c4120e611188110f2e1daa3d0d5ab0ae6628a3cfccc90ac65ada369c06d10f90d0e12f9510832b2664547856518a500863a1819528ae0f9400483431d1a1e7c3bf81bd04460e1c1a588211cb600821a1d457068620e40ca83e50012114439f879f0d421e840bb863f0da654bca6f94088f3f0f943ad80090f3d1e8611186a10f42165a41cc75b1072115c39d8e7c90731d0c157483388ae110a40dc2bb030909fe01381b984fe06e2181ca210d62158418148178cfa24d23fbc22304d62f1a2a5c5650a962b0a3f7c17d117919463ac95aa866f01243a9429187e60cda147c8a511524d5c4368291051e194400082e68fd70d8c01e88a68fd3164496c47e78a2e65323e2c7e9227e1f9c89987c509de3fd23e2c7c5226d1fa689b84b722751f9e89b84ab22751f86254891e8c631a3431847c5897244ea3e0d7571549126e111849a8f732d6cb5141cd8cfe07349c94143824a050a341c68300820a4c43788c112811eae40a94da8f4b41f499084bd263d1e8e25e90588f270e049b4478f810a021c538477587e650623a8c0cb0309170613287510b811d8e86a81e7252d1d8612d964289374e6408d84f881df03bcc71849a881b1034049475d88620c8a3abc0df036a4d9a3aace33329650623a9c06d0125196e31999468063196c886803120051cde6af83b285530aa43e047258a365c32283d1050a0e43da27bd0f70a0e163488244f186e658fa0b6c16d09ee13c496d858d0e491cae05593ac8e4b05b427884fb262505b60b692fe89b750f46a9816b09b505b6278889b0a0e16349834025804a05b204fc681013d136e11184da8e2f19fc774433f8fde0cfa1b4c01506d1036611180d8848b090c122470d809254c2112c06f04491c2e03f8a368dfb01fc04b46f98402088c504412f844604ba372c2690c722b9c0048a6c8dc325ec3f046cf85062ac2208c97108211b2613689a88d7f088c36441bf8d3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a403582f5062e311c2e68d79012d0c5e3e292b7232a03c4958831730c6120a0f8c25915fa006c0f842dda5424abc25292aa83e309646ae84910b420b7411c87e32a860d140f8838c8a6f1dbc2e680968a5714ec4b3853e89070d84bc8420184021a2c4e98bbf10f9080659d868b04010ede00c81e884030124241820109a2145412c84ef066e024c524806900d61f74379942f12e2259c2ba86450a6e14ac4a583b730b514de9598a0f188d14ae3128773147908060248bbf012504b612c8d43015607d41008ab5005a33dc184812c8a4b4abc8c982d724b9143e631871e8a130b042db81da89e7633c66944db94163802266c6e50c922eda250c7a900a1125e07898cd1cc612dc938423f93ca0c1c3f940f1847e40e4078928b2502125c250926f066e49e224bd2811cc603c611f903901e213bc93740f1847e40e403f8323080e461c0208479107e4a349408703092e1c4407844978b96482a078c877092e49e434f80f10d85132e0a38aca894f1b9c35084cf093b1bf4028449584e657c20e6c5ff0399123e3c7849d15f111ce135815f2be111b60bf952c88c3021c598445b84c616c44028643120a23a4bb8884f0e9e535c254973c88ab4ffc3b544538b4e087221fc5d92d921c72213c0c9051a0cb21d8c8c3084d0de62e18c3307623142111c16d264107a637998e683c700f41b18dee83c3240c1f84183809e1f9a0a4c9d5009e1a1cb4d80c505fa4d6c0df947d08a2060c07e40c5ad3614e202dc12708de1b34340809d00720a5c9fd94bb06020524433886f10d603943fe93570fa620dc0628d1d2c4e1e340f481e303c21ec44a3883d0446016c087434d90c64e4a153c681054d07e644281f885e344a41a682f1225d0d3611f8ff3069a13bc893434d895644aa178c4b7225506062009697015637dc33682f106965d2c21380150302217450642ef8ac25dba07ac77b03da1cbc39c863e815b00ec01a80411fbd01de28b804f015a01dc35582832926036c1bc811d01ea21e20f8c66d048209240f8834d05de106221ec26504be2c32215c1d106bd109622696b0883f006422d415d8e761d1c16f415784da551412c815d02ae087220bc5ff2ad503ae11b80ea880f4d0402843d18012114450a869f13590f1e0228525023636dcb8d80a70f910efe60e83f0877b337cc288cb08773101c29e43b18be2312a1d4c4b1097a268a1c2c385096612c483f43858f464baa095c12b07090e9e52e84a681b3036426d40c79222031c56d85e915c10dbe554856307790d9e1a98b4d13810d0605595ac85ff1ce4397863f1acd025604a88d0855b1ccc1568b6f084a3082156c42b083d0a1e004836d05fd009639d872306e60a1cb79974b0f7e2684012800907da0d02143c745050e07b41d4839d0e460dccba582ad06820092156c2870e460dcc0f683a9073a5d2c156834188520142156c373050e07b41d383a9073a0ff415680511aca02ccbca4287830a0a1c4ab402586e600941548440843713f4289906a804b1a2c3918287004a0d0410d845312ba2c941a4c4ef00a10c4631a92828437086c0f6872306e65d2c3df802502764dac1a08133003a008c00a868b06221cec24182870a460d2439387670cca231c2744349901e134c248421b8e461a2c143821a804b1c8c1b983490d161eec3db8287004a114c38a87df03df1dac36140258e461a2c143821b0e460dcc1a48025080207b41d3847f14dd0096012837308021a2c391974b0f7e1eec3db828703de0d9c18f8461095e08cc0bb86db0b0e27da1b3c68b0f761c8c1438453117a2574b688050804b1a2c01281ef87320e9c1d281ee804b1c8c34587b70f760614230802486230c8c18887bb050e0d9c0f6852b0de211b21b3c2a90f6e1eec188963d1f2a390439183730692100414386850e221c8445e8537137d0c46391837305523e541a542c386ce0b0a154c72305521edc21f87bb087a3a341a58347004600740c0836f065a0c441dc80511c023d4a1b7c2a9087a0dbca0c8723087e0d2c01183471d1a1efc6ce848f04760ec40f683a706290ec639182872d5e5afc345897086df0aa421f843d0f761edc1d883b906461c8c143836e86230c441df8a7287631c8c154843f087a0d1c1a58181078e07b41d8830f03090f1e154843d0e4610fc1a58023068e06041e3832d05e20a1c3a289be85e30c2417843c7855210f47468723087e1efc1a58015003a0a1c3308db300a107be391828703da0ec422981ee85531d1415443bf8de60412154c3231022188424a82a90e8e5832154c6210646204424a8e8d197636fc39182872a860aa439d83c7084e09ac1f883be878f0db41dfc81b07610ede0af8b5486f3045436442358012057c10e8dbf0a1221f4a07423385f6151c31f419386165caa047c08f0309024604881928453024422a422781222182111c091046907e604887d683db1eec3db837883871f042b1856519bd06b6034943c81670f440e181ad004202cc5fb83b717e506b65f88c7507a2070c1df802118e105be5518009162d054e34287f502ed02464098153129212cc048415382a60244258894482a7054c0b780430359054e0f6882a812325ac048816f0b1a24ec345862f13a6088c451889126a6132a048c22903f2089c11484b102de012c0f684b3128a20ac4a4869f00da652403f80910c46) (q (ReplayFast.packedGroup 6 0x4840a08cdf0b72071c6588cdf1806011c23882190cd609c42f198cb0d45071e0a08cdf0b72070c60182f319610506a608121804e095c0908ce7196208840a08c930782091466f81c7046d09162fa8218838f535445a88ab072a17bc3d994c90176086426284ff19be124465f41418242339c0138cb129aa22d44558189038e33943288140838f048467380271962535445a8909072e0f6c66f81cd26fe071c66c4237839a33620a0d37f09123362090c12102821cf464041418282642466f414199ca0504013823719260914126c90d116e171465842458b76119cabc8cd8846f0f243038cd90bd209320a0c027031a1d943ac8c9319ca0f2465887611162213c498990919be1f2c4f48beb0976224a090d90919be009c0a0834f031a32c41e684810432178c2f985e9197e33643cb8a41065615cc2208ce50bba39543e2970f046e090c12284d110b60484565424d843232c2116c1a1163108667e186390b722c6400481c312a505ae6588481190232841108cb102d609040d08b19273e0f04672897b192505ae658977519260f0c3a18ce48107020c10c822c810705ac19193b3010508b604194c102d6020c27585e306f22a5462b855d185e51dc62d822d083e093458285b918ad0936133880d30a508b662b892b083a36d407185ab189105ae04184eb0bc6006446d837903a208b462b8c5b0ab6315c0048b050b7205ac6da422d91b608662f88c0082d709b420e821902d60bda041c5e3051a19bcab0828d0cde178c0418b7d0bd609345ba4083851a19bc2f185f70bda08b4c7c8a950bc63014c958c2f2d8a020c582424db2562b8cc7c85bf049a29d460285b50532105c5bc42998dba157c988408381061e22146c28d32123002146c5e30c7217cc74a8797051a2b8c131873b180a2c0c40282a516f2156cbb78905118a24c42a286270532116cbb2850d16e62dac25f857330650a9639d8c0513260064aae8747138e29d40f68b690aba1d341ea82dd2e3d0a66483892305310a362f18e950be6002453a855d0e7630143cb828d2aba1d1c20e8b691ae22dba146c5f316f2002453a873b180a0a34313876c8533189c3848b78851b0c842f1992a849b2dcc0e68b74845b31440e68c48841f36cca08804900d600b20d8d4d52e9253220d5c009036206ac35f41f58ad226aa0d2c15f13d9062e42681a51b95055e0af816b0316055c1f88ed10645055e106820f02d609640fa815f009657ac0ab80c9049a0a341f4418b82d6057c3c183f080ab22cc1f6402b87c20f9c1da80ff0012063401582990a7601540c58aa3154e131c54c418b94b233842e08c9080ab2a6c6448055196500ae1f083e7076a00aa071c1d108d900ae0af80ff04d60024669847326da00ac3a380e30ea22d22071c0ff19a611cc03d817f04d600240c680e302de338c6578c9f06fe23d4211878d045a039c07288ad198e31ac44e93c1095d038e0c585b719662a9c67482a52942577c2f380e30856336a29dc009031a0a6435b815b19c2158c55342998d2e30042b186bc805700ac16795b4819b4f441ac404d809a0a641c080190199013602680192c7a0a641c081851732014219fc8110c61058e19f81628a7309644e342a789fe0a9a27cc6812725008e0098022834b013c0d244c1804a38ea203c793080d0da608d84f88117090c045402980520da2122c04b04890c4e26086c482cf18e40b341638626058a29bc0c90d9d0b46168896089b31a1426c451f859a205a0aac1552dd9038612c80e0811708dc04543ab86720eaa283d10d05ae4542280c021288d130e06385650c4903b60768050894315542b08563062d127e28391088923184429144538c66024a195c7590c0d0b162c3927e85871a2c25041e587e20fac13984c2838b08742f0414f81565e92011c023015628b2066c051008611441fe87f1019a2e7413581f5029e180a096c043068259c40f2812c811b1edc3dd82c5011a0b0a010c783038a01fc04b832b1c020084a3f831486570114049807f012e06bc31986bb0d7220543bc84530cda2124368832b02be2742229c6b9102a11440d6c71102a502b6056804100724352056c869233d00be0568d5b1ffe00bc84941a9835206b21c6d9630cc50bd63ad851085df152c6c9854d158d08aeb5c8dbd1589046600d80110232046cb8d8632834b146c39541a39a16007c28040d38ffe0d3c06980b30349034e1a780b304c616e431c822b004e0bd41778561322a241c30c892301a6329c36e98d50d2d034e2dc826305de241442799150456009c3d3818d01a61bb40d140d381a60d3c09f861f08a50bd631c8483085a5154b8b85f1062e179c17a838c890732c400c8a9a834b16e42b181a52ba90e3666c801915410bd64f386a705ea2a9218bccbf00322a7217ac51f16910b7657b8770853b201c4018cb0840312f477841f1801200646008af1180a300c131830283375cd4352853e803f066c218819b066e2cec100801f14c20b740f8849f14c907c63ab88190eb9066e100801f03e21634c7c819b0cc60a74565419b83e2080400f858d31f2164c3e2873b0b0e5054024825925564974956819b05ea01b4158870d172e055c57442f58402007c16e41f18b260cdc76f8201003e2cec0f882dd0402007c08d8ec50a6e0bd453241f18092080459d801f0d16161c2c681f10126) (ReplayFast.packedGroup 6 0x24c2278b9d2c7902560048323027a012c2c9800908a201e434287130e2204d4c9086c300a203ec0f7869f01b20e1c22784d91072025428e413582be00242cb813510fa06a40d7806713a20d7a09ec0790d0a04f434f86c3029206f43bc877f0012114429987310b161b44c9c8411045d052634f80210d8104f603c8685029206f409e85010f5d04f603c8149037a13bc0ba813d0389052609a859302ea0524022809300d607168f491f1093247b20bac07900a205d4010813882eb01e43428b27038a002422784ef027a1144c9086c5135a5eb40ba41c58012639c2cf853e82eb1a14361869d0e421c0cc9080790b9e1394874960101e243cc8da92fd26220b24556413d801201e4342813509de2c9c22781491c0214fc09e86c30d8a1a74bd687210b9e5e5a0a4c009070e1a145938451008a28fc09e86c5018a03ea09ec0090042132a09ac07900a103ee34281650c7501e60a481a104561e0c34286c30d361a7ca238149038a0724134817509d603ec1c1836d06fa0d3c38187930012063403c813d026a46fc927915523f2233c78b82cb25c213bc83a413d8f8a48cc95b9195024a1a046bd961d2196070ca424135831a04d488791c303d60a7c58a4135801211440c68f17026a45648a3914d0f5a13bc1d38aea826b07ac01e80031082210c4228887122e21b458a82972622494c3298291026901e60a481c503921a14115878332420f4462386c30d3a326ca23826902ea03ec1c1837d0f260024390813d00f2165428e85d30afe1dcc1c3957280f305240e281c90d0a08ac3c1992107a2311c361869f288e09a40ba80fb07060db41be879309de161c23f940d29c601e4ab9413d8392142203cc07903b21dca03cc00908a201e4140813c838b05d43c180fb06fa181434286c30d361a7c2c69447324208ac134836d029200240c2871329ca115417487870a820d04334417581f60df40a48175046a05240ba81c901f60e0c1be80090f061a14361869f030a0374a7281c48393206460e417584d21a143c1858301f60e0c1be814900121b0c2c6869d0d3e061406e872129ca5eb4bcb81c9004e43a40ba883484d3052401580fa84571d1c07d420384ca09a4551417182e232ca0e2d797038906b61c083f082931e0c34286c302921a7c37e866882931e0c37e81490d8a0064226858d2ad6137c2a941538a46163429041498f061a14361869f134903ee3c186850d8603144dc40f9a0a2065c8a140c5818a1a8400c8451054a52543778152818b1c4411580c510224f1410199210032114434280fb035a13640f788390d3a1a7cab587990cd20f7cb6781490b261d1c2c385a105322d5407c8b490b090a66ab5801908a21c3c156840f0532554c320879f0ac629ea14cc7910ce508ae06288110406648400c8451089e13bc02198e70d0a06b426c81ef1072234428e93988407054c35d8b26818b031438880fb90221a140a987b703dd0316062801908a21c4414c88110d0a054cc90949503de03ec26c88390d3e1e6427094950d3e0064ab5822b058624bc1898355038a057c969415380321144440859681f71c4400c8451324213641a48526818b03ec388801908a20b4cc90829910221364342815303de20e434f87990f6e13843a387113242006422881530d3e1a1406283bf2f2e0acc17580151042080a159c6690e16071207dc7110032114416988112a9a1a1c0f787990c3a148ca0c879728fa64840c2831529ca03ec27442a59376525214cc6670cda197c4458c9a851b155450b41ed86fa07b4222419b94c6066a12bd193208a4784957803300ba147a126d1b5200612f48dc4247a5b647a4b3e9050825f055c0d5812e848b3a641f74237a35e0b6497f422d994224a41819434842308443cc8074835b1c4c0d6419ba08a4abc25e824680df0afc037819a844f14e44ae4221a81e057c6df42198236010cac9887483ef136c40e41f586b22fc2087c10f1076089a0f4c3c30565071e00c84510efa1e2a0e1c3692b59065663a8c83152e239463f4175ac02504c67a416b808a024c0fb856a82bb06540f48a64827f13dc88441219fca140c9e6404783422c640238121008e068458c8cb1079a1d0c640412182423392023c13f3212339c2518ce50ff633940d08b1902ba095c0238cd118060544230413f82ba077c09f8cbf19be17cc0b5415d9962068444b815d19ca009c0e1817519cd070e013813f03422c640238cd1294e337c2d784a108e105d60ba95e519bd05d609f8cbf0be208620aec02702ba530466f415d996206840ba8ce702ba04fc65f8b19008e33442e28219116217944748cd903ea57420bac1a1163204fc65f824d071504fe658813f03422c64023939f19a104fe6728cb1038e337c0d08b19027e223c10c413f844210741168cb1008e33440d08b19038e337c2d781750bc604fc66c81d12bd608da09fc22d038e337c658880d008e33440d08b190b5e05d42f38ce702ba11c43dc81c3027e5f3a110c1c719be32c40238cd103422c642d79439048a33642f38220848b32c40238cd103422c640e38cdf0b5e0ef4116817513ce1a9c11bcaa510a6300a116c1c719be009c0b585f504431cec673416b9962011c66881a1163216bca1c816b0431071e0238cd103422c64658939f12fe33920a0ce711131011e023822c82430f746014047831a))) (q (ReplayFast.packedGroup 6 0x490982fb060e47a434a805d0e0d003604a8e4100321c0c0009213002a506400e800d09c602ac02196f1067e1474b7d8d41252d007604a92db0002484c0ba919f05ae626c935830729ba02bc17c401580f6025472080190002484c1428175030a0bec3d5830706160c2417491e93136301400a80430682306c06f926b0a2224ca00ac09525b61a5496e8175233e4354056985917ee2a1c28f886700c221cc0f488d4801b4b7496586cb02ea467c86a90e91271002e17d8307048d000e000921302ea467c1ae8353252e100491d4001a5ba05d48cf86cd000600540059051001a4a5c00e811b009649ac1ae809525b60b5c59f828f10ce4d5c173940b0002026c96586e925b21eb4466843709d6077cc1b404b8016414400e811b002a06cc0ab838328d500760069297002a000c0ba919f0d0243540568d1d05564d5c91d886705264e741ae926b012a394cc4d400d8016414400a800302ea467c340800d21aa02b468e935710ce0a4c9ce834f02d606cc93582d700c90036005905100b60052005c01500061b340ba919f0d023d8c01980db21aa03e493582d50526219c4379357105e0b9c003809b0142028c0059297041a36dc013810701220222005c175233e000c019868101f249ac16a829310ce4d5c00e86cd05c61bac17380a101360034003886d1152221c439801501b643540258f6306ba10d4005923b0262018c0828655056e47a418280b910fe1f849604105a4d605d48cf80330d020b54149886710e6012c13c865900ca05ec34991e901724b02031c38f2669002e1ae82e70142002c00382e310620cc403183930e3207e418240f9802a036c86a80e5252e05d48cf803300061b34340809525b64e84433935710e60b8c17d81a923d236341c793352476341c2c592d481cb0dec09740db82ea467c0018d1d26ae219c9d08064803b05d48cf801d05b2019604a92da803b05d48cf8033002a000c366868105260194780886709d64d5c68e82e721aa026c00e80b18032011a00ec97d0c7a4a5c3d692d8802b025496d801520a212f496b4015a286005404a800302ea467c01e8681003a4a5c1b1829710ce4d5c68e90d50086103200ec175233e00f4001868101be06d400e90d51a3a4d5c4338293273a02c41a7835b012a48ecc4d840508063b6c3c08162803b037c00486cd00860da4191818501b61c0c17d84eb05c64d3427c401582ea467c8a1803d00061b34340926b06c20a5c433886f26ae211c68e82e705c6502c86a80070016026c05192cb0236025496d82d7003a4a5cb73801503be2a5c14a825f032208a200ec11b228600740ef81eb027a1cb200ec175233e0b5c8a1803d06c20a5c43688a910ce21cc14a843301f20f040bd91e8802b49ac0ba919f22860d8401e83732dce48ec0ef819d0285000e00e801521aa0fcc0ba919f0d020254746872325b6450c01e800324d60db4744834b068e47a4c4d8133026e0e3c149885d10ce21cc6c6838720a1000e0ba919f003a0fcc7469143007a025496d868106c225dc437884701ca000c0f592d90b064b5459692d6800700741f98e8d2286025496d8175233e25dc437884706c20ed40ce800281f3063477a80f881cb0fcc7469143012a4b6c0ba919f05ae0d8494b84f106e6009409d844925aa077cbc8401d87e605d48cf923b07ea4a5c00e914306b6049404a92db01ca49ac16b819d119d03960ba919f007a1a0414b886f108e0df49cb844080b70f1c08c81651ea5007600a90d507ea4a5c10683f3063900561f98175233e025496d801524d60b5cc2c886f10d620dc48b801d00b60e2404e803901760ebcb0c874080b700740ba919f0d9a027404a92db002a49ac16b985910ce4d5c172886f106e211c01c83f30d02450c1b0805b017e0394082923b09e2043e091937c820b05d48cf83611ec60fe40a1818f04be065c087405b803a05d48cf809d012a4b6c00a926b05ae61644378837228606f43df86cd10ce4d5c17282fb07e6077c22283732476016c1c8810523d21aac1b2405ba476025496d8175233e49ac16b805a820b0e3c1c891e91bfe537496084a920a1016e1b38104803b05d48cf809d012a00541f98681252e0fd491d8e8d228605342b7810705524a5c96d8175233e49ac16b96fa802b027405d83f302ea467c3408f63076a02c494b83f524760db474693bd2c7e450c96a8015003a0d8c0a6856f00b609bc08382a909d6092a058c09525b602740ba919f007202c417d96d510f64d5c41b8867274258a4828989b01be094c42a806b061a450c67688c9037a07fc0f640b186fa025496d809d02ea467c01c8681035e450c05882c72e6a48ec960835b08d61a4c14b886710de38c441b871b037a04162c192d481630df404a92db013a05d48cf80390176626cc2c886f106e06f43df92d7088a077c0ff820b2c4e02fc8748107097a414406f8633119202c4082853506c906f60ba919f007202ec96c892f270506be04a8253040906a604a973506c9067652f92d6831f06340c8818f24d6037c8284175a87e09720a4ce8d247504f628c92d88123067404841358eee0dd44b883c4806f4a1c85b920905e200dc36681e7152103ee2c185a480371b6446c40138036004c04940d9a00a41e4c478fea812b025403c849c812b01e404a947526a10256004845100f204f404a81bd0086) (q (ReplayFast.packedGroup 6 0x3962288d3529a658f201bd39b09f24862018c037009a00c480184bd236900c63698031009b013401b40cd806e033498884bd20e5033698880cd000600043578e410032114419b82191da21634ab58c46819b12c4988400b8cfa002a048ca1b22a500de0c2801d080e2cec00c943f06ca0f2c028401d812a0072012c0850966186200ec7ab00be00746028025076a2fdc44f8c00804b1eac00e8c050dea257402f8e41295a00945fb8c01047a16dc23896fb05ee5fec2d640258f56017c00e841d0479007637a895d00be1eac720810505f6006406d800308f200ec08c8527003a196c3948307012e01ac0498045004a187c2258e7d069e16b40724025804a036c292803703ce02cc9e48026803b000c23c81050f56017c08c85210dea257400c8125003a28aca0c98a92ab6025c12981b5316e517c284401d824a04143d5805f0dea2574a56801901b60074c5483152ab6090c11d82530832085413f401d800611e41b283b5295a006435593e7082a00741298549019a065200ec003012200ec23c870301e6407c634801d03720d32092c00308f204143d5805f02320d9437a895d1c8252b417d8019024a04b498093e72dae35641a787d5084904b60018479020a1eac02f811906ca00640928521062a12bcaf685a3301104960018479122a0c24446955b1bf2232404b4119994e330423a8cbc820b1bd408280950f56257472094ad024a046411e83b5016616b420e97fb2df5049606d800308f22ce4091c4b10b1d04665fb8c01051a301a082c09500bd03963819287230a1a2490440db81b60414072410f914a111a082c4b121e503e607c805121e6039409c810481f343cc07c875d1fd1041625890f681f312cc072c09521ee435487984bd094a3fa419b90e281b7025487b40d3830a0c2c04a837d01a61edc4ae81a103c1034e1be81850616110c204844b039e226ca5a8fd88117040c257808b14a102fe37f8ad88173185c0dd40af88ee4b9c25a8db8815b650cb78406fa9ca01ba052ca4d22a1028e13588950381028623e8a14813f4a1493b84a501e102760248452813721c48da40918cfe19ec04a93168113084417f407d96aa03c2032cb0f1986034c65e406380ea073c15e406189fe419a02dc80b053a32ca02cc6b10d6a3012025c32909d9002e33c91ba8007000c2c980008007000459d8001030a002c277800323720cdc018d1a9094a46d2001c4ef006210c40018a610b1a287a003c681052d000e018843109de000c5308a10800700f4018843109de0164025801f03d6000c1b68a6105c21a043d682970fd621bc1f98847029658fa001c43105f6151c003820f031a016c0014007807a0b840038681024a392a02dc125024e161c922404b886213bc1be8a6100960c8c3d583ff29b5012e06f868b00950166345843109de0d8c1ad801f01be2984003804b89821eac0d04031809213bc2bb865a804b141c178400da6260b5c941400b8002002c0c28001001a0254012402d8c2a3872012d00300620becaad830722de00942c391b323761a2c2c691b713a602948d74025a2de09f48dd910d21325b5404e887b106e161c8d9846f024e209c03e80bf0b1a28ba006c031030a0bec00080952ab60c1c006801d0d021b3402580250012016416c805b052e4fec4338a8d26ae2494172802d046d016e1a7835b07d20e64925405980b20d3c1ad83e9073240a202cc30705f60a5cb58886726ae24941729063005b026c28b807729ca05e49ba40258062012caad8307001a0074340830f05f60094345802d052e5ac4433818326ae249483140258062012c00e955b060e003417d82d900b20d3c1b1835b255e492c19187ab08d20094b3940598d020a5c9fd8867151a4d5c0c18925046d012e7fb82d922a100b61a7836306b641148148399098206dc44d401da98a4c5a00ac687288d003690e82d92041002e1a48728800f492c16691cc80070d0c33e8350800305d40009213012a000c48a989a800700545a3800325ba05d48cf801521aa61644338873001a0004909824f2832002c200923b005a1d749354003a5ba05d48cf801521aa6164437883710ce21cc0068047012a069c96d800124264a5c00191430ec60a9c965824f1456506417d91e907e60ad43f580070dba257a001d2dd02ea467c00a90d5003a49ac001923b005a4b2c04f87e8805b4b740ba919f002a4354c2c886710e6025496d80012426093c51582fb23d21a54701400380060ddc5f8401d87062fc4001d2dd02ea467c00a90d530b2219c439809525b600049098003252e0d741b1835724d6450c91d8e8d08161c8c99d8e53071e0e6c8f48d8d02f6414402c842904a1000e1a78001242605d48cf800322860d6c91d80252cc5000e0ba919f003a49ac1a9800302910076006875d030a002e04a80010016484a00ac001242605d48cf8015069e007494b818124760d6c1a9914301ca49aa00ec34f02ea467c1ae836324d604bc8a14015802a025410240158002484c055809525b60a140ba919f0236010c1a096f1025a077c8a18015252e007428e81fd041218cc01681231c4a363a00ec175233e4b7404a81a70002484c28c941925b20fcc3d687ea802b0004909811b025a450c1a081df0156010c0ba8095034e0a148cf8119021e00b2006c18502ea467c04a92db001a414416c8033034e) (ReplayFast.packedGroup 6 0x6caad800123ea006c02d907100ba01fc048915101021a040328107022a047404e882d03324c3a04ed15105120d8c052809d006d000602d801b00fe024403280011fee02ec102409d8e460ec433b400180fe02440408289016212d435884bd00021634afd868b13a6453498692fd03c64aac5d984c11112320a048c12f00c9020600d907300b64c5c25e931080ff01fc001801b06e201941da80092e021a5a03fc4790036016c102406980360dc202dc07900c900d677c8c00800f00d403f8006806b01fc01a8003003611e400c86c513b900d600c8047020e30145fb86bd00fe16f422c40078032011c0838007180a2fdc22c86bc800f00242bc8019008e016c003815b14f211640348cae800f000c0c280f705f600242bc801b00320bb4362928520e206b41f883ef204a00d498b91b9069e0e3c1cc839f10460aec15c80072496217490e853710ce1b349ab8887124a0b8c5a992ff07e61804985407f80320542034ccb3161a1acc2dd971f04c6520c48287d116c50196028801b8862006c04f800900d202fc39d874300ca31da00dc11b0036149c004809d32be027c0368093008a01a4c5d80bf00fe00642c180c10ce2024424b80810d31026e2b08c00812301fc29084d3092e026c048865b0d5614ca048c01901f200043418090818301fc04e809f0012657c00d80bf0cc60a6c19780010cb6125c04d83bb07f5027e004809d32be006c05f84eb023601fc00c90b315a625cc16b81130246000204ec09f0037002408f81173176004c08d80bf00d201fc23c80491c5e0cdc04e82f504821634c7f873f0e62318c287852b0f5205dc1c685230036000c59e40bf9df201a605f806900fe125a05fc0090af1027e03f836480d301a413a809f009200240098e2f1266266c288406988f201fc00480690162000c02c9215261d01a60048049012601a419b809f0cc60e3405f8932813f0cdc03f80f11cd6027a05dc58d20de1a2c59d900320e600249ba89d30b0e1734831906d03c641141be8bb313c102e6067842680d7465400f8ffd0972464a01bd2af006e007c525403794c64aba00ec01d017213ac006801900661bccc738037009242ca00ec0b909d600c400e826b02be01acab38b9a8173023c00e826b02be006422880b8811f2fe4006801900620a2c08c406b803a00343a1826b09e603c400c800d000a1d0c36b8b490de601ac22887030176158c5a5808f062d02ee00c800d000a1d0c36b8b490de601ac22886df197a023e19a87bd2b3a28fa035c01d04d6061400c845100d6023c0dd87ef094e133c3548f130b5a0074135801908a201ac04781bb094e133c3548f13030a0c3423180f1001a334a056cf91006502ae2b1800481071cec419405f8b6e0ee2026d41f0065010629185810a4100de3798019015900c6010803080675e5c0024031801a2054012c00527e65e5a00ec019012d003600c97ad012d002e48a818107fd001604a800b00324c5c0268185003a017c00284eb02da192c0c19071000212cc00685670d2d00360c2800b00324c5c002816d009a0074275864b20e2060c000805f05b60092002c005001a002c989804d030a007405d86f512ba46e498b870300820ed44a98bf7194e00dc001851900663ebc97f4005830a1bd44ae805f009a007417d800b237252b42f180310082001490e83070612020c6008c07159a2afc5fc84f5004e5e3428b8000810702ac026801908a2000caad84790086126c0e180df0a3a306ca0c4005801601348dc93170e0613e448c8005118228cc0014041830a1eac005804d23724c5c7208703250a02cc2d68579069e5384183921d0d9a1a249d58041000500c6005931702da002c98b80190bc6144c286849f03060002006c019001a204406289da801b061404a804d003a02ec0058019295a4c4c3d594db00be1fe46708caf18022a8c10183d9021a119407388b5198e20f49af810b140e146481292af01ba0c1cad797be8017006438186af295a013401881850dea00743d594db00be257405d87f90016003404180cd195e3004551820308ca0b6406040cd92a6035a041c2d7016616b4b6297d32df500de24180371969003600586af030a1bd44ae8031019a1c0c3d68c0700060104286847a80170034357818529b61fe4026801d01761bd44ae805f0f560bec01880190e06042408280e300f60b649d0825701ca020c43583070002245c00540e38e061abc01881850dea2574026801d017600643d5805f29b61fe408481050bc60034822801f0002039416b80e2821333846578c0107b20b640924105a942035e5fb8483196a0b6401bc10b04ce4d24a8f400d8d5e0614a6d87f9009a007405d86f512ba017c3d58031295a0064381841d006e000407282d905ae0424503812501c6041450f800d20de539408193e701ad04966578aa30182117a071c703024a32cc2418cb50772099c2fa85e70b7605c40138cad01c62c32092c4b130a1042601886af030a017c37a895d083a0064a56804d003a00dc00080e505ae0b64a6d87f901760334381935f021204142f1850d0a3a329c18b864d196d04266578aa30c9a331a082d4a10906042465440e597ee300460384f5294100de20e8479009e060c392800301ca2fdc6008abf2941002e3578e4700620334026800b295a0064381803709f21c7428b85a9241d)))) (q (q (ReplayFast.packedGroup 6 0x1bcc9f9853f281a028a007c00f001603fc011803307c20614304823e8047187c005400f8016187c007401f822e02c4150814a801f002c1358023005602440fe800f003e05fc4dc8492803f007c015c0230016057c13595bf28be1e7401583eb0b0658fc33887368057057c2568d0f01fe00cc00586e302be1e74256802301fe09ac33699210b3a00942398f1507fd008e1f580ff00661bcc0af8023095a14fa011c17d003f03fc019800b0c26229a005c07900562b74005841d00c6258a005c15f04d6007c22181cf042e008c073832d01aa110c04183eb295a277c0c2800b11421f3a00fc15f043a0884021801f01dd03361008128802f03343728017024903d60a18114819706fc334406b80d6463a04fc3e100d1026e04d81210a16416204dc1210a0a4f3201bc03705b2027a00bc265002d000607a80008047021c03f8185029a053c06583f107de10e40118e4101360cb41cf8113283202b204dc249061a35ba011c14f00fe06140a680cb07de021c389809b0045032e37a87ab075a071c01983e30195053e03f81850dea053c3d583e70759053e03f814d030a126c04381fb02ae081c0a78a5113da10e40658032829f0924a07402380fe061437a832d073e0e8c011414d80fe021c109951c8047044c01181688003000414540a1935e02820a5c00115d504d64d78134829326bc10c41438002295a09ec0010c3504ee4d78244827326bc0fb41378002130a099c00102b904c60008ace825f26bc26d412d8002053a092c0010999048e0008182823f000421f411d800222e2063c001018d046e000836e8233000416740bd800202f208bc0010f3d045600082ee8227000418a410d80025e92085c001070d04264d78374820f00041fe4105935e289207ec0010c6d03e64d780fc81ef26bc0ac40f580021b5a079c001099103a60008b4a81cf26bc36a40e580022992071c001091d037600083f681b300042a840d7935e0582069c00104ed03464d7875e819f00045a440a9800202a2066c0010c910326000844c816b26bc3cd40b180025b1a04cc9af087502260008098810f000406e407f80020c8a03bc001063d01960008a8680b7000454d405980022a9a023c9af02ed00fe0008ad0805b000454f401b80022b2200cc0011575005e0008a828013000453f4007953a000600394c1000e09b40328001003600240f99797002e01e403f4017800e032400c93750cba0614c65935f29ca01dc27388d70c1200fa004c0070036215a003c019002e1b1402380650012005c0d68059000e021c03f4007800e016c42e8185008e09640048065002e0fbc1f880b1000202240169797067225340e980d105721d241224089800e632c17e949300fd016e0c2804704b20024032801707de001c0588001132a0e7c1cd805b095e5e5a02dc047016200043aa935f2f2d011e03280091fb2005e02c8065030a005c3a1804701ea112a023c065030a016400b874300120fa4023805b01ad011e0448074805b02c405a400780ca01e4003806512b2001c0168046810f006c01a407f8036081202cc0b100fd011e03a80d6806b029401b82d900d5001e39d8007019a00b601a8064800f001c0c280cf28324d7c02380b10c3a00b2023c0b10002148cbcb4007830a033c220834f05f6001c05880590012137c00d8065076a000400c810701b2011c0f88561010e05ba02cc065030a033c22080b107c6032c02c40cf8f32006c77e8065050e509c20d87bf01a502c6ab2956100360dc406780b100ca006ca5582050fb2062a058c611016200040718557194d038e0008557004e033c06b842f1985035e000801b14c5033e77c8186819b183403240c386fa0d1201ac381006902d60008019016903062ff8d1e817f0db4b3940bb91ee142c8b440b9902a28d204bc01b012d029604a809f94c6411204ec7b50f6e08d43cb821f00f21edc3a387b5046a084400480dd0f2a1d1439d87e3219a027495d80370fca1f6495687150a161c144ff409d84b2564c1ba97972559026e08180328123025456e40818c3e00ca034c17d003a0f3a02ec25b072a06c421784ff0f6500d604a803500ba006cc228efd02aa01a400d807f30e600241f780810e76076a040c00100321584023407f8032011c04d8000806b017400d98451dfa0554000800900320f8c06186e104ea020403f8193283200d417e988281030f8c0c3407f804e0064023801b018609d411d8009308a0f8c19e8185076a000446b84af2eda1d1c1199797064a108423e852f0a9e059c18d95cb193a15ec666405d8036611477e815500320174980806507c60e64b9a995b0186104c1768255076a1b141168151006d017600d818505da0614a7280598cc6000201ac01b1dfa0024c2283ef0dc20554000916911ee61cc285815325a500b6bcb80018002001c00d973b0002001c00d824d0002006c00c802c800f50fc03240018036000402d828900ca00d4001955b2d564c041f18006806b016403283b50162002457880070dda14b445a890904f600d202cc065000202c400d805b20e201641f186b5076a00245788bf317ee05cc9c58034800301fc000805d000201fc048805b0512019400d80090cea0e841cc839f10ba06141f8830f057607d4074806301e5017608a828300ca00240c283e901720fc4187844b14a61102000c28900b6) (q (ReplayFast.packedGroup 6 0xdc379895d13721d2c112868b0a7e149c07d80ec8043002c3e38007000a061400dd4e5019d006600080372a99005e0008037129500560028007002e0054067401780160fac028401580160fac0038005012a046c379895d003a03f40d1400b8016004600380cf0009003600380ce8017205404a93f2800f2064bbd8001804a00ac00680170022001c1bd94e3000220640564007805a00ac00b800d003200441f08381000e0004019882930e61d1c0008017002200ac1f080331052002c006801907ce00540178ca7004e1f3421785b71b55006600b801100560f9c6028015001a16c42db801b186a30c400c8494803700340038001006e008400d402b800e3b4400b80df000e01cc002802b002e00441c08015000e0004019921502020112017c01700220e040038001006e012c2c6803080570054016802b19e900460088007002e3b441f840218b1a00540038001006e017401f4011808600bc00b8021002a001c006800b1c26161c4ac858d17420044480808d1b9a311c0189600808700bc2c98017000e0004006800b0b0e50342c685db0392010c03a819f03ad010e0178017002a204404e9018805f000401b90e90042010c0038c45002a000401b8703001a00bc11886c702560e14024804d20ae41a4088852900c200ca026c015000e0034118801707521adc98083e51981012625984bd010a121c9684043802e001c01b800d001602f43634015802a000401b8864802b005c00a8185076a0004bd6935f01b100b640c8024802b0054015c815004b001c4ef401581c6003400b8001035a0fc41a78009806e1c0c83c8feb20ca4014365868e800f01243898711002e0004006800700120064029936707e20fbc11d836b1f2238440654009800e648400680490e261c4400b80012f5a19149b381e507de08ec7c8800901963844c84833900850026024871326ce08ec11c8007002e5eb43228c9b32421a1c00a81ef0bfe642409d845d0225001e0068049000a1c4c388801700021ae435d877d0b32071c04c95e5028e27ec05a864526ce002496980e3047208ec08780a48003005c0168001326e0122000c00500025eb40168049000a1abc1da800d006e03240c294e5090a009404d8bf9000e329c58780c5005610f46618cb910022bb415181cd13c90096175947d004a0044a8d961a809300040024045806e02ea018c037134d00b6016800480430034028800d16761e4c1024017801a0142009c0dd013e03a2006c037009a0124009808f2166023c0068031003a005c657807b0aaa32cc02d80f300bd005e03d801d001a00c404780210aaa005c1ec85b700c9005e2aa880d001a005c03d802700b217cc0a040218062003467083d91801004e00e804d00920114009810b012e003401986f300d600840388535119201e44ae94ad00da139cb4c806680db199432e84dd0db2030c03680bf01c20772038c079009a01241b24021804202e2035c00d122600ca033c5d50b29013604980670ea600340264065980a02f403283b9180100de01b80132dce00dc00ec09700160072027c00b07e100de0288079006d010e1ce80c10e4100de10280432766014401b8071009e57ec28b800500d6033a038ced10396055c1f783f10b0e0cea035c0f91f21010e027808900a200dc08680a9014e277c08988151032034a01bc051006e002c0434037940201440058005006e039437980e532860434102403780a2010c035838106fa00da035c00500a2002c02183e10702024406781db030a1fcc2b1935f296204b40638519128602ba01bc03700d5010e02880431da201440f281a50122256400280fd033501be09880e507b2045a02ec4bd00b900b6bc480070a8600b2036c89b0689018600c8273092a63a201fc58d2bf600fa01dc03b1ccd00f604a8003892e2cec028806d000600f403f80610586146c28b83370ed203c4277800d295a390400e8091012e052403787730bbe047c2c480ea80df12dc947406185861da4030809700de145419b84ef1c82564c00e800d01e201242be801302661ab40ea8add08fa0edc3b984d701ae164c075406f80c2025c037833709de19ac09794e50a7e6294138851508fa13444fe86990272075439a813680df025c19b992b0a2a01dca7280f480c3054c161403d81e20144277803d00c2012403783b709de3904789800d026101be037809700e214541614071b25619aa037c3370239018625b927c807b13bc19b84c500fe00347208dbd1e2604c2001c00309de4a1407884a500c249da001d185000603c42c6859305e200f4037808100e2049c1624081b0b2048c06d407189de4a144378847028a12940c68e6524ed01be0ef9493062101b60289287009213bc04b857d05a204cc2c6992a80c3399403680490b26161c3458e131c020ac409a86fa80bb01747f68fe709f63fc202ec21b00c21e9201fc16d027e088c27e930880370334276401984e6164432340098ab2150c004801b007e017400c406b97c201aa02ec5ed00b9018e980806e8087057c0d5402b87ae0982012c71100e1003e03f800b801e002c21c83e101fe008c3a880328017008c005826b001e00940ff83eb14a203fc3098032804b003c22b83e7055d003e005800f0b1a205407f826b02be00ac08c80210026343c01281d113c500ae007800b01fe020440a815f0c26) (ReplayFast.packedGroup 4 0xce4a0c9022802b000427580370e0600247f5900520f240ac9ce803906021a2443386572046221c3ba83328023003c1f087d50702002c0038001006e60545aa876503124dfc0148575008200446d486f313161354269848b020a011c07b805680230db4007c00b001e0fc4083400f80020054011800b07d6003c1d08011030a1bd43484015801e0044005800700a2007472d844b088202cc40887990d1a03c42fe876519a5003e00780110016001c00084eb006e1c0c00a80171f06007400c82d111e2334cbad8b9b007a00ec193847a8033001c09e8004802b003c00a8106802f003c0284015802a003c0088001006e112c00e87011da9005600783490031003e008800b000e0fac00a8025001e007c22080170f321c8200fc00f0895005e00a800b07d664843a280d0802b004400a8add08950056005804e8023004400280210de62574003800b002a007c012801701fa39040be83b329c2061404581b5033500961f8975b0049005e0af8016804b0b7c03e401f804a008472080150016000401b822713720d14112801f0de614fc78a81892712015405080fb0a4d007e0058021044e0014ab18007000200dc098880901ca0f4c0a58117085a009c293852f0bc6007a013c57d006900960108005002a001c1cc83a50e46033c720800b0002))) (q (ReplayFast.packedGroup 3 0x15f41d58e410f09004600c800b000e005400880170016001c00dc06f0009005e000958527e5005600480b7000200dc59d8526802312341ec85d6801b002401e84ab000900260c280050dea0004005800907de008c006800f0702001c067813d00c64d7ca5894e50a2a0cdca3e895d0632405a006c019001e1d1c0c28001001600241f78023001e0e041a7800709d600dc0028521002a4c0400684d109a612bc0818079040a1d2446480111bf2292c66982c10d6e293a00ac0070035004600080370a422234084966c8013003c1f080c9001e1f541c08011071e0d3c00084eb006e1c0c0048feb200a41e400a80390d12) (q (ReplayFast.packedGroup 2 0x400280070012125a003c00b000e1b7c2b180e880030004004800d01e100060058007000220449f9801a80030024007800b000e00040348013015614c2000c011012e002400087c3012e002472083650afa5382008c00900a100060008765031203ea000c011000200dc2938009012e05f400797b50216) (ReplayFast.packedGroup 0 0x7f012a001400080070012002c23c80028017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37210 : (runProg 6 (evenMask 217) (s37210,get4 s37210 0) p37210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h22 h36 h84 h86 h88 h96 h104 h106 h108 h118 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37210 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3268 63),Z6755,(R u1 Z4 1)⟩,⟨Z708,(R Z4428 u96 96),(R Z7395 u118 118),Z708⟩,⟨Z1478,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1478,Z1478⟩,⟨Z2376,Z5968,Z2376,Z2376⟩⟩,⟨⟨Z158,Z3538,Z6888,Z158⟩,⟨(R u113 (R u65 Z847 65) 113),Z4763,(R (R Z7668 u104 104) u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u106 Z1758 106),(R (R Z5337 u22 22) u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2548 49),(R Z6150 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3758,(R Z7028 u108 108),(R u79 Z344 79)⟩,⟨(R Z1151 u24 24),(R Z4934 u84 84),(R (R Z7801 u104 104) u118 118),(R Z1151 u24 24)⟩,⟨Z1935,Z5515,Z1935,Z1935⟩,⟨Z2855,Z6410,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z550 79),Z4098,Z7228,(R u79 Z550 79)⟩,⟨(R u122 Z1329 122),(R (R Z5075 u22 22) u86 86),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨(R u106 Z2167 106),(R Z5746 u96 96),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u122 Z3110 122),(R Z6564 u118 118),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3321,(R Z6786 u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z726 15),(R Z4548 u96 96),Z7568,(R u15 Z726 15)⟩,⟨Z1503,(R (R Z5247 u84 84) u96 96),Z1503,Z1503⟩,⟨(R u106 Z2393 106),Z6016,(R u106 Z2393 106),(R u106 Z2393 106)⟩⟩,⟨⟨(R u1 Z206 1),Z3593,Z6920,(R u1 Z206 1)⟩,⟨(R Z915 u86 86),(R (R Z4794 u22 22) u86 86),(R Z7698 u104 104),(R Z915 u86 86)⟩,⟨(R u36 Z1824 36),(R (R Z5360 u22 22) u86 86),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2624 113),Z6192,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3828,(R Z7102 u108 108),(R Z401 u104 104)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4968 u96 96),(R Z7849 u118 118),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5551,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6456,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z588,Z4156,Z7251,Z588⟩,⟨Z1376,Z5110,Z1376,Z1376⟩,⟨(R Z2236 u108 108),Z5808,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),(R Z6623 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3412,Z6829,(R u1 Z45 1)⟩,⟨(R u79 Z747 79),Z4638,Z7597,(R u79 Z747 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5289 u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨Z2478,Z6064,Z2478,Z2478⟩⟩,⟨⟨(R Z270 u22 22),Z3639,Z6982,(R Z270 u22 22)⟩,⟨(R Z965 u84 84),(R Z4858 u96 96),(R Z7734 u104 104),(R Z965 u84 84)⟩,⟨(R u36 Z1843 36),(R (R Z5388 u22 22) u86 86),(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6236,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z471,Z3874,Z7128,Z471⟩,⟨Z1273,Z5024,Z1273,Z1273⟩,⟨Z2029,(R Z5605 u96 96),Z2029,Z2029⟩,⟨(R u122 Z3006 122),(R Z6506 u104 104),(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4240 u84 84),(R Z7284 u108 108),(R Z617 u108 108)⟩,⟨Z1400,Z5159,Z1400,Z1400⟩,⟨Z2300,Z5832,Z2300,Z2300⟩,⟨(R Z3227 u118 118),(R Z6656 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3464,Z6853,(R u1 Z100 1)⟩,⟨(R u15 Z764 15),Z4716,(R Z7638 u108 108),(R u15 Z764 15)⟩,⟨Z1629,(R (R Z5314 u22 22) u86 86),Z1629,Z1629⟩,⟨(R u113 Z2528 113),Z6110,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3701,Z7001,(R Z299 u86 86)⟩,⟨Z1038,Z4900,(R Z7759 u108 108),Z1038⟩,⟨Z1918,(R (R Z5413 u22 22) u86 86),Z1918,Z1918⟩,⟨(R Z2776 u22 22),Z6278,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z499,Z4016,Z7178,Z499⟩,⟨Z1302,Z5052,Z1302,Z1302⟩,⟨(R u36 Z2047 36),Z5704,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z3061 127),Z6540,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z676,(R (R Z4294 u22 22) u86 86),(R Z7346 u104 104),Z676⟩,⟨Z1423,Z5186,Z1423,Z1423⟩,⟨Z2347,Z5866,Z2347,Z2347⟩,⟨(R u127 Z3252 127),Z6715,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u63 Z3272 63),Z6761,(R u1 Z11 1)⟩,⟨Z712,Z4454,(R Z7427 u104 104),Z712⟩,⟨Z1482,(R Z5222 u84 84),Z1482,Z1482⟩,⟨(R u106 Z2381 106),Z5988,(R u106 Z2381 106),(R u106 Z2381 106)⟩⟩,⟨⟨Z162,Z3557,Z6895,Z162⟩,⟨Z864,(R (R Z4773 u84 84) u96 96),(R Z7673 u108 108),Z864⟩,⟨Z1808,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1808,Z1808⟩,⟨(R u113 Z2571 113),Z6156,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z375,Z3762,(R Z7034 u118 118),Z375⟩,⟨(R u88 Z1158 88),(R (R Z4939 u22 22) u86 86),(R Z7815 u118 118),(R u88 Z1158 88)⟩,⟨Z1939,Z5524,Z1939,Z1939⟩,⟨(R Z2882 u24 24),(R Z6424 u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z557 79),Z4108,Z7234,(R u79 Z557 79)⟩,⟨(R u122 Z1333 122),(R (R Z5080 u22 22) u86 86),(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨(R u106 Z2171 106),(R Z5750 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3124,Z6580,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,(R Z6811 u104 104),(R u65 Z31 65)⟩,⟨(R u15 Z730 15),Z4592,(R Z7573 u108 108),(R u15 Z730 15)⟩,⟨Z1510,(R (R Z5264 u84 84) u96 96),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6034,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3602,Z6959,(R u65 Z225 65)⟩,⟨Z924,Z4813,Z7709,Z924⟩,⟨(R u36 Z1828 36),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2635 113),Z6204,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3832,(R Z7111 u104 104),(R u1 Z420 1)⟩,⟨Z1241,Z4975,Z1241,Z1241⟩,⟨Z1977,Z5556,Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z6468 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z593,Z4184,(R Z7258 u104 104),Z593⟩,⟨Z1383,Z5118,Z1383,Z1383⟩,⟨Z2241,Z5812,Z2241,Z2241⟩,⟨Z3186,(R (R Z6634 u104 104) u108 108),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3420,Z6835,(R u65 Z65 65)⟩,⟨(R u79 Z751 79),Z4680,(R Z7614 u104 104),(R u79 Z751 79)⟩,⟨(R Z1551 u86 86),(R Z5302 u84 84),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2503 u108 108),(R Z6076 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z275,Z3661,Z6986,Z275⟩,⟨Z972,Z4878,(R Z7739 u118 118),Z972⟩,⟨Z1886,(R (R Z5394 u22 22) u86 86),Z1886,Z1886⟩,⟨Z2700,Z6248,Z2700,Z2700⟩⟩,⟨⟨(R Z483 u42 42),Z3879,Z7137,(R Z483 u42 42)⟩,⟨Z1285,Z5028,Z1285,Z1285⟩,⟨(R u36 Z2035 36),Z5638,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u122 (R u106 Z3011 106) 122),(R Z6514 u108 108),(R u122 (R u106 Z3011 106) 122),(R u122 (R u106 Z3011 106) 122)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4259 u22 22) u86 86),Z7296,(R u15 Z634 15)⟩,⟨Z1404,Z5163,Z1404,Z1404⟩,⟨Z2318,Z5853,Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R Z6676 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,Z6860,(R u65 Z116 65)⟩,⟨(R u15 Z768 15),Z4732,Z7643,(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5321 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z6122,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3719,(R Z7009 u104 104),(R u15 Z314 15)⟩,⟨Z1063,Z4916,(R Z7764 u118 118),Z1063⟩,⟨Z1923,(R (R Z5417 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u63 Z2814 63),Z6310,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4036,Z7185,(R u106 Z503 106)⟩,⟨Z1316,(R Z5059 u84 84),Z1316,Z1316⟩,⟨Z2083,(R Z5721 u96 96),Z2083,Z2083⟩,⟨Z3071,Z6546,Z3071,Z3071⟩⟩,⟨⟨Z689,(R (R Z4306 u22 22) u86 86),(R Z7355 u104 104),Z689⟩,⟨(R (R Z1441 u84 84) u96 96),Z5190,(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2352,Z5870,Z2352,Z2352⟩,⟨(R u127 Z3256 127),(R Z6724 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3292 127),Z6769,(R u65 Z19 65)⟩,⟨Z716,Z4468,(R Z7439 u108 108),Z716⟩,⟨Z1493,(R Z5231 u84 84),Z1493,Z1493⟩,⟨(R u106 Z2385 106),Z5996,(R u106 Z2385 106),(R u106 Z2385 106)⟩⟩,⟨⟨(R Z189 u100 100),Z3572,Z6905,(R Z189 u100 100)⟩,⟨(R Z886 u22 22),(R Z4781 u84 84),(R Z7683 u118 118),(R Z886 u22 22)⟩,⟨(R Z1814 u100 100),(R (R Z5348 u22 22) u86 86),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2594,(R Z6164 u118 118),Z2594,Z2594⟩⟩,⟨⟨(R Z379 u24 24),Z3773,(R Z7061 u104 104),(R Z379 u24 24)⟩,⟨(R u88 Z1165 88),(R (R Z4944 u22 22) u86 86),(R (R (R Z7825 u104 104) u108 108) u118 118),(R u88 Z1165 88)⟩,⟨Z1943,(R Z5533 u96 96),Z1943,Z1943⟩,⟨(R u88 Z2892 88),(R Z6432 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z568,Z4120,Z7240,Z568⟩,⟨Z1343,(R (R Z5085 u22 22) u86 86),Z1343,Z1343⟩,⟨(R u122 (R u106 Z2181 106) 122),Z5792,(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,⟨(R u63 Z3140 63),Z6591,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3372,Z6820,(R u1 Z37 1)⟩,⟨(R u15 Z735 15),Z4608,(R Z7581 u104 104),(R u15 Z735 15)⟩,⟨Z1519,(R Z5279 u84 84),Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6042,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,Z6971,(R u65 Z233 65)⟩,⟨Z937,Z4825,(R Z7718 u108 108),Z937⟩,⟨(R u36 Z1832 36),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2664 36),Z6212,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z440 65),Z3860,(R Z7116 u118 118),(R u65 Z440 65)⟩,⟨Z1256,Z4989,Z1256,Z1256⟩,⟨Z2002,Z5573,Z2002,Z2002⟩,⟨(R u122 (R u106 Z2994 106) 122),(R Z6475 u108 108),(R u122 (R u106 Z2994 106) 122),(R u122 (R u106 Z2994 106) 122)⟩⟩,⟨⟨Z603,(R Z4198 u84 84),(R Z7270 u118 118),Z603⟩,⟨Z1392,Z5135,Z1392,Z1392⟩,⟨(R u36 Z2250 36),Z5816,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R Z3200 u58 58),(R Z6639 u104 104),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3436,(R Z6841 u104 104),(R u65 Z69 65)⟩,⟨(R u79 Z755 79),Z4692,(R Z7624 u108 108),(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5306 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),Z6086,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z286,Z3670,Z6992,Z286⟩,⟨Z979,Z4882,Z7745,Z979⟩,⟨Z1899,(R (R Z5405 u22 22) u86 86),Z1899,Z1899⟩,⟨(R u113 Z2738 113),Z6260,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z488,Z3883,(R Z7155 u104 104),Z488⟩,⟨Z1289,Z5033,Z1289,Z1289⟩,⟨Z2039,(R Z5660 u96 96),Z2039,Z2039⟩,⟨(R u63 Z3025 63),Z6519,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4266 u22 22) u86 86),Z7333,(R u79 Z648 79)⟩,⟨Z1408,Z5169,Z1408,Z1408⟩,⟨Z2330,Z5857,Z2330,Z2330⟩,⟨(R u63 Z3241 63),(R (R Z6682 u108 108) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R Z6866 u104 104),(R u65 Z127 65)⟩,⟨(R u79 Z789 79),Z4742,Z7649,(R u79 Z789 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5327 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z6130,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3735,(R Z7014 u118 118),(R u15 Z320 15)⟩,⟨(R Z1070 u86 86),(R (R (R Z4921 u22 22) u84 84) u86 86),(R Z7778 u104 104),(R Z1070 u86 86)⟩,⟨Z1927,(R Z5432 u96 96),Z1927,Z1927⟩,⟨(R u127 Z2837 127),(R Z6330 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z512,(R (R Z4060 u22 22) u86 86),(R Z7197 u108 108),Z512⟩,⟨Z1320,(R Z5064 u84 84),Z1320,Z1320⟩,⟨(R Z2108 u42 42),(R Z5727 u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3094 u58 58),(R Z6552 u108 108),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z694,Z4348,(R (R Z7378 u104 104) u108 108),Z694⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R (R Z5194 u22 22) u84 84) u86 86),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2362,Z5915,Z2362,Z2362⟩,⟨(R u127 Z3260 127),(R Z6729 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3298 127),Z6776,(R u65 Z23 65)⟩,⟨Z720,Z4500,(R Z7461 u104 104),Z720⟩,⟨Z1497,(R Z5238 u84 84),Z1497,Z1497⟩,⟨Z2389,Z6006,Z2389,Z2389⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3579,(R Z6910 u104 104),(R (R Z193 u84 84) u100 100)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z4786 u22 22) u86 86),Z7691,(R (R Z911 u84 84) u86 86)⟩,⟨(R u36 Z1820 36),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2610 49),Z6184,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z390,Z3816,Z7097,Z390⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z4949 u22 22) u86 86),(R Z7833 u108 108),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1959,(R Z5538 u96 96),Z1959,Z1959⟩,⟨(R u49 Z2930 49),(R Z6444 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z580,Z4136,Z7245,Z580⟩,⟨Z1369,Z5102,Z1369,Z1369⟩,⟨Z2191,Z5804,Z2191,Z2191⟩,⟨(R u127 Z3154 127),(R Z6604 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3380,(R Z6824 u108 108),(R u1 Z41 1)⟩,⟨(R u79 Z743 79),Z4620,Z7588,(R u79 Z743 79)⟩,⟨Z1532,(R Z5283 u84 84),Z1532,Z1532⟩,⟨Z2454,Z6056,Z2454,Z2454⟩⟩,⟨⟨Z244,Z3620,(R Z6977 u108 108),Z244⟩,⟨Z960,Z4848,Z7727,Z960⟩,⟨(R u36 Z1836 36),(R (R Z5384 u22 22) u86 86),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2678,Z6222,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z450 65),Z3864,Z7122,(R u65 Z450 65)⟩,⟨Z1262,(R Z5009 u96 96),Z1262,Z1262⟩,⟨(R Z2024 u104 104),Z5583,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u122 Z3002 122),Z6494,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4230 u84 84),(R Z7275 u104 104),(R Z613 u108 108)⟩,⟨Z1396,(R Z5145 u96 96),Z1396,Z1396⟩,⟨(R u36 Z2260 36),Z5828,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u122 Z3215 122),(R Z6644 u104 104),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩⟩,⟨⟨⟨Z88,Z3454,(R Z6846 u118 118),Z88⟩,⟨(R u15 Z760 15),Z4708,Z7634,(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5310 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z6102,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z295,Z3684,(R Z6996 u108 108),Z295⟩,⟨Z986,Z4896,(R Z7750 u104 104),Z986⟩,⟨Z1906,(R (R Z5409 u22 22) u86 86),Z1906,Z1906⟩,⟨(R u113 Z2745 113),Z6270,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u106 Z495 106),Z3976,(R (R Z7165 u108 108) u118 118),(R u106 Z495 106)⟩,⟨Z1294,Z5047,Z1294,Z1294⟩,⟨(R u36 Z2043 36),Z5693,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u127 Z3050 127),Z6535,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4280 u22 22) u86 86),Z7340,(R u79 Z659 79)⟩,⟨Z1412,Z5181,Z1412,Z1412⟩,⟨Z2342,Z5862,Z2342,Z2342⟩,⟨(R u127 Z3248 127),Z6692,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z139,Z3521,(R (R Z6876 u108 108) u118 118),Z139⟩,⟨(R u49 (R u1 Z821 1) 49),Z4754,(R Z7655 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,(R (R Z5332 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u49 Z2542 49),(R Z6142 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3742,(R (R Z7020 u104 104) u118 118),(R u79 Z335 79)⟩,⟨Z1075,(R Z4928 u84 84),Z7791,Z1075⟩,⟨Z1931,(R Z5443 u96 96),Z1931,Z1931⟩,⟨(R u127 Z2847 127),Z6402,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4080 u96 96),(R Z7220 u104 104),(R u79 Z539 79)⟩,⟨Z1325,(R Z5070 u84 84),Z1325,Z1325⟩,⟨(R u106 Z2115 106),(R Z5741 u96 96),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u122 Z3099 122),Z6559,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨Z704,Z4400,(R Z7388 u108 108),Z704⟩,⟨Z1464,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1464,Z1464⟩,⟨(R Z2370 u42 42),Z5960,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3264,Z6748,Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3269 63),(R Z6757 u104 104),(R u1 Z5 1)⟩,⟨Z709,Z4436,Z7423,Z709⟩,⟨Z1479,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1479,Z1479⟩,⟨Z2377,Z5972,Z2377,Z2377⟩⟩,⟨⟨(R u36 Z159 36),Z3542,Z6889,(R u36 Z159 36)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4764,(R Z7669 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1761 u100 100),(R (R Z5338 u22 22) u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2551 49),(R Z6151 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3759,(R (R Z7029 u108 108) u118 118),(R u79 Z346 79)⟩,⟨(R Z1153 u24 24),(R Z4935 u84 84),(R Z7806 u118 118),(R Z1153 u24 24)⟩,⟨Z1936,Z5517,Z1936,Z1936⟩,⟨Z2859,Z6412,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z551 79),Z4100,Z7229,(R u79 Z551 79)⟩,⟨(R u122 Z1330 122),(R (R Z5076 u22 22) u86 86),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R u122 (R u106 Z2168 106) 122),(R Z5747 u96 96),(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,⟨(R u122 Z3112 122),Z6572,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3323,(R Z6788 u108 108),(R u65 Z28 65)⟩,⟨(R u15 Z727 15),(R Z4550 u96 96),Z7569,(R u15 Z727 15)⟩,⟨Z1504,(R Z5249 u84 84),Z1504,Z1504⟩,⟨Z2394,Z6018,Z2394,Z2394⟩⟩,⟨⟨(R u1 Z211 1),Z3595,(R Z6927 u108 108),(R u1 Z211 1)⟩,⟨Z917,(R (R Z4795 u22 22) u86 86),(R Z7700 u108 108),Z917⟩,⟨(R u36 Z1825 36),(R (R Z5361 u22 22) u86 86),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2632 113),Z6194,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z406,Z3829,Z7104,Z406⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z4970,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5553,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6460,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z589,Z4168,(R Z7252 u108 108),Z589⟩,⟨Z1377,Z5111,Z1377,Z1377⟩,⟨(R Z2237 u108 108),Z5809,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),(R Z6624 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3415,Z6830,(R u65 Z62 65)⟩,⟨(R u79 Z748 79),Z4644,Z7599,(R u79 Z748 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5298 u84 84),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2479,Z6068,Z2479,Z2479⟩⟩,⟨⟨(R Z271 u22 22),Z3641,Z6983,(R Z271 u22 22)⟩,⟨(R Z966 u84 84),Z4868,(R Z7736 u108 108),(R Z966 u84 84)⟩,⟨(R u36 Z1844 36),(R (R Z5389 u22 22) u86 86),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6242,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨Z480,Z3875,(R Z7130 u104 104),Z480⟩,⟨Z1274,Z5025,Z1274,Z1274⟩,⟨(R u36 Z2031 36),(R Z5606 u96 96),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u122 (R u106 Z3007 106) 122),(R Z6507 u104 104),(R u122 (R u106 Z3007 106) 122),(R u122 (R u106 Z3007 106) 122)⟩⟩,⟨⟨Z618,(R Z4250 u84 84),(R (R Z7285 u108 108) u118 118),Z618⟩,⟨Z1401,Z5160,Z1401,Z1401⟩,⟨Z2301,Z5833,Z2301,Z2301⟩,⟨(R u63 Z3232 63),Z6664,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3465,(R Z6856 u104 104),(R u1 Z102 1)⟩,⟨(R u15 Z765 15),Z4718,Z7639,(R u15 Z765 15)⟩,⟨(R Z1630 u24 24),(R (R Z5315 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2529 113),Z6112,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z300,Z3703,(R Z7002 u104 104),Z300⟩,⟨(R Z1045 u22 22),(R Z4904 u84 84),(R Z7760 u108 108),(R Z1045 u22 22)⟩,⟨Z1919,(R (R Z5414 u22 22) u86 86),Z1919,Z1919⟩,⟨(R Z2777 u22 22),Z6282,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u106 Z500 106),Z4018,(R Z7181 u104 104),(R u106 Z500 106)⟩,⟨Z1305,Z5053,Z1305,Z1305⟩,⟨(R u36 Z2048 36),Z5706,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3062 127),(R Z6541 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z682,(R (R Z4298 u22 22) u86 86),(R Z7348 u108 108),Z682⟩,⟨Z1424,Z5187,Z1424,Z1424⟩,⟨Z2348,Z5867,Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z6719,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3273 63),(R Z6762 u118 118),(R u1 Z12 1)⟩,⟨Z713,Z4456,(R Z7429 u108 108),Z713⟩,⟨Z1490,(R Z5223 u84 84),Z1490,Z1490⟩,⟨Z2382,Z5990,Z2382,Z2382⟩⟩,⟨⟨Z172,Z3560,(R Z6896 u108 108),Z172⟩,⟨Z878,(R Z4775 u84 84),(R Z7679 u108 108),Z878⟩,⟨Z1809,(R (R Z5343 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6158,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩⟩,⟨⟨(R Z376 u24 24),Z3763,Z7040,(R Z376 u24 24)⟩,⟨(R u88 Z1159 88),(R (R Z4940 u22 22) u86 86),(R Z7820 u104 104),(R u88 Z1159 88)⟩,⟨Z1940,Z5526,Z1940,Z1940⟩,⟨(R Z2883 u24 24),Z6426,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z562,Z4112,Z7235,Z562⟩,⟨(R u122 Z1334 122),(R (R Z5082 u22 22) u86 86),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨(R u122 (R u106 Z2172 106) 122),(R Z5751 u96 96),(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨(R u63 Z3127 63),(R Z6583 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3327,(R Z6813 u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z731 15),Z4600,Z7574,(R u15 Z731 15)⟩,⟨Z1512,(R (R Z5265 u84 84) u96 96),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6036,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,Z6961,(R u65 Z226 65)⟩,⟨Z934,(R Z4815 u96 96),(R (R Z7713 u104 104) u108 108),Z934⟩,⟨(R u36 Z1829 36),(R (R (R Z5367 u22 22) u86 86) u96 96),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2636 113),(R Z6206 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3854,(R Z7113 u108 108),(R u1 Z426 1)⟩,⟨Z1242,Z4977,Z1242,Z1242⟩,⟨Z1978,Z5560,Z1978,Z1978⟩,⟨(R u113 Z2956 113),Z6470,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z594,Z4186,(R Z7260 u108 108),Z594⟩,⟨Z1388,Z5125,Z1388,Z1388⟩,⟨(R u36 Z2247 36),Z5813,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3192,(R (R Z6635 u104 104) u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3432,Z6836,(R u65 Z66 65)⟩,⟨(R u79 Z752 79),Z4684,(R Z7615 u104 104),(R u79 Z752 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5303 u84 84),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R Z2504 u104 104),Z6078,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z277,Z3665,(R Z6987 u108 108),Z277⟩,⟨Z973,Z4879,(R Z7741 u104 104),Z973⟩,⟨Z1892,(R (R Z5395 u22 22) u86 86),Z1892,Z1892⟩,⟨(R u49 Z2706 49),Z6250,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z484 u42 42),Z3880,Z7146,(R Z484 u42 42)⟩,⟨Z1286,Z5030,Z1286,Z1286⟩,⟨(R u36 Z2036 36),Z5643,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u122 Z3013 122),(R Z6515 u108 108),(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4260 u22 22) u86 86),Z7321,(R u79 Z645 79)⟩,⟨Z1405,Z5164,Z1405,Z1405⟩,⟨Z2319,Z5854,Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R Z6678 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R Z6861 u118 118),(R u65 Z117 65)⟩,⟨(R u79 Z785 79),(R Z4734 u84 84),(R Z7645 u104 104),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5323 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),Z6124,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3721,Z7010,(R u15 Z315 15)⟩,⟨Z1064,Z4917,(R Z7766 u118 118),Z1064⟩,⟨Z1924,Z5419,Z1924,Z1924⟩,⟨(R u63 Z2815 63),Z6312,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4052,(R Z7186 u118 118),(R u106 Z504 106)⟩,⟨Z1317,(R Z5060 u84 84),Z1317,Z1317⟩,⟨Z2095,(R Z5722 u96 96),Z2095,Z2095⟩,⟨Z3091,Z6548,Z3091,Z3091⟩⟩,⟨⟨Z690,(R (R Z4308 u22 22) u86 86),Z7359,Z690⟩,⟨(R (R Z1442 u84 84) u96 96),Z5191,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2356,Z5871,Z2356,Z2356⟩,⟨(R u127 Z3257 127),(R Z6726 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3293 127),(R Z6772 u104 104),(R u65 Z20 65)⟩,⟨Z717,(R Z4470 u96 96),(R Z7446 u104 104),Z717⟩,⟨Z1494,(R Z5232 u84 84),Z1494,Z1494⟩,⟨(R u106 Z2386 106),Z6000,(R u106 Z2386 106),(R u106 Z2386 106)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3574,Z6907,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z887 u22 22),(R Z4782 u84 84),(R Z7685 u118 118),(R Z887 u22 22)⟩,⟨(R Z1815 u100 100),(R (R Z5349 u22 22) u86 86),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2597 49),Z6170,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z380,Z3774,Z7073,Z380⟩,⟨Z1174,(R (R Z4946 u22 22) u86 86),(R Z7827 u104 104),Z1174⟩,⟨Z1944,(R Z5534 u96 96),Z1944,Z1944⟩,⟨(R u88 Z2903 88),Z6434,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z573,(R Z4122 u84 84),(R Z7241 u104 104),Z573⟩,⟨Z1345,(R (R Z5086 u22 22) u86 86),Z1345,Z1345⟩,⟨(R u122 (R u106 Z2182 106) 122),Z5793,(R u122 (R u106 Z2182 106) 122),(R u122 (R u106 Z2182 106) 122)⟩,⟨(R u127 Z3151 127),Z6592,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3375,Z6821,(R u1 Z38 1)⟩,⟨(R u15 Z737 15),Z4610,(R Z7583 u108 108),(R u15 Z737 15)⟩,⟨(R Z1521 u22 22),(R Z5280 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6050,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3617,Z6972,(R u65 Z237 65)⟩,⟨Z939,(R Z4827 u96 96),(R Z7723 u108 108),Z939⟩,⟨(R u36 Z1833 36),(R (R (R Z5371 u22 22) u86 86) u96 96),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2665,(R Z6214 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z446 65),Z3861,Z7118,(R u65 Z446 65)⟩,⟨Z1257,(R Z5003 u96 96),Z1257,Z1257⟩,⟨Z2015,Z5576,Z2015,Z2015⟩,⟨(R u122 Z2995 122),(R Z6476 u108 108),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z605,(R Z4202 u84 84),(R Z7272 u104 104),Z605⟩,⟨Z1393,Z5137,Z1393,Z1393⟩,⟨(R u36 Z2251 36),Z5823,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3201,(R Z6640 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R Z6843 u108 108),(R u65 Z70 65)⟩,⟨(R u79 Z757 79),Z4694,(R (R Z7625 u108 108) u118 118),(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5307 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),Z6092,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z288,Z3680,Z6993,Z288⟩,⟨Z980,Z4889,(R Z7746 u118 118),Z980⟩,⟨Z1900,(R (R Z5406 u22 22) u86 86),Z1900,Z1900⟩,⟨(R u113 Z2739 113),Z6262,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3885,(R (R Z7156 u104 104) u118 118),(R u106 Z489 106)⟩,⟨Z1290,Z5042,Z1290,Z1290⟩,⟨Z2040,(R Z5662 u96 96),Z2040,Z2040⟩,⟨(R u63 Z3037 63),Z6520,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z7336 u104 104),(R u79 Z656 79)⟩,⟨Z1409,Z5171,Z1409,Z1409⟩,⟨Z2338,Z5858,Z2338,Z2338⟩,⟨(R u63 Z3242 63),(R (R Z6683 u108 108) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,(R (R Z6867 u104 104) u118 118),(R u65 Z128 65)⟩,⟨(R u79 Z791 79),Z4749,(R Z7650 u118 118),(R u79 Z791 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5328 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6132,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3738,(R (R Z7017 u104 104) u108 108),(R u79 Z328 79)⟩,⟨(R Z1071 u86 86),(R Z4923 u84 84),(R Z7779 u104 104),(R Z1071 u86 86)⟩,⟨Z1928,Z5434,Z1928,Z1928⟩,⟨(R u127 Z2840 127),(R Z6332 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4064,Z7216,(R u15 Z518 15)⟩,⟨(R u122 Z1321 122),(R Z5067 u84 84),(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨(R u106 Z2110 106),(R Z5728 u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3095 u58 58),Z6554,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z695,Z4356,(R Z7379 u104 104),Z695⟩,⟨Z1447,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1447,Z1447⟩,⟨Z2363,(R Z5935 u108 108),Z2363,Z2363⟩,⟨(R u127 Z3261 127),Z6736,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3316 u96 96),(R Z6777 u118 118),(R u65 Z24 65)⟩,⟨Z721,Z4508,(R (R Z7469 u104 104) u108 108),Z721⟩,⟨Z1499,(R Z5244 u84 84),Z1499,Z1499⟩,⟨Z2390,(R Z6010 u108 108),Z2390,Z2390⟩⟩,⟨⟨Z194,Z3585,(R Z6912 u108 108),Z194⟩,⟨(R (R Z912 u84 84) u86 86),(R (R (R Z4788 u22 22) u86 86) u96 96),(R Z7692 u108 108),(R (R Z912 u84 84) u86 86)⟩,⟨(R u36 Z1821 36),(R (R Z5354 u22 22) u86 86),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2621 113),Z6186,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3817,Z7098,(R u88 Z391 88)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z4950 u22 22) u86 86),(R Z7834 u108 108),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1968,(R Z5539 u96 96),Z1968,Z1968⟩,⟨(R u49 Z2932 49),Z6450,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z581,Z4140,Z7248,Z581⟩,⟨Z1370,Z5103,Z1370,Z1370⟩,⟨Z2212,Z5805,Z2212,Z2212⟩,⟨(R u127 Z3162 127),(R Z6610 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,Z6825,(R u1 Z42 1)⟩,⟨(R u79 Z744 79),Z4628,(R Z7590 u104 104),(R u79 Z744 79)⟩,⟨Z1533,(R Z5284 u84 84),Z1533,Z1533⟩,⟨Z2465,Z6058,Z2465,Z2465⟩⟩,⟨⟨Z247,Z3632,Z6978,Z247⟩,⟨Z961,(R Z4851 u96 96),(R Z7728 u118 118),Z961⟩,⟨(R u36 Z1837 36),(R (R Z5385 u22 22) u86 86),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2684,(R Z6226 u118 118),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z452 65),Z3866,(R Z7123 u108 108),(R u65 Z452 65)⟩,⟨Z1264,(R Z5010 u96 96),Z1264,Z1264⟩,⟨(R Z2025 u104 104),(R Z5587 u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u122 (R u106 Z3003 106) 122),Z6495,(R u122 (R u106 Z3003 106) 122),(R u122 (R u106 Z3003 106) 122)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4232 u84 84),(R (R Z7276 u104 104) u118 118),(R Z614 u108 108)⟩,⟨Z1397,(R Z5146 u96 96),Z1397,Z1397⟩,⟨Z2261,Z5829,Z2261,Z2261⟩,⟨(R u122 Z3216 122),(R (R Z6647 u104 104) u118 118),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3456,(R Z6849 u104 104),(R u1 Z90 1)⟩,⟨(R u15 Z761 15),Z4710,Z7635,(R u15 Z761 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5311 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),Z6104,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3686,Z6997,(R Z296 u86 86)⟩,⟨Z990,Z4897,(R Z7751 u104 104),Z990⟩,⟨Z1907,(R (R Z5410 u22 22) u86 86),Z1907,Z1907⟩,⟨(R Z2750 u118 118),Z6272,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z496,(R (R Z3986 u22 22) u86 86),Z7167,Z496⟩,⟨Z1296,Z5049,Z1296,Z1296⟩,⟨Z2044,Z5696,Z2044,Z2044⟩,⟨(R u127 Z3051 127),Z6536,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4282 u22 22) u86 86),(R Z7341 u118 118),(R u79 Z660 79)⟩,⟨Z1413,Z5183,Z1413,Z1413⟩,⟨Z2343,Z5863,Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R Z6695 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z141,Z3524,Z6878,Z141⟩,⟨(R u49 (R u1 Z827 1) 49),Z4756,Z7657,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1737 u42 42),(R (R Z5334 u22 22) u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2544 49),(R Z6143 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3745,(R Z7022 u108 108),(R u79 Z340 79)⟩,⟨Z1129,(R Z4931 u84 84),(R Z7794 u118 118),Z1129⟩,⟨Z1932,(R Z5463 u96 96),Z1932,Z1932⟩,⟨(R u127 Z2849 127),Z6404,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4086,Z7221,(R u79 Z543 79)⟩,⟨Z1326,(R Z5071 u84 84),Z1326,Z1326⟩,⟨(R u106 Z2116 106),(R Z5742 u96 96),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u122 Z3101 122),Z6560,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z705,Z4408,(R Z7389 u108 108),Z705⟩,⟨Z1465,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1465,Z1465⟩,⟨Z2372,Z5962,Z2372,Z2372⟩,⟨(R u63 Z3265 63),Z6752,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3270 63),(R Z6759 u108 108),(R u1 Z6 1)⟩,⟨Z710,Z4448,Z7424,Z710⟩,⟨Z1480,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1480,Z1480⟩,⟨(R u106 Z2379 106),Z5982,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨(R u36 Z160 36),Z3543,Z6892,(R u36 Z160 36)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4767,(R Z7670 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R (R Z5339 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u122 (R u113 Z2569 113) 122),(R Z6152 u108 108),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩⟩,⟨⟨Z349,Z3760,Z7031,Z349⟩,⟨(R Z1154 u24 24),(R Z4936 u84 84),(R (R Z7810 u108 108) u118 118),(R Z1154 u24 24)⟩,⟨Z1937,Z5519,Z1937,Z1937⟩,⟨Z2871,Z6416,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z555 79),Z4104,(R Z7231 u104 104),(R u79 Z555 79)⟩,⟨Z1331,(R (R (R Z5077 u22 22) u86 86) u96 96),Z1331,Z1331⟩,⟨(R u106 Z2169 106),(R Z5748 u96 96),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3115,(R Z6575 u104 104),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3324,Z6790,(R u65 Z29 65)⟩,⟨(R u15 Z728 15),(R Z4551 u96 96),(R Z7571 u104 104),(R u15 Z728 15)⟩,⟨Z1506,(R Z5257 u84 84),Z1506,Z1506⟩,⟨Z2398,Z6020,Z2398,Z2398⟩⟩,⟨⟨(R u1 Z213 1),Z3598,Z6929,(R u1 Z213 1)⟩,⟨Z922,(R (R Z4796 u22 22) u86 86),Z7702,Z922⟩,⟨(R u36 Z1826 36),(R (R Z5362 u22 22) u86 86),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2633 113),Z6196,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3830,Z7107,(R u1 Z414 1)⟩,⟨Z1235,Z4973,Z1235,Z1235⟩,⟨(R Z1975 u118 118),Z5554,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u113 Z2952 113),Z6464,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z590,Z4172,Z7254,Z590⟩,⟨Z1381,Z5114,Z1381,Z1381⟩,⟨(R Z2238 u108 108),Z5810,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,(R Z6631 u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3417,(R Z6832 u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z749 79),Z4676,(R Z7612 u104 104),(R u79 Z749 79)⟩,⟨(R Z1549 u96 96),(R Z5299 u84 84),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6070,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩,⟨⟨(R Z272 u22 22),Z3654,Z6984,(R Z272 u22 22)⟩,⟨(R Z967 u84 84),Z4872,Z7737,(R Z967 u84 84)⟩,⟨Z1871,(R (R Z5391 u22 22) u86 86),Z1871,Z1871⟩,⟨(R (R Z2698 u84 84) u100 100),Z6244,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R Z481 u42 42),Z3876,Z7131,(R Z481 u42 42)⟩,⟨Z1282,Z5026,Z1282,Z1282⟩,⟨Z2032,(R Z5607 u96 96),Z2032,Z2032⟩,⟨(R u122 (R u106 Z3008 106) 122),(R Z6508 u104 104),(R u122 (R u106 Z3008 106) 122),(R u122 (R u106 Z3008 106) 122)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4254 u22 22) u86 86),Z7287,(R u15 Z621 15)⟩,⟨Z1402,Z5161,Z1402,Z1402⟩,⟨Z2314,Z5834,Z2314,Z2314⟩,⟨(R u63 Z3233 63),(R Z6668 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,(R Z6858 u108 108),(R u1 Z104 1)⟩,⟨(R u15 Z766 15),Z4720,Z7640,(R u15 Z766 15)⟩,⟨(R Z1631 u24 24),(R (R (R Z5316 u22 22) u86 86) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2530 113),Z6118,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3706,(R Z7004 u108 108),(R u15 Z308 15)⟩,⟨(R Z1046 u22 22),(R (R Z4905 u22 22) u86 86),(R (R Z7761 u108 108) u118 118),(R Z1046 u22 22)⟩,⟨Z1920,(R (R Z5415 u22 22) u86 86),Z1920,Z1920⟩,⟨(R Z2778 u22 22),(R Z6286 u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u106 Z501 106),Z4028,(R Z7183 u108 108),(R u106 Z501 106)⟩,⟨(R Z1311 u58 58),Z5054,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u36 Z2049 36),(R Z5719 u96 96),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3063 127),(R Z6543 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z684,(R (R Z4300 u22 22) u86 86),Z7349,Z684⟩,⟨Z1430,Z5188,Z1430,Z1430⟩,⟨Z2350,Z5868,Z2350,Z2350⟩,⟨(R u127 Z3254 127),Z6721,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u63 Z3274 63),Z6767,(R u1 Z14 1)⟩,⟨Z714,Z4460,Z7431,Z714⟩,⟨Z1491,(R (R Z5224 u84 84) u96 96),Z1491,Z1491⟩,⟨Z2383,Z5991,Z2383,Z2383⟩⟩,⟨⟨Z178,Z3561,Z6901,Z178⟩,⟨Z879,(R Z4776 u84 84),(R (R Z7680 u108 108) u118 118),Z879⟩,⟨(R Z1812 u100 100),(R (R Z5344 u22 22) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6160,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩⟩,⟨⟨(R Z377 u24 24),Z3764,(R Z7046 u104 104),(R Z377 u24 24)⟩,⟨(R u88 Z1161 88),(R (R (R Z4941 u22 22) u86 86) u96 96),(R (R Z7823 u104 104) u108 108),(R u88 Z1161 88)⟩,⟨Z1941,Z5528,Z1941,Z1941⟩,⟨(R Z2884 u24 24),Z6428,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z565,Z4114,(R Z7236 u118 118),Z565⟩,⟨Z1335,(R (R Z5083 u22 22) u86 86),Z1335,Z1335⟩,⟨(R u122 (R u106 Z2179 106) 122),(R Z5752 u96 96),(R u122 (R u106 Z2179 106) 122),(R u122 (R u106 Z2179 106) 122)⟩,⟨(R u63 Z3128 63),(R Z6584 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,Z6818,(R u65 Z34 65)⟩,⟨(R u15 Z732 15),Z4604,Z7575,(R u15 Z732 15)⟩,⟨Z1513,(R (R Z5266 u84 84) u96 96),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6038,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3614,Z6962,(R u65 Z227 65)⟩,⟨Z935,Z4818,(R Z7714 u104 104),Z935⟩,⟨(R u36 Z1830 36),(R (R (R Z5368 u22 22) u86 86) u96 96),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2645,(R Z6207 u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z434 65),Z3858,Z7114,(R u65 Z434 65)⟩,⟨Z1247,Z4978,Z1247,Z1247⟩,⟨Z1998,Z5562,Z1998,Z1998⟩,⟨(R u113 Z2958 113),Z6472,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z599,Z4188,(R Z7263 u118 118),Z599⟩,⟨Z1389,(R Z5127 u96 96),Z1389,Z1389⟩,⟨Z2248,Z5814,Z2248,Z2248⟩,⟨Z3197,(R (R Z6636 u104 104) u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3433,Z6839,(R u65 Z67 65)⟩,⟨(R u79 Z753 79),Z4686,(R Z7618 u108 108),(R u79 Z753 79)⟩,⟨Z1553,(R Z5304 u84 84),Z1553,Z1553⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6082 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨Z282,Z3666,Z6988,Z282⟩,⟨Z974,Z4880,Z7742,Z974⟩,⟨Z1894,(R (R Z5396 u22 22) u86 86),Z1894,Z1894⟩,⟨(R u49 Z2707 49),Z6254,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z485 u42 42),Z3881,(R (R Z7153 u104 104) u108 108),(R Z485 u42 42)⟩,⟨Z1287,Z5031,Z1287,Z1287⟩,⟨(R u36 Z2037 36),Z5648,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3018,(R Z6516 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4262 u22 22) u86 86),(R Z7325 u104 104),(R u79 Z646 79)⟩,⟨Z1406,Z5167,Z1406,Z1406⟩,⟨Z2326,Z5855,Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R Z6679 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,(R (R Z6864 u104 104) u108 108),(R u65 Z118 65)⟩,⟨(R u79 Z786 79),(R (R Z4735 u22 22) u86 86),Z7646,(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5325 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z6126,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3722,(R Z7011 u108 108),(R u15 Z317 15)⟩,⟨Z1065,Z4919,(R Z7774 u118 118),Z1065⟩,⟨Z1925,(R Z5420 u96 96),Z1925,Z1925⟩,⟨(R u63 Z2826 63),(R Z6323 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4056 u84 84),Z7193,(R u106 Z505 106)⟩,⟨(R u122 Z1318 122),(R Z5061 u84 84),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R Z2105 u42 42),(R Z5723 u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3092 u58 58),(R Z6550 u108 108),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z691,(R (R Z4310 u22 22) u86 86),(R Z7363 u104 104),Z691⟩,⟨(R Z1443 u96 96),Z5192,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2357,Z5872,Z2357,Z2357⟩,⟨(R u127 Z3258 127),Z6727,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3295 127),(R Z6774 u108 108),(R u65 Z21 65)⟩,⟨Z718,Z4480,Z7450,Z718⟩,⟨Z1495,(R Z5234 u84 84),Z1495,Z1495⟩,⟨(R u106 Z2387 106),(R Z6003 u104 104),(R u106 Z2387 106),(R u106 Z2387 106)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3575,Z6908,(R (R Z191 u84 84) u100 100)⟩,⟨Z888,(R Z4783 u84 84),Z7688,Z888⟩,⟨Z1817,(R (R Z5350 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u49 Z2598 49),Z6172,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3810,Z7076,(R u88 Z382 88)⟩,⟨Z1181,(R (R Z4947 u22 22) u86 86),(R (R Z7828 u104 104) u118 118),Z1181⟩,⟨Z1955,(R Z5536 u96 96),Z1955,Z1955⟩,⟨(R (R Z2906 u104 104) u118 118),Z6438,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z577,(R (R Z4126 u22 22) u86 86),(R Z7243 u108 108),Z577⟩,⟨Z1364,(R (R Z5087 u22 22) u86 86),Z1364,Z1364⟩,⟨(R (R u106 Z2184 106) u108 108),Z5802,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3152 127),(R Z6596 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3376,(R Z6822 u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z741 15),Z4612,Z7584,(R u15 Z741 15)⟩,⟨(R Z1522 u22 22),(R Z5281 u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6052,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3618,Z6973,(R u65 Z238 65)⟩,⟨Z940,Z4836,(R Z7724 u108 108),Z940⟩,⟨(R u36 Z1834 36),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2666 36),(R Z6216 u108 108),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z447 65),Z3862,Z7119,(R u65 Z447 65)⟩,⟨Z1259,(R Z5006 u96 96),Z1259,Z1259⟩,⟨Z2016,Z5577,Z2016,Z2016⟩,⟨(R u122 (R u106 Z2997 106) 122),Z6482,(R u122 (R u106 Z2997 106) 122),(R u122 (R u106 Z2997 106) 122)⟩⟩,⟨⟨Z608,(R (R Z4210 u84 84) u96 96),(R (R Z7273 u104 104) u108 108),Z608⟩,⟨Z1394,(R Z5143 u96 96),Z1394,Z1394⟩,⟨Z2252,Z5824,Z2252,Z2252⟩,⟨(R u122 Z3209 122),(R Z6642 u104 104),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,Z6844,(R u65 Z71 65)⟩,⟨Z758,Z4696,Z7627,Z758⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5308 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),(R Z6094 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z291,Z3682,(R Z6994 u104 104),Z291⟩,⟨Z984,Z4892,(R Z7748 u104 104),Z984⟩,⟨Z1901,(R (R Z5407 u22 22) u86 86),Z1901,Z1901⟩,⟨(R u113 Z2743 113),(R Z6266 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z491,Z3886,(R Z7163 u108 108),Z491⟩,⟨Z1291,Z5043,Z1291,Z1291⟩,⟨(R u36 Z2041 36),Z5676,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u127 Z3045 127),Z6522,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4272 u22 22) u86 86) u96 96),(R Z7338 u108 108),(R u79 Z657 79)⟩,⟨Z1410,Z5178,Z1410,Z1410⟩,⟨Z2339,Z5859,Z2339,Z2339⟩,⟨(R u63 Z3244 63),(R (R Z6684 u108 108) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3510,(R Z6874 u108 108),(R u65 Z129 65)⟩,⟨(R u79 Z793 79),(R Z4751 u84 84),Z7652,(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5329 u22 22) u86 86) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z6136,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3739,(R Z7018 u104 104),(R u79 Z331 79)⟩,⟨(R Z1072 u86 86),(R Z4924 u84 84),(R Z7788 u108 108),(R Z1072 u86 86)⟩,⟨Z1929,Z5439,Z1929,Z1929⟩,⟨(R u127 Z2841 127),Z6336,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4068,Z7217,(R u15 Z519 15)⟩,⟨(R u122 Z1323 122),(R Z5068 u84 84),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨(R u106 Z2112 106),(R Z5729 u96 96),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3096,Z6555,Z3096,Z3096⟩⟩,⟨⟨Z702,Z4376,(R Z7380 u104 104),Z702⟩,⟨Z1452,(R (R (R Z5196 u22 22) u84 84) u86 86),Z1452,Z1452⟩,⟨Z2364,(R Z5947 u118 118),Z2364,Z2364⟩,⟨(R u127 Z3262 127),Z6737,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z6781,(R u65 Z25 65)⟩,⟨Z722,Z4510,(R Z7471 u104 104),Z722⟩,⟨Z1500,(R Z5245 u84 84),Z1500,Z1500⟩,⟨(R u106 Z2391 106),(R Z6011 u108 108),(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨(R u1 Z200 1),Z3589,Z6914,(R u1 Z200 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4790 u22 22) u86 86),Z7694,(R (R Z913 u84 84) u86 86)⟩,⟨(R u36 Z1822 36),(R (R Z5355 u22 22) u86 86),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2622 113),Z6188,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3823,(R Z7100 u104 104),(R u88 Z393 88)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4951 u22 22) u86 86),(R Z7843 u108 108),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5540 u96 96),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6452,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨Z582,Z4142,Z7249,Z582⟩,⟨Z1371,(R Z5104 u96 96),Z1371,Z1371⟩,⟨Z2214,Z5806,Z2214,Z2214⟩,⟨(R u127 Z3163 127),(R Z6612 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3397,Z6826,(R u1 Z43 1)⟩,⟨(R u79 Z745 79),Z4634,Z7591,(R u79 Z745 79)⟩,⟨Z1536,(R Z5287 u84 84),Z1536,Z1536⟩,⟨Z2469,Z6062,Z2469,Z2469⟩⟩,⟨⟨Z262,Z3635,Z6979,Z262⟩,⟨Z963,(R Z4855 u96 96),(R Z7730 u118 118),Z963⟩,⟨(R u36 Z1838 36),(R (R Z5386 u22 22) u86 86),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2694 u100 100),(R Z6228 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z455,Z3868,Z7124,Z455⟩,⟨Z1265,(R Z5011 u96 96),Z1265,Z1265⟩,⟨(R Z2027 u104 104),(R Z5599 u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u122 Z3004 122),Z6496,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4234 u84 84),(R Z7278 u108 108),(R Z615 u108 108)⟩,⟨Z1398,(R Z5147 u96 96),Z1398,Z1398⟩,⟨(R u36 Z2262 36),Z5830,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3219,(R (R Z6648 u104 104) u118 118),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R Z6851 u108 108),(R u1 Z91 1)⟩,⟨(R u15 Z762 15),Z4712,(R Z7636 u104 104),(R u15 Z762 15)⟩,⟨(R Z1627 u24 24),(R Z5312 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2526 113),Z6106,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3688,Z6998,(R Z297 u86 86)⟩,⟨(R Z995 u24 24),Z4898,(R (R Z7752 u104 104) u118 118),(R Z995 u24 24)⟩,⟨Z1911,(R (R Z5411 u22 22) u86 86),Z1911,Z1911⟩,⟨Z2767,(R Z6274 u108 108),Z2767,Z2767⟩⟩,⟨⟨Z497,Z4000,Z7176,Z497⟩,⟨Z1299,Z5050,Z1299,Z1299⟩,⟨Z2045,Z5697,Z2045,Z2045⟩,⟨(R u127 Z3056 127),Z6538,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z669,(R (R Z4290 u22 22) u86 86),Z7343,Z669⟩,⟨Z1414,Z5184,Z1414,Z1414⟩,⟨Z2344,Z5864,Z2344,Z2344⟩,⟨(R u127 Z3250 127),(R Z6696 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z147,Z3525,(R Z6879 u118 118),Z147⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4757 u96 96),Z7664,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z1755 106),(R (R Z5335 u22 22) u86 86),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2545 49),(R Z6144 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3746,(R Z7025 u118 118),(R u79 Z341 79)⟩,⟨Z1141,(R Z4932 u84 84),(R (R Z7798 u104 104) u108 108),Z1141⟩,⟨Z1933,Z5509,Z1933,Z1933⟩,⟨(R u127 Z2850 127),Z6406,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4088,(R Z7222 u108 108),(R u79 Z544 79)⟩,⟨(R u122 Z1327 122),(R Z5072 u84 84),(R u122 Z1327 122),(R u122 Z1327 122)⟩,⟨Z2121,(R Z5743 u96 96),Z2121,Z2121⟩,⟨Z3106,(R Z6562 u118 118),Z3106,Z3106⟩⟩,⟨⟨Z706,Z4420,(R (R Z7390 u108 108) u118 118),Z706⟩,⟨Z1470,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1470,Z1470⟩,⟨(R Z2373 u42 42),Z5964,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3266 63),Z6753,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3271 63),Z6760,(R u1 Z8 1)⟩,⟨Z711,Z4452,Z7425,Z711⟩,⟨Z1481,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1481,Z1481⟩,⟨(R u106 Z2380 106),Z5984,(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨(R u36 Z161 36),Z3553,(R Z6894 u104 104),(R u36 Z161 36)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4768 u22 22) u84 84) u86 86),(R (R Z7671 u104 104) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1770 36),(R (R Z5340 u22 22) u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2570 113),Z6154,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z353,Z3761,(R Z7032 u118 118),Z353⟩,⟨(R u88 Z1156 88),(R (R Z4938 u22 22) u86 86),Z7812,(R u88 Z1156 88)⟩,⟨Z1938,Z5520,Z1938,Z1938⟩,⟨(R Z2881 u24 24),(R Z6423 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z556 79),Z4106,(R Z7233 u108 108),(R u79 Z556 79)⟩,⟨(R u122 Z1332 122),(R (R Z5079 u22 22) u86 86),(R u122 Z1332 122),(R u122 Z1332 122)⟩,⟨(R u122 (R u106 Z2170 106) 122),(R Z5749 u96 96),(R u122 (R u106 Z2170 106) 122),(R u122 (R u106 Z2170 106) 122)⟩,⟨(R Z3122 u108 108),(R Z6576 u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3325,Z6806,(R u65 Z30 65)⟩,⟨(R u15 Z729 15),Z4590,Z7572,(R u15 Z729 15)⟩,⟨Z1507,(R (R Z5259 u84 84) u96 96),Z1507,Z1507⟩,⟨Z2401,Z6030,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z221 65),Z3601,(R Z6941 u108 108),(R u65 Z221 65)⟩,⟨Z923,(R (R Z4797 u22 22) u86 86),Z7706,Z923⟩,⟨(R u36 Z1827 36),(R (R (R Z5364 u22 22) u86 86) u96 96),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2634 113),Z6200,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3831,Z7108,(R u1 Z415 1)⟩,⟨Z1236,Z4974,Z1236,Z1236⟩,⟨(R (R Z1976 u104 104) u118 118),Z5555,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u113 Z2953 113),(R Z6466 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z591,Z4176,(R Z7255 u118 118),Z591⟩,⟨Z1382,(R Z5116 u96 96),Z1382,Z1382⟩,⟨(R Z2240 u108 108),Z5811,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,(R Z6632 u104 104),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3418,(R Z6834 u108 108),(R u65 Z64 65)⟩,⟨(R u79 Z750 79),Z4678,(R (R Z7613 u104 104) u108 108),(R u79 Z750 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5301 u84 84),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z6075 u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩,⟨⟨(R Z273 u22 22),Z3656,(R Z6985 u104 104),(R Z273 u22 22)⟩,⟨Z969,Z4873,Z7738,Z969⟩,⟨Z1873,(R (R Z5393 u22 22) u86 86),Z1873,Z1873⟩,⟨(R (R Z2699 u84 84) u100 100),Z6246,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R Z482 u42 42),Z3878,(R Z7132 u108 108),(R Z482 u42 42)⟩,⟨Z1283,Z5027,Z1283,Z1283⟩,⟨Z2033,Z5623,Z2033,Z2033⟩,⟨(R u122 (R u106 Z3010 106) 122),Z6512,(R u122 (R u106 Z3010 106) 122),(R u122 (R u106 Z3010 106) 122)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4258 u22 22) u86 86),(R Z7290 u118 118),(R u15 Z622 15)⟩,⟨Z1403,Z5162,Z1403,Z1403⟩,⟨Z2317,Z5836,Z2317,Z2317⟩,⟨(R u63 Z3234 63),(R Z6674 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,Z6859,(R u65 Z115 65)⟩,⟨(R u15 Z767 15),Z4724,(R Z7641 u118 118),(R u15 Z767 15)⟩,⟨Z1659,(R (R Z5318 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u113 Z2531 113),Z6120,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3716,(R Z7007 u118 118),(R u15 Z309 15)⟩,⟨(R Z1048 u22 22),(R Z4910 u96 96),Z7763,(R Z1048 u22 22)⟩,⟨Z1922,(R (R Z5416 u22 22) u86 86),Z1922,Z1922⟩,⟨(R Z2779 u22 22),Z6304,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z502,Z4034,Z7184,Z502⟩,⟨Z1315,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1315,Z1315⟩,⟨Z2050,(R Z5720 u96 96),Z2050,Z2050⟩,⟨Z3068,(R Z6544 u104 104),Z3068,Z3068⟩⟩,⟨⟨Z688,(R (R Z4302 u22 22) u86 86),Z7350,Z688⟩,⟨Z1436,Z5189,Z1436,Z1436⟩,⟨Z2351,Z5869,Z2351,Z2351⟩,⟨(R u127 Z3255 127),Z6723,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3291 127),Z6768,(R u1 Z18 1)⟩,⟨Z715,Z4464,(R Z7437 u104 104),Z715⟩,⟨Z1492,(R Z5226 u84 84),Z1492,Z1492⟩,⟨Z2384,Z5992,Z2384,Z2384⟩⟩,⟨⟨(R Z188 u84 84),Z3566,Z6904,(R Z188 u84 84)⟩,⟨(R Z885 u22 22),(R Z4780 u84 84),Z7682,(R Z885 u22 22)⟩,⟨(R Z1813 u100 100),(R (R Z5346 u22 22) u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2577 113),(R Z6162 u118 118),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3765,(R Z7048 u108 108),(R Z378 u24 24)⟩,⟨(R u88 Z1162 88),(R (R Z4943 u22 22) u86 86),(R (R Z7824 u104 104) u108 108),(R u88 Z1162 88)⟩,⟨Z1942,Z5531,Z1942,Z1942⟩,⟨(R Z2885 u24 24),(R Z6430 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z567,Z4116,Z7238,Z567⟩,⟨Z1341,(R (R Z5084 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u106 Z2180 106),Z5791,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3136 63),Z6588,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3357,Z6819,(R u1 Z36 1)⟩,⟨(R u15 Z734 15),Z4606,(R Z7576 u118 118),(R u15 Z734 15)⟩,⟨Z1516,(R (R Z5267 u84 84) u96 96),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6040,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,(R Z6966 u108 108),(R u65 Z232 65)⟩,⟨Z936,Z4822,(R Z7715 u104 104),Z936⟩,⟨(R u36 Z1831 36),(R (R (R Z5369 u22 22) u86 86) u96 96),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2647,(R Z6208 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z437 65),Z3859,Z7115,(R u65 Z437 65)⟩,⟨Z1248,(R Z4980 u96 96),Z1248,Z1248⟩,⟨Z2001,Z5563,Z2001,Z2001⟩,⟨(R u122 Z2992 122),(R Z6474 u108 108),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z602,(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z7265 u104 104),Z602⟩,⟨Z1390,Z5134,Z1390,Z1390⟩,⟨Z2249,Z5815,Z2249,Z2249⟩,⟨(R Z3199 u58 58),(R Z6638 u104 104),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3434,Z6840,(R u65 Z68 65)⟩,⟨(R u79 Z754 79),Z4688,(R Z7623 u108 108),(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5305 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6084 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z284,Z3668,Z6989,Z284⟩,⟨Z978,Z4881,(R Z7743 u108 108),Z978⟩,⟨Z1896,(R (R Z5404 u22 22) u86 86),Z1896,Z1896⟩,⟨(R u49 Z2719 49),Z6256,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z486,Z3882,(R Z7154 u104 104),Z486⟩,⟨Z1288,Z5032,Z1288,Z1288⟩,⟨Z2038,(R Z5659 u96 96),Z2038,Z2038⟩,⟨(R u63 Z3024 63),Z6518,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4263 u22 22) u86 86),Z7332,(R u79 Z647 79)⟩,⟨Z1407,Z5168,Z1407,Z1407⟩,⟨Z2329,Z5856,Z2329,Z2329⟩,⟨(R u63 Z3239 63),(R Z6680 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3495,(R Z6865 u104 104),(R u65 Z126 65)⟩,⟨(R u79 Z788 79),(R Z4740 u96 96),(R Z7647 u108 108),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5326 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),Z6128,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3733,Z7013,(R u15 Z318 15)⟩,⟨Z1069,Z4920,(R (R Z7777 u104 104) u108 108),Z1069⟩,⟨Z1926,Z5431,Z1926,Z1926⟩,⟨(R u127 Z2834 127),(R Z6324 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z506,(R (R Z4058 u22 22) u86 86),(R Z7195 u104 104),Z506⟩,⟨Z1319,(R (R Z5062 u84 84) u96 96),Z1319,Z1319⟩,⟨(R Z2107 u42 42),(R Z5724 u96 96),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3093 u58 58),(R Z6551 u108 108),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z692,Z4336,(R Z7365 u108 108),Z692⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R (R Z5193 u22 22) u84 84) u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2358,Z5891,Z2358,Z2358⟩,⟨(R u127 Z3259 127),Z6728,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3296 127),Z6775,(R u65 Z22 65)⟩,⟨Z719,Z4492,(R Z7456 u108 108),Z719⟩,⟨Z1496,(R (R Z5236 u84 84) u96 96),Z1496,Z1496⟩,⟨Z2388,(R Z6004 u104 104),Z2388,Z2388⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3578,Z6909,(R (R Z192 u84 84) u100 100)⟩,⟨(R Z889 u22 22),(R (R Z4785 u22 22) u86 86),(R Z7690 u104 104),(R Z889 u22 22)⟩,⟨(R u36 Z1819 36),(R (R Z5351 u22 22) u86 86),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2609 49),Z6174,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u88 Z385 88),Z3813,Z7095,(R u88 Z385 88)⟩,⟨(R u88 Z1218 88),(R (R Z4948 u22 22) u86 86),(R (R Z7830 u104 104) u118 118),(R u88 Z1218 88)⟩,⟨Z1957,(R Z5537 u96 96),Z1957,Z1957⟩,⟨(R u49 Z2927 49),(R Z6442 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z579,(R (R Z4128 u22 22) u86 86),Z7244,Z579⟩,⟨Z1366,Z5093,Z1366,Z1366⟩,⟨Z2189,Z5803,Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z6603 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3378,Z6823,(R u1 Z40 1)⟩,⟨(R u79 Z742 79),Z4616,Z7585,(R u79 Z742 79)⟩,⟨(R Z1525 u22 22),(R Z5282 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6054,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3619,(R Z6975 u104 104),(R u65 Z239 65)⟩,⟨Z941,(R Z4838 u96 96),(R (R Z7725 u108 108) u118 118),Z941⟩,⟨(R u36 Z1835 36),(R (R Z5382 u22 22) u86 86),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2667 36),Z6218,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z449 65),Z3863,(R Z7121 u104 104),(R u65 Z449 65)⟩,⟨Z1260,(R Z5008 u96 96),Z1260,Z1260⟩,⟨Z2019,Z5581,Z2019,Z2019⟩,⟨(R u122 (R u106 Z3001 106) 122),Z6483,(R u122 (R u106 Z3001 106) 122),(R u122 (R u106 Z3001 106) 122)⟩⟩,⟨⟨Z612,(R Z4222 u84 84),(R Z7274 u104 104),Z612⟩,⟨Z1395,(R Z5144 u96 96),Z1395,Z1395⟩,⟨(R u36 Z2259 36),Z5825,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u122 Z3210 122),(R Z6643 u104 104),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩⟩,⟨⟨⟨Z87,Z3452,Z6845,Z87⟩,⟨(R u15 Z759 15),Z4704,Z7633,(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5309 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6096 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3683,Z6995,(R Z294 u86 86)⟩,⟨Z985,Z4894,(R (R Z7749 u104 104) u108 108),Z985⟩,⟨Z1905,(R (R Z5408 u22 22) u86 86),Z1905,Z1905⟩,⟨(R u113 Z2744 113),(R Z6268 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z3911 u22 22) u86 86),(R Z7164 u108 108),(R u106 Z492 106)⟩,⟨Z1293,Z5045,Z1293,Z1293⟩,⟨(R u36 Z2042 36),Z5677,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u127 Z3049 127),(R Z6526 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4278 u22 22) u86 86),Z7339,(R u79 Z658 79)⟩,⟨Z1411,Z5179,Z1411,Z1411⟩,⟨Z2341,Z5860,Z2341,Z2341⟩,⟨(R u63 Z3247 63),Z6690,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3517,(R Z6875 u108 108),(R u65 Z130 65)⟩,⟨(R Z810 u96 96),(R (R Z4752 u22 22) u86 86),(R Z7653 u104 104),(R Z810 u96 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5331 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z6140,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3741,(R Z7019 u104 104),(R u79 Z334 79)⟩,⟨(R Z1074 u86 86),(R (R Z4926 u84 84) u96 96),(R (R Z7789 u108 108) u118 118),(R Z1074 u86 86)⟩,⟨Z1930,Z5442,Z1930,Z1930⟩,⟨(R u127 Z2846 127),(R Z6344 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4072,Z7218,(R u15 Z531 15)⟩,⟨(R u122 Z1324 122),(R Z5069 u84 84),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨(R u106 Z2113 106),(R Z5738 u96 96),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z3097 u58 58),Z6556,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨Z703,Z4388,(R (R Z7381 u104 104) u118 118),Z703⟩,⟨Z1455,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z1455,Z1455⟩,⟨Z2368,Z5958,Z2368,Z2368⟩,⟨(R u127 Z3263 127),(R Z6741 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,Z6783,(R u65 Z26 65)⟩,⟨Z723,(R Z4538 u96 96),Z7567,Z723⟩,⟨Z1501,(R Z5246 u84 84),Z1501,Z1501⟩,⟨(R u106 Z2392 106),(R Z6012 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩⟩,⟨⟨(R u1 Z201 1),Z3591,(R Z6915 u118 118),(R u1 Z201 1)⟩,⟨(R Z914 u84 84),(R (R Z4791 u22 22) u86 86),Z7697,(R Z914 u84 84)⟩,⟨(R u36 Z1823 36),(R (R Z5359 u22 22) u86 86),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2623 113),Z6190,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3826,Z7101,(R u88 Z396 88)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4966,(R (R Z7844 u108 108) u118 118),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z1972 u104 104),(R Z5541 u96 96),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6454,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨Z585,(R Z4146 u96 96),(R Z7250 u104 104),Z585⟩,⟨Z1375,Z5106,Z1375,Z1375⟩,⟨Z2229,Z5807,Z2229,Z2229⟩,⟨(R u127 Z3164 127),Z6620,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3399,(R Z6827 u118 118),(R u1 Z44 1)⟩,⟨(R u79 Z746 79),Z4636,(R Z7595 u118 118),(R u79 Z746 79)⟩,⟨Z1545,(R Z5288 u84 84),Z1545,Z1545⟩,⟨Z2477,Z6063,Z2477,Z2477⟩⟩,⟨⟨(R Z268 u22 22),Z3637,(R Z6980 u118 118),(R Z268 u22 22)⟩,⟨(R Z964 u84 84),(R Z4857 u96 96),Z7733,(R Z964 u84 84)⟩,⟨(R u36 Z1839 36),(R (R Z5387 u22 22) u86 86),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R Z2695 u84 84),Z6234,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z459,Z3873,Z7125,Z459⟩,⟨Z1268,Z5023,Z1268,Z1268⟩,⟨(R Z2028 u104 104),(R Z5604 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u122 (R u106 Z3005 106) 122),Z6500,(R u122 (R u106 Z3005 106) 122),(R u122 (R u106 Z3005 106) 122)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4238 u84 84),(R Z7283 u108 108),(R Z616 u108 108)⟩,⟨Z1399,Z5157,Z1399,Z1399⟩,⟨Z2295,Z5831,Z2295,Z2295⟩,⟨(R u122 Z3222 122),(R Z6654 u108 108),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3460,Z6852,(R u1 Z92 1)⟩,⟨(R u15 Z763 15),Z4714,Z7637,(R u15 Z763 15)⟩,⟨(R Z1628 u24 24),(R (R Z5313 u22 22) u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2527 113),Z6108,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3697,(R Z6999 u118 118),(R Z298 u86 86)⟩,⟨Z1023,Z4899,(R Z7757 u118 118),Z1023⟩,⟨Z1912,(R (R Z5412 u22 22) u86 86),Z1912,Z1912⟩,⟨(R Z2775 u22 22),(R Z6276 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u106 Z498 106),Z4014,Z7177,(R u106 Z498 106)⟩,⟨Z1300,Z5051,Z1300,Z1300⟩,⟨Z2046,Z5698,Z2046,Z2046⟩,⟨(R u127 Z3057 127),Z6539,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z671,(R (R Z4292 u22 22) u86 86),Z7344,Z671⟩,⟨Z1416,Z5185,Z1416,Z1416⟩,⟨Z2345,Z5865,Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z6714,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨Z152,Z3536,(R Z6881 u118 118),Z152⟩,⟨(R u49 (R u1 Z831 1) 49),Z4760,(R Z7667 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z1756 106),(R (R Z5336 u22 22) u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2547 49),Z6148,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3756,(R Z7027 u108 108),(R u79 Z343 79)⟩,⟨Z1142,(R Z4933 u84 84),(R Z7800 u104 104),Z1142⟩,⟨Z1934,(R Z5510 u96 96),Z1934,Z1934⟩,⟨(R u127 Z2852 127),Z6408,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4092,Z7227,(R u79 Z545 79)⟩,⟨Z1328,(R (R Z5074 u22 22) u86 86),Z1328,Z1328⟩,⟨Z2135,(R Z5745 u96 96),Z2135,Z2135⟩,⟨(R u122 Z3108 122),(R Z6563 u118 118),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z707,Z4424,Z7392,Z707⟩,⟨Z1471,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1471,Z1471⟩,⟨(R u106 Z2375 106),Z5966,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3267 63),Z6754,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37210 ok37210)
