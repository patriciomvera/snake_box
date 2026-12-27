import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s30277 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 846774591849726002) (lf 57349)) (node (lf 127005875364007) (lf 116557896908816) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 76972189384712) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241477) (lf 8707773006888699510796) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3260771) (lf 8707809066472044118084) (lf 13624270987)) (node (lf 130303739125901) (lf 1008898681950601256) (lf 130303739125901) (lf 130303739125901)) (node (lf 113813078204559) (lf 990895278490615868) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943787) (lf 1062960569982205972) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 11275624488) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669463) (lf 900815587817979950) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327403610133) (lf 1062939679260966920) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724918087124272316500) (lf 7748515306650433257508) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 86441664369572614215221262) (lf 14362894422) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 105565801365660) (lf 113263120072776) (lf 105565801365660) (lf 105565801365660)) (node (lf 53332555767837) (lf 945832893064839180) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 127555295051826) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597579) (lf 3440961) (lf 7305793459875714990136) (lf 1597579)) (node (lf 57728185999369) (lf 8264898035527627112476) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933703852041) (lf 882782499154460684) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911047) (lf 1044925280483049492) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 3195253) (lf 1044943972181147718) (lf 95118293049477)) (node (lf 855780147877691534) (lf 9150485872852442087464) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412305) (lf 115455096979538) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307833233580) (lf 1062977062656868372) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14429642899) (lf 927841589735833654) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119913) (lf 954868679756480564) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511432038939215151126) (lf 13153894408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 1044925280483409956) (lf 7986667575) (lf 7986667575))) (node (node (lf 4362346525) (lf 8855139796094808195088) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705568800) (lf 123158724870216) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 778319) (lf 6272640659568023879692) (lf 778319) (lf 778319)) (node (lf 17249018081) (lf 120958896275516) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 891816085681651772) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 7379562406379015110684) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410416439435) (lf 129749620613140) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751488355205487591464) (lf 14764703764) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13892722831) (lf 89619861889040) (lf 990907372917162066) (lf 13892722831)) (node (lf 1089971177395601554) (lf 131952670539816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102157552558725185994768402) (lf 1044912086343319560) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1974385) (lf 101166076067876) (lf 1974385) (lf 1974385))) (node (node (lf 12550643867) (lf 1116998271643877440) (lf 12550643867) (lf 12550643867)) (node (lf 67623924949035) (lf 1008923970718318644) (lf 67623924949035) (lf 67623924949035)) (node (lf 66526426882121) (lf 891816085010481160) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943288) (lf 111061815083046) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 303139) (lf 94567664025616) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 119860592590926) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 120955675049996) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 134153707094086) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926016521) (lf 3211609) (lf 9003002003250161090620) (lf 40134926016521)) (node (lf 33538124898341) (lf 7084324435803647606824) (lf 33538124898341) (lf 33538124898341)) (node (lf 6241787973) (lf 1564752) (lf 6241787973) (lf 6241787973)) (node (lf 9150666052579048063176) (lf 1062952873400696852) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 87970662170764) (lf 774708756574732316) (lf 87970662170764) (lf 87970662170764)) (node (lf 64325255864341) (lf 105564659515436) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929206034056095482002) (lf 127550328307720) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679251) (lf 8560090981101837107236) (lf 7852679251) (lf 7852679251))) (node (node (lf 103914386186381) (lf 1008919577168183374) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548349) (lf 116560715481146) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 5906235400) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 11409162282) (lf 8255135803) (lf 8255135803))) (node (node (lf 125905692598437) (lf 8855301925681393827856) (lf 125905692598437) (lf 125905692598437)) (node (lf 98530627489893313900199942) (lf 119861129461846) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990851) (lf 8117414146134136815628) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 134154512400466) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3227955) (lf 9002857882564526833714) (lf 155659)) (node (lf 8486322021408760414342) (lf 117657408552976) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874311) (lf 778248) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676901) (lf 8707809035685718540300) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 1062957271447437380) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 7379517376979811090472) (lf 130304812884109) (lf 130304812884109)) (node (lf 999912930287337614) (lf 107758515585092) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224444023324234301610) (lf 120952453726228) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981059645083369476) (lf 981879287706239020) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 7822320302841473335342) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 91264834125832) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087123332661300) (lf 8707745998485074772004) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1564833) (lf 1080987066810892384) (lf 1564833) (lf 1564833)) (node (lf 516155) (lf 9150539933640156676168) (lf 516155) (lf 516155)) (node (lf 123709890977949) (lf 6125057699778824273932) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 107764488110136) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1089541) (lf 3547567) (lf 1044936275599687736) (lf 1089541)) (node (lf 128105521160359) (lf 6862963500321660567580) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147973) (lf 76972190007308) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1062940778772611092) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907479523466) (lf 3252619) (lf 990902974870585418) (lf 774704907479523466)) (node (lf 8781505959233624260750) (lf 7896161319033439420456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436416017) (lf 120952655151192) (lf 5436416017) (lf 5436416017)) (node (lf 7584210991) (lf 91270471270436) (lf 7584210991) (lf 7584210991))) (node (node (lf 12349341846) (lf 1080963977066709046) (lf 12349341846) (lf 12349341846)) (node (lf 136902151184567) (lf 963880277192015924) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116164759) (lf 14093533192) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130743) (lf 1062939679261392932) (lf 16712130743) (lf 16712130743))) (node (node (lf 6510092321) (lf 7379454313390888255504) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231151800) (lf 7896161339924160348238) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827023) (lf 93467883945996) (lf 1827023) (lf 1827023)) (node (lf 17248821441) (lf 111063828348996) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 8117477222917199183932) (lf 1006706695)) (node (lf 129204361732267) (lf 109961632350236) (lf 129204361732267) (lf 129204361732267)) (node (lf 1053962173196812426) (lf 909817291058266148) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132506789404841) (lf 891810587452260372) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13892706439) (lf 864780748316999696) (lf 9003056058540317540434) (lf 13892706439)) (node (lf 31339638579221) (lf 864785690750517292) (lf 31339638579221) (lf 31339638579221)) (node (lf 120410953392339) (lf 91262015406088) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323242064) (lf 111061680865316) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12550627467) (lf 954873085252239432) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 1080987063388209204) (lf 103916399648923) (lf 103916399648923)) (node (lf 66526963769417) (lf 1044938474622779400) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775554745) (lf 120957419880486) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1351843) (lf 900799095143563280) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 131955220676686) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 6789203536828359393292) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 127556905664586) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740205152082650513412) (lf 3391835) (lf 891820484265033796) (lf 9740205152082650513412)) (node (lf 59927477723179) (lf 8264916056523206393896) (lf 59927477723179) (lf 59927477723179)) (node (lf 6241787917) (lf 14764728412) (lf 6241787917) (lf 6241787917)) (node (lf 9150666052579047833768) (lf 945863679390810132) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10738606220) (lf 774711505823563816) (lf 10738606220) (lf 10738606220)) (node (lf 64324987297813) (lf 9150485875051465343020) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972369429) (lf 765702099425329160) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846332147) (lf 7453313358275015016484) (lf 16846332147) (lf 16846332147))) (node (node (lf 121506840682637) (lf 981901280086278228) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504365) (lf 109964048269376) (lf 33539064504365) (lf 33539064504365)) (node (lf 120410684874907) (lf 115454627168264) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 129753781469226) (lf 16846250171) (lf 16846250171))) (node (node (lf 1026913085091496068) (lf 8043681215233716191248) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127007486189767) (lf 9150666042126304673878) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315726437) (lf 7453367388276404027404) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 16375513176) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 9002902918560800620594) (lf 1204357)) (node (lf 22542605918217) (lf 8855446040869469945872) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 6376062984) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 9003074034455920082956) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957921293) (lf 3244397) (lf 9003074065242245660740) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 9150449844055423057960) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436465225) (lf 909835982755938374) (lf 5436465225) (lf 5436465225)) (node (lf 7584194605) (lf 990907372917112852) (lf 7584194605) (lf 7584194605))) (node (node (lf 3691175955) (lf 109964249595956) (lf 3691175955) (lf 3691175955)) (node (lf 35737953558581) (lf 8265123225404600696878) (lf 35737953558581) (lf 35737953558581)) (node (lf 134705007206597) (lf 891806189405683720) (lf 134705007206597) (lf 134705007206597)) (node (lf 136355885498596) (lf 8560181053094384680996) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1564827) (lf 15033983072) (lf 1564827) (lf 1564827)) (node (lf 1564859) (lf 9150548940839411433544) (lf 1564859) (lf 1564859)) (node (lf 1008927827197329564) (lf 6789140486433576091660) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105473) (lf 129754720993336) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 882808886426894396) (lf 4630585349)) (node (lf 127554691580068) (lf 864776894657495068) (lf 127554691580068) (lf 127554691580068)) (node (lf 15570903238) (lf 90166329114644) (lf 15570903238) (lf 15570903238)) (node (lf 66527500754985) (lf 12348489748) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1140973579) (lf 3473785) (lf 990907372917112912) (lf 1140973579)) (node (lf 92484965266054652776169490) (lf 8265105207707556298792) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62128917192777) (lf 1062970465587028060) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 747687703466000420) (lf 16175194319) (lf 16175194319))) (node (node (lf 12349341846) (lf 864793393975787578) (lf 12349341846) (lf 12349341846)) (node (lf 12953526441) (lf 954876376337989684) (lf 12953526441) (lf 12953526441)) (node (lf 1108007568553951382) (lf 15838576648) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 9003056033251550101540) (lf 16577781943) (lf 16577781943))) (node (node (lf 15100813469) (lf 8855193839290336739344) (lf 15100813469) (lf 15100813469)) (node (lf 565315) (lf 8043744299713359953998) (lf 565315) (lf 565315)) (node (lf 106390194929471084095471648) (lf 101164465455116) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3195139) (lf 127556503011396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4765048839) (lf 3195219) (lf 1044938474622943292) (lf 4765048839)) (node (lf 102816082649227) (lf 116558702215196) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315529803) (lf 1062939679261450276) (lf 7315529803) (lf 7315529803)) (node (lf 132506789388489) (lf 1044932977064558612) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 44531361898505) (lf 963859940119330832) (lf 1062977062656868440) (lf 44531361898505)) (node (lf 64325524299827) (lf 963864884029063212) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410819158163) (lf 101158828015624) (lf 120410819158163) (lf 120410819158163)) (node (lf 141303419347177) (lf 120957285662756) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 51129237069845) (lf 1008916280780783688) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001394393243) (lf 9150449851752004452406) (lf 138001394393243) (lf 138001394393243)) (node (lf 12691900403601495457864) (lf 107758045659144) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 136905641238713) (lf 8560118003799113007142) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351717) (lf 981863889644191760) (lf 1351717) (lf 1351717)) (node (lf 954873085387358340) (lf 117661971955796) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876131) (lf 7305739392490930634764) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 720976) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2885787659) (lf 3375457) (lf 909834882237677636) (lf 2885787659)) (node (lf 59926403915789) (lf 7379481348182792060968) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315431437) (lf 882803389875388466) (lf 7315431437) (lf 7315431437)) (node (lf 7315742795) (lf 1062957271447273492) (lf 7315742795) (lf 7315742795))) (node (node (lf 5570453523) (lf 864783498371137576) (lf 5570453523) (lf 5570453523)) (node (lf 65424633258023) (lf 8265096202707324796972) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158341) (lf 846766893925957640) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 7231970443788607258660) (lf 16577880243) (lf 16577880243))) (node (node (lf 990879889489084556) (lf 1117009268907638868) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738221977629) (lf 119859653066816) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956933029609626) (lf 129749620555784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 9003074050948594499626) (lf 1056879) (lf 1056879))) (node (node (lf 56628003282983) (lf 7822347307946563190800) (lf 56628003282983) (lf 56628003282983)) (node (lf 127008023109831) (lf 123159932829786) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 8707745985290935238668) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 129757942218856) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 9002956961756329164850) (lf 1204359)) (node (lf 57727112241161) (lf 136349106503696) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 76972189450252) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040927463) (lf 891802890870751252) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743115) (lf 3482023) (lf 990900775847329862) (lf 95117487743115)) (node (lf 11142328850567594819598) (lf 7896107275837910876200) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412361) (lf 1044943972181205062) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957302051044) (lf 129749620555796) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1237127) (lf 1597492) (lf 1237127) (lf 1237127)) (node (lf 66524816023607) (lf 900822184887795764) (lf 66524816023607) (lf 66524816023607)) (node (lf 134154714497220) (lf 1062942977795899400) (lf 134154714497220) (lf 134154714497220)) (node (lf 136355885383892) (lf 8117477209723059650596) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1826967) (lf 6198808649475800924176) (lf 1826967) (lf 1826967)) (node (lf 11806208975238779568160) (lf 9150566955237920948296) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1826911) (lf 738667310608580620) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 111063291478076) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 8560172059089269456956) (lf 2483200005)) (node (lf 1400875) (lf 10469408796) (lf 1400875) (lf 1400875)) (node (lf 7181295691) (lf 115455096930324) (lf 7181295691) (lf 7181295691)) (node (lf 66527500509225) (lf 13556596756) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3154239495) (lf 3416479) (lf 129749620555856) (lf 3154239495)) (node (lf 133603213631667) (lf 119858042454056) (lf 133603213631667) (lf 133603213631667)) (node (lf 101553901350691461298454544) (lf 846753699786227720) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16040911055) (lf 6789167521225479897124) (lf 16040911055) (lf 16040911055))) (node (node (lf 6107144219) (lf 1008913531397734458) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120780456) (lf 963886874261880884) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 48934106603593) (lf 1098976173398310920) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528306077785) (lf 101166210285606) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12953329809) (lf 7379472327789397770256) (lf 12953329809) (lf 12953329809)) (node (lf 1614019) (lf 117661569302606) (lf 1614019) (lf 1614019)) (node (lf 123709958095008) (lf 111060070252556) (lf 123709958095008) (lf 123709958095008)) (node (lf 3318163) (lf 115462009143366) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 1044938474623008828) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 123155772080156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5033730061) (lf 12819333180) (lf 5033730061) (lf 5033730061)) (node (lf 136905372803273) (lf 882808885621522452) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10035389081661512728588) (lf 1116982327450206224) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 33538930286613) (lf 7379517379178834346028) (lf 33538930286613) (lf 33538930286613)) (node (lf 8929206034056162730178) (lf 111055640625160) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140753663541484) (lf 7305712384087305895972) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 51131384569869) (lf 13423108168) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029098) (lf 8265123229802647207990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104575551798932480008470554) (lf 108857557303304) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1121531563521933496) (lf 103365502009386) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88255274378863047984037892) (lf 7822239221555506102288) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 131955623329876) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 7231970430594467725324) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 16375513168) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10403029131) (lf 3490145) (lf 1044942872669454404) (lf 10403029131)) (node (lf 95119232770189) (lf 900812289283096616) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 909830485197799484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846266603) (lf 1062958370958917652) (lf 16846266603) (lf 16846266603))) (node (node (lf 14161240211) (lf 963862690173468712) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 8855446056262632734764) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672078421) (lf 90165322481672) (lf 64327672078421) (lf 64327672078421)) (node (lf 9224480056519836713138) (lf 8560136017098110894116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 270359) (lf 1008923977362178134) (lf 270359) (lf 270359)) (node (lf 106115557187741) (lf 136352327729216) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555816989) (lf 1099008059235991560) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 108863597101106) (lf 2105595) (lf 2105595))) (node (node (lf 88859811120682653817520134) (lf 113259361976336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 131956428636256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 8707754992490189996044) (lf 7852564517) (lf 7852564517)) (node (lf 3506473) (lf 7305739413381651562546) (lf 3506473) (lf 3506473)))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 846774592386596914) (lf 155653)) (node (lf 6715398561535624495238) (lf 8043744265628499492880) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259987013) (lf 6375505928) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 76971720179724) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 3309923) (lf 9002956971651933814852) (lf 11476885643)) (node (lf 103915460010125) (lf 1080956277062271016) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532717199) (lf 891820484734795844) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250187) (lf 1098989367538040852) (lf 16846250187) (lf 16846250187))) (node (node (lf 10182836931262867980292) (lf 819749701120606252) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135801968418983) (lf 954858784151732270) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045637) (lf 11140382728) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272185396) (lf 882795692824231972) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1319067) (lf 1008926174237950042) (lf 1319067) (lf 1319067)) (node (lf 103916332482716) (lf 7896161336625625464904) (lf 103916332482716) (lf 103916332482716)) (node (lf 6510321693) (lf 76971719688204) (lf 6510321693) (lf 6510321693)) (node (lf 2056431) (lf 129754318340146) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335443) (lf 3473729) (lf 7748515317645549535288) (lf 1335443)) (node (lf 10920940896786378440740) (lf 9150341751067296202780) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874249) (lf 891789698409218060) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1062939679260966932) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 3277173) (lf 8707908146763358076998) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 109962437656616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62127843434513) (lf 990907373118521426) (lf 62127843434513) (lf 62127843434513)) (node (lf 131957302001836) (lf 1099005860212703252) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 12282159239) (lf 963877534855512118) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023593) (lf 12885426228) (lf 66524816023593) (lf 66524816023593)) (node (lf 103367511432038939215052822) (lf 13288128520) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130803) (lf 1098968476817162276) (lf 16712130803) (lf 16712130803))) (node (node (lf 6509830173) (lf 85771570872336) (lf 6509830173) (lf 6509830173)) (node (lf 106115557171361) (lf 9150666034429723279432) (lf 106115557171361) (lf 106115557171361)) (node (lf 1843423) (lf 91268860657676) (lf 1843423) (lf 1843423)) (node (lf 17249018049) (lf 127555966140476) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 8560181066288524214332) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 8265006121918684200988) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053962173398212802) (lf 11006369828) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108807751488355205353373736) (lf 15570108436) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11745222795) (lf 109964249595939) (lf 1044950569250914386) (lf 11745222795)) (node (lf 1089973376418857106) (lf 136350717116456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102158438002440724053245970) (lf 1062926485121237000) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695761) (lf 103365099356196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14698127515) (lf 12886237248) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 14362001460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287332425) (lf 103359462211592) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643749955258445950812216) (lf 11140726822) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 319523) (lf 783705503489703952) (lf 319523) (lf 319523)) (node (lf 5704851525) (lf 8855446074954330406990) (lf 5704851525) (lf 5704851525)) (node (lf 942181) (lf 127552744914956) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 13556645962) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740061023700435124228) (lf 3277145) (lf 9003074060844199149628) (lf 9740061023700435124228)) (node (lf 24741897609229) (lf 7379472340983537303592) (lf 24741897609229) (lf 24741897609229)) (node (lf 7315529797) (lf 778320) (lf 7315529797) (lf 7315529797)) (node (lf 9150666052579048063144) (lf 1098981670956531732) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9731948684) (lf 864780749122306076) (lf 9731948684) (lf 9731948684)) (node (lf 33538661720085) (lf 7600959372857044434988) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 129749619998728) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 8707664933691781955620) (lf 7852679219) (lf 7852679219))) (node (node (lf 121506572230797) (lf 1080977171206242382) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026805) (lf 123157785346106) (lf 35738222026805) (lf 35738222026805)) (node (lf 138003542139083) (lf 120952453726216) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 11409227818) (lf 16846315739) (lf 16846315739))) (node (node (lf 774711505958748292) (lf 105562780467216) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217785703672605851654) (lf 8855446079352376918102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 8707709956493916209164) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 14764703832) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 7305793456577180106802) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 8265123208911926280208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120453641) (lf 107758515421192) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 1044912086343942156) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3260777) (lf 1098986069003272260) (lf 1155085)) (node (lf 846771849111306380) (lf 9150404808059149271080) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1071978770998050958) (lf 990899676537126980) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1941613) (lf 129749620490260) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840616371454885892) (lf 11544059948) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 109962840309806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330785989) (lf 1044926379994693640) (lf 121510330785989) (lf 121510330785989)) (node (lf 136905641320661) (lf 9002893903664964468772) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1826977) (lf 1117015863829921888) (lf 1826977) (lf 1826977)) (node (lf 516151) (lf 116561655005256) (lf 516151) (lf 516151)) (node (lf 121510733455517) (lf 6272631652368769122316) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958111) (lf 12348686392) (lf 1958111) (lf 1958111)))) (node (node (node (lf 872488965) (lf 3178821) (lf 9003074058645175894072) (lf 872488965)) (node (lf 128105521160357) (lf 7379472334386467536924) (lf 128105521160357) (lf 128105521160357)) (node (lf 127556839325892) (lf 990868890211549196) (lf 127556839325892) (lf 127556839325892)) (node (lf 9076870068535266164902) (lf 11408850964) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774704907278172292) (lf 3375481) (lf 1062960569982255178) (lf 774704907278172292)) (node (lf 1466419) (lf 8265096200508301541416) (lf 1466419) (lf 1466419)) (node (lf 7584096337) (lf 127550328922200) (lf 7584096337) (lf 7584096337)) (node (lf 7449731119) (lf 6789149506826970382372) (lf 7449731119) (lf 7449731119))) (node (node (lf 1310870) (lf 1116992774085738550) (lf 1310870) (lf 1310870)) (node (lf 12416639145) (lf 1008916274136809524) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 720904) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 1098968476817227812) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319069) (lf 7600815242275805528080) (lf 1319069) (lf 1319069)) (node (lf 1153027620231151776) (lf 8265096221399022469198) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1843297) (lf 8117333081340843999244) (lf 1843297) (lf 1843297)) (node (lf 1157561459784024256) (lf 13153992772) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 8707773033276978577468) (lf 1543577607)) (node (lf 102815948431499) (lf 7896134290838605381660) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634058124478159274122) (lf 945846088077295652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835915977) (lf 97861903990804) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13892968591) (lf 900809545336029200) (lf 1044956066809086040) (lf 13892968591)) (node (lf 64325255864371) (lf 900814488306352172) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605092925651) (lf 93461307097096) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323209296) (lf 11006509092) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14698111115) (lf 963880284506996808) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393267) (lf 15033172020) (lf 138001394393267) (lf 138001394393267)) (node (lf 103972048137830297584173128) (lf 1062952873400696840) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 136905775456441) (lf 127554489745446) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1368227) (lf 927820693310439440) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 136353267253326) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 7305712370893166362636) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 129755928952906) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9740205152083120300038) (lf 3490139) (lf 8560181070686570725444) (lf 9740205152083120300038)) (node (lf 59926403964941) (lf 9150359772062875484200) (lf 59926403964941) (lf 59926403964941)) (node (lf 7315529741) (lf 15570108511) (lf 7315529741) (lf 7315529741)) (node (lf 9150666052578913616040) (lf 107758045659156) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1204243) (lf 92369915904040) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 109962706092076) (lf 1499191) (lf 1499191)) (node (lf 51132995625029) (lf 11006148616) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 828752496758816804) (lf 16443662547) (lf 16443662547))) (node (node (lf 121508719763613) (lf 1008922875703066708) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064504349) (lf 113262583201856) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029675210) (lf 1044950569250865160) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 134151828045866) (lf 16846119099) (lf 16846119099))) (node (node (lf 1026915284114751620) (lf 8265042144118633463824) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113812943986823) (lf 131955757547606) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852597349) (lf 882782498147827724) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 127558113624156) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 7748542335944778924082) (lf 1335429)) (node (lf 57727112241189) (lf 9150593946049359642640) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852101) (lf 120952655151112) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 11006148628) (lf 7047274567) (lf 7047274567))) (node (node (lf 1946296333) (lf 3285391) (lf 8707773038774536716358) (lf 1946296333)) (node (lf 1062952877763625100) (lf 105564391079976) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223439) (lf 945864779774967878) (lf 6510223439) (lf 6510223439)) (node (lf 13429734148749317144620) (lf 1098993765584617492) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5838659591) (lf 117660831105076) (lf 5838659591) (lf 5838659591)) (node (lf 31339772813353) (lf 131953073193006) (lf 31339772813353) (lf 31339772813353)) (node (lf 1098999269653364932) (lf 909820588183601160) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136355885498580) (lf 8707755005684329529380) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1826971) (lf 16107462768) (lf 1826971) (lf 1826971)) (node (lf 1564855) (lf 117661166649416) (lf 1564855) (lf 1564855)) (node (lf 123160135155868) (lf 6936714439023520940044) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658034801) (lf 134152767569976) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 7748515319844572790844) (lf 1409392645)) (node (lf 1044936279962468516) (lf 900805692213329948) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15570903236) (lf 107758515421204) (lf 15570903236) (lf 15570903236)) (node (lf 57731273269289) (lf 12616957972) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1140973575) (lf 3539321) (lf 1098993765584617552) (lf 1140973575)) (node (lf 92487031301390908245950482) (lf 9150548923247225389096) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750363153) (lf 76967156219912) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194287) (lf 8560036937906308562980) (lf 16175194287) (lf 16175194287))) (node (node (lf 1507488) (lf 900827140340645946) (lf 1507488) (lf 1507488)) (node (lf 136902151184553) (lf 1008919572671742004) (lf 136902151184553) (lf 136902151184553)) (node (lf 1108007568553853078) (lf 16375513096) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 9003074047650059616292) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319057) (lf 9150341744470226436112) (lf 1319057) (lf 1319057)) (node (lf 581699) (lf 8265105228598277226574) (lf 581699) (lf 581699)) (node (lf 106390194929471083827036192) (lf 103363488743436) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3219847) (lf 129755526299716) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79187223900077411688054791) (lf 3227987) (lf 1062952873400860732) (lf 79187223900077411688054791)) (node (lf 129205167055019) (lf 8265105201110486532124) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436432397) (lf 11140849702) (lf 5436432397) (lf 5436432397)) (node (lf 132506789388457) (lf 1062947375842476052) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 44531361882121) (lf 981874338628845584) (lf 1099005860212703320) (lf 44531361882121)) (node (lf 29140480991253) (lf 1008900880973856812) (lf 29140480991253) (lf 29140480991253)) (node (lf 133604958691475) (lf 103358119706632) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731837160) (lf 127554355527716) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 33537050976269) (lf 1117002669690388552) (lf 33537050976269) (lf 33537050976269)) (node (lf 102816351084699) (lf 105565330604086) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900407449987481672) (lf 1044942872669356040) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 141303956185273) (lf 8560136018197622521894) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 29140078370853) (lf 1008885487811067920) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026930679425286276) (lf 8265123246295321624660) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 828739302619283468) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 14764703824) (lf 3178773) (lf 3178773)))) (node (node (node (lf 5033271307) (lf 3408225) (lf 7748542345840383574084) (lf 5033271307)) (node (lf 59927477723149) (lf 95668786282536) (lf 59927477723149) (lf 59927477723149)) (node (lf 7315628045) (lf 882806688410271800) (lf 7315628045) (lf 7315628045)) (node (lf 7315742763) (lf 1098986069003108372) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013723795) (lf 900812295390167080) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 9150539918246993887276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 46734814781461) (lf 882795691481792520) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315731) (lf 846766895268331556) (lf 16846315731) (lf 16846315731))) (node (node (lf 990895282853224602) (lf 14228414548) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 35738221912093) (lf 8855446067257749012544) (lf 35738221912093) (lf 35738221912093)) (node (lf 9224371956382669815962) (lf 1044956066809085960) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 101167015591986) (lf 1007727) (lf 1007727))) (node (node (lf 56627600613383) (lf 7896134284241535614992) (lf 56627600613383) (lf 56627600613383)) (node (lf 8486466157489772093634) (lf 9150666044325327929434) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693637) (lf 9002893890470824935436) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 134155988795496) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1098976173398622258) (lf 1597575)) (node (lf 31338833158153) (lf 756690502795198492) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166948361) (lf 738667311078342668) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577798375) (lf 909817289648668692) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 3506545) (lf 1044943972181082182) (lf 95118293049483)) (node (lf 96218744414351) (lf 8043681228427855724584) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434569) (lf 111057050468426) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218402152620) (lf 134148203937812) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1499287) (lf 864791194952532022) (lf 1499287) (lf 1499287)) (node (lf 66524279136297) (lf 1080966172666970164) (lf 66524279136297) (lf 66524279136297)) (node (lf 134155184283844) (lf 11945787400) (lf 134155184283844) (lf 134155184283844)) (node (lf 2023543) (lf 8707773020082839044132) (lf 2023543) (lf 2023543))) (node (node (lf 1564815) (lf 7084252365015470014480) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705601592) (lf 119860189937736) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 794719) (lf 8117306059743079727116) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 12617121852) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 8707746011679214305340) (lf 4630683653)) (node (lf 32438747504683) (lf 7084387479601361141788) (lf 32438747504683) (lf 32438747504683)) (node (lf 7181393995) (lf 6376062996) (lf 7181393995) (lf 7181393995)) (node (lf 108807751488355205487820872) (lf 655380) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5301985295) (lf 3359103) (lf 134148203937872) (lf 5301985295)) (node (lf 133603213598867) (lf 8855446054063609479208) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728595) (lf 891789696731021320) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 765702101975515172) (lf 16040911023) (lf 16040911023))) (node (node (lf 6107389979) (lf 1080966176089964602) (lf 6107389979) (lf 6107389979)) (node (lf 1531963) (lf 1008922871206674484) (lf 1531963) (lf 1531963)) (node (lf 66526426882133) (lf 101160438923272) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077753) (lf 103365233573926) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15100813457) (lf 7600833256674315042832) (lf 15100813457) (lf 15100813457)) (node (lf 1630403) (lf 8265123242996786741326) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 9395896332) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326211) (lf 13288276038) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3408215) (lf 1098981670956761148) (lf 13355901063)) (node (lf 8633913990596238000266) (lf 136349911810076) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7315628107) (lf 13154115652) (lf 7315628107) (lf 7315628107)) (node (lf 136905372803241) (lf 103359462211604) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10035389081661512728584) (lf 9663963152) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64325524332597) (lf 102266124582956) (lf 64325524332597) (lf 64325524332597)) (node (lf 8043744303020015894674) (lf 5368872968) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140753663541480) (lf 801730898994544676) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 85837127537679366701088780) (lf 13422362691) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227824150620029082) (lf 105565599039546) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357961242) (lf 990900775847247880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315186360) (lf 107763548586026) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88255274414891845003001860) (lf 100065222246416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834058006599) (lf 8265123247394833252438) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990891) (lf 7305757406889440149516) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 14093582418) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11476770955) (lf 3514795) (lf 1062957271447371844) (lf 11476770955)) (node (lf 130303739125925) (lf 927833887449972776) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929465358) (lf 945859282216828988) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 945866977925742612) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161436819) (lf 1008898686447255592) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 9150593961442522431532) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133264076821) (lf 90165859352584) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007157) (lf 7305793448880598712356) (lf 2007157) (lf 2007157))) (node (node (lf 270351) (lf 1080981569252753494) (lf 270351) (lf 270351)) (node (lf 103916399599773) (lf 7822347338732888768584) (lf 103916399599773) (lf 103916399599773)) (node (lf 6241869909) (lf 738667307118788620) (lf 6241869909) (lf 6241869909)) (node (lf 2105591) (lf 11946033202) (lf 2105591) (lf 2105591))) (node (node (lf 100617059377319) (lf 7896161305839299887120) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 136355548954736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778560549) (lf 9002902897670079692812) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 7453313365971596410930) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 8117414167024857743410) (lf 90119)) (node (lf 8486322024707362447522) (lf 8265105194513416765456) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 40136939708425) (lf 14965440520) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 1062926485121794060) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624369291) (lf 3342691) (lf 990899676335767620) (lf 13624369291)) (node (lf 130304812884133) (lf 11274715176) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405532684431) (lf 909834883244310596) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250155) (lf 115454224498708) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981046450943836164) (lf 837764099630121004) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 11677368366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51132995510293) (lf 828753594659684360) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434528969722038816768052) (lf 8117450188125295378468) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1319063) (lf 1008926176385433690) (lf 1319063) (lf 1319063)) (node (lf 105565801250972) (lf 8265096218100487585864) (lf 105565801250972) (lf 105565801250972)) (node (lf 6241820701) (lf 1044912086343385100) (lf 6241820701) (lf 6241820701)) (node (lf 2056383) (lf 134152364916786) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597587) (lf 3506497) (lf 7453376419664914595896) (lf 1597587)) (node (lf 101716168335525) (lf 92369446043676) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745161) (lf 909804096918732812) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 1098968476816801812) (lf 16577781959) (lf 16577781959))) (node (node (lf 702640716170477700) (lf 3309941) (lf 9003056051943247773766) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 8265069178910537269288) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223433) (lf 1044950569250971730) (lf 6510223433) (lf 6510223433)) (node (lf 1957999) (lf 1099008059235991572) (lf 1957999) (lf 1957999))) (node (node (lf 14429642887) (lf 1008906383028650038) (lf 14429642887) (lf 14429642887)) (node (lf 106115288719529) (lf 927851479636181044) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804116164807) (lf 13556596744) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 9002956954059747770404) (lf 16712130791) (lf 16712130791))) (node (node (lf 4362346513) (lf 6346436645261274316816) (lf 4362346513) (lf 4362346513)) (node (lf 141300197728441) (lf 131954818023496) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827035) (lf 747674509326467084) (lf 1827035) (lf 1827035)) (node (lf 17248952545) (lf 129754989428796) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 107763146522757) (lf 3440975) (lf 909830484191166524) (lf 107763146522757)) (node (lf 102816082665643) (lf 105563585773596) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982089117834) (lf 11006631972) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803303) (lf 15838576660) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892706443) (lf 756694357259911184) (lf 1098993765584666706) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 819749693805723692) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020455122562727954) (lf 1098955282677071880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323242088) (lf 107763145932836) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12550627475) (lf 13087801408) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 1008926169741606964) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526963769429) (lf 103359999082504) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955258445145505848) (lf 115459861659686) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 352291) (lf 95667175669776) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 123159127523406) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 129751768203276) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 13556711498) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9740205138888510980100) (lf 3342681) (lf 7453376426261984362564) (lf 9740205138888510980100)) (node (lf 59926403964965) (lf 7600833269868454576168) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436383245) (lf 14093639762) (lf 5436383245) (lf 5436383245)) (node (lf 8855486620552901755048) (lf 891820483057057812) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 87970662170764) (lf 10940022812) (lf 87970662170764) (lf 87970662170764)) (node (lf 64325524299813) (lf 7896107278036934131756) (lf 64325524299813) (lf 64325524299813)) (node (lf 48933972369477) (lf 134148203380744) (lf 48933972369477) (lf 48933972369477)) (node (lf 7718199347) (lf 9002812838871671652388) (lf 7718199347) (lf 7718199347))) (node (node (lf 121508719730843) (lf 13825761358) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738222026797) (lf 136351925076026) (lf 35738222026797) (lf 35738222026797)) (node (lf 121510733373595) (lf 127550328799240) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 120957688315946) (lf 16846315707) (lf 16846315707))) (node (node (lf 1026915284316102818) (lf 7600959357463881646096) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 98531217821732469624815622) (lf 9150593984532266614870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 9002857861673805905932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 15570108504) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3326259) (lf 7748515314347014651954) (lf 1106053)) (node (lf 1384489) (lf 8855419019271705673744) (lf 1384489) (lf 1384489)) (node (lf 57730333745223) (lf 108858027065352) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547813) (lf 8560280119092047478796) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559947) (lf 3309929) (lf 9003002007648207601732) (lf 15944059559947)) (node (lf 1062952877763674276) (lf 7379535391378320605224) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1071978770998018190) (lf 1044942872669577284) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584194667) (lf 134148203872276) (lf 7584194667) (lf 7584194667))) (node (node (lf 10182981059645553156100) (lf 11678277678) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076653868811560468630) (lf 116559910174766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206611) (lf 11408850952) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641205973) (lf 7453376408669798318116) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269911) (lf 1117015865977405536) (lf 1269911) (lf 1269911)) (node (lf 516143) (lf 8265105225299742343240) (lf 516143) (lf 516143)) (node (lf 123709890928797) (lf 90169349013516) (lf 123709890928797) (lf 123709890928797)) (node (lf 1958079) (lf 12348751928) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409359877) (lf 3195205) (lf 7305793462074738245692) (lf 1409359877)) (node (lf 101166412513444) (lf 94568469331996) (lf 101166412513444) (lf 101166412513444)) (node (lf 13490503876) (lf 1044912086343999500) (lf 13490503876) (lf 13490503876)) (node (lf 1908841) (lf 1062942977795899412) (lf 1908841) (lf 1908841))) (node (node (lf 774704907479523460) (lf 3424633) (lf 8707809069770579001418) (lf 774704907479523460)) (node (lf 32439284441139) (lf 9150539916047970631720) (lf 32439284441139) (lf 32439284441139)) (node (lf 6510223377) (lf 129749620613208) (lf 6510223377) (lf 6510223377)) (node (lf 16175194347) (lf 6936723459416915230756) (lf 16175194347) (lf 16175194347))) (node (node (lf 12349341846) (lf 12215148598) (lf 12349341846) (lf 12349341846)) (node (lf 136901614297257) (lf 1080973869248479284) (lf 136901614297257) (lf 136901614297257)) (node (lf 1108007568553951430) (lf 14764703752) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 8707854084876131860516) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805813393) (lf 7895963147455695224848) (lf 10805813393) (lf 10805813393)) (node (lf 1153027620231119008) (lf 9150539936938691559502) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 53332555800657) (lf 9002776796880513089548) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162371) (lf 13154058308) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 103359999246396) (lf 2617319431)) (node (lf 129205167038635) (lf 8043735265026314502172) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436432453) (lf 90166329540644) (lf 5436432453) (lf 5436432453)) (node (lf 128108608430249) (lf 945853783786012692) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7600842263877932630150) (lf 927831143100301328) (lf 1062970465587003480) (lf 7600842263877932630150)) (node (lf 33538661834789) (lf 927836086473228332) (lf 33538661834789) (lf 33538661834789)) (node (lf 118211795902611) (lf 163848) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132188991568) (lf 115459727441956) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14698373275) (lf 981894683016511560) (lf 14698373275) (lf 14698373275)) (node (lf 103916399583387) (lf 16107044916) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691792317210438565960) (lf 891820483057057800) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141303956283625) (lf 129753513033766) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1400995) (lf 954842291477315600) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 8265105231896812109908) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990885) (lf 7748434228663000907788) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 134153975529546) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205152083120300036) (lf 3539291) (lf 8707755023276515573828) (lf 9740205152083120300036)) (node (lf 33538124849165) (lf 94569274638376) (lf 33538124849165) (lf 33538124849165)) (node (lf 7315628101) (lf 15838576735) (lf 7315628101) (lf 7315628101)) (node (lf 1925227) (lf 990899676335603732) (lf 1925227) (lf 1925227))) (node (node (lf 3422724115) (lf 819747502097350696) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 8265069181109560524844) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045651) (lf 801730896981164040) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 8560118002699601379364) (lf 16443662515) (lf 16443662515))) (node (node (lf 121508719730829) (lf 1008922877850550356) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064438813) (lf 116561118134336) (lf 33539064438813) (lf 33539064438813)) (node (lf 8191345281055680184474) (lf 120952453791752) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1130536563082215610) (lf 8117414162626811232298) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1368103) (lf 8855337954478412857360) (lf 1368103) (lf 1368103)) (node (lf 127008023060679) (lf 8855446081551400173658) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 7748515293456293724172) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 129757136912476) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 990889780731052082) (lf 1597573)) (node (lf 31338833174537) (lf 123154966773776) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 127550328922120) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 801730896981164052) (lf 7047274535) (lf 7047274535))) (node (node (lf 3020038157) (lf 3375473) (lf 9002920943954426413126) (lf 3020038157)) (node (lf 1433647) (lf 7600959370658021179432) (lf 1433647) (lf 1433647)) (node (lf 7583965263) (lf 108858027212870) (lf 7583965263) (lf 7583965263)) (node (lf 132507057873069) (lf 120952453791764) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5838921751) (lf 123158389325876) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 12214255668) (lf 66524279136309) (lf 66524279136309)) (node (lf 120960574963908) (lf 990885382684229640) (lf 120960574963908) (lf 120960574963908)) (node (lf 1117027414004498644) (lf 7748542328248197529636) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1237135) (lf 16644333688) (lf 1237135) (lf 1237135)) (node (lf 1564847) (lf 8265123239698251857992) (lf 1564847) (lf 1564847)) (node (lf 121510666338460) (lf 7305649320498383061004) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658034785) (lf 107764756545596) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 882808886963765308) (lf 2483134469)) (node (lf 127555698237606) (lf 1008892084880834588) (lf 127555698237606) (lf 127555698237606)) (node (lf 1663051) (lf 108858027065364) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 13153894420) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3154255887) (lf 3187075) (lf 120952453791824) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 117659019165736) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843385361) (lf 738667307118723080) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943823) (lf 8707610890496253411364) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946378251) (lf 927843788759089210) (lf 1946378251) (lf 1946378251)) (node (lf 16711688377) (lf 1080977167783411764) (lf 16711688377) (lf 16711688377)) (node (lf 9076798001593970114710) (lf 846774590507466760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 93469628776486) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1581217) (lf 92368640737296) (lf 1581217) (lf 1581217)) (node (lf 614467) (lf 8855401038958056620110) (lf 614467) (lf 614467)) (node (lf 141302345474209) (lf 107761535320076) (lf 141302345474209) (lf 141302345474209)) (node (lf 3285391) (lf 134153572876356) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 1098981670956695612) (lf 11208351879)) (node (lf 6862972516324592599178) (lf 8265123215508996046876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6241738821) (lf 882796792805621798) (lf 6241738821) (lf 6241738821)) (node (lf 136904835899593) (lf 1098976173398310932) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 82209907356971112272592904) (lf 1008895936393117712) (lf 9003074085033454960744) (lf 82209907356971112272592904)) (node (lf 64324987412517) (lf 11543150636) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605361377491) (lf 107756703088648) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837160) (lf 129753378816036) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 51129237020685) (lf 1117002671837872200) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001260109979) (lf 109963377180726) (lf 138001260109979) (lf 138001260109979)) (node (lf 1794139) (lf 108857020432392) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 1044926379995037734) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88253503491431971867082756) (lf 1080943082922737680) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670170696942895236) (lf 9150593983432754987092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 7748461250260765179916) (lf 1990887) (lf 1990887)) (node (lf 3195157) (lf 15570108496) (lf 3195157) (lf 3195157)))) (node (node (node (lf 5033517067) (lf 3440993) (lf 8707773037675025088580) (lf 5033517067)) (node (lf 11068532865973856010252) (lf 819747494782468136) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1695823) (lf 101161445818424) (lf 1695823) (lf 1695823)) (node (lf 7181262891) (lf 909835981346619412) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161207443) (lf 900827139132686376) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 8265105209906579554348) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158293) (lf 891802890870751240) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315699) (lf 846766895805202468) (lf 16846315699) (lf 16846315699))) (node (node (lf 990895282651873420) (lf 14228676692) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 33538661785629) (lf 123158187999296) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810525) (lf 1062977062656868360) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 103366038880306) (lf 974959) (lf 974959))) (node (node (lf 56628540203047) (lf 8043708236831480463376) (lf 56628540203047) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 131956025983066) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315693605) (lf 7453376395475658784780) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 134156257230956) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 9003056040948131495986) (lf 1204363)) (node (lf 57728185999397) (lf 7379454319987958022172) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 9395757068) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 90165322481684) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 3539313) (lf 945864779305205830) (lf 95117487743109)) (node (lf 131403384971431) (lf 8265042157312772997160) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523123217) (lf 1044946171204460618) (lf 44535523123217) (lf 44535523123217)) (node (lf 1080994218402152620) (lf 1062970465587003412) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1761431) (lf 900819991971561526) (lf 1761431) (lf 1761431)) (node (lf 35737953542185) (lf 12482723892) (lf 35737953542185) (lf 35737953542185)) (node (lf 1761367) (lf 12348489736) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 90165859713060) (lf 8121147479) (lf 8121147479))) (node (node (lf 8191210140627507527822) (lf 7379400270195359711248) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 96718788228421268288241696) (lf 8855446071655795523656) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778331) (lf 8707601870102859120652) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 115461338054716) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 9002893916859104002108) (lf 4630814725)) (node (lf 90068884532267570048622626) (lf 8855274910680699322396) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 99740291233317385788735498) (lf 120952655151124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807456308923179341512744) (lf 14093533204) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956871) (lf 3383707) (lf 1062970465587003472) (lf 9731956871)) (node (lf 837769598262853778) (lf 9150593959243499175976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 50033618231379) (lf 909804095508938760) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 8117333094534983532580) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537361555) (lf 12483584058) (lf 10537361555) (lf 10537361555)) (node (lf 33539064487979) (lf 1080980466318344244) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332287348809) (lf 1044936275599491080) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528305946681) (lf 107763280150566) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15101075617) (lf 8264916043329066860560) (lf 15101075617) (lf 15101075617)) (node (lf 1663171) (lf 8855419053356566134862) (lf 1663171) (lf 1663171)) (node (lf 1153045214564941984) (lf 115458116829196) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3350935) (lf 127556637229126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3424599) (lf 8560280145480326545468) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 774711498374479912) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6241738765) (lf 13556768842) (lf 6241738765) (lf 6241738765)) (node (lf 132506789159081) (lf 103359999082516) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10035389081661512712200) (lf 10939924496) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339638464533) (lf 7379562415175108132908) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 5905743880) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753663525096) (lf 7748434241857140441124) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 85837127663781805736280084) (lf 13423370312) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 109963645616186) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 104576584825608357357895706) (lf 1044943972181000200) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410180968632) (lf 108863060230186) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88255274414894044026257412) (lf 102264245534736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687883271) (lf 8855419057754612645974) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925315) (lf 846753701128798220) (lf 1925315) (lf 1925315)) (node (lf 3391773) (lf 127557442535506) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624254603) (lf 3162467) (lf 945863679793578052) (lf 13624254603)) (node (lf 103915460059277) (lf 954855485616848936) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929432590) (lf 103360469073980) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 111056580591636) (lf 15906726059) (lf 15906726059))) (node (node (lf 945853788618670227) (lf 1080956280485314600) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101717107859607) (lf 131952938975276) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610181) (lf 990882084149297160) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306044981) (lf 7453367401470543560740) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 221199) (lf 1117010366271782998) (lf 221199) (lf 221199)) (node (lf 106115557073053) (lf 8043708267617806041160) (lf 106115557073053) (lf 106115557073053)) (node (lf 6241869853) (lf 9395404812) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 11946098738) (lf 2105583) (lf 2105583))) (node (node (lf 127005338443943) (lf 8265096187314162008080) (lf 127005338443943) (lf 127005338443943)) (node (lf 1646665) (lf 107764958093380) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 909804095912099852) (lf 15906709733) (lf 15906709733)) (node (lf 3244331) (lf 7748461271151486107698) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155655) (lf 3162419) (lf 8707709977384637136946) (lf 155655)) (node (lf 8486285992611741450374) (lf 9150548910053085855760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852103) (lf 90166329114632) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 1098955282677628940) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3178857) (lf 1044942872669519940) (lf 13624500363)) (node (lf 130303739076749) (lf 7084369471799921393704) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978770998051014) (lf 945863680263340100) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15772246187) (lf 5906235412) (lf 15772246187) (lf 15772246187))) (node (node (lf 10182981059645553156114) (lf 927836092177694764) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9076653869361651925158) (lf 105564793733166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045589) (lf 846767993437601800) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724904574675183108148) (lf 8560172045895129923620) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1319055) (lf 14631067738) (lf 1319055) (lf 1319055)) (node (lf 532543) (lf 8855392028460266979400) (lf 532543) (lf 532543)) (node (lf 123709890978005) (lf 1098955282677137420) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023663) (lf 103366441533496) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 7748542339243313807416) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 774704901304713244) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 945832893937762316) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 11140382740) (lf 16577781927) (lf 16577781927))) (node (node (lf 774698310208405636) (lf 3342709) (lf 111056580640842) (lf 774698310208405636)) (node (lf 1071961176664227982) (lf 113260972589096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965257) (lf 1062964968028889170) (lf 7583965257) (lf 7583965257)) (node (lf 7584211023) (lf 6272640672762163413028) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429905047) (lf 1008913531129298998) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 954873077803057204) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 655368) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 1044925280483475492) (lf 16712130775) (lf 16712130775))) (node (node (lf 6509830161) (lf 756683905725431824) (lf 6509830161) (lf 6509830161)) (node (lf 869299194305118368) (lf 136352864600136) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1827031) (lf 9002758782482003574796) (lf 1827031) (lf 1827031)) (node (lf 17248952513) (lf 134153036005436) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1105927) (lf 3457359) (lf 7748542341442337062972) (lf 1105927)) (node (lf 96218878664843) (lf 7822320292945868685340) (lf 96218878664843) (lf 96218878664843)) (node (lf 1053955576127045770) (lf 882795693293994020) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789404873) (lf 16375513108) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745222791) (lf 819744752043212816) (lf 9003002015344788996178) (lf 11745222791)) (node (lf 31339638579237) (lf 837764092583641132) (lf 31339638579237) (lf 31339638579237)) (node (lf 102158438020456222074355730) (lf 90162369560584) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577312605488510992464) (lf 108862657576996) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14698111123) (lf 954873077803057187) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 14630469684) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426865737) (lf 990895278289027080) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775554793) (lf 11140792358) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 417827) (lf 837748699420852240) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 9150666037728258162766) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 134149814779916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 120959835799626) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605864921497911300) (lf 3359067) (lf 891820483728162884) (lf 79791760605864921497911300)) (node (lf 33538124898317) (lf 7895981175048344272936) (lf 33538124898317) (lf 33538124898317)) (node (lf 7315628113) (lf 778328) (lf 7315628113) (lf 7315628113)) (node (lf 9150634525732254580904) (lf 909834881834975252) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10738606222) (lf 13087506460) (lf 10738606222) (lf 10738606222)) (node (lf 64325524299797) (lf 8265042159511796252716) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327403610195) (lf 747687700647411720) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577896691) (lf 6936804524210208047140) (lf 16577896691) (lf 16577896691))) (node (node (lf 103914654638221) (lf 963886881576763476) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026781) (lf 7822320312737077985344) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003407855819) (lf 134148203872264) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 127554758180906) (lf 16846250203) (lf 16846250203))) (node (node (lf 8412490009117514285188) (lf 7822320286348798918672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 118211393167559) (lf 123159664394326) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876069) (lf 7305793435686459179020) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 15838576728) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 7453376416366379712562) (lf 1138821)) (node (lf 31338833174565) (lf 119856431841296) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964745) (lf 115455096930312) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 9003056020057410568204) (lf 15369543845) (lf 15369543845))) (node (node (lf 1946263563) (lf 3342697) (lf 8707908145663846449220) (lf 1946263563)) (node (lf 1062944631225090188) (lf 7379562412976084877352) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092016033906830) (lf 1062957271447494724) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194661) (lf 115454627168276) (lf 7584194661) (lf 7584194661))) (node (node (lf 1237015) (lf 105564055535668) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 8265105211006091182126) (lf 1515577) (lf 1515577)) (node (lf 134704470319301) (lf 801734195516096520) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117027414004498644) (lf 891802892078989348) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1269903) (lf 15033720928) (lf 1269903) (lf 1269903)) (node (lf 1581247) (lf 8855401035659521736776) (lf 1581247) (lf 1581247)) (node (lf 123160135155924) (lf 6567779557548658819084) (lf 123160135155924) (lf 123160135155924)) (node (lf 9445859000902036996286) (lf 127555697705016) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 7453367414664683094076) (lf 2483101701)) (node (lf 1044936279962468516) (lf 837755296490618908) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 127556839325892) (lf 1062926485121916940) (lf 127556839325892) (lf 127556839325892)) (node (lf 66527500755017) (lf 11945787412) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1171471) (lf 3449251) (lf 990902974870650954) (lf 1171471)) (node (lf 30240126951443) (lf 116559507521576) (lf 30240126951443) (lf 30240126951443)) (node (lf 7583965201) (lf 1044956066809110620) (lf 7583965201) (lf 7583965201)) (node (lf 16175194343) (lf 7453232293481722200100) (lf 16175194343) (lf 16175194343))) (node (node (lf 1507478) (lf 13087719478) (lf 1507478) (lf 1507478)) (node (lf 16711622839) (lf 13422362676) (lf 16711622839) (lf 16711622839)) (node (lf 999917328870719638) (lf 15570108424) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 8707908128071660404772) (lf 16577781975) (lf 16577781975))) (node (node (lf 12953329821) (lf 8264898028930557345808) (lf 12953329821) (lf 12953329821)) (node (lf 1597507) (lf 116562057658446) (lf 1597507) (lf 1597507)) (node (lf 106390194929471084095537184) (lf 97865930522636) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3187075) (lf 120959433146436) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3162451) (lf 990895278289190972) (lf 4764803079)) (node (lf 129204227498123) (lf 8265096193911231774748) (lf 129204227498123) (lf 129204227498123)) (node (lf 6241787979) (lf 990882084351082532) (lf 6241787979) (lf 6241787979)) (node (lf 136905372803301) (lf 97862440861716) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187857) (lf 954870333050617872) (lf 1098999263142838360) (lf 1187857)) (node (lf 33538661834773) (lf 954857684640104492) (lf 33538661834773) (lf 33538661834773)) (node (lf 133605361361107) (lf 97859890479112) (lf 133605361361107) (lf 133605361361107)) (node (lf 132507192107241) (lf 11006574628) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1286173) (lf 1008916278633300040) (lf 1286173) (lf 1286173)) (node (lf 138001394393259) (lf 16643981364) (lf 138001394393259) (lf 138001394393259)) (node (lf 12691900407449987498068) (lf 107757508788232) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 141303956283577) (lf 134151559610406) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1466531) (lf 963849490866274320) (lf 1466531) (lf 1466531)) (node (lf 1026937276696404162) (lf 9150548947436481200212) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1876163) (lf 9002812825677532119052) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 14093533264) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1138699) (lf 3318163) (lf 9002902928456405270596) (lf 1138699)) (node (lf 59927477723173) (lf 783718697629237288) (lf 59927477723173) (lf 59927477723173)) (node (lf 6241689613) (lf 16375513183) (lf 6241689613) (lf 6241689613)) (node (lf 8255283307) (lf 1044942872669356052) (lf 8255283307) (lf 8255283307))) (node (node (lf 5570207763) (lf 837761900606865448) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 7896161321232462676012) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995624981) (lf 828752495148040200) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 8707691955289546227748) (lf 16577880275) (lf 16577880275))) (node (node (lf 846764701413228684) (lf 1080980471888609364) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738221977645) (lf 117660629778496) (lf 35738221977645) (lf 35738221977645)) (node (lf 9224371956933029675162) (lf 127550328864776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 990885382684540970) (lf 1056891) (lf 1056891))) (node (node (lf 30239724216359) (lf 109960827043856) (lf 30239724216359) (lf 30239724216359)) (node (lf 118210990497927) (lf 9150593986731289870426) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 882782498684698636) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 134155183489116) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1098976173398556722) (lf 1138823)) (node (lf 57728185999399) (lf 131951059927056) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 129749620613128) (lf 44535120437257) (lf 44535120437257)) (node (lf 6912794663) (lf 882795691481792532) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020136461) (lf 3457393) (lf 108857557385286) (lf 3020136461)) (node (lf 11142328850567594852366) (lf 7822320299542938452008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436465169) (lf 990900776048754758) (lf 5436465169) (lf 5436465169)) (node (lf 132507057823917) (lf 127550328864788) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237139) (lf 1335348) (lf 1237139) (lf 1237139)) (node (lf 35737953558569) (lf 864793387331960884) (lf 35737953558569) (lf 35737953558569)) (node (lf 134155184283858) (lf 1044928579017981960) (lf 134155184283858) (lf 134155184283858)) (node (lf 134706416615636) (lf 909817290588504100) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1564823) (lf 16644595832) (lf 1564823) (lf 1564823)) (node (lf 1581121) (lf 8855419050058031251528) (lf 1581121) (lf 1581121)) (node (lf 123160135106716) (lf 7748371178268217606156) (lf 123160135106716) (lf 123160135106716)) (node (lf 8658034753) (lf 108864268189756) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 8117450201319434911804) (lf 4630618117)) (node (lf 127555698237604) (lf 1080949679992504348) (lf 127555698237604) (lf 127555698237604)) (node (lf 6107553867) (lf 111057050353684) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642281) (lf 13288128532) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301739535) (lf 3219847) (lf 127550328864848) (lf 5301739535)) (node (lf 102816619585683) (lf 8265123222106065813544) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192721) (lf 9395339272) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040943791) (lf 93469494558756) (lf 16040943791) (lf 16040943791))) (node (node (lf 3959660571) (lf 1008908582051905594) (lf 3959660571) (lf 3959660571)) (node (lf 16711622825) (lf 13825065012) (lf 16711622825) (lf 16711622825)) (node (lf 53332287348821) (lf 1062947375842476040) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 97867675353126) (lf 2039929) (lf 2039929))) (node (node (lf 1843361) (lf 774698304234946576) (lf 1843361) (lf 1843361)) (node (lf 680003) (lf 9150548944137946316878) (lf 680003) (lf 680003)) (node (lf 140752589668572) (lf 108861046964236) (lf 140752589668572) (lf 140752589668572)) (node (lf 3293443) (lf 13288210502) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 9002956967253887303740) (lf 13355835527)) (node (lf 8633913991695816810658) (lf 119857237147676) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7315480645) (lf 1062940778773078054) (lf 7315480645) (lf 7315480645)) (node (lf 128108474212521) (lf 1062950674377408532) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10035389073414974177288) (lf 1080953530431176720) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987412501) (lf 7084369473998944649260) (lf 64324987412501) (lf 64324987412501)) (node (lf 133605361344659) (lf 108856348934152) (lf 133605361344659) (lf 133605361344659)) (node (lf 132507124990184) (lf 134151425392676) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 51131384569877) (lf 13422362659) (lf 51131384569877) (lf 51131384569877)) (node (lf 7010609527555859234970) (lf 8265105215404137693238) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 51133398278219) (lf 945864778902454280) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284664) (lf 9003074048749571244070) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88255274414894044227608610) (lf 9664102416) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026937276495052932) (lf 123159530176596) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892547) (lf 9002839847275296391180) (lf 1892547) (lf 1892547)) (node (lf 3277077) (lf 15838576720) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597722763) (lf 3473761) (lf 107758045757508) (lf 9597722763)) (node (lf 103915460059301) (lf 864783491727261736) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523139655) (lf 1044936275599810616) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040960235) (lf 1044943972181000212) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013756563) (lf 954870334661230632) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 9150548925446248644652) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133264076869) (lf 909817289648668680) (lf 51133264076869) (lf 51133264076869)) (node (lf 16309182643) (lf 8117414159328276348964) (lf 16309182643) (lf 16309182643))) (node (node (lf 990895282853224588) (lf 1008923975214694486) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 106115557187757) (lf 131954281152576) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510321755) (lf 1099005860212703240) (lf 6510321755) (lf 6510321755)) (node (lf 115457138689183988937637950) (lf 107764085456946) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 56628003266567) (lf 8265069165716397735952) (lf 56628003266567) (lf 56628003266567)) (node (lf 8486430125394151096454) (lf 9150666047623862812768) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 8560181039900245147660) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 7231952437086679138354) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335435) (lf 3408193) (lf 9003074055346641010738) (lf 1335435)) (node (lf 57727112224777) (lf 7895963154052764991516) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333810761) (lf 801717705861644300) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257831) (lf 90165859352596) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293082253) (lf 3178869) (lf 8560235114981610897478) (lf 95118293082253)) (node (lf 131403384971407) (lf 8855337967672552390696) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192783) (lf 1062960569982378058) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957302050988) (lf 1098999263142838292) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 12282159251) (lf 900827140072210486) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023605) (lf 900825483422728244) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106587207) (lf 12616957960) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 990882084149657636) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214830097) (lf 8264843985735028801552) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705601568) (lf 9150593976835685220424) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 778327) (lf 9002749775282748817420) (lf 778327) (lf 778327)) (node (lf 17249018097) (lf 12617187388) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 7453376421863937851452) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 102265050841116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 127550328922132) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807751456828358694338600) (lf 720916) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11745239183) (lf 3506559) (lf 1098999263142838352) (lf 11745239183)) (node (lf 1089973376620322978) (lf 123156577386536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102158438020456222141603906) (lf 990868890009567240) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8855513644349823500462) (lf 97867541135396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537361547) (lf 1008911880586788928) (lf 10537361547) (lf 10537361547)) (node (lf 32439015923739) (lf 14227767348) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769431) (lf 882808885621522440) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 108862791794726) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1335331) (lf 8855211853688846254096) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 9150566958536455831630) (lf 1728707) (lf 1728707)) (node (lf 140752589668512) (lf 9395961868) (lf 140752589668512) (lf 140752589668512)) (node (lf 3408135) (lf 129755660517446) (lf 3408135) (lf 3408135)))) (node (node (node (lf 891803995751956615) (lf 3178841) (lf 8707854098070271393852) (lf 891803995751956615)) (node (lf 1417261) (lf 6715389554328785485864) (lf 1417261) (lf 1417261)) (node (lf 7315480589) (lf 655423) (lf 7315480589) (lf 7315480589)) (node (lf 136904835670185) (lf 990895278289027092) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 87970662170764) (lf 756694358065217564) (lf 87970662170764) (lf 87970662170764)) (node (lf 64325255864357) (lf 9150449846254446313516) (lf 64325255864357) (lf 64325255864357)) (node (lf 8929206032956583854226) (lf 120952453234696) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255348851) (lf 801730899531415588) (lf 8255348851) (lf 8255348851))) (node (node (lf 85837127663781805736280076) (lf 981897979403911246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227823600260169882) (lf 113262180548666) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439179) (lf 1062958370958917640) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332411) (lf 111062083518506) (lf 8255332411) (lf 8255332411))) (node (node (lf 95119098552453) (lf 8265006115321614434320) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821735768226848834) (lf 9150566962934502342742) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925283) (lf 7748479264659274694668) (lf 1925283) (lf 1925283)) (node (lf 3473693) (lf 129756465823826) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11476787339) (lf 3228003) (lf 8117513256112264724548) (lf 11476787339)) (node (lf 130304812884139) (lf 963862685005807656) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532717255) (lf 990896933999181884) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943819) (lf 990902974870536212) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004465157) (lf 1116985077504344104) (lf 29139004465157) (lf 29139004465157)) (node (lf 135802102669479) (lf 136350985551916) (lf 135802102669479) (lf 135802102669479)) (node (lf 48933972254741) (lf 1044925280483049480) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528305913909) (lf 882795692287361060) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 188431) (lf 1117010368419266646) (lf 188431) (lf 188431)) (node (lf 105565801365676) (lf 8265069196502723313736) (lf 105565801365676) (lf 105565801365676)) (node (lf 6510321749) (lf 891789696731086860) (lf 6510321749) (lf 6510321749)) (node (lf 2105535) (lf 120958225186866) (lf 2105535) (lf 2105535))) (node (node (lf 100617059360903) (lf 9150539902853831098384) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 129755190755423) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443580645) (lf 7748542315054057996300) (lf 16443580645) (lf 16443580645)) (node (lf 3309867) (lf 7231970451485188653106) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p30277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf5a8ffc05d085d47f602e862907f5030e06380c3004d0f161d883c4a3f70e4c394811b061116be2cd879d0b5d439e7208fa102a6370283ec14921cd39ae73584e70a0213f47344e6ba0fa13d42788e6aa0fb3a3c284907c89bb0efc26e51e7823a479a83fc4f520fd1f8e41487e2a3f304ec3b084bd0ab516ce2cd85b2a3ef151429d8ab0a3eb187c33351f38d5e1ab42f243058726046c18251f190ea22b645788ac997332e48f8815702b232ca8f8ccdf02a632fa8f7c61f0cc532e66698cb902aa351a8cfc60f233d422e739908b09d2420a846ce9f211a13cc86351ed876200ec08491a10789137637b84dca3d70efc1dc8518a3d304fc04d816ea3cf169c39783ed0a65415e731905709e640f28f2cfb51c8e13cc7f044dd81f613728f1c3bd0d0e1792056c03f050e02b21adc39106b5200640d8800a3c3010c1eb51df8c4e188c3c751dd848a0d62159c1c7056509ce1398d8ca3b70efc26e51d98c26013c31f91d780d2475644687c590de1f12185c11b0615474e0e5861f04090a6605a8298a3a3171c0fc87bd11090d761c8835ca39f1a1c043825a854f0e5415351cd871e06bc1d351cb8546472635d86b70bc9471e0e28071048116fe3d285bea10f471c843841120d1471e20e840521410eb63d483aca38b10742f683c4a38734740698db0a3831e043bc875aa37f11c47a651bd9e7a08647d851bb823a14c28dcc3910dd21bb41af51b78306063409551b587221ba43768358a367071403a8240a363072414181ea906721bc4194131831a04c28d7c60f008607a28d6c60d0e2146ae077803905d213d48949132a35321bc3ec51a7807e078a8d2c1cf023203cc10485d5058107ae01f81eaa347181438851a1906a1f6e40d87daa33f010c056519d8ba617543b64a8b8c522a2a8cdc10102b9122e2d180c1091546663d481bd0755465e3549195871a02d414b51938b361e6425b85b0837306e41d551458be200bc8a251918ff61faa8c7c6e30a0203b408482b3231b03a43e9507b837641ea8c3c7a9230d462e3a587530f1d46262808108900f01d411f40e9916a201a071c0e9030e038a8c3c5a3037a16fa8c2c1b3230703040705091a30617e42fa9090a3073c242f88f0a82673b141088f3c825f04bc0c28132a30303ec27042f387160bca8bfc7c31059457e1c3915ea2fb0eec02b80cb07f545ee17b8a8aa2f341dc23690b49c0741dc2388e02a2ef01f42225175903a201645e8804a2e7384c1088e2682b7166c2d8815b10e721cc3eec8b90fb942ae08e8130a0f702fc07350719d963d0c1088d2683cf19fc35f40ad8392079a054c0a9001e02b2103c1cb040d381603e84469517072c5454dfd9fae115c7e14deb9bfa41ec6f590709bfb37f422c84571c0937f685584711bf945c61c783aca2df06e40744deb88be115c6f5516d8d521b2a88bc5a90196445a8b5c07d089145a63b184cf0add459e34185e4a2cb17f433d869ca2c7166c0d4915f0b624586412887990f621e28afc1a9074145761c581ef0d520a640bf82f4a2b7046c0da8327026145663b0813b0685455e1c887690d5a1e3a2ddc5a30b1a16ea8aac5a507221dac3c751538dee03ec16041778dce1794392871482eb05d40c18176a2a30b5c28480ed0215453e2f781daa29b185c02883e4a29706cc09851498fda1f0e45b87c2a28f1acc36c514583820b9413781dca287053c2ca475d829e15542ca47598eba1dec3ac5141843e076289fc5070e0d44f60e0803504e207723ebc1ab02591ed641887b50fae0412448c8a9112144ee1728706a27303bc08451378da21b3c3c7513589ea03bc08551338bf20ba40ee51318e66049c298512f821644b63f7912b91261f5a894c7ef0f6a1f5c084474d8e8e1d343c7512780820f4a892c6b10db1448e35982a6a2431d1440788bd1155447e30181e4a23b01ec051511b8b4616fa3dcc3bd0f711b7630f822905fa016410446d78dae1df436e47b98d0e021c22347b38bd61f0c3e287b30f72228444687050b8a18fa88cc76906b1444640388b5113d03460689110a22f1af42455115872a0a92889c45b1da144460168e3a906f3ebc22d8fa88fef16a424547bd8f7a1fda3d7c7af106d443e0e481e88ff722d43fd510d88b63eba885c11d033921563da8854a213184c1f148898f662222883c7391b8d441630790fe8feb22dc3fa51039b660a146e242a1872a0a82880c8090ffb22a43fe50ff839207aa87ec6150c7d43ee43b87cd91321f32351c121024a009a34fc6a30b961a7a091c123023e009a87cc119022e009a1d5c38f07552d4605a80da95231b642fe86da95170174104471986f206bc1d5439f870e0e7a389c7190b9a1c4a543ca87063e0c4418e8a8a950f2a1c5a8831315212a1e18a8321150d43de6d482711ed143d66c68ed504d63ada879c2711b8d27fe4ff89fd0a7e27ea878c1ab21df046c09850ed827e050c22450eb8806107420c8d5883b307040ec50e98396175415c820aa1cf1dfc3bc824b06b943963bf877902820d6a871cec305aa3dd2870cfa50d863e8a4fbd0e1092227b65ce84ad13d9124625284a9092227da870c4a7095612545bf50df80aa01640ce50dd8656046c09750db80820f5a6bdd0db21ba00ac0178d7aa1bb436c66380351965436e0168033007232d286cc26904de3ada86bc1a90739) (ReplayFast.packedGroup 6 0xcc40975243a4861b2294ec4c923754a6e02083d0a5330c3c097529783b64a563f98834a52720143e4455d8ec210dc2ae52918f4e49ea947c76b0ae549ee0da927aa51b1a5c2f24129830e0654094528b8366037a944c4b724a90c2608d8308a49f1a9c92752878b9a0b02942c0b525070e7c92d80d8a5031d940a282bb06bd49fe1229114a4fb2274364527b866245c293cc13b0ab949de12e828ea277061c89d527587d21792939c0c101cd49c630f8206a4df181c1e7526d8f4a4802935c60903c949a60a18570a4cf1a9c23d52658c520fe2070c18f01c121ce0d18872a4c706ac0b85261829a1dac2b846cd87ce12343c385328d8f1b343b886c6a4bf068492ec79b073d496e3e78824a4b302fc88a52578f3a0e7a439d19310e6057a92ac79d24a20e7a929c11b067149468b085b0a49f02dc23d524d91021b2a925cfaf08ca3702924c4631b69491e0af88730b612276413889c84eb025c3488274a48b06ec88d5243a47616ca920c1b10b7948fe0d5911aa47b1a9c365523b90f2226a91cc245246f1acc88a52358d7a44528f2ce6b23c948ce14191a6a46318041e7522f81b646ac36547df8f9a1f7a916c8551061485e10c8ed2875b0e3c1d65201836e446a8fcc8010f7d4776301910ea3b31ec43dd51cb8c3a17f4331477783021dda8e2c0d90d9246ae3e8889ca34b1ac4246518f8bee48328c4c6030865458e35886d2a2a30f9c299514f8d621b6a89fcec50bee3b5a89dc195025544ce35982a2a21303ec37b82c2a1af181434c42a583960a92185c3930615422e1ca91ca96a310448ec48bf838e463a0adc1a302b522f6735908a917700b48c448b98be244fa45bc5f922750e1e1c39162916b0e4490b48af8b3a47e2454c031238909ce137827285330e3414c48a3872a477244cc11b2349225e0e091aa900f19d440348938f4e1b62442c3b32211220e01c913290f707048a7486f80764542158c1c7056107560e081d487430e1c1d04297871a0a5a11ec1c5047909060e2824084870714121423f838a08fa21ec3b5087921ae0d28b508b63166c2d843df87660f7a1f2c3b307c90bd61c582f483f3070c0fc41db8382076a0ebc1c103ad07760e081dc856b071c15a4829870e435a1cec38707390e6e1c3839a87330e1c1cc44c3876e130a1f0c3b307c10f8e1d983e2897f0edc25f44c7876e131a260c3b7098115662ce85588abb16742ae447b8b4211ea413c829104d20664148818902720a440948039052200a3e8c8290fa1060643d81808fc321ec3f0484990f6212240dc87b10d51f3e43d87ce8017206c00547f390361fca3e3c81b0f8d203640d880c8f6321bc3d8485790de215a440c899112d211e44c8846907b226441e485d915e2172434c8b910d1205645c881490fb22f443e4867917a219a420c8bd1081203e45e880e90ff224c45148639126218a41fc8a9107d218645b8860909b22dc42647e7916a1f9a1c4c8b50711213e45a884e8eef22fc3bb487d91761dda2e3c8810b8d1fa643f85c68fcf21f42e347bf910a171a3ddc8830b8d06063f481808f6f1f9c0c040538f7e014a005c7bb00151ec63db800a8f5b1ec400543898f5a002a1a1c38906850d161c483448ab716742ad45218b3e1482291c59f0a4511e62d0847888fb168423e44c5876e13128f1c3b9240116be0d485ae8b7f168c2df43ad837a0eb286dc3b921b547861dc91e0a377169c8dd51b3839a478a8bdc62922f507ae0e481eaa34f07248d35193834e464a8afc79d22bd460633a91b2a2ef0ef48bb516b8dee46028b4c3bd22d544f62fa913c8b7706c42dd51598712456288fc1c9223d38161de8e04a29b0ecc8a651278772449a2d2c5a522d1448e1ca9122a2330e4488c42a3872a0a8a154c3950551078e0e481e283cb07240f2448f8b52123a12ac1cd04a909660e6825884af073412b522b877a436a1eac3b907a90f4e1dc83d28ad716942b543d187720f421ebc3b907ad0f3e1dc83ce88970ef42254445877a1112221c3bd088512262d48488890f16a4243448d8b521232183c393060d0c361c9830c89b30efc26c435f87220d7a1acc39106b10d5e1c883568413072c104420583960812105c1cb0415096e0e6825a857b073c15e42c1839e0b02270c3bf09c1136e1df84da8407072c10143f987760fe229ac5a70a6914ce2d385328a63169c298430987260c2238cc3910e310b160e782c4857f073c15f42c3839e0b0a12ec1cd04b90fee1dd83fa87ef0eec1fb43f387760fca1fac3bb07e9111e1de844688930ef422444df877e137a296c5a70a5914be2d3852e87530e3c1d443a7871e0e9a2b9c5a50ae515be2d2856e8adb16942b645718b4a15c2876c3bd21d916e62d185b88b6f168c2db45bd8b4616f28fec3bb23f947ee19791fa815b182405651cf839a473a8d7c1c9235d44c62d39130a2a7073c8a946dd83961b72914c5ff0e21489e02a8206854b080c1048623054948960d583392447046c09547e58fca0602910c03b0789487e8d083c48fb321bc3ec8108a43b17fc331921b8baa1c4290cc11d025520464578810a22344441595217848a0d5a90ac11b067204ba909c1ab025548463168432a41f05040b741e98406081400685c903d14836382920b878a20cc452520981da47b2903c1af075548160da83aaa40746a445252018c0e)) (q (ReplayFast.packedGroup 6 0x109403680930209382e2358f229bef0bdc1604d7788222212660c5cd0b9200a4008800d1aee330486980ef00521b848688f271c16070413882e91bee220c26287f10fde15548d4887f226a22e40a78595219537de1748d85a7e621626bbcea11d4638846708d851aee14741fc8e770a3e3a5a6bbce971aee0fe45c1840f1ced35de37084bb226237dc89e87eb109e130c0788d769bef0b546bbc2c11ca1330625d8cc107f214748988e0f1bee35dc86a4e0f9aee383a6fbc0ef1aee3cc46fb8ee1a25244f26fbc2d3058240726bbc0ef0dc2130c42c87db02120b5c17482c11dc133066608df71e22428c8528271112d3306077851f281a103c6ba8d7719fe330437081c104e2130c9cb8882a81b147c25d8b8328170474297540989d2139c75153258e664c92a03c43307e5501601e81dca8071fd43f647438f2e0e749fa8742a803007405352df83424b7a9ffc0ed22514ff607886e509894fee30287168013002415a53f98cf61a829fbc60526dd4fd641388b2a7e71f6c08453f18fb222929f7c7bd10694fb600b80a6a7d7004400e80a4a7d3007415e53e789ea1b8438353e5809a01a29f1c5db057d4f8613881d8a7bf108c309804f0c7a019c25183e2a7bb10449de53db80ce475431e53d9a2924d529ebc6eb23b54f461c8839527a14f568bf83c4a7a70b7c0ed53d185260a2c33e825c8ceb19d48fc9180a79f088401893b0a79b174c35053cb8ba61a629e4c5db0d314f1e33d8e04a78b181438752098a1248229e1c03904364cfa9e0c5db0e214efe96d81daa77b013c03453bb857e0af42ea93b98032082a9dbc07b04b94ed60b6828ca73f013c9cf5393809e4e4a9d9c687010e09729d8c8350f8e01a29d7d39709854eb601782d510f54eae9cf81d8a75319cc3f353a781da0b5c9cd920311754e6e2f582d727354e961f285c509854e8e26193a190aa20e295ec5ef257a21ea9cfd14900d14e762f5873916a14db607682d326d94e6e371938282171fac3f883892352023c08553998fd61ebc442539790ae1fc29cac38927271f0403449e58f621fc2248c9e509222dfc24b89eaa72318a402e820aa71f00e416e936ca71b19643aa538b8cf645a29c4c01701494e1e96d81dc87bf184c1ef53858abe45a29c1c7390a021c129bfc60b26fd4e06375870ea6ff144486d537d8cf61a629bdc60121b54de608492030e094dde37682bea6eb182414381eaa6e70d9c58e514b866e452a9b8c7f707f54d7e9af81daa6df1bac38b536d821244b443d536b8822184c02783e4a6d300e49b153678c3a0fe29b2c6e501e2130a9b1d12903b54d860ee935f8e0a21fc3f7535d8dc61c129adc197031204aa9acc6a90d914a0e3cd81a525054a5694a81d8a6af07340e582a28de31bd437852f9804e030c97c5355807207529a9c093033e057a9a8c60b224d4d3e88a82a7049207f42f2534d8d5212d4365534b8efa446a9a4c1870fed4d1e33e8698a68b06342b9447b817611ea9a1c7f7091a10fc93a53418ef61e1c36a43a7836a0e9a99fc069267b45240ed533b8f421d5a99cc58d0f42490297fd25b074104d6047813502bd06f60de92fea66f1cc418653358f42446a1d5c37d07554cce0d384a125b90bd6390811505e94cc62fd83c4a65f34747c7821f1d811a8e3518532a65b370c1388ed2a65736c41388ec0a653025c6e2523d8c6e48f2993cecf1fce09c46df5325824e14d2879ced721e63fd207cc0f901ea067257fc69115fd295e2c1857714ad4c8e264852ca643160c2bf8a50a63f06c42c685b8a63b0e440a0819ca5c7032435892e2a63705041ae53198d7a032c24653179d8636cc1318f58a60310a41185279822a4c0240fc345102a207a92bc1a924ad465e3b0927893cb124c25684a513c919ae0d291970f36201440e83a08cd319a42e4866aa62b43ec06c52d98f32069c96c41ff818e07fc15347b78f6e0362989c4c90a614c4602681f8a6071af4981530f85424c360ca830ca6170b546994847908e21da984c2ad22b14c1e0938532a60b0efc1de856ca607032c15353018e420bca422d117239e48d2291c52310894bfe3d485bca5fb1de43be857125f7063c3fb52f9848e445297bc11d22a14bd60c78570a5e707bc1898f38a5e3091491ac0cb24694aa60d892a8a3c701048f152c587224b12977d05b1cba142481a52ed831e039a975c7dd02bd37f66fe8faaa5d3172c2ed8714a5cf18340f252e583c6079400785cb04b14b8e1f5848c9a13359467c82131a114b862e59168a5bf0e7c0af87e110494b7605b80d8a5b74a541e252d98d4e02dc8e252d79fae09bc76552d5835605ba969c78324fd4b460d9819ca59f180c333413f8f4e06e209ec13d027e009a966c11d0a651ede3e687b6908721a442152cb835646dc0b752c98e561e3a963c43708f71aac23d52c58eca0d6c378c6f10f1d4b0e0d792c18f4e0eaa14bc6ab052d4afe0d58172a57b18fc95dc8890fd94ae63f586e30fcd4ade41288790b654ad63b4835ca56713242b787810a614ac605a86a923894abe3738714a55b1e9c90252ab816a03628b6c2450ef21df41ae818f24fd036e43b88810f9a21c440280b50d5245b414c821901b54aa63d285bca217169c88552a78f4e1b6a42ec7a5247d148e42e8522a54b06c42dc52a38f5249ea950d1b724c549560d49254a53f) (ReplayFast.packedGroup 6 0x1d740e3804102aa32e445d8d151967098c44b48bb8cfa09fc350475d85d2070427a80ef00521d74441825f1176025c89a48bb8dc21f4c42784c50aaa1a7c2ca885d0b1d1d7617484f50dc203bc3ae48b98baa0822442c2e302a644bc0ee47f58cf6111a21cc25f22c90f8e0e383cf008600a421c842907c603bc37084f50fea070417488851ae2357c28f88bb0985221617484f501de3b8221cc02907c610e402187f59a0211ac67c443989ea1b8407782e9087235d489e87eb0fe21fbc42791a910fe131489a88b90aaa053c2ca8d72887310e4698475d8fd61fc442791a9098a1d7489a46718ba6081a21dc687089110e62fc82e909ea22121f1cd671af10f3695d81d8838f0104021860b0c0e0f2c1e68601038e0034007801100520f8c27a84e91fd10f8e1f194091d2d0f8e1f18ce509ce33721f1c5cd0b96179c2e484390ce20f8c21d846b1d191ef62c781430b2d131e2c78597028615ca21dc4e708d63a1a1f1cea51c463a04370821f0876112422387eb0fe2155423a87af109e1f141f18e7907f2147474584c70846034c00380668ce3117c75284e71d3110ee10f87f5275a394a21ccd8709ce360a0e3c0290022003c0068cc10ce21ef46be85cd0b96179c2e483b7038e3a9471186e10382087c21d8e790822013c21c87c10fd6019c04a81d88873184c3d787e707c610e423a84471d0110ee10f86e107f214746618e530fea10ec3f58e81109e32cc2244cc3843e1b8407893af275910ee10f81c10dc20edc3fa87eb0fde213c43f84bf08761f9c30a8e2919860b7c16082f71cad330e38287391d311fd60ec826d04c63984716868d868e0b0a0e3c5cd0b96179c2e4846b038e38742358e8d043e09c40ec87ed11121fac0e083b70dc21fd422f868d097639d41fc8cbda2620b023fac6e1043e09c40ec87eb109e1ebc22484470aaa11d426284bf000e14741fc8d771c6d071e2f381c70fd61fd410f93e08feb11ac70e41c78b9617241db884f0fea389470a86e1038e03c49fe84c30aaa147422483f91c363864039804f07111fd642785cb0fea39549fe845f0aaa112474147f58bce11ac2e587f5196b0b54725468d8c2610443f3868d0c791fd63708271043e07643f7887f0e0a1ce43fa8e4e9967155425f47f5909e4ff422f8555089239f23dec5cd0b960edc6718cc719ca32cc37087bd227a1fac3f787fb109e21fc45b8cd30fea333c9fe85550892117c66c47f585860cec1a38da719951ef60e085cd0bce0b5417282df199e334c66882c105860bdc19d83471992332c30a867323f2369a338c5cd0b96179c2e480290022003c00680ef0fea1b843de86711a0232d44a38cf1197a21644278801113e330c16b8ced05860cec1a38da719d1330e370938319f532f626285550892223e22f8cf68ce31b8407783b703820ba44478cc3198a130c262851d0aaa0fe42248cbb197a184c33885570b8e32fc895914322693316174884f113e1c1a447c2e90382223c45dc8590fb61fcc89a80971105223e44786e101de130c28e83f91abe147c6b8488f85d2221637080ef227a1fac3f887ef109e46a443f84c5226a4e0c45c8555029e16546b647bd8dc203bc2e685cb0bce172466287bd110a0ba410f81db0fd61fc442791a9098a22ec89a8555029e05542248595219a117c85748858dc203bc2e585e70b920edc4428d8b038e0b5c44791a910ae22ec89a8d9f009e023c3d84d8b88d63b6a1f1c6130822013c1f1488f914a1b849c191390fa6213c6c848858dc203bc77182d7110a22946cc488581de46a445d8f288f7b179c2e48d8b0f7a08341108219110a3bbc6ca8eb4910b1b8407785cd0b96179c2e48947250e0b0c10c8221110a223a4a3c2e727ce054c45291a92269223e44787ff10ae130c262851d0aaa0fe42248d8e911f36b417b932e910b1044027845f111e1124223855508ea13149d08884911f3ba417b8eae8f7b17242f38d8b0dc203bc2e685cb076e367417382e105820b0c3de883b10b2223c26184c50a3a15541fc84491b1e184c208804f07c618f44a384370f7e1a3478d4d8f9e26117c78647bd86760bac40087bd1b1e36b417b8eef1dce369c1a38eb89b5b0cec75a8da71d5a0d1c7534da78ce609ac8e34d9f898614741fc8f0e9b3b03bc9f885e71b161b8407785cb1b334e0c6c28d918dc203bc262855508923ca422f8f169b1703bc174821f26c5331637083b7198a362c6c8821f03b6364e3f7887f0e0d36461db86e11b1636446c94d9585ee08226c9c6e101de2164261851d07f236542088b269b230edc3708d8b01de1f6c45d8d989b1f18549884d8b85d20b9c17082c1058636746c98d9105d60bdc1a38d891b16070c30a8219009a19cc8e84cc5998a0b5c1748d8e998b331410f8d8c998b1b8407781090fa61f54895884f0f861fbc261887b0a3a0fe49ee8d948feb17342f3802900221fd46cf8cc5043e369c9b68dce9b4f03bc6cf821f271e375c7089363043e0b8c16082c31bca0bac17b83471b4e36b430a804d04ca07e4a0181d88feb03bc2e685e7005200441db8e0b1e6635e40e0821f271e40ac707901f1c420b8c16082c320c60bac17b83471eae3dc430a804d00e207e43fa87ac9c434d8c7994e0f843e00a49b64e0b9c16359e2358d669c1703bc2f3802908d6382c138821f03b21fc48d487c52176))) (q (q (ReplayFast.packedGroup 6 0x34ac0698dbe9a9f0e648ba82989a9b35346a78d99082235726a7cd4d1aaa353c2048d529a9b35346cc8d9d1ab935366aa8d4c9b3b366421190669abb357483c4d99882e366269bc0ed1a6d32d665a82d305d2405a65accb51d19366620e840521353576211840b20d535566ae8d65080635526aec41507fe35726c9d1df21be08226c8c6f10585363e6c7846d08ae41226c7d03708b640ba51ac36306ce28d26c5c6b50bc9361e3c187f69b0b02d425b931523250e1e3ce83869b0701ec12d422f8f4608ba072c1bb01c9057e09c81a302bd35e637182b29aef100c9104d75909e130a6b9c51f26c935c607682d323d935b6554853f1555359e37584e09abf1bb46fb4d4b8dda1c4269bc039225e076a69ac2dd03b5346607686e322224e6a68bc1c1110646444034d158c16436a689c21f0bde0b749c780072785344607784e9021118ce11291ae8c63087c0ed462f8b821714317920d078a18c494b462f8b821714317863326bd1f563e187d49a1f00e40844d018bb617343504cfd807a4efa67bc07b04b133b63e3883a99d3013499f4ce585ee0afa671c607224d33660e285e92751334e160835e99a30bdc1014ccf8c1e4782665c5ef228133262f781d8998f10749e74cc5911218ea661c33d230132ce2fd9404980b47c43a24947829e164a447c28303d522162e493cc90ab176c270485386760e0241fc0870d0e112a40ac6ed058507ae30681ea901b0d1c1bf48018212480c383429781760a5a3f4c75d0b610666430882c831706640c5812a8f7f1e6c35381a509461ec633a83a08ebb48ec365468d8f360e6a33ad24d1045171e43f888a8a9f0efc8b54475850a49aa21ec2e903b50f8e33d844287bb1dac0a6835c84870a24054422f836a0cd48b841f78396072411741f380ba4992070c0ed0dc60b5c084918d0569014e0c180e08017002c029411385ee43a4160410b8bd64e0a029c04319d5002e69983e300a6333400582e909c600a4770400b9a66333444b810b0052014c69985f907c6138c666888505d2002c0e3800f04be044c2fc87f10d4220343ae8d4a8227138c3ec410b8052014c69983e3199a002c0e3800f112e097c13882630bf2138c44282e90dc21f643f8880b02161a8415a880d0676096a085cd351a6e22ec68740b98cca199c358918a80e3187c6ca400b8016014e0778ccc80170f8c69981130bb619b437083c909c6010c0148011001a0edc0058cc719b207042fc807300e21fac0298ccf05ca0b7c16182c119a6334419d834705ee332c6648263238e076433a87ff03e61ec2038c5d30cda0edc42787e70712130c28e83dd1985014e89e81dd19c6098c33e8cca80170f8c69985d30dc2138c014800b05ae014c6c280b880a734cc1f1800b05ae138c0148ee11a66225c1318d310cfa3432005c1f7001617e4174804300a601c42e9866d0dc20f2427181c700520edc42c88a70f7e130c38287370486184c1ee810b1106076c131820d0cce35d433e8d1684870f2400685d30a3a0fe46af867d196634420fbc0290016138c17493f28017010c02980710226174c33686e10792138c0148011001a0edc6808cf719da19f40398ce901722164428885310ae1f6c400800b10c220fc22e8cfd19f6339421e87bb03ee33bc170810883ef176c33682c305820cec17b824303ee339a21eccfb09c610f42aa8109020a1bf40a7854f0b56164a21ec5d30cda10f423a8cf881730f242718043001a130c6728cfa80e307040e28d010cfa33a2029c1130086014c0e0888e80a717c433686e1076e014c03887e680a7014c01485f1128e176c02180110fd6023c6748ced0d1a33c2047c271110501c601481130ba61b841e484e3008600341db884f098614741fc807107120f7467a82e91dc101c60398cf705d2023c6624053805217c44a3866d0dc2138c1db81c504d601c402987e680e309ac03881c5005217c42ed866d0dc20f242718043002200343f58883017233b2029c071038a1fec8e38053047d044e2ed866d0dc20f24271804300520044006867b0d0e171c42a8cc71a0233a407785f104d6071403880b98fd2344a029c3b7109e0e2426284c3022602e40fb83dd22b2205402945c78b8e215627185f9001a00440148043038e0f2460286e10cf61a1c6c9880da27a07741318d188b8f003400880290086071c27183c9180a1a1c33d85d30cda1b841db8cc71a0233a467680ef0be209ac0e280710fd208fc14a8cfb19ca130c42c8855101a002c2e382b303ee0bac1058ce699cb147428f8ce48fd3174c33683b70ffe1ff442b87b10fd2130c28e83dd19c930166028ccf999e0b5416b8cc6999f333c1748cec980b1a1c33d85db0ba61b841db82c305820cec1c88c05198e340467480ef05c207140388da719de1ffc17b88570f62339c26180510a3a33961fc8cf4980b1a1c341867f0cf6174c33681c105d217e416f8c0519c6332c66882711b4e0bdc3fd87fd19921fac3f481d90c2a08346728ce09a27471c19d82c299cb462c3334cdd8c3a0fda442c26d11093316897913c88eb11d423b83f719e9330e1fc8cd687c70f8c666475d868e096a1f1c3e31a66010c3ae8cea99831ce42a54cb985ce054c89a475d89ea1b8407781c700520704174875d197244d43e9912b109e1fbc262888304be098c350867d0cf634542ab8d129973) (ReplayFast.packedGroup 6 0x460e8c189e2811306340ca808921f14ec60db832b21dd491e0d392469adf14fc6b74499939612644e452478126160c92353af839a072414541f980a207e29d6c36b148949a62c49268a7531e5c5ba4d459b3e35129c7c23705fa08c29c4c2e31d194e0e33b8698a6a7160c9a949e18956278206ac0d50b6130163ca871d0a7e30129b6c3e71c314b6607d84dea5531bfc5004f19834e3c628c6c58d25513c663ca84b31e31460e4d1837113ad44a63c3918d1b154486009801f014942de1f5805ea14f00349c4447d8f061e1c23e478d8ca61a5c36b478b8f1a1e2c0799128a14b06ec8c1439d8f2e0e725afc36716bd428631083fa9ac335842b950978dda0b0282cc0c1091140e63ca879716e535be3cb90a49ac315c42688596946f28dc5bb4d599ac235bc21184091ab135be6b7840b214135866b09097082242da81ac5970b26142c2b94d9f9b3e10642128d3e9b3f40e420d8d489a8b416481a841d1a892d8e6cf91211ac128fe31083f28af329142bc8b708d4747e43514a3586c60dc451f40e7830a039a4c6ca3516c5255637692d892a307340e4828e929725544a890a70a7e252a4aac9551319429e2a489509637429c83b8455216925564bf853d12a925464bc854112a128f6148835b04b928de51e8a3706ce2c6a51ec37106c628f2988c78d0f061e2c3be9310a6c719fc22351ad8dda46b29afc07900ee06729a7c4ad092626aa99fc9af093226aa1a4c0f706920af299ec05707ed4cbe55e853d15654c468ef820aa61f0b0c18652ed83064bb2983c5150a361bac38852f9877e0ee428952d9a3c21462963c6ad0d414aee0c7835ea057061481552038b16480a94bc1cd0396073c9875289a80e10aa943c77d0f0e4e32942c6190cc904562599142817702ec24c8114958f072c0e4822c8d7f17542ed86be945306142984a279452289c1b38ac694530dc41b18a2881cf065407352658cba1b5a566c493159949462658530a33704dc1b5919aa49b1864331520d8c321982904c6770d3946361f3918c9b171ae46c55203899e369a8e8c63523a1452e08e914aa3ff47e42f241258a6214b409283f6a3f30efc1dd852c824f049c186913123c3073c1df86f70bc9474618c8f049dbf0c7c52e476185ce3caa2adc2d71dbd04ee3b0813b0ab5471e8e38afb0a7a2bda8e3c5490a822bd2788cf11080a3c1a793c1cd03963c9a8c8c4cb23754636265852ca2fb17942659130a2eb0cac105516b819a06724cdc1a31335459608e921291571c7c78282ad1e3222ac0bc880f1bc945763038432a28726ec24c89b8a27314cc89c852ca28301fc12c513d974e2e2c421c6ff165d15762ae88431d4511f62b9818d0a69045608a83db0e4211f2515c09314553b6e093830c8fcf1f9c3e04521822a148265accb51e46387416b8eda80cf013c9b58ced00cd148e0c1856e88fb148c23e51398242137a897c18d06191f0e03387c30f5944ae3ce92511051421e3cc85b29aa3421c6a84efb883a104477d4063a67a018a894c0f70339448684b840520ed44460a6814509bd419e83381d8a1d71df493d5067a0ce1faa06ad0fb01a943a689082f4a13703dc84d50a3a14615c286ac03903b1434e8fe917d054143461fb80c70541432e59a89d509422d22857c05904113cb603e80a69dff3cb477f8421082633ca77fceff083633e2796ccfb1e3a105c7814f1b829a0d7a77ecefd1e363c2422a8f2ca1570174103501f80b2407a852c39d27ea1d126a8cd6f21d63542851c14d02860e0a84dc349058541e626485128eb71df43c3875aa0d747fc1044d77a7de35da334c331066a19a280fc2fd04112996532901f19e6100467a501f881e106c77d4f0f8352407a533c82110220bd2532ccfb1e06101478748b194ca299c531483d8e8a20f4458434d869a096a533c3db14cd41a602693b0a0cf1fec403502b832a037a2d7c5af22c220a280fc79d256e20a27b8c01d01453d5e0b680a89e6303e42704f298efa1e1c3aa4f198a92301660285b29e0b1c7c3a24efd9e323c1422d8efc9e33115c2368f189e4f02fc1504adb95c20d8c56d41ad817e06b40734f1780f6029a789c03b0a121b8c8c74f0d85ae48226bcc0ed1af10b162e685c905ee365400c82c49ddf4d5c97c4ee9a3924d3a6a7c1a51a9d18be01e862e9dcf0b9c9f34ee380724db2770c2dd27853ae69968ff09d6b128c96c4eaf834a4a1245fc2d7117d388627e8e209b3318646cc4d85834e36120afc57902bd18c62f786309d4b00d49f04d35807234d26bbc5ed1aed346616b8d18811f07040474cb9806632e2751c0bb258d157609d855c9d4306949554e99834e4a220f4c1c903d13a5e3d39170999700bc6654e8b836e42aa454c3b11151201e0e28806910707044414e8386361c7c8ae48298f3a20a273ec0c1234939e64a1893d06ce239272bc1cf039a394e1bf8e51870a05041af4e2d8c1e46c2714c673047d388e20d84ff078938862fb841b0789386e2af84489c331ccc9834e0f8c32186c3c74e0b8c02449a1d5c1af075536b62c58dac9bcb1c7c1794235845a180c11a4dd7848a0f726e7c07b00ee4452423c5b1108e11f26d6c4c91b4f050c2b74d9f9b3e105c20590689b3f35641ff8d509b3b06340c281709b3319dc2fe85e49abb18841fb4d5580ae0672508c4a50952129c5084d539fa2)) (q (ReplayFast.packedGroup 6 0x447ca4cc22b025d525e3cc85b08d2717c43495495896e128c599512b835244aa9e4c6052792468aa49c3930e521e3a946c69525195246359810ca91f19f4350443b810e10ea67ac05d19e94d269a485b8a80306dc2dc50df8c9e19142f24f118022500277dc013003e029a67fd0df041528ae04a8a2a99e733cc77d8f1099eb18a41fb4cf399fe33cc2018cf4a91b1cbc299548b8ba6172c33353618de20afa74ec5f926c13a064ba89970dfe2462738ce9d1ce21154740548984fa02a2a43c6f30dde1e3aa42c2891ead520e30383d2a903142c937533d99ba187499e805d224551fe115911ea8fb187c104547b88ae3f32a3cc6e90dce1e3aa3bc4591b8d51d611491f4a8e71d4438954719fea51be2388fb4a8db183438b546ba2d21da4343835ca8d31e7c8a3534d8bfa1982392c7250e461792435c4b50f3621ac8d5934ca8cf1c9c3aa54658e4e518e1f3915128c3065424642af855e0bcaa2fc6b10f4a1b6aa2ec3e7086116ce3cc81a7096e16caa2dc01f0891135e293805b07f10396393853280db135c2b9406b80da000403540bf817e0392a2cc7a10b6d500ea01842508323482a2bc6a724f95156312878ea8a7383c330545181a6371a51fc1f3054e1af451f544f8c6a2a0a154c1cb055151360d28f2e9acf146c6b38514a1e30cac878439f834a0e7a97fcb6906c62d7290bd2ff01b144b601c81db020744b408150758dd613627a9d075242e3d4aa25caeb165e0dbc5b454498baa4cf2904d2091f5e3fbc2848e40a88f17242e9869aa88b128c941405787f2015c3fb44438d06110aa21cd2d08b63492a20c7830ef21b52a1fc7790f021d52a1ed0e11f354ade3cb81a922be152495b543b8f061de436c543982360c32a09c1b7266949f63cd927d0735043632d81078f3e1b6a001c10d0006041a4f2c5fd0ba619e48c5866283ab27940ea47e98f32068c3f4415982aa056471954058c0e1a626f5c3bb1bd526364c68b74a7531e645bb52518a1232ca901cdc304c63d9a711c02d1c453b9e2f88ee68be717ec2f951918d165012855c795275140e639592509eab1e4c81c4e2180623882318c02f0c613a962fa8ea49be31e849224b9f8ec6480a5c8c72b23211f6631490aa8b5303bc3ec40b98b5202e25c4cb8928262e7c29b8b9095433d545504deb8c4217926f4cdeb1be2118c23584511bd150de35e83bd286e4d8a87bc73b0e7a1cfc7f950f588c2113c7d450c7a1ea431c87b82631b89504e5c485452825186630c86010cc92e265c28b890a7e2e0a83acf531c0313f427f8e469be337c4229846520e937c66f8844d1c0150de00f91c8a86b2a7c2558a9c9cd71ce490548bd917a39ac27f84e51d2550ce7678fe504263d1aa18c5fd0d3950be3c187870a6a4e1e0c6856e9d4f15f42c18bd29b1336241338ea6a5b700f49c3520b8bee00ec284920b0e114976234846f1f5548269048e470a0638d2904c5070a0a3ed28ecc2631a2d188e3118204a293142c66746c98d92490a56ecadd070e2b9a863d0f504ca43da7a8cff11a62087c76a4f2fa4ba1b2644e86c89e4b13a427d90c69d23140427c84e71d21368613682611b413bb630392089d6701448ec4cb3996617ec01e92da9a7b39ac79588bd1cd613947924d038436340a685c1b30255341607784f323d933be017806522920772673c5f91fe9085e7598d0519fe339c10b8cee9a0b341410e820f1a1534166828d3c9d673bb4110821504363aca776cf2f1d5608647764f2f843e08447a845f38be617b4797508f8bde17d42fd908ea85b188c103542b9fea14247224d0584263412a14c213257944fe89f85f90bf63ed2a13ced5284b3b242288ecaa8473d8c1328fe6a42f3fa42848e3e9ea73ed47d685011c69341e77c8d2f1a0e33aa77ccef9242e3aa277cc21f04223d2a756ce391c82115471a4d07843e084c6814cf19d5a352467882131a0d3ab67a98ef904323ab27a9c211043e3d4aa10cd3119d60994686541f9a563d1ca0ec2111d9d506ea0c8b62a8135024a0cd4190842104c69054199a4e106c7d55409a8123f42a0bcfd704ca3d82a0acd2b1fca08647a354138a762e32a08d4111a4e3f5420e8faaa823504420a84231a41504669784171f61503e2268ec8a81b34ac767821f1fc94b7e1b392dea65f1294253898895432a8454e853f15313d5699785410a922ac2758c6b522d24162684cd091eaa086410f8eb09eab3c841088f54a81334ac20b8fac83cf11fc0f3518f807614248c74f3f809e013479f52d98dee4b62a03c5f503b550162f99090a5733f9c7b18fe91fca36fc7dd93271d9e38fc7be85e9038a19cc01983b30c264ae40ee50d99d9609c46dd4f59a1b23d62a01cd2f08363ec29fec45108c63ea29facf5b04ca3b127aecec704ca3d7286cd0d91ed2098476a4f599eb23e941328ec28ceb1e6c33a925ea5bf04dc96f4ea3892a3a8a9f9c0f909b54fc63c38621024a28fa9f7ce9109e239b2921c79b07411b263cd86c8a4773f8c7d684551f891b1e91d86c68e773e347f2873b1fd145863cc9242a09306a43ce85b322c2495a362c79b0d8940de44e925ca05f40dc230844f205d40de824844d206d4f9e1dd83b908594f8607d8518a79f4c4c2c94d61828e35829e6ca5b06ce2d929a5c1b726954f0e2678596a77f18146a551ffa32247fa3d6c8890f59) (ReplayFast.packedGroup 6 0x19c3618c6f0b42166c228863b1942326c61d84f5097e2144427884d113e12e4773846b019e31f4614816d1117010442cc07d014918ee637863b0a021ece2738c388c7731bc39c80670d8617ac660885f10c62184427888b114212fc31d86430b8a08343828c3905d246bc62543df9952328c20f84e7180d076e03386c307be107c637873908c617ac317846b0f66308461688631866222c0ed8643188e08343f6c03f221d1ece033846b08ce1b0c1ef841f08a231bc2f587b318563094285855f199e4b6460d8c1f05aa1fb23d9c06708ce18bc02083d70a1631a21efc06708c618bc644846708d632a4614850b21b5019e63785eb0c5e2f1c60a8c6d00ce0f7c1eb8ccf23c600a460d8c2918323004174821f0e7214043d98069000e4da21efcc6f09c60f7c2ba850b10b2330442f884f097e309c4fd9375175921662718c291876328425f885913f61fcc60b937518992196064802687bf145c63784e31826330442f87af07be218445088650fe61ce41dc862d0c5e257c6158c191802308c9cd8c17183e306c22781cf0dee010c61283d30cf617941f683e9176d257e1dc8041224e10c44af897d09a2133c2648bb707d6362ca508026976f16842cf859b176e51645d9497d8b4216749c58bc30b6e1df43d09349177d257e2d0859d12fa0f9c264895e92fb167c2cd897728b225f2609c3b90c5a18bc2cf859b195230a402091270862145c2278c9b271601f43fa84d109920fac0138977263e16e40dd80a480cf2f1c60a8067182611a46344c13999e138c637850b18ce330442f884f097e3192603cca919463304601d4a7097d019e5e38c1518de11a403384e313f62eb46608ca9189a30ec2858c17188a32825d6c4e310be219442787f3097e2eb42858c3d182e313a5d6cc39182e312a4fdc4e31822304c660850b10be52cc6074067978e30546368067011618bc63783d724de003c2298c3513f6034c04a8c111806301c66088830fe621924fdc59f0b362eb41f38bcd214a27ea5d6c5a10b362eac4f887f51be2326c39c8bac986b114c0078c3501a631443fa8c9b0a0230da628c08b0b3e166c1f38c51230a2812628d0a51893167c5044c35982214046014c31987a14046544c0989f2141c61d483b8cf61792033c62d0c5e31bc21883d3079e003c01484e300ce3024234883a9813002c25f84c110b231343f98c169077022c41d40678b3e300c6188c35043e034c033483b98a2312422983df10761fcc6048c3d1872529461b4c09982e3022624cc1b1896313c22994a51891314664b8c231926114ca528c90988b4e5c25f4c15978e316c60a8c6f0bd6310401d8c7b195930566378c1508ca118462885eb089a31741438c4518d613f433d94b5195131ae144828704be31c46278c6b190131c6143867b04be4e1463c8c4b18d70b9496d4c458bd6311464e4c518bd630a463d803b1831311601e8c44982b31bc317844d27f217ac60a8c7b1935305601d8c36978716842ce859f0b362f6c1f38bba83b717ac280803905d2330442f886510c21ebc3f988a107be34d40ed939b190631cc106821318e118be3178bc30c022f1c5f4ccab084230525e3c41f084630425e1c62f0c02181c63386d718d631bc39c862f296e1b0c62886010b9216842cf859b178e2e745f1945d17852f1e020859f28ce10c45e38f291be24cd43d0818703621d5405290a70e4e01f49b84bc78b42167c5e3945d17d1519e5c78ba30f42519aa5bc60718d933062cf859b19813146303860f296e31442358c1aa96f181c2f394b7185e1b0ca5c87ed980200bc10f94070fda22243218739185152e61748c18a96f181c2358c6ca7a716249524c6b8c5e18046354caf843a4f4a616c59f0b361ce42a58501186518be62d8c6f185a18bc6578461245952ce42784bea45b118c6584cc588c232c2657d4ad0bce18242308c4f007a32a463dc59f0b3613f439c8caf0789305e17486308c5f11943178c6f295a179c63d8c9d0062118c6038609182d31ee3178c7b0b9633143048c4b270a11346244cc58aea172c231844d296532be0cc854a98f7306c3048463185d18be616862d18de52b42e585e703a200f43088c9d08ca11343178caf05ca0ba460c8c79851231e49c28c7a995f18bc12f844d0bce00f464e85cb25b613f4284922d185118be22685e7007a32742e5869f0d8252dc31780a9029e48b401e8509078a20d43ed8cae8c5f179c01e8c9d0b9a172c6138c251c36157c00e84df1832138c17483c50c5e30a44168739198952de36085e7007a32742d0859b019e12e4426882d078a13f461485cb18ba52d69c28c64985b31bca568c6b0bfa30b2916cc37270a30e2657c50905d2000a616c5e7195e00c464e8463185932be2318c16985b11846164c9d89e23272616c465089a30b264ec3c5245a12fa616c5cb296617f46168caf193a4e1465254b3996230bc64f9385194d12fe2ce859f0dc212faa58c415082632aaa57cc8d083e3222638cc7122f63152a56d4ad181732242108c0aa95b105c2098c10a957118c65654a98a9a013c42f87af07c113062cf859b09d2153426094a7909e217aa52c67b1c35528e30783d2a94301dc03e87f6a7cb00b49f243df8b42167c1ef4d35843a34d2260c59d0b3e03bc260549f8f4a16daa4ec73f084a190a663c04d198d44160219104a937)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee45de87f6891731bc26884c107c203e42d0859f0f4a2ee425f8bbd091513461f080f90b42167c2688ba90b0e16dc2dc87a503762ed425789f289a313041f080f90c5e13442c392f90b6e16e497e87a50306061c0dd843f0b4a12342cf8c49095212bc5c7897b24e913462cf8bd089830f842cf877d248a2f1c35884bf941212bc5f543e181f2019c637859f0b3622845ac83e1097e138c58884d109820f9c26e84d517ca1bfc5a044d587ce13c488b865f0fb2197c2cf859b161e2ac48fd8b5703de314a268cc6f07c2305425fc3e116b222842cf859b097e13041f385191799130645083e1085912fe1f088a1085a0efc5ac88a101f218bc2cf859b07ce0fa44bb8bcd099e362c2f2843f088344ec3fb43e196b2228407c862f0b3e166c1dc87b307c212fc1f383eb12ee2f3426884cf0792009c6c58441018a1fda25fc3b90b3e166c25f8977179a134426783c90a16362c609848d0882219225fc4d5099225ac50643e18f6622841fe806718de16842cf84c1085212fc6088ca107c2325225fc59f0b36228403387b318de130421483fd0b4227ec42884bf181e52a464949fb8b3e166c45087b307fa2186430854c89830ff426047b38f6631bc31780f916b22ef41dc88a100ce2eec214848720b212243c38bbf032a45445ac86b10b3e166c4fd4bbf8b3e166c46a8a0507ce135450647b38f6631ba5decc091862157c3d9c7b30a0213d465047b38f6630ea5ddccab0a0230fa260ccab194a130461f4b7f828e009a278c4f109fa13e42738c8b0abe321a278cc8909e2140c650855f19512d662d0859b17892d165c885e496232c4465548a18b42166c4508b7f168a2d64203842118192d6664a840b18212d162cd85a111422dfc5a280670c3a2fa25a2c59b0b4222845bf862f168a0fda450c8a116b12df62578b9c96b3166c5d04a0d9b16121c246843f032a52342f24413882632241ff8c948827101c2098c829143228450680f9099218bc1e794ac9143167c2cd8b8d0c5e2282506c62f0b3e166c5068b8d114322842548a0516b21874469912723092d6631783f9168b00341e994ac956f06340ca8d870ae5283607c8a03141a1e1c514c78308fe4d142984a0d823a280c1f883bb01f218bc2cd85310f021cac2da87f7087e179400983d3129e234c501862f0a6203e421f87810b6a1e241dd859b03b612a446a92ed0b324b422dac18f090215ca07cc5a10b3a167c2cd80f90b6a2f6c5dd8a0317862e545148c19141928a62da80f913e928362cd85b50b3a03e42cf8bdb0b422eec5018bc3172a0fc44c189850c5e1fdc50685310ef61cac2f2867b094e1b645f64a0d8b3a166c2cf811d17b5280e297852d032a1e1c24649f58b3a166c2cf8bdb0f0e46ea2dac5b5099b167c2ce92010f4a2f742578a03037613342dc463ba66a1c9c51445b581f246ec3bd92008a4f516c2f240f98b3a167c07c8be0899b167c2ce87a517ba16845d885b5095e49cc50140f981f2133429383e7177d149e0db911b0ef61df42999461177d03e607c84cd0c761674293877d0f421e944f481bb0b72142c5cd862f0b42167446986610c3a12342538bbc91a7019c55b4527899a18ec317859d248a446c4f4818913ea149c35887f7091a12a42cc9487077e16742cf88d3140614941f891670f1d27d62ce8b9a81f31674266863b01f2283490045278b42167425489f481f3166492281bb0efa1dfc2dc80f9177e165426d84df091612342ed852721da067255bccab08263232506c7a513d32e6c50784b517e918ee0c3911b0f4a16842ce863b094e2df406084af13d118ee2d0859d177a2e5c06084a9141913362d0859d0b362eec2668b9518322adc2ce859b0b3e2f6c31d85250b422eec1f884cd172a260c1df862f18de1fdc25384a917da282c5a285e50cf62d64605912701c52d6620994aa968b16742cd8b950b3e2f6c2cc84cb0de62d145e983cf17de0f0c3cf8c02968b16742cd859f17b6132c5a28bd2962313f46464ab78b3a166c2cf8bdb0c7614942668b95130616845dd83bf00ce18bc3be86b11b162fb426584b517a6282c55b92852296483255bc59d0b361d54655854717dd18ee2cd859d099a2e542d08bbb156e18ec2464ab78b3616742d08c19177513362cd859d130616845dd859f17b60efc3178bc31c324c645ac8b11183e2f4c2669129090e12340ca80c101020324a46915114161124013820b0ef612bc33d83c917da1b4c32e8ab703de31542318c56983f166c2ce85a117762f0c2cf8bdb18de307c5f684af1416030424687871d6240ac2994c1f8b4216742cd8bbb0b3e2f6c358946517de2d1637f8b4498371fdc60cc0c10952282a60acc15190e142461c4c1589e2305231dc6b10c75305e24384890f0e065429a4c1589ea30ca609c48709121e0c97a456d8ad615b43c192fa980f05349474c0397fa1e3a600c94f095223525e3c5a10b3e2ee25dfc5a10b3a2f0223ec47d090d2ede3b187670bc92ece35887f6975b28144fdc4af17c525f664c83ff1919257e060848c87c3013c25f93a107c122862d0859f0b362ecc5c684a709522f8c73e8a04909b2e5431dc4a717d9152e042844889731e1c23f853487bf4cbc4a741db8c361cac2f2406798de019c23181db0a9612e423383de8a97167c2cd8c89190e107c39c84e71806152a25cc1db178e) (ReplayFast.packedGroup 6 0x144426a8530890b03e42ce84d1094e2e6a241c0f9090a14ac241448581f212143be859d0b362fbc3cf9465109914ae1878e8b0909120e07c8483090b16742cf859b17b61e845ef4483890603e43bf877d0ef2019c2ce85990b362fbca32874d0e9e2e5463b841f18e9120e07c859d0f421e945f984d1094e2e621eac4830b3a167c1ea8be08907019c37580f90efa1de43bd859f0b3611fc241856f1b4e060c0c684850a5614c44f48bcd14a6161465184e9187914ae07c877900ce1bac24184f18ade060c2dc44858b72167c2cd903917cd120e241858717221212241c3d508fa121223fc4870b6a1fda23ec0f900ce0f863d0871287ab03e403386eb0ef646ea07cc06724022c4407c86eb0dce0f541f08ab70a610f8603386eb0b3227d431743d580ce03e43758b110b3218bc23f8a0281f303e4245806701f218142ff9163097217442e585c909060f5458892010b32166c2af85650ac6280c1f085b507ce15a45ce87890a5612bc0ce81b313d503e6588848308fa0f5490080f900ce16642cd84f112d613242888a0307ce2cda23ec3bf077a0eec23e44f19b1613045068bb70bca10fc3fb819b0a6a1e3a241c3d51622480407c80670b3a16642cd898517a6260c286851114060f9c1f88b95107612e46c585e509061e043c4872728a644941e18c1a890714c40ca81970fee1a0c3c743d596224804033859d0b32166c1ea8983090613c41f383f108fe2e5431783c30f6512e6033860b097113c6588806709e21bac50144f18b3a48042cd83d5130a260c58880f917a613c46c5848d032a120c0338a03291a143c1e1886489e3019c2ce859b0c1617fc278842b1729120e900859b0b3a0f544c189851622019c2458483182e121c3758d8a890748041ea859d01f2166c5e98b11172248041ea848b0b3616744c189851b16166c1ea92010b3a2c441f38c1b17290f56588920101f2019c2cd84830ada304c1df86eb099214941f383f112d62e141ea85330fed0f5603386b51bd60f5425cc5ff1075120e588920101f2019c2cc859b0972063c0cd8483090251e429987810e5e15bc264896b13e512e621f8b112402019c2cd86ff09721e043c186e9131e15a61de80670bca0f0c30588a089732c4437f83bd240203e403385990b3612e446983e7091a50bc264856912d625ec58748d38b32019c58884b90dfe10fc1de8b7d16ae234c2f24b57a40203e42cd80130ba22d5a5bec59900ce2c4425c86ff240203e42cd86050786004c5abc96b07a62d5a25cc6eb0ade06340c884b928f12d5e58880670b3213242b7818d032212e4a3c8b570c0a21925abcb11091a0f9c37f843f077a48042cd85e5166f52b44a74b11a40212124afc59b0b3e1ae425384af171a28141f4895e961f2edc2f2843f0ae12aee9aa803927fd282e0a6876b06b527ee19a83a881f3480407c84858b3e166c5f340f981f2061c0ca80c1090a27ec88d859d0b36282c5f78a2909522e52514c72722a127ee24280f9032a138c033859d0b361cdc4fd8abb172a0f9c51492af22a12aee24280f913f616742cd8c1893f703e40c3911a890b03e40c3911b090925f62328c2e890b03e4242853312fa14d4243855f0e5e1c9c0cd859900ce51e44fd4a298c1617fc21549fb89c6019c4f985d10e2927ce1de806712f628324f4c067195211842348c891852182c915497d890a03e429985351405159e5be89ea8a6b1e0429285b48a6703040cd81950b321e3c29983bb07e212041f3859b1802122c5db45338a6a159c243448581f206543c384850a6525ee1e188d38c16219643288d292b326bc2578aba9143166443288a10f1e158c469d22d191522865fe846317fd21962308467191d0f5630583d50026179237fc6b907e21232278c97d082a102464140f980ce03e427887870dfe1bac8dd46ff8f0e47e4271913908fe1bfc2458d8a89e303e403385990fee123431783e707e213c241dd4b1295d13c603384e30a4e13c4345859d1076491489289e890771a2c2ce859b172a1ece253912517d91bfe2ce859b2402260a293c60b079d13c61de806709e2181433d852689e3323c65684ff18810f0e1de8605107503e627180670b3203e43fb848d077a10fc1f383f109e20f3c31785e518b60f0c4ac462fa8f21bac37381970a6113c6033859b0c1618142ff86d309e218bc6448c8d083e1b0c9008b9c8c5f019c305860508c613c66478cad09ca13dc653855f196103e6033859b0d620f8407c860b0c0a17fc245855f08fe16dc209842b173a13c46628c8e89e3118c3618c8c81f3019c1f086eb0f0e47e435a86b901f21792245c0670c0a182c3178c9f089a323a1f0c7871452280a07cc6b10f0e138c00983d701f2491491f911b224206149c1853308fe37a207cc6b10f0e166c97b83de80cf0f8490080f907c2122c3bd84f100ce16845d783e100ce1e8463785a117961bfc59b462f88a2118c64244f18b0e4c4c26ac1850b71019e24583e101f218bc2688067079e161c264851680cf122c26883e101f2019c2c3907889a31df43bd946280cf18bc07c848b0ef647e426083e10f4a1e843308066898317542ec83f11419019e31783e10f4a03e4637806709161df43d084c111a62e2a260c4e3177a121c1f383f1079e198458844bf8cb21b6a245c3e101f231bc2d0859f09821344245911b030e)) (q (ReplayFast.packedGroup 6 0x43fc48882c11efa03c4156939304be1fec1c4918100e63d8c13c8dbe98634f9c1dc83bb16c634ac86e801a91eb34ac1dc83bb16c63eb47dd804f0bf623d47c68ee11c7d23d69f38d2b07720eec5b1801b122223d4617cf7d05a638fa47ac5e1004a175e19582c08037006c2e785d711ea30bc767941d043e086c7a38fe51f1a47d46ca87511efa3fa416a8910985f173c00a910e985b3eb422b8fc483f3185c0fc4c2b896e1b2a47bc8f712de18dc4b84c1f86f2307a613c793184d30a63e688770b61309e05b84a30d4e18dc917494d984626023efc3bd077e24cc603894c82bf1f7c0af4969834e45822abc3b9077a0efc9048fcd1fde3f842ab8968984b17842e787168e4f1c9c8fc4c2387760efca054c218d62121a14bd33325260a5a60fd0e5240d14ae2e485d50c8a14aa60dd29b02e1306619790ee982f2a2c9814a6b94c23b7c5354a3583564c724bec97d146a4dca60ac1b50f4e0c9c8b84c13942250d251dcc1105ca28ea608cc111c4a0b4470a4c11859e0b9c7724c0fa79e165a606c27f0709302e2a48b3a981312cc601c549063e3c3a600c37b241d2ffe193830497fb41dc85d85091d0d29362bb85830afe29325fac57f155d2fce33b86790f1d2fbe9af916a97db17249e54bd18bf62f421f6c4af092a26aa093c3ed0e66049a5f5ce9b1c3e0b547274be99502151453e4be7a392179433e911497c71de437c42a3a6064d8c1514be188921fda5efc5cb27812f763be911485471ee41514bdb8f4248fa5d4c2dd09fe2ed2090c121175117ce84785f31e1217a47834bd1807a2f425e9cb49095a27525e8d29507892f2e9778bcb1cb213f47314bcb89fe140481e4ab38a8a14dc5594bc78b2e164c5e1c55f0a312f066b08592971b176c5c64bbf87760fb48be4b4587760fb45a24bbd892e2a925ddc29300f60a325dcc77b0f0e1b6a2d4c4e90b51002619e800904812ed62fd8cfc97633f447ea87391fb12eb635890a0838f0f440e383ce97531c9c2984b9d8b7e061c3fb867b22492e6e90f800284e709cc76a826d1b892e663998eda972f3e141698e46914318d44504b95849a2e3e3b4835e971b09248454b7d809a2df25bfc32b27212df610a8068945728ac4dc4ab78a1a2ada338c44916fa19c22b1c6830ac61122327c64f0e492df621d923508892d662ea85cd0cc1110e2b18442907308248e980552229130e28f86130e72139c37084c3000e0f9441c887f0e01130e37085f10a3e1ce4261884f113e1c025abc46b1ef52cde8d480029623182c38b4aff9996087c9cf4ab78dd6294e2af84de947728ec16982e3201128ee73182cd1ca9283692d80d694070cc41d349fb833e024c95847e989561fa24fac7a313f50f562e583d493e7367c6a849e98a221c4a4c2c17326fe05ba4c1c511199d25f651c8a35275a28ea4bdc751045925e62ea85cd0ccd25de0c594788b4f169c964496b8b9a1a624afc4a31e5d0f7e0d783de91a7146c70d851891571b84077937882f7144406ec60b07ad035e06b817b01b922862a48799096222aa27cc4fb09f2391a434c0b72889219622b910c903f0d9c92f8137103d216e2569246909b0b5c76b483b8b92175438b46c7896e1b1c8c9420f841e084468e47b39a063ce23aec7990b6612dc3ae477fa8e238446f984631c0d1bfe33d84488d6b177c2e886a08c5f159c4a845b58bfa166434c459f9c0611ac2318dee8b3b2bfc5fd45998ba6172c331456d8bae173c33145698bb2174433145678bbe174434c45658bba173c34c45358ba6172c33042a9839a0aa21cac3950f4a1acc3c745338c02187421486668a5747cc36a415982b235f40ab8db289e3010ca5144d583863aca266c51f26d513062559496897303bc27a848b8dc21312242c60726f9120e02080a488ff1fec11f447d836e04aa215c7270a59104e434885a87e31c3438585e481f347cc36d40c18c3a0fca033c3f100ce03e406084130c1616e42db81830f4210ac375850f0e1d104e1f880c100ce161c23e40c181f2019c20985110b3a1684060859f176245942ca40f9818216842ce80f91781104ea0083f081f3104c03386050b9603042458e0501f1104e1f8806708261ba4375847d0b0e13c223ed4130e25104e1f88067036e104a215c56f0ef216da209c5b9266a161c38743f181822d6207cc0f912fa323a0a5c14b16fd0f7e1be92c087ab176c38b40f988d6118c61040c18182019c302860b01f21dec21583f107aa21942af91ba87ab122c060c0f90ef610ac8fc84d108260fc41ea877d0b36130423e83df0bca10fc3fb80c11422159a23ec0f90ef610ac1f883d500ce4a7423f442b88fa167c209859b12ee25e41f883d501f21df4033842b08fe2f8c25784a7140a2e34060934288ff1e7c387442b81f2104c2cf859b085611f41ea897712f20fc497e843f0bca257c5f1879f0e22019a215c47d0b3e104c2cd897712f20fc41ea80f90efa1de403385110a1a11fc21f85e5085652b45c6442b882603e43be859f0b360fa4246842b0182191c5d6447d8826019c2cf859b0c1617fc25c84331719104e1f880f90f4a1de4033847d0b0e4bf42dc843f0306435c2b7850f10c90fc61f8859d0b362fc21f8c4cd01f21e942ce848507e213445cb43f181f21e94241873707aa1dec03383fd09721c3c26a841310760fc433044d58a1e) (ReplayFast.packedGroup 6 0x495444ec49f11991b16362889d0d19259e19186370ac90aa60e781cd06ae0d640c7878305510ebe2f185d1075d008e2f180230ba2004c1eb84df0e2e47944b9495fa4d216243bc924092132424472495d834a0092484c09312ca21a44a14907892a12bc46648af81961af41544413882622ba2c0c1cd039624349ab913326063c9c2f181c90ba250dc2c091210ace18bc863890a8b031df42e880130b760f5c920878324d207240e6856712a2431c3178907121210dc2c04951839207349da8efa929b12cc95b494b8392073498b49498d1625424a3c65922c525160e781cd06f6230a49cc58324a9085e2b48216926707240e6813f0bc3159c146414d829a1782497c3350e2506c60d8858d02e1249e3ca8f04923f26cc4d6853f135d24661ad83570d0a33da48ad1f71ad9244e76784e91d99244630a85ef042618fa47bc5fb0bda3b4a3d9c03b0f65225e59d84b71399203e4078e4490cb38fc27c8e40901f3fc47a68ed51f06084c77147df9f9e3f6471d88971d951ed601d80ef0f671ed41e247b18f6243d47e3844d1f5d1ec67e18fd308aa3eaa390d0e31f4d185e00a87650ed2437a26ac61709a91c5616a8e9c880f101c20784212131101e6b184071ab505660ac90e68dcb1ac408346ab834606840cf89de8bc3073c0e6876b06bd177689093ae8b9f2cfc1b88a508b0336e47d484711f9515963cd87b08aaf17f434c45218bee0f1205dc6ab017512f63cf938c80431c8401043bf8b02466a107c20f0f650ef67f688651f8d0ee66c7904b2076115482f43a99b423622010c4bd0a41006e1bc88c2802b006c6118021002a0ea4a2c8990875300542f085cf07521c5474091b7260a155a1d4c3bf002a0ee428985e10b9e1c42012c6a712bd005600a8025132108ce19b865b046500966118021a7ce260429e895c802b308c4c08015004215044cb4021a7ce257200ac025004200546f88bdb014903c637280f0826306ac098816e804b00941d485cf002a0eec88743a9877a16ac61183a8877b15944c843bb866e04ba012d3e70776253440785650a3a009415585cf0bba0ef41df894b23f6249c3508915055a24e46038593035630021ddc94d101e159428e80250a7a0eec4a588f7055647ec48f85930aaa1f7c156891091ef0aac8fd891f0b9e17740d586a11222300415689328777253440785cf0bba1a641dc83bb085e253429f8659132d239e3cd86ca901f0ee41dd83bf11ce203c47b845f123237b2473c3bb077e239c48984591c12147c6fc49198a3e379a47bc3b907760ef41df8946901f11c422b880e91cf0ee41dd83bf2102147c836480f87760ef41df8df50a3e37fa393c43724cd0ea69f3894a825b301c2c94025984626042b280250a6e2642012c9750bc2173c407812d0e4e0ea447389190bc2009447b82c103563062489c3bb077a0efc856851f21251c9e393856587720ef493685648e4f1c9c4a6853f132115962b28de88e4f308c393898091ef244c17189488e4f23dc0968727128a27d44cb48f7825a0ea61d4892f11ed251e839851f20c924be22c83b907760efc819851f2059248e25789fa91ef0eec1df8ddb0a3e377a45ec0931b091c9e1b889188adb15544a343a987760ef41df903f0a3e411a096cc230e4e22f41b085e1004a173c1d489670ada25c438b88f705820cbc09648f7922625241748c328adb22f41d489670e6e14fc4b68e8124da173c2f08715004a0efc61982c1276215b447b8c390a3e43221d4c5e10b9e0ea439b880f8e2247aa0aec1a1027205721d4c92323d617842e78711075247ec1878361066a2514497898124f2203c40e88291322163447381a107310ea68f585e10b9e1c4401283a892471c9c2f08025077a0efc612892305820b0c603896f12fe30640db859292df0eec4b78c37186a30ec22c8dd105ba35fa61dc3bb077a39d416e9024986b0ee41dd902105ba39924b7c3b9077a0efc28f896f186a0ee41de83bf05ba360473484591cf530e61dc83bb077a42546fd845920dd30de1dd8ec6986b3c0478a84591b2d25be1dc83bd077e409c6ea84592045248e393896f124530ce1dd83bf2032147c80849238e4e25fc8fd892307720ef4117894506223fdc6e484591ff5309639385e10b9e05ac8f58711184a25bc4c04c258bc2009460c82c092df0eec1df891312920b747fc851f1ff925261dd83bf1dba147c76c491387760efc726851f1c911c9e39389491846244a4a4c5e1004a2524160896f0a8214f45a78915065e1ca499d496fa7ce24424a4c3bd077e25244b7851f186525be1dd83bd184a403a4a4c3b907760efc806851f2015233e10d8bb4825b15d41dd83bd077e4c9408d8967025a060c0d981b7036a06ac467896d128a164429e8e990a7e15cc4a4896f12e219648e047278bc200942e787110e4e0b04618c32f025d1c9e2f085cf07720ef41df87110e4e244c618851f201a30ce6e68459202530c61dc83bb077a403c8058c2588b2372a45ec3b9077e22f42718c2491eb23d47674b63a8463b3a47acf6304c636fa0c9c1930f1d0ad6394830681e303c419e82b522024602461c14106ad1e8e17282e31d350ebe38893390e2d0ea619782c080e71e8c1d4401ba7ce178401285cf075e0ee400a83bb077a0efc6958fad1fb62d8c7dd8fc5009e00c4461801b041a23d47678c31123e))) (q (q (ReplayFast.packedGroup 6 0x8e4c7814d0476007c2ef87a90146111c2dd895f0045028e36080a3019f448431740a38d8207242e8801f0bbe073400980a3019e238211dc23b11b9057e01280b50d52006c1b0815e8477053411d8965033e263c951822f12021b040e481cb0ad2265477c8c2688f7391c71782d51c250cfe2b482a8847705340a7801b06c224220afd44d067e4a0a0a6cc3f047611ec0a6898f003623940af894306ee24f20afc01b06c224e20a6cc3f131e08ec46e847b11ca057c49e814d130d057e48581a700360d84012809102be4aaa23dc8dd0476264c42488df072e11ec3e587dd11ca006c1b0813726a511ee0d38025016a03644b8809308f5237e19d823b0702006a424cc3f131d11ee471929111bd0a5e1788902847730fc00d802508f60df41bc88dd121624f44b2898f0476025414b447b987e23744a1898f12ca009400d83610f3a3abc92b88251092495422e847a987f49b44c941d581da075261ec945025530ee5948b2b0a6e2c9a61cd3fb0eaa25f4a184c3780b6355261ac6550c961792619c13d02e13096043868704b1308e17f873497ff03240134be786e6495218cc31907392ede1af819d0536489a1c5c58b07152e363ec911719e92c3e33d86070c3a10a41e9800d001e0fe422481db12fe44dc24240018002001c08444c581de131251dc5d90ba2199a1a8c351070127ee7028c0683ab07040ea46438b0e16f40c293128c831bac28791da8b83190c2e08640932f00b403444138c425152010c4130041005600a8be68a570054295464f802a193a4c8c01517190fc600a83f093030054587497f802a2eda0edc01503b5052e00a814a81f3005407c413d802a04f2392c0150e4925f600a90de92eb00549464089802a02224b9c0151b1525be00a8d9892db00547774955802a3ba24a5c0152391252600a91f2928f00548454177802a05da091c0150245251600a90f8804f005401345e5802a1792268c4d1240121364268ebe927700e438ac6e30e2924de3548d4e91a3234446a81a91add24d63cf8946926714fc8244931804a07240e581ef06263aaa496c7830db5064e0c881928bbb073c0e583390bba241244ec5cd11390efe0d183be91cf1aa44734921872e25f2487c361147524369ad8976855f17bc657411182220aba05dc53d0175241672b801a91df1e9c8a345a3834a490a1cac5a3072901b60a3806c91d71e749d448af80ce318a061c015052a009406140d5834e035244ec5d512a9217618790f68f931e5c8e8411587fa04523bbc5851d4d1dc62808f2486c70d8c9d646b5819242da2f0d23521a5039e073812a8bbb1e041864215841e3aa4760821519d50ebe2f185d10ea21c421d4d4171d950d062238de8853306943e487cd100a208c14c877107410cf66d482611b190bbe25780950d22471209fc32b05dd006e00d825f0392073435a8f588037242c00d813f0392072c11685e30ba2245c1a088e506e20cf47d383370e210d0648b93af0116251449e836307520cf47d383af131d0cf60e781c921c5006e00d8942827f04fc00d81c90396240419e890b275e027c73c8580867b240409f890b0036177473c8341127a237419e84ad10ba263a2eec1c90396160679d85811d8516860a1858b24c5166e98a85b087531e74012809f11ba12b4757438b82864afa1a0c1c9039a1782194c825109211ea09fc901068224b40e781cd06ae0504472802503de006c4a181cb1e760dc448b401b803624cc09f890a856b073c0e582b4827f17442ef801b027e24cc34d83288683073c0e581cd06b20d5c3c0912e865307240e68f588037280c00d8901071607240e589f50ad2341a00dc1c90ba2177c0e6801b0d363d64485401b8036242a15ac3290569006e00d834085e3073c0e58bfe80370bc401281cf0392007c0e581cd0026006c1ac835701461e040c683a9061a24040f7892c8b03084468f438b8f4e0eac2ee434184be007c00992c30146252a19fc08b12910bc648b890b06d224f2177c1cf03960c12072c11d01c90aa60e481cb1a0d009648682f1004a3c9c44e833f094225cc46b4025921a009479388dc804b25bc48681cf039607349ab82a10f0e1e0c0c7929706be009447788ed055223aa067c69b218d0096486802526ae1e1c94b877d019e49ec48d40cf921a4d5c0e581cd004a033c0e787830542063c1af8931121e0aa61568f7a819f43ac9ab402585e2069c067859b121a22bc0e581cd05520d041c5896d004a4d5c15087870d4a02bc94b82ef12410e2e154833d839e07347bd833d1ec10d064b989928553243417882a9039e072c0e6935722660a843c192bb12750cfe45781cb039a44cc4b142a9834e22bc154925512ca0096434847300490aa645781c9039a0d841548935067e24149d7828d01161a2c75a433f8392073419f8eb504d209bc75d433f83920734133826d1d750bc62c0890d115e25844b788fb12e6262435385a1039e072c0e68f2726ae0a8446a889d0f0e1df43c180af031e4a5c1af8925126e0bbc93d893e85df0e2c0e781cb039a1e6c0d28f7b1ec23d0c19f834105de0bc43bb497383960734899496f921a072c0e69133121a22bc793896f12e2227446b84a112c525c60e481cb20e125be4868f270b0207240e5898920e222762c0890d115e25bc44e88d492df160448688af096e128c4b0496d9d32) (ReplayFast.packedGroup 6 0x23260c59360918f062c5f748c583162fca460c18b146922f60c593f29143062c6c8489f83164d7a44dc18b290d22560c58cfe90fb062c4f248798316524a42fc18b1b2521260c58e0e8de3062c378483d83164b123f3c18b23bd1f760c5918a8e9b062c3a647d5831644da3e8c18b22ad1e3e0c5878e833b062c0ce42f185e22ab23abc18b290e3cc2382c7250ead171e2f587050b8e18fa3e5c9790e21130e20685eb09851e362ea85cd0cc91d1e595853f16511c6e29e8bce8e0f151429d8b408dfb2cec29f8b388dbf10b430e86628d8b1734331469d805e0844674466f8bee3c32317c5f723d9178e3e389968bbf09e48d345dd801e11122b4c6e119b1153611591ae83f335dc0fc442799da0a5a1cfc02f266245fc19f438d88362f4219fc02f009a08440344071845201c218fc01d04b50bb620782ec860b45fc4cb42f195662af2177c61d07f50bb628f829727424d9216ac61f0cc90ad62128069020b1f5408242a980762e6a14bc51f229909ae01c9428846715045e64217907a109a10ac5db0b9a1a72107c7c5132d07de303869c83eb484c05441c9801a4fb2067c04f019d06fe3c6894901f21b64324897482bf1254a2b414d8fb23862067c51f01de153442f87af109e4e92004c6e30be219cc383889f0ff603a400440a38456467a033c5ff0ea2352a011d153180d007e48b801f24da019c10780250146008c06788fb03de2492067c067041e028c01181bf019d008e00f926d03ea18b40af801b06c2073c0e58b99060a0bc408d830f061a1c6c01188c911a22362011c11b05e2072c0e78305041e008c00f839f0d62072436c81f705aa034c0a641f782be019c00d82890bb907260af8067003e083c0e781cb0ef61e9c0e441f582be019c011801f0d62083c0e781cb0db64a9c3bd81c9a8720bb20afc023003e1ac43cf84bf00ce083c0e7941323f6028c0a680cf039223cc0af88fa839300940f780611239033e01288c503de231a033c01f0392072c119801f0392072c033865d0461019e107806711b2254c067898b02bf12cc1cf413f88e63eca033c01f2522006c1b080671192232c06788d5094a300a067d26d003d019e09f80cf003e019c10781c9039608c40af926d129e06fe256839e82bf18b438f8f1924da263a067c01f118e4a4449581c90396246c118801b06c2197448e926d18122492033c01f039e072c18781f70cb64a4418280cf00ce0c7c48d40cf85d60c54033c92b0622250200fc01f019e019c19f88c480cf07240e58231003e235c0af830f00360d8406788d906622324346882311022084456881d041e028c1068793004a1aa42e885d90c5a19841fe814d0d8a239c033832b061e23644608025071a06fc463871f03ea21f43a0806b0cde1b7c37e87e682bf007c0678ac70392072c10b88c4819f007c1078025039e47ec46380a304d607bc2f183371189007e0e781cb02be007c067892b060a0cac19f88fe819f033c0af81cf03960a5c5cc811b060a0c34195877b0ad20aa4900801b06c223c447c88fb042a24ca14bc0cf041e007c0af801b06c200940e481cb123624a417681a5063e0e64411888104620ad431688e6819f007c0af8025016a033c14b82f112521aa43c985df124a069c17745df85e207240e592a30ad2341c47640cf80360df4067426b8146073c0e4826a803f177c107801f05aa025404987470c5e23823a3c01b06fa242a00fc01b003e004c77d837d0149177e107815f05d60bb40e481cb04620ad42ef42d5839e07246c68daf05aa371a2efc20f073f073c0e48cb4856b177c15a920128021de448285570c5e254406742ed86722a1c2f1415f82be0cdc563426b85da3e1416f8ebe82bf083c11780a3039e47ec012815f282608540f7839f1251057e01280b500360d843e581ef123624a40d287470d52057c33586c9250609ac48147cb804a02d400d836111e223f40d287470d52057c33586c9250609ac47440a3839e07240e580a28e8f0c7418888ec829b073c0e4814c8bc7073c0e483af9f263b0416a8f72841f178c2e8820f075e1c42107c20f12e224021d7c1c9039625ec1184329862a228206cc1a701b10c1e80a8f1f05a63a22107c5e30ba2083c3888023060e006c8c38bdb224218bc1c243078bc6007c2ef86b10f4a0ca489293fb0b6e4cd42c3818717c1083e011820f056a1ac40868328856b0ad446b84ad13110ad625784ab11a9083e0e781cb041e085415485690ea21d1c18382b51252231c1cfc4b712490ad601281cb25e5085647e88c5096e23ea107c0230392072c35883290f3e1b6c32c8751041e085446284b311e5083e01186b106521e7c36d865911f6083c15a831d127d0ca62f185d10e210ad647d82a911aa253c51d80610ea23472107c8fb0552008c2f181cb0f4e44948d183af056a24941078930829b33ac9858d1a81473cdc75482d51e9d008e0a680a300460ca40a6802324da125c25689608653125c4b1414d919a028c46b8023092649b446a40a3920e008e012814d0046237405181a7016a1e6442588410fa221c444a80d90b6211cc9ac40a391ba05344b2924f004600943cc80a311364d6422d845f1b0908ee2c188bc814700944b281a7016a1f3c06c879910f216c422e924e8047008c0a688dd004a02d4354801b06c225944a1879b289a4a0c1cf845f0651)) (q (ReplayFast.packedGroup 6 0x32b61998380995738e422f8d7c995334cc20d8fb4994f25fc37c42bb849a0aec1ad436386c62d6a652c9210b5d328e9c88230987f252461f4ca18106097204ecd2d1e9208447684099813202744a28d0a955b4234556907f09d5327e2e4901e993b0e3c19c471b8a86152438d45618b2e158428c4c9b8b06291264cc57f16d91cbe397878e8a571e7c2954c9795ea2b823c5c78b0579325637580fc880733cc20182e313e52b7e359862286430c841918ade86970d2c15f4c9180b2081a57dc6510bc924ae49585e4959b2b345694af786962282191c31d06462d3a57ac37114592bce8298ddd08e240c2578c50909ea40ca577caef15e22bec29d8af495e3324429b8af695df2bcc5778af09927118c2358dd88fcf08149ad87e699231514577c53f15dd2e661f88526829b05345cc4c8f8862323602d812a88ef11dc7cc4a399dee351c10f905c84cf366c1338ebc84db09b41308daa94630dd451c436d86da28c2517c36506e628ba645c35d028a246c1ac4c899eda37841318ef6990f10946914c858582394a641c79725bd1c3e4bb870e990314642c74c7d9b8e3b5c1318f6a889f113c7e84c7b87220672227cfc5089e3f8a099c1331a4131e66da8ec504c63d6a031c02f00c50fee2fa80ed26d1016e02d811d07f5259610c896489ab0ecc26a4a7b9f2a106c68f40bb94fe29d45378a81017629ea54bca99152e14dc54e4c77957e41245494c75a0c640ec730866f200d31ce0f281e30b96003c2234c7185fe2faa637ca8f153a28742c1838698db3e8c68f82191e7531ae9fa8fb298d33b0c7d1821f1a3d186e30d873498cf38cc1748fa698cb3e947cc84571f290dd61b7837514890cf698b833d04da099c75b427384e63b0c6d982711f4906ce33c86a081cf06cc0734c6394ae2e8262ec6d90d5a381418d4c5b9466160c5954c5791f211942268db898ab00ec7094c0b969e302c5934c538bea339a5abcdaf16ae3e0a628c6f112f9313e0da8e9686131aec1844c4d8bfa1a82625c1950dba0a9a1a6c083069931269869122988f032c51f9318988b0d1c15f85db1b05310635d830c846b08b411a91b0987f1a242f24c35a786164a3b4c7690eca30d261bcaa517d60bec1af4c2fa3ea4cda3a2c7930e891db644d876c984f17dc2fd91911e6510161af8765080930262ff89770e21123e03e848e980725dc44d851897e733dc1d44bef8c3a52325f5c3910f1e24063e8890097c31d941af4bcf8c0a2f36462869a96731a1459c4bb78ed63c6a392c72509792e6e4bb91a2972f1ab41f892869683486439a4b39869e095a594c89b23b524b611b823116fe10ba48ac7791259233646683f885e324541784b0f80b2080a574d3b905812b9e2f7912c95c71aec3c7498983c607940068988958f217c6834abd8fce0822559c50509d52ab6275850921192a9633c89018eca1792397c5a70e5e17922adcbeb1202156c7954a878bb6096a51dc60711751cc642291fc880b1da42f24403880639bc67084051ced100e398841d0806335a398ccd50822399235dc7310e5a179235bc295004a1aec35b83f11e5128d63a4874f0f1d261e14a80250536094446044178cfa1792205c4ab13a50ffe4c3840b1a820ffc69f440b8816105c81640cd80fe0332204ca351a9210246a14a35946a410c2059050946b28d4204c409084635024cec097012a267251ac411208127ee46286a0923308ac219425580f6246412a45c78e72171a4c4c5c904110c0e9ad86f1060623142f241ada05e262481840ab80821acc6e780a7035a02aa4f2c22923dd178e27f8e230f6620d400385e2912f225c59e444b80f61a1c8e789fb0895265654983731449264e16e9368931f06ac8854989a05e26224c5c6070d410aee15d85e4924b249482a4989a09e11548224987a082350c202903091832514460497b8082029a4b8c2f727212596026861527b51d6e3cf875b0db5258e44f80a6927b1814350484d927a21324b0c60b0a1e4dba4afc2dd05c23b5a4a9c2dd1d9524fe4a287d6822b045449f4951a1b23f5a4a7c14b0add250e96688fe928325fc2b549318ef61e1c36c47d381de344428f8d750fa5045608a893115c5045608a849d15d924fe8a189bc927b0ba45cb49399eba3efa499ced11eca09947f6493189422b9a21ec5f9007210f23a3c747169d1c161f8870483df1c7c0f7492b8b4a112a494cdbb1d96098c7b044998932274a492c2e91cb52476174905a92371bc4160491792fe15c2485c3910c2e1e3a484cc2f1d9d241e88492610a9d0a5e28f80ef0dc24e8c14b47478e8e15242a08b40920b0e3c3d3884892070b8c1728e4692032fac17482d3203523fe8e38ae915ca14fc57348fd8d624a1247dd33f093a12cc55248f99b6a3eac2298fa891e7338c071431b9bfa4ff47e5844d1f65047e08f80fc83df07bc18d90e891e339441ac48ed8c0e0052474c3472211016602c805503391bde07d86f71bed239620e821f1769238e02782210822265a470c5eb21f9237e2fd8d7090df17dc910452185ae35e2281c50910de468429044eb91be13ac74985031cd113ae27584ed1ce5237e9f78e9e897f1e7c25f48dd8106067246bc8d715d52366174925091af1a445d248d59dae3fcc10f8d3291a3370c6da841d196d062e0c58bb6919b062c61b44138316104a465c18b161d) (q (ReplayFast.packedGroup 6 0x12a425289ae9a47348c2308463219939f6040819c99a72a4c1b78a8497df429c103463da3ae18f2509c89f014928168bb8c3e93ff2fbc2f281db19a515164ff8545140a14ec5094a978d6635ba2a1c543152d093e12780a4985b2f8413e835a96f709342f24689985a3f9a127c07d049e1a22503c03f23b9132e26585188e0f279c5c284a116f5015e02b80c08a8b151429b8a068dfb2d3c38386fc977b4d3c5de89ae9677128459d4e57a79a2de2491c79b12452ac63038e56955732dc0058d2892bb26a45478a9512ba2a7a398c4250e612aa622a8fca916322c47db45438a862ac429c8aaa8a8714f42a18aa89cf729fc5a7853f15010c8e30e88cc86430c8c1908ac88dfb1bf45a74e79891a03249384e77a3863e2a73ac60123dd266604b8095133139be4d484ad153939a635d8bea9ccb03b41584e63a56a179241cc61f10711cc66988ceb04e232da032c03100c91c263ec842c8e071cc43ec45c38e12170c3814e6183a6178a69dd0291a76087c7754e578a220f3a72ac0e71391189e8988a8b0a5a14bc31390ae9ca3187433242cb85963afa726cab3058539261609153024138963488ac0881712bc2054b6586d62d925fbc973090d0e8692183a11eaa2fda70ac4652075173e2e78b6c9c1338245b4436786ce2db2704c37114912f2670483f8978b4bfc5974b61967a15945904a5185ca4e22492c9251de50d9e528836716c1293e462855689472dac25089e2893f2f2424f8a1509462f1224fc49f096e27e23bbc777149d384639c826a921f243c3904e0f8f322f5a704d19d0825381e35e90a09c071eac4624dff8876445a2acc1390ab1325e0c68c96927724ec7e84dfd8d8639126fdc26b1e7937e60b38161033937d62e4921a9793285c5fc84a1179137ce7198fa705ae3dd26f8ce3b05ce3f626f7cbd11c69372e6e58e1297ab3f9c7d684631fa12ace0798bd4955b38cc7ca8fa70a063dd2275caad09d6141c5594ded9c36176c5294dcda1360b0c1a9829091a738dc6e68fc090ab146428d88d30abe21526f5d0970dda31ee07b80f318f60afa6f3c2e91d9d257e4af8ec11c620ba47c94639969e18e453c8637165918e631c944e89c30b8c2704de19d8e3b346b98ebe9aab25ac6aa413f9bc236d409f8fae9bc33784236846f1b8937867f68ddf88e237026eed0c7068e09ca270c2d31ee910fe46985190bb610fc2704ddb9d8637665e88f949bab13fc2728e3c8d0719fc34187dd0b313746376871697872f0c28d4b35934e2a0c25b8a80806f0b9c7f94033806600ec01b8d7c936326c42578495139526c64ea8497166925664ac84ad095626c24afc95f1c260b7c7234dcd85d23b1a6e5c2e71dad3726865949508150f3648885ef0799254e4a98e3a909b21347694db987aa435a6d5cfab1d963f6446c8e3a9b534d1c1454da7848a0e0238ac7151ef5319e6338ec286e70dcc5914da1986a14626cfccd90585366671d82e91fb1365e34286811469213672182e91fe51ca61c9872911890fc63a783f088f7213423d4d939b2e36646c98dc49b3311ac2288db89b2f36ec7e1845f1fad364e2298fca9b23114c7644d8f8b0629226c5cd810aad2b8e1c98ae29aef0a8c6bb4d89941610ea3b3d363088e11143b38a349b0f32cc7098ebf1e263b5a60bcc172631080612482009b03174c2e586649aff0504650493b9c763b2c7ec8f7b0a0224ea6bcce3b0a0e3f6241fc83f276535de21d8a0b276520fe505883e8d8b175436249139226384a6bace2709d23d1227cc4f910ca14047f7485d8cee50c239dc85d0e763e3c39c8f929ae325cc24640339b6a00cc71a4d6f83fe25b26b6d2350fb1358e7d58f7b1fb2140c71d4d618a063afa6adcfa91c6a3b147ad8d171f69080610085e492d7176c4b54d558a3614642c384e09aa31f6431485e09a9f390c76982d31f0135267da94771f990fc63a488c507e1325e0c2816e8bc7106c2f148ed89be23b2485c79f12151ed608d930e80130b4400444f389e61ed200ac4df002928be3488ad4944f28bc513437586ea325a57ac36f15e928be1b78a2e9a8f19ec4c54b978d5e2e5a622c27d1889140e01d85029323172c4c84b9d8d5a2e7244ec5db1139255626f8954928f137c4a3434b8dea0d2a6a1c03d266132be251924e80db1d8c03644df9e4e007a224c55f0a16172c224801d0b9a137a2adc55b257122ae27a88aa8f271e4c91e4127824e38625cec7a517391fa62c187e890fb0884a4e46778cee21f2135c61504d5315e9908caf149d23e662b88f91f8611646dd4d419d8a3ecc1388db48577384c72282711af905160a282ba9a7f3e7c7f38f7d1fd200247b14d359c6a3b141698f76987f039c00f8c3e9a47422483b8467210934767d68e3f1d9e23647f44d118a32146c2c584e09a173ed476282e91c69167e2cf8fe69a073ed47bb8ec5127638d264ac6ed192933fe4908b6888ef3e5c23b8f9a99fb11b47e94cf3976e0e02676c5730ae233a62858596985f30bc3334ce7851e336412e4ab389de2acc8414ce199c237149248dba99c333847d584711fad338623584651f6533661478347052531463cf81cf0d9e314266bca5916ea0dc45a54cd58ae6142c48b4cd3913614c2662c24b06bd33066578a588577006c15d835c97ab03dc0ce423384662f52658c01d0292334a657c58517ad) (ReplayFast.packedGroup 6 0x14e19580530461037e04f82850d160c3c21981e90cd6037c683858481bf2fb41b080df040919ae21981e9013e25ac5f682850d160c3c195823114d6082c00c82c108f507a604c809f04fe2f7204fc1e90866097c3358287013e1c844918e870e5e33c4551492383d219ac140809926964962390c1e90cd6027c14380990866097c19582311d0e41ec9c88afe8cd7038c0f4c68b061e1c840f4866b050e08c468384330b0b26a45478a9f14e2069425785848cd71c8404c8433036e1a2c09592191ea6045c64b8d55124507a63908099036e097c345830f03d20a1c2198a6b0cd6243c44c812a8cd74d6c0db832b272224da0f4c721013206dc345830f18221f642178a6b0cd6488c0f4466ba6b60c3c14582390cd6294469c82f706a62c3a608c0990e424d6c0db825f065608949c8842f126f2bfc5f68bc518223a1a390ce990e4224dc1438ebd9a0e10cc55149378e4224dc390828b048e3b62390ce990132097c39082870866504c6d58ebd06711c8674c809908661c8413d8bdc8e430a2c122896b178a339468f8fa31d861c8410f8a789d33006c74c82311322182434c4e9981323a641408bdda40244ec5ee4e99844a006c04c81b70516091c0228c3c926f09ec89d82a0837725ac1038db923460e4499c838081bf0c3c0f682f708f627245968b1f126e2c0205ec1bb01be02f45b3405383764d6c0294c1182822252535ca8314d52fbe5f68bee80a7014c74c409981320a040718edc94a31c845288c1087cb14741f2466b951e2a7c4d4866b14e13b76219809904f6097c33e90d714aa36aa76dd117093d3b6615188f89d7b0bdc4878a829d7708c4196939094df3b147d8821f1a41269e53b89a70cd629ba637cc6f06711ef63de92d50b2d3ad604d80a1004d3ace7d68bd11d9d3aae0508a4c9a730bdc9dd4355859e138475f409986aa0264144801b18f7028404d8a4d835630f204cc30f06aa0a1c14480990462341c21994351a71081e4b58bed18f636e204cc35508663a1c5f68289003602648538eab04160cac10345e19aa217848ba472f8fb22bfa2bdca4d0af61cba57fcec31a3e00bc57f4eb19d863e8c68f8f971996013c9cc4b7f96fe08c257fcec31f46347c57f8f969d5748d424f8f9a9d4f1aec2a340c98912121c064942c8b9f35442e74e9fa46a33d44a3944905413a76112917a9c973a7472582e7202d3a7616782d11d19173e4a385d50bc10d662e7836306b213aa74dcd8d17a236d20fdc1fb046137c66f88f9a98c7318c9258fd298c749746da84611b752e1e6668d211a36140c699416f831e061c0b74b6797da081a1aac35512bb18249be88f88d533dd47198f950cde3e9a1aac25f05161aa41aa820d06560cdc118871312ba4e44217913d1dae3ed47a98bd092bb1c4c89d928b246a44544ae9165086644f44fb8b89217525763c18713236e0e041af915323ca10cc5c546a9808a0a2c89d928b236e4d6c2b3830f06aa0cac19b823108661aa44ae8b6703563a625b3c381176e2f8463191a308f62d9a4aed13b236e48d488a878306be0e040d592a10b160f8c5c346a9a77e454c28c435585160d8489d928b04be1a2c1878355065e257474d8d0708662a3c54f8a71153a1aa274dcbed04090d5689d91b7061e0ce408d921307023a6c683843306a93a6e19c82f717c20d7c8d18783222a1f640a68d1d08f610bc3a34e9997da2252739cc571f41257614583610d1648d4219895d13ee39467658fd5043e349a637c12705e10d5654e8c6e83270be417d83550326067263dc3f123450dae5978a4906d62d72611c38f07220d8a490c62718450d8e63d892106c534e66378e8719e131ee4908b22977f2a2c5df91fc953b26a454f84b715392ffe50a84af17f103160628bfe97d301542464be597a241da5e9c48d018a1bfa5c3c0890255151ea1c83388a73151c29c8be496cf2cac59689c9163e12dc1c34a6b96022cb44e48a6b163d1aa6354927c96c3272425b8b2a96132c845b081a5139901b603682bc952b17f47284a83965a12bc4e44a8185c60b947394a478866472c2164923948e2d9c5c38b091246279a1b3c3dd06cd057e54f8a8f02be2a52535c1a50b090d560ce83551c9929564f784af1749294616682e51a72087c80e477780323652397ca4d0eed1bce08e85310d931dec397435987ba4b641ac83570de644422c2c6a90d9115ee2bd858514a91cbe3c087870e5d286e1608117025524965f48924846708cc5c44969834e036a492cb3515062a044d38a6f0d5225a206bc09301ad08ee5418a81134e29bc11d8a1a8cef19dc2ab47898f021e1c3c4872e8a9719ec2a548dd98f60b02119c71b04650c8619089248817102c5e948c7921e454c8f2432194a23c8c1738e1c82d30c84535416382d2058c463413191ba04c2731c67b18992dee4bf85728c7b013430a863c951310141c0483d907a2dec5444cd79b663e6c0698d1e80bf251402f430b8d760c2a594c3911652301a54dccd70966460a54cc01907f124fe0c7848c91bb028404d893e80ff01fc46e4a8d894a12a44de4a89907a398a515c0111ee126764ce8a2a818303041fc801701921bfc3fb4021951a2a2454c802115353a5e6698a6c9d271fdc5fb80c907f1123e03b848e9d17349c7658fd511ca3eaa6bbcd7d01a638ea043c0871aed3a1e7048b2e9d03)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13b4742414b80360054078828504fe052c2428607093e2a3c88b84291d7607a20a5c01b0c0e1a6433c9383002a03c4142827f090a0ff412f8c611ec238ec7ec8fc31d961f7468b8a111fa20a545b382f7272210c2096c12d070103c600a814b01e251620a5c01b0c0e1a6433e845d0036181c34c867d0cf24e0c24280f1002a1cdc00f825f0296478c14380410a2e171c8a98907221203ec43c8e1907de33c20a5c28b066e46ba078c0152826006c30386990cfa19e44b58bed090a005439b825f01e2478c14380410a16052c98d85c7065e0afa2e3c90f081624ea078c01b0c0e1a6433e867912d64e0c242801504be0a2c02191af0c6613c4667914904560cb41fe84e30b8e05bc98d87f7057e127c0788f9a8b8f2f7438a8bc113220b042e3414b803e429c0a585928e2b2f044c882c102bd14d67658fd90a6a1c524c8c01f1782379c24f49258432389a432d04d20a21ce482a463994223f447ea8d2705ee10945b344f989f221947f485071fc5005600a833902360e4c31c827f0036181c8db812b035606dc34c838113220bec5c74639802a006c8d786388b8f3dec7ea8f431fb2349c37186150432171a31cc0150b6a005419c811b124a287c23e80df064218e47ea4a1f87fa11f467a4925802a006c19c82f7235e243c08d8e7504be11f42058a108feb2884511853f143d1c8654d8e868a6b35e47e940158036121400a408988f601d62058be4802b005400d860701120a1434c80750a6a08c203ac015011209fc00d8607270625ac34c8289050a0cac106825f260235ec118848726b61fd439087ab036e286c23d89b100e91fd68db916528160e048a98b8e8113006c30386990cfa022422ec4f119c60a2a044c0150036181c34c867d12d64e0c19583fd01120a1c98091b7090e4ad415f890f13622f92044c01b0c0e1a6433e8679003e1a2c14580430112484c23e91b719da4ad42c9845c802b006c00a860707a600341958bed12d6082c89d8954802b006c24282290fea006c1e4801504fe0a24112801f04be022423e8da90862249414a8b7e802b0894114801f0036181c70891e3227631ec4458da908622dfc31491fd172200526d4c22504520cac88b8b7f1b513846112828b0cfa380ea02801a8193445c3ec80c89bcf03144b987f69b57426c0b840759c76349c7db8fc31d963dec7b08f3f00e936a6243848900aa4c420eac3b3009e075203ac075076607526b6c8bf1ef52f9671d8fd91d960ba47ec8d271d962f947a1409f813e416a6aacccd1c86104471b4cf59a0e25645b38fd099e341f40134bb19c4e0ba47544b679c763f647658fd51e860ba47084a11976224ea4c8ce030d31249624f8f611c763f647658d171f85037e50880de8feb006c303868b199e33c467a8393023611f43fa89911a0e1a643d588c505f611ec4928b4e9323006c30383d7001a2d9a3fac01b0c0e33d400f87f513221a623fac2950036181c1eb811b08fa003c8f18ccf05ee11ec2058da904fe48d47b087f51f8638ec7ec8dbb23b23b2a67accf1067113d661190b109ea3a22678c01b0c0e0f5c0068ccf04620cac9c1869917da19f4105913b2229328e8548f1f1ede42fc68b8e8898b334b40698dc098473a3485984ef217d304674a90cf09ea43025ffd1071b852fc66a989b497cb17e434e4bdd9aa6460c7cf445d86c61172078c7f7093e03c47ec445da2063e8422e8f9881e33dec7e18fcf1ec20b440784b659f2e3cec7ce8f7505da347a5a4cd271e863edc7bd82ed1f9d11de23b8eb0953b51447ec4a959f461ce47d34a8f803e25ac9be8bf7093d1cb619c91a30e5a151a538cea7067129ae0088a5b9bee17546ca435188f6102a0cdc19b18460d4462c4a5197fe12ac2568a1693ab3964174903c896b3ec45e88ed2896312c44ea84b3169112c625a84b113a5293e1c882bc8297052c5bd41bb848e06ea51fcbe51e3927b61bb82be86a30e041c8835093d7379c71f401b8036506c4f6801b07fa18744f5934c93db504400d49eb80360ff419b8a9486e30dc4549458587ea4e4216ac22905a90d460ce83510f1d0fd691a8584818f28fc06380cb07e919ae4a392810375161674f8cf50b9243422abc50d2701006e2c2801b0aae362c19b85348b0b006c2c2801b13d6197c33549eb803616d411485fd26fa08ac106825f1ea644fc6d589ed1a1627ac79e49ed84be2f44a0749eb9d8a1a74690495d9dae3d3c1088d32927f06242de41db83b64b3249bd35b0fb9248e2be8bf08e5f507c4da402380460afa390c96b0c36293a335d35b0ced16163a893c880bf49c400691dc80a7017c013401b80a6461c029801b051245bc0298331064e006c1d1827f050a0e3c2c2843313ee2a7491a8d070fb22c3c311893e8b0b014c198833508662a8c5d38ba50c6e3f520f4c959093e35b468341bb81860a820dccf431faa0864693415f9c96396c82a82d7200102fe5b28a5a8037014c00d81b917da1df41938a03017e0a1c1409259040a3af205fc05322de006e00d8053071e097c2198207017e0a1c4ae40bf81be0c8405f40df93da12bc25589ea817f102c6d540bd864a328a04fc09f05ce0b5c801409f9c9e0b4472e409985ae4012029c09900a6027c2b381ba813f014c00d935b040d014e04f8289050a0d8404c868b061e037c21980bf214a014c05e8d0702bd) (ReplayFast.packedGroup 6 0x2161f4801b0c0e19dc00f93832792081c19a87490e9e0624042467787d20e3e03980f1074a06d41938335071e006ca02896b17da2d0446243e980e609fc00f86970d2a0fa431c879f066a03e48db91b9070118e63898df51a9610c45a28d510e5a06d4953856b8d62323a22ed13b246d0fa600f857f08ba0ce40398381050a09fc34b891524da097c8db913b06be0bdc15c8d0712ea0fa45de863888bb4a9c35786b1036a323a0cdc7512439047e078838f0ced04367658f9b05c638ea039c073025d02160cb819a80e70214039801f003636e44b084850c0a14445f686992792081c4a087490e9e0e3c0c88189072211744c2810c810b0214097410d86c609ec63f4085823e0cdc042871300e5021608f801f010a2e5c0864085823e19745dc807323461bac8dd801f0d2a047c32e891500e6468c95686f50a221bac1e48085293e15ac35d827b18f605d235dc0730a2218146a591b704620d6c14392cb0bb30d8c7d0456b9bea10c402e91fd0bc210ec6d444d38aee2dc214dc577168d047e00f80730d2a047c0bbc6050ea248a436886cf0dd20a6c604411f823e01cc389879f0d2a007c302817727ee1b6c218843307ae00348dd8bac823f01cc302801f023e0d663cf870b01f1047e34a80730c0a007c8d18df51a961bac373843108660f2495691b7237629c419c805d023e178214dcae319390a662698a2484f7176452b8a58826336842cb412785323a82042c56f129e15ac04292e3088d02b614d8a1480f301e44fe8497175501e624984ad13e101ce09892ad013601e409886950d2e01cc00f80ad0502429c9f5812f236e4d6c89d9237024e191c36886cf24e220f44508a70824f04c434a80ad050244ec91b80790d2e04bc0398339024e46dc143926d01362454218843306ba354444583631a0e2ecc5de8f9a815b04c4936809b00f202b434a869700e6007c097935b06721aec13d86470da21b3c4ba86f111360d6428b427b80f209ec1b8d1af086509ee03c8073025e0ce48db813124da026c05686950d2e007c145843108662d141e4811f1a0e2fc43fa891f04f60dc466b411f977e1f648bd86b1023d09ee73d8bf0823f35bc08f820081374b2c04cc09b0142007c5264079815a04c412f801f0dfa0264143828118f60f2432e8231046e029403b923700f24fac85383fd21ba2dfc10585d505820d5c39240998dfa04c432e80ad00e64b2c93690dd236e245413d850b22a60d6c1b18cd70e2a275c04f80990b5a285204cce5f0132418213dc1310cba10c4097926d259602b428b85930f7a375c1ee827b16fd1ef605685170aea04c434b801f0d2a19742188b45025e0c3c93692cb00e60d8c66b8a19142a1ef429f8a088f7b32944f1478f93a614fc4e7462b8f1e18ac4bf472586c62bfa38ac86514311bf609886f58cba10ca269c583157d0d662c98c35194d04f6050809b027a009c08fc4d3023d0c2662c8fd2853715dc50740ad82621a5434b8073003e49b438a92ad015a478c66783d7025e003c19c93d10f7a44ec35d811b25420a6c32386d10d9e27fc3ea897506121bd4487429b867210c41ac829b150a0c2451c812724720d8a1acc90f029645ec6838c6e86130a6c37e8fe2815b04c4956871524da0c2413d80ad236e4b543de8359179639ca184c131003e4d6c21986470da21b3c4ba889b0de247944878b3e839f073c184471582621a5c32e9291086610c48f18ccf07ae04bc8db90dd22762dfc00892d50d6649fc1b182bd19ae243c4eb4131826201ce00f857f0e4a197c38a838f0cee01ca392c75913ea03c22bfc6970d2a1c9214dcb4b0afe2cfa066c29b0199248e177842c8abb270c4e889c70aba272a48ec98d095a460a483cd3b120e359410e8cf8920f088410d8f2087d30fa46b848798a224f123e9c7c5000e01a23d1c65f0eb1033e27480ce874f0e9c8ff45d98b06248a1b7c765185909a63bc836e801309a4004436986d22b6a295c5d90a550a7e340829e882f073420b478981ce007a0c5c39103151d864bf8cd4860713a43e941cf839e0c0a1b7c78315ed09b6552931a84cf09b41338c8886d30dbc1b48b5a8e5312b44f0413182621a7a37fcbb11e9d0db65138b1706da2b2214fc29f2281152e2a58e7d0dfd12ae39484ab095a26fa394c9bd095e2be2136c26d191116d6061823b92964452098c23b026203c40d791e9003e3aac96541318476007c09843a78ef61e2211dc7610e2a08ec8d7801b074d08ee3b085b50e521e8c00d8607090a1a649c1867d05164fac8538041014a25b403b8bef0fee127c1908d0904751e8e1d387148ec3280c38a46df8dbe10ca29ac1a713350b6e16d85348e53461c38ac0f1025d0b6e16d8e4705b23e9a16dc2db05c238ca29acf871f260b9c718414d95660af2093c1271c3225c40a6414b82961e8c3b08e1e88bb24fc46243938cf20e4488c8c8b07260bec462414b9cba247477a40f180360054078827f029611743d08607280a520c4b583cf0e52004499c82c1070246dc5c7445d829603c41448285002a117429a45c785d233aa258c4b116c22cb229ac01b0e6e181c12f93830d3225ac1e980df0cf235ec0088c610a6a1f7431c82c088bb006c242814b01e20a1400a87370c0e097ca40896b07a6037c096801106f60b0c49d414b802a504c0a543ef8cbe3aea0f4cc230a0e)) (q (ReplayFast.packedGroup 6 0x2921edc5870992190c2de87810a45085e2a0871d07b6085a119c65d0cb649b41198b890e3614e2492c02f2755247e9c88be90415246e7c08d1b043e3afa09ec18f027923de7098e43117f087c66648a19b1a32dc10f8dc28e631cc475c48659c4a29b2004c0091f452156a158fb2907b32cc76947f59f6a34cc20e8ff28fbf1dec5f147c3a8de371a1c9cf531d9e38fc7f482e907251d9630083d284ab053446e81410eca09541ae47bd93aa3bc23c7c5c90b9a2ba2310cbfd147d13d631081e683d307a427a47638d8625923a2c4511f8d020e17c808303390c36186840d190d1cbe27c8c568d771aec71a472d978610ea377c3b3009e1f0a312c5f10bd23fca292c5250c4a1bbc39a4715868e0532381c53b15a1104e20983f880cb013403246f5a3e21d12315ce43124a3332004cf671fe63e047d88ff11c8614240044573870a37ca12accf704aa176c46e439b984e42421a9ca6707350c762b987830c550c4e18e831315ad020e0418353150e39322b0c5611a611aee721841d19990dce1ba83728d533b0c7ca85811769153e7198ec31f2a237c7ba4503a8364d9ca0844cf94f63e7a265c01b0d3d0196032803127a90f76219842d0c3a1bd2063d367018e2dfa1b9c37315a90db63c08779179d073e2f581ce861b34bc2078fbc84a70bdc8e9424f99b24f8c67340bb817629e2100c90f06b60db20e7c7390e01002e20684251aae002c65d41cd914a46a4687418b831a0e141c0835f039a092c4a2416b9f663fd47c185031c8905967d98bb51da9057e7da8f5b1eee00247d9413d832a03f40624131849a0a3204fcfed1bbe3eba02dc3e90996499404f870306723864399936d23ce49b402d851a813f027c1f487150e060ce408d85190a361b5c498943b0c8e04c409e838506fe05940b5858b0a9e062c624413d83ca0ff4909813d0a9e44248f0825307b904f64878ad506e61aa2098c5190e120c349f0889d0a9e2f0c6f48d110151027e3818339023614641f4872d0efa027c098913b242649fc1c0413187d21c0c36b89310e5e046c21692130fb20e041868cd9068e04c204fc01f07d2146438183390e5a1df436b8651126249b428d824f22da07fc8848547013e0a4c1468201099e04f42c9409f87d21c0c28c83390e5a1df4127916d22121b5c175926d07fa4774503802925960d8c66b8c75013e073c0af8463207a3ffc45f8e58813f027c4eb424f87d21b5c3288647287624c408d85190e5e0a4c21687d9061a44ec90991e10d76093a397d1dd22761aec216472d8dae194432389310db2451c35691e10e4b1c242a347158ca210ca381c3e90f4e1b5c89286470dfb06d437acc8d08591b9e10c8ff28997196426546bb801a003c00882ef10aa2eca34cc4611f651a5e649869689974d0425e443f8f724982098c6d70ca2191ca1d851927d6429c09884cb09920f9c50241318dae146c1778bad224a528421f87a50c8e194409844a38946263472b91830a7e12845af8a4a8d2f38546f145619a1a347c69980091a3504c609885930ac230fa251c4a3131919de23684571cfd085610a93fa86173eac1858fd08c7323dc76285ef1f6115fe39c857e8b8f480c769457f9f6a2ed476b42cd859a38ba2b5cccd0b8e34ca270c47b01090dce1b98a3088bb35f46e382d71b5d0fa61f48206880b38cc2708ec287df293c48d43e98dea0bc202dc05b2426303a1c9cfad176a3b3a042c0851d8a38d469b8f76810b2ed40428ed685e30bc41c987530e9619642fe807326b62f321c9c0731a020e4c302871705e20e4c039801f26b622141f8439385e201cc79481070d3d0e3e4878b3116762732178ca4705e20d6603983338c0a340438842f180e6007c21985fd0c8e1b4436782f106660c9c1c2835906fd0cce03984330c8e10b419c81b522760cca178c42d08661b3c368807324d649b41fe801f255a0ce408d82f1189a19f433d8393255a44ec0958be5176606ac5de83630b010bc636786d10c8e17f41788c710e050d660a088bb186d0cce095805b1cc62eca17fc18513fd0bc62fe901f05e24d6c4ff42f1a6b619f446282ff10710a6e7068cbf043e366a103c0730d3d064610c8f44831332dc10c8da2810b2ed46b08e1280e701cc142808503120bc432f8236831302141788333003e01cc142829b06b203c41448db9040e06241c8819119590d6632f949107de10c2103c01f040e03c214dc2f10536021403982850cbe006c11b430b89fe38ea178c12f0536006ca028bdf071d0a6e0428073050a197411b80850cba01cc13f8285086211745bf41cf8f1e2d3a0bbc29b1695047e0e7830a810b04bc0398085023e0df40bb819b01e105de039811f06fa021432c9224823f02140bb819b023d05de042801f0d2a05dc00f80850c8e25d436786d10d2a17f4039828904fe0a1432c864724da097c00f835907d20c9c41c82f087d30e04734833886b3191c00f83a70cb2191c936801f26b646dc89d86f11806226c202842907024694193883906b211ec5a7878f0fbe125c2568b3285e3165c00f935b236e0d6444d86f305e2027413d87630add0d666a9872e810b01cc144801f010a0df41ac801b01e206ac6dc81918a22081c0c8817086b30fa434a869700e602140d5827f003e0d6441d87130f3e15ac36d435986b218e21f4c01f00e602141be857f2449) (ReplayFast.packedGroup 6 0x6fc056897704be04bc115820d180608cca04862080af028c0978229010e44cc36786d126b6039c00f80b9037e226c056822b0c92196c32e85fd00ae308424880d5023e46dc5bd411f8aea12444bb86f10b26047c671828b196a0dec3a38d530ab9047e601858e81ab1b3c368935b0146039c00f80b9037e25dc44d80ad0cba047a043c6cf0da24d6c05180e7003e02e40df89770de2226c34a80ad025e08a4324865d0bfa09fc140808700ae30849368491024a035408fc517023d04965bd818f054e301c65040d5a596164a05cc0ad014602e4324865b26b61b442fe80d513f502b6051812f045202e4324865b0cba4d6c36886cf0bfa039c00f80ad024a226ca4085e5082e25d44a3867b118a14942948c2111f207240b180a8824b502c073801f0bfa028c32481250bca19ec367865d03660f4c006844119b906ce9ad80e7003e17f40518649024a179433c867b015a08049368519098d049605686cf01ce007c051864926b6197436885fd0bb625dc2d3872b03b625fc092819705fe3202056d49f0d9e039c00f80a30c924d6c097822b045202e432d865d0da217f40d9889b0bca105c4ba867b118a14942948c2109220804056926f28362f92056c4c90a36338c4948aeb05da02b420390b485db0c24909827a84031b3c368865b173506ce36780a326b6196c36881b31736145a0d9c0a30cba17f493781b30d4219ec3d841b38bfa039c00f935b0d2a1bca08fd26f04662c6a06acd010e6903065e983e28173030405c80e7003e1b3c05186490cba4d6c2fe81b30d4234043ea867b0cfa1ccc749926d2932197407384910e66196c32e80e71fa223fc494811b0fae02a2060c0b90146192436886cf0bfa039c00f8695023d02e619580a3a4da02e4073812f07d210a403985fd0d4219ec61080d50d9e030445d88390cb24d6c0d987d51a02186c05186d128160c0467482ed04010c0632c89c285db09ec264870f0e5d08067e9809d1779035606080e7017201cc60a811b24260e12060c0d50cfa039c05c8073018204bc368935b118a176c215919f089e110c17d83010cf2196436791b724260bb460482010ae62b52221c0e700e6467c32c89c324da110a227c0e7230e4b0c221c0a919d22372215c0b9018210a4a0580b90c8e039c03980c1025e03542ed86590da24d6c4628921085219ec610867d233e0ff439a82fb060210ac43c890f17ca49b403982ed159910ae06a867d01ce02e403980c1025e1b449ad88c50c8e19642ed873505f644641808921085219ec610949f05da113c57784e301ce2d245b28c152426128a176c073233e07d419e41db8d9214b206ac0e70bfa02e403986a0818302e407389ca81734d6c36886cf0bfa039c00f82ed0d2a076c3c080b90c3a25d44bf889b2376030205cd35b05da1a540ed80b90d9e035428986d124090356215935b05da1a540ed80b90d9e039c936863b08860a1c06a848729424e2c2b1876b178a3e6c7ca84611f41035604584911c0a3eac7658fc308aa2e844f78aa317022da43ce8387016e086c06a444381720bb49ad869503b6110c36784ea8c771b3c289c289088613ae24684870102158c631444391f2110c631442b81725022176c5fd0d424d6c36888c529161d2c09740b989e249b405c42179d8e33ac7548ecd05da3afa0edc6d10bfa039c00f87d51092193c33340b981ce338c2158d530bfa02e41e9926f001a076ca0f89a91d023f420edc6950da217f4073801f0c3e47d4a3e832f0e0902e607380b919c610ac6a983c10bfa18b4097830f03b613ac8fa941f1a8e26a44d689af1366308447d8795042e26aa275c12f26b618ea0edc0e7025e02e49ad85fd0c76007c0ed442b81ce4d6c36785fd09e249bc05c8513025e10ac31d91f5154244ec27590708c771b442fe874b13f510ae2fe80e7003e10ac0edd48b03b510ae9ad86d10d9e039c00f874b0fba10ac30b88c526461db2289c5fd01ce02e400f869503b61a5412f85fd07a6003407384f101724d6c367801f227604bc24684910a2641c455087370c8a2e64628893a8a27187c6ca947d23f651d2275c48d092102e630e85fd0cce04bc3a580b90c3a1b442fe80e7003e17941f9d35b118902e605c85db189902e630e85fd0da21b3c073801f12ea065c097940909d60fcc060897f26b602e2275c5fd0cce4d6c3a885fd003e1f7444d897f0c76320427585131715065e30e85fd07a649bc0068cdd07f240e40ca819711961fda437c50910dd284620d8bb4941b10a42784a0588362df24ffc5ef043e10444f8c04f12492786073807280bf089c02f476381a61d8a4eac0e72909274e11591dc855313fc20d82a893a31dec3d38546939f319c4818dca93970fa409749c9941a168a4e3c0730525270e8b2861a8f7b2a043de49bf809a084449242c3937e3c4416149bf9b5605d24c8cd83132119de73886771cda116c733499ba41213824c8c34d02e126364db8acb00c2297246ec33d02b228b23bbc0951391064e0c988dc8ad317342e487771bed0ede1db856892cb41c4892849080b7039c02d494f826644fc23d8b87055245ca4a0c437195d0bfe3d285bf15222e7417f86da927f0f04219492386f649da38ec92308650c7e8638ddd063e0af238dc6730481190e81b88e68b7b0a3c5dd824b070115065f989508a7345e485c452381ce))) (q (q (ReplayFast.packedGroup 6 0x3ca4083427791ea171c39c8c7c84d705d446e4215893212742598b32840305d451641e788da2aa20e1c0e70151047e02b86d880eb24448ea833e80c304bc03081ab18320eec3a781e7042a44ec9099165023201d498182a7214210c204dd1af0c1a09dc2e7842e80eb079c9ad8029077606ac60c8061025e1d3c04d8075042a0804073807326ee0ff41b8825f0e6e341c1478d972766248c037811f1e6e3aa47138ee31e95047e6bd81c3023e3b4c7098ebf1daa3b24675861501da17a41da804d0f5a18fa08fc26b0bde047c4df8cb684d7390c7c08ff11a9e0fea10ad35b151606ac8db92a1085e217c374816284030184097807503ce039c03983bb0e9e138c1b8828f1076097c01481ab18324ddc1fe8737127e080430589610e2e244c374826b121a085414e87e684d709ac721811f1af909ae14f826b023e0b4c6d7429f9fca13a47ee42159aea3d1a100c3fd20d634d471a8ec51bf63ec20f3c0750133039c04c41db83b6141427f8fe283b738fc27b8e408137039c04d8075805206ac60c812f26ee0cd41dd83fd25ce01d4271837f02d614440dfc54f01130da4044419380520dfa03ac12f07764b9c19a80290356306403a837f26ee0da42024075825e0cd4014808900e905ae0d591b702e502265918ad506ca2c7203ac029025e0cd407383bb25ce0c3c030837f042a2c8c5428ad5169a275c7d28fa31d86087c13886c3139101860df81ab22763064014935b029a484c09786dd0ea60eec1fe814f01ce480403083e91ea605ac03a8a071ac60214235845c810b039c205407588f60212030d213025e1b741fe80e7235e0222014c1ab025600a40d581410722039c08e81f7293604bc1dd874b0ea61b7403080570cb20c8c5ed801f12161acc3e886b10cb2064c4b2854111610186014812f0dba1d4c19a830f077607dca4d81db0c5a06ac60c839101ce007c03083fd0ed2192c3ee86a50402079c14f933900e90a7e59e89cd095e2c22042d13f129e02120f3c12f0dba07dca4d8195072206ac4e7847b14361c5442e82a10d7e480414f842d03ce0c6a14fc3fd025e1b740fb819501ce10a45f2848909563774145c0411e59080601480610caa0ff40fb80e7025e1b74a4d81db09c63d4c86d8bdb17ca1a7c205847b1bba12aa030c1f701ce0eec097833500521b743a9874b2936045c08e8119032a076c31681ab18320e440a7878d058211ec1458c4b22aa1d5c14f820100c10a7e01481f72936076c07383bb025e06ac60c81170f1a0b0423d86dd2672102c8388a8485174a1430c85e71ea6140c4a784e080c329f45938b3d139a2c84581806110d50806271923123c9076e01481bf8ea204ba014c029025d058e2888b1081c303844de84931375038624b84ad15d900a6014874f035630649098117212e06fc0b181f7023244ec19a833702820e4468382a5281a2a2c80f885f069e0c3441d898509c610bca25854e805306fc0b181f72426045c08c916522760cdc0d58c1902820e4419d943f03b6235468382a5281a2c3c80f885f1132261c2ea94470f4211ec48d80290402138c68880e100820aec56a420195160c342188c3a83b750fc0df8163066e06ac60c814107221e7c56341bf83ee484c08b913b066a0cdc0d58c19028206fa0b1c1f72426045c89d8335066e06ac60c814102c606fe4c481e5234e4b9c2e692d5287e3ca464282a725c9058e0fb9213022e046489d8337035630641c882011e5206fc50d8a5b02c6176c2e6879f0d360a9c53691530356039c18f82551eae145c27c8aae837f0804a1f81f722ca0cd419b830f035630640a0839103b63a5c0df81ed10be11ec3c88a7514ee0d4c53f42518aee2afa100c337066a07dc0d58c192426045c84b8e970e9e046489d8141072208040df8a8b203e217c152883b069e138c4c289f30a9d08060fb833714d907de0d580e7003e31ec60041db866e0504a1f835b06f611ec52e41bfa426045c8b28141037e1e7c0ed81f7287e1d541af835b0e46344451d934083ef039c00f879f04be1c34385874912921f445f586a10a55076e0df913b066e448c0ed8bdb155e459490981170f3e097c61281f702820e440d5858f02e213e46cb8cf683ef301c59493d71e5106fe19b81f7037e2b020fbc25f09c61a7c432880e837f039c12f83372426045c08c9165227605041c8801f03b606fc12882a7260625143c3877d0f06381c794835b27ae2f3c0fb8d9d008a0aec99393630c161cc418e825f0b1e21942d58fdf1a62033c7df41f7a426045c8b28f2927ae097c020816d089610cca2c85432475076e12f8141029e039c00f835f11862f845db8b8f0f021de4a1f8c390e2e431c5b194210bce182c0b691691d5a178c63541bf866a039c12f8337061e0e4411c89a708f6365c67b839104720cd4073825f066e334c187814125aa2ce451a86a5037e1a3454941bf903a20145399195136906ce0788292832f121c14f848883270e4400f849101be449430b87d482c71bc40c941258cf607da08fc03504260f3205cc69715e5028e3bd82fb07dd021e96988a280af49b436786d10146039c00f80b9037e1a5432e85fd00ae021c1e98197001e111c06ad13b0919021e04386cf0da24d6c05180e7003e02e40df8977113619748f28c03281202b64f384ad1709021e367935b0da2028c073801f0172) (ReplayFast.packedGroup 6 0x391a2aac78112010d5e07384908377003c0dd41e1844a07840ef83568a87077c2a0c3c9008906ee00e81ba84032f7c2f2415984e6056410045358d62047a23ac0731a8d11be6d38384802f005c72144598dae127a07ec0fd0ae241d2221ca37095e460a00bc0171c8d06e69ad8962832307bc19c41899a0e08342a091af237a06240c88dc326ea3fc423181b8832315041068d07235e46f423281b8831318ac2a0820d1a0e46bc8de8543115220bc448841d0432062429a81911b464dd491985df234e3d346368f3504be0b9c339920b0c6e1a4a0c8c1890a6a15041068d07235e46f42a188a9106a1f6c10c847108b211bc7a68f411e92182423a867b221e31b40078cb91c3606420c4c541041a341c8d791bd0bda086430692e70fda06242aa8f450aba31b40a984432829157614291be8aab341c2a0820d0c1a1fb40c491af237a0864375846f1e921434a3645438c5613fca0a419183223f722a0cd2f1a0e150401f8189041a46bc69084651a4d15061068d07235e348488786091a62118c69345359a661b9c7a7452d844a15a4887452ba72244c48fe4197a63230940cb45298d624c6473c4525807e274c09745138c0218742148664879b1ce41e64357848a19aa043c24506ae063c0434505a6b6010450945038bea17bc7f844f78bf2113e174844e89e717d434e44ef8c1e436a1dbc615076d13ae32e9230820b333c4c186330966143c2718fe7235e08348828e451a623fc47a68fed020a3f7c02683611c5a03bc15a81552205139e062848889bf37140698fd682c71bb40b142b5805a0ad2082c1051fe1128602684c30e721282082cd311c8a3e947a68fed1fce3f7c016804d02ae130c0778104898710944cb44a1a3aa1282259c4b3045646bc7d944b3896608ac5038dc4896711947eb44ab8c4e3542251cd89239d128610c88e0893b08ac967444b8a0200b422544998c6e2a8a245caf120ad0c7618e87710a0e13bc86244778e723d2a224cd730a3e2184428415f82be3e52208c057020d103602b86630036511a1b4d1890dbd0abe1b48e1d005a33e200bce3f002e38d415788a51066388466643eb9c6a0f962388d7c855f0abc00b8e351c7e13f42f386091c8a1ce42e587010dc238f42388d7d08da115c72093851c710abe71f8739002e38d427e86fb083218b42e685e71c26184401e8d43105620d4418882d0f5e1f1c3f9887f11120abc4888e311c4e38ec1f282f7199a104410f93df11ca38dc4e78585068e33921f2c6fb1c5e11ec9ae40178c1e384c45f8e3f08920f2c1fe860b1c8e181c72280171c761ce42e885cb08ce1b0c23584511c8217046be8e39110e4e1403e9169109e38f4013855509ce03ac2454017878e0ff43058e470c0e39142e5801707ca38dc1f58e3b088e114471c43e58032011c39c85cd0bce184c261840d1c7a221c8ed87af07c911263038e450c1e384c45f84491c82119c71d44498c0e391423b81c7253638f46be844908be38e223bc60b1c8e181c722860f0b9a1724316850b1c7e38f439c8e3b0dae1b0c20f8a9f17461d6419684c3165a38dc23d812115320b02206c613081a18fa22ec45d1b85023e20b808e88bb11ac7ea44558892142c1eb800f002237b2070c0e701c1020604080c5088d113e01c843d26d21f4c3f842dd85ba086c9b4444b81da1b8c400442b81ce10aa200c0e7214d04860908cbc85f7100417d4443883613ca215c2831ead105e3f8803905d216a2208c5fd22b910260188a04819f103c06744078f4a4492051c787014505260a48cc4819b015406642698f0a09a21e0c3c1063508ee10485d50396172411d820287f706a4073853487df102423b43a1a2be0e8205ec0bd046d0fa631485e081ef03dc6e643ab89be16d21aac36106a90dc6170862e823f047c36d43418b0e16da186cb2b164a128472a430785260dca178c30d1ab1096e8ea899684af370c2388fb083df0bc436b81ef036a48620f7cc150f4e4a4411783070c5a0bc48c38b4f16962a1458a8b430f2a14fc0f79147160901fe12b825b189601fa183c2f10f4e449494881b506821944183910f235e003490c871c860f0bc43d386d906821abc89286fd189e0dc449784e305e21e9c36c80e7003e0d0432889490dda1bac90083fd182a4a4456f86ad2876449411792ad036a14cc4f491b70ade0c1c13d83ab0e3226444848b4901c22ef42d689392842074c8b980cf1d990c1e04e8bbd060d0dc63d38c1505e21b6495681b508f60dc41bb913b0f150dc660a929105e21e9c36c8adf0682480423d83fd0d5a44940da80e722762f943c5871901520c7c0704341a52208bc17887a70db21abc33386030c0225e49148c1505e24ab43d386d90d5a50ec89280e708f60afc16083470e320ddc6588a2b06810bc61b88c4f255a4a4411781b501ce1b3c1f482f100e60a2490c918715422fc2178c6ad0d9e039c350860705e2504455143e9982a4a4456f8c4f255a11d4684926d07c71ac435680e709220fa41dac07313150e464cc8a2d012626921b8c057254d0da6017803919b50d962118d2a86bf341c1188a6286a74c0c3149318863b1dc460843098b4a2602180d31f27a64b841eb42ff843e27c217dc51f17050bb62f7841d137d0b1e1638f8480db039c1f44023a2a6008c603806c854b42746b4841121850a7e6c78ba0853b)) (q (ReplayFast.packedGroup 6 0xe9c1608b952812316c5198b1f19062c6213ec0e70cba196c3299499006a023c89383e904aa04bc948864927d602a400f832b236e09f444e82c084fb0b3413e8a8884ab484c87881ab260e4594097913b02da1d1c625809904aa0b32047c65d011e015c3d28653224e0fa436c43e1801602a2047c05719c2015c203949f0b5600d4a4c865d041a1d9427585110a16003400784e30b0e33742228aab011e3efc72280cf1fbd023e655808f081e033c7668fe10bea113a047cec71f8236dc0478fb8806b197402b80351fce3f8c23684731f5a382c6df4035806a0f842c383ef006a197402b8fe70b3e101c6df845f0eca17747e243ef806a194c32e8057224e1a24203917687c3197402b923117a900d6329865d00ae00d48938bd4806b526402b820d1fce36fc767859f08be11cc01a8ea509d63f147f187eb0fe238fc27184550a22213c8d48fdb07c23fa21f4c0570efa1ac462e42659fea09947b543e185d21b84262856d22690c364d185831429085610a830c8107020c6f5401d803a0adc12e432d82aa38ea116c32d04590f7e87d85b28797039c00f8948804b0a54012894a87733e0c76a82d31c890dae45787b686ab22bc3f24181915e0602189c03d18aa3b1201ec03d007238d2166c40506aa0b3470943119dfa19dc17183b885030a047eb86991fd90a061408fab08ce3eba140c46319f905a60b4828118620c4c530831114bd0c5e23d82f712bd082602c820885032b2452e8169062e30c4562426d80ae1a0a056c0ad094a12a44fe41ad97ce2da207cc0570eb60f2c302879f01ce007c3a883e104be163c143807305020a2408380f9236a1b9438586eb278e50449f8826d23320f7c2cb836b035909b635780e7003e09b41f743e187961e7c3a483f312790f6e2728f9c8797015c14e436985ee1f9a136cbc504da3a1a0b9c56717da25bc2ff934d02e61792177c0e7133d071e1ed877b038d08be02b8484838f1de42d241b1883217b41e241738cf216b20b5ca2f1699030e1fc84810b6d01160a0837902e5002ea09816b01860df4005853a80430df429d400b801605ac909811901324a842c4913b025e4594073926d040e008491f80450efa08ac17787f70876071a022c00b276200840b5921322ca02649508589008a4e448db81b10866333c9804045823244ec70382a7222a47f421d8440804306ac00591b702d6484c04c81b122ca4a842c485df24da030c117837b276244ec0a6812f022e039c10383e106d2071c0108045079625543ef920086d3002c097816b01324a8493680c301ce081c1b443e1999e0f821b4c37b086208ac0e393b31b25030e0b580c306d2077c1e843e1845610ba1e8c1ab01ce007c8f48c3c86d3030c005926d235e48043d08368820700e408181dc848f069490b422f80c21c4a061c16b013205ac073800b24da081c149402181ce007c0618247004105ae36f816b07d250042c683e1005208bc044837f07a10fa6005926d00c21b3ca00416b82d6002c93680e7003e0fa403086cf17be182c6a581bd025e29c419c82fd08f90fa61f494008b77494c23e43e98dbe16341f08029045e02241bf8e331f4e3e7c4e78501167d0f860b5812f08fa046c8c3833882d7039c005926d040e484c0ca816b0cae0f841f4923f263e4f4c3be90db07ae123400784451b250fa6005842d07c3002c0b586df01ce49b41038429247e500498f83e11ea62cfc4e7825982da33820b5d213023a04649d8812f0dbe08c40b5820b04b247f41f493d31bfd0966218800a82d7002c909811d0dbe08c4219818d07764a8c9d880e724da081c0d5801f0b92174c2ea862903fa37d450d847b169e09641eb8c3d0b1a16ec0d8807b02d6156e3bc8e5284b3003c1e4804104b2431c2ad8703159d1b9e48c812e8dbf4414a4d843300150f465e589cf167d0a9649b948a838f4ed4147400b80164a92010c9450339002e8b281ab0b1a16242ef8021054a46dc36f929b07a20f3c2939231038e1724310800b213e103c6b546df854a1b7ca0d453ba42a484a152d413054a00845d3853b17250a962c68b8a804306ac2c685890bbe15d4152812f2426046c3738029066e2e2c01086f123ca333c1e79231193e50ca378c7511076407c0c446e7854a06ac2c685890bbe44f438990c5038e47945c542a5835616342c485df236e0a9436f91b7054a506a36fd1b703560c8ca0842a5879e48c40e385c90c420a922efd13b0bbd1b4608c812a8d9f163438946c988621f640c446bf8f4a047a34dc0590c2d13b61698aba863b13b418e8e911c8d0d0e09b834289db0c746088e4709da3a3a34bc631005e4e7a349c2f7069501fe9ad807e88274d6c2094083a6b6020a12ad35b04a91a0e9ad885c8cd74d6c38a414da6b6053232ad35b1921152e9ad854a8c9f4d6c5e44323a6b60c8a31dd35b0d050db69ad836c8c5f4d6c6fc462ba6b61d9a1f8d35b07e118869ad88cc8c374d6c6044617a6b62af2309d35b146918469ad8b0e8c1f4d6c4c74059a6b601622f0d35b1191177e9ad88bc8ba34d6c44f45cfa6b622522dbd35b221516d69ad88488b5b4d6c3a645a9a6b61f520ced35b0339169e25b90488b4b4c4c26493868b1f01cc67142ff9aaa384c71b8e43199a140c17f457794c244ac5344573801e4d8a2b7c22f0327064c1c2455d88322ea2168c2cf05a2) (ReplayFast.packedGroup 6 0x4c42012c069004a13c400340699a4e38ec0328fd9000e143c7e780ef0a223f4c271820d009e3f547e88f430462013415a81570cce0cb2012c04f086238ec0328fd9000e143c7e780ef09c608347ea860b025e18cc76585ef1dc64da47bd810d0dda25c417b834b004a184c6a5404f809e014694c8f8a809f001c0328fd91c763f442a681f90ea23b2c69382af038201a402885331f6e0ecc02780e31cea177c03380e700ae14a47bd8fd701da17d406681dd020633bc3f587f1071246a40468d0f1b7613ec9bf8fd2819b001c12f92d7075225447cd80cd008218bc88e40e3800e349c0328fd90ea201442998fb7009e01a471d854d1d9607e47a1907109e6109c7eb825f04d901460348fd11c76001c69380651fb21534765875103f2182c1068229006a3d0c0268427067e13cc12f87c11fae1ebc21c836d01c63edc8a680510a3a3f3c375850f0c8221e426e84d9028e03d407e40e3a6021972034c0071a4e01947ec87510c163f441fe840f054618747db40079c763eac01d830b1fa2349ca0480eb1faa10cc00388a90bda3b2c7458e5100d220d42f1839f11be04341c687c7029e3d0c7bd825f01c60bdc1c183470b0903ae075852500ca3f642ff92991f161d44115840d19c103ae7e88e3b1a4e50241858fab00ca3f6476588df1ef6019c7c5895306e1019671d80651d960ba42fc80eb1f560734202940920e219bc6828f7b0dee3f3a202c0eb1f5638ec0328ecb05d23f442808a111a4d08b667080571b1507360758fab00ca3b2c71d82e91fa214042028f8a81d704bc7e88e3b00ca3b2c69384091faa18042fc82e90a021bec0e68be520e20ff4207843d26d23edc20b80eb01da18747e78f7b0546454c88491e101461d4c11687d11b0107367e88e3b00ca3b2c2048fd50072187c11481cd0e6e39d402b820505d60bdc6b64205840a23bc19c41cd9fa238ec0328ecb0bf20ba401c850111563f3c37b8f7b01da07349ae44098a02109422240659c763f440328043235e349c20489d3044a3f547a18219884a0862204cfd11c761bec03291af1f161cf41708b4f0f4613c2032cfab0bee38ec7e885010df6349ca0480071c4219bc7ea882b106a3dec3fd87c70aba3d0c20480651f16274ca3f803f1b76196c6f8828519c1196e12f8fd11c760aa46828153011a3f3c7cd910911d20a1419d8f610e363f5a2aece3b0cde3dec11391dd001a01c409744059a4e0dc620d88ce85b3017403842c981ce3cb20b9c05702e507e676586611b31038e32d8d2680d3241c2ae8e3a800f38ec0718fab1a4e22a441a87c70fb6107490885ed0c5a00c40fc8f8b080a331c47180691e863edc003800103e60dc43d982d91fb23e6c376888f065a0b24a368fd30a1a04820fccfab115220d43e3841d0c5a3f440fc8fb71d3a3d0c0c493e483f322a441587af03f213347e741f98c5a454c37b82eb1e8606240fc40e38cee3f6471d8f7b01da3eac908862d282217b48f687b3059e053c7cd888f1b76038c6708285133919de71d8f7b1f5618b4a08866e8ccf223c7cd46619d960b4c0338f7a8cbb1874151455d9f163b2c7d58fd50aba3f4232dd41b277a3eda295cde7075614aa32bc093012a28b22fec5fd0545194e1fd86ab148509be137849e8c93504c4fb402b805617a421187628bbf1b7409741c78b0e071a196c32d1b750b2671d82e112a60b247ec91ad1ef517762e985cb0545171608e92b28b8316d415145b78f2e2fea0acc29302b116b60ac89cf0a162634555442780724f64034405180a2103c2138996852f140414b45a588d6370a243c4a9094e285a133c90f165d05d60ba827b04cd09be03981251dda121a128c251157107a685e81e904dd167e5de8c2112b116365fa8abe84df413c8588f1f217e1b8413788b7114e1fcc8a2888319bd0b7e7408e6e858f0b7c1634589a4da15b22b9c0570ad9033e0678f9c8adb039c1034345932a29b2151c667006a1982052c041015202942c78bba820f041c02b9468830304dc0c088170689041e3598106841f4da43f88007041d05ce4b58172837706ec1514045835e01121a4c34b06921a6a2b3c6e305ae463a1aad2eb06a913ae0738073098b00d436b44a58d62039c039889289431ac42088934890b20dc7d944818a22182c1e7887900e63402239c96b10f10c0e3708302888b17ac10f844e880f0ba46c682e705c20ff410c8739080e46bc1069105088a440c36185c1111a1f140358e770c66368a222cda50c66374a203c3fd04320b5c170862d1b6236bc2178e9d1b45086610c84a082171ce401c82e9087a4af43f785c510fe042a202cfd50442349a1f7c03504610fa6073895884fb08ec0c4425583b638d427d8fac8467387c2848f2a811f0e0466c8384806b04bc01a825522760cac9488233011e5264329865d00ae19244988ce1023e364c246876509d600340089367023a2e448b291b30582303c147855b04d500d6119808f006a526432d865d00ae039c248893119c2364c4a887650f7200341478cdd12850956119865d00ae1ac46708d930ae61d92119c12f04aa09f407393eb006a08cc32e808f0cb6194c893949906561c4c7a98c0b08f6454c05191ba84fb00d412a91650465095632e8653224e0fa4045808f006a526432d864901ce007c948825501524fac097832b236e09f43a38b4f1722)))) (q (q (q (ReplayFast.packedGroup 6 0x15ec02985330fb202740714053852610b402087131776039c00f89310d463084a1d81ef000e44ec8db8339122e15ec07b805309b60bdc18e838e81ef05142ec40e3a4120c4453e405f810e00d44e9805f140e003c00880e30176015c148865901ce007c01a893103de0ce42a380f7021a09343da40f78bb60ae412e40e393a6003c0068035140e021c30191af0176039c00f80e30ea2191402b829102a609744be822d063e1ac46ae941b01ce46dc0038a3d1ea6227438340e3806a281c043805f0c0646bc05d80e7003e17744bc849d0c3a038c538805701ee4b54003872119ae0ffc4f740e38c0600d44bc83cb00ae224a043c087020e02ec01a80e704a2038c02b914722da07fc8d781cd00b614ec1b18cd7179628020ffc6b31896484c07380bb00ae0a4c05280e30176015c8a3916d07fa0944043842d06c62f2c89d912305b2153a071c1ff2606015c05d810706a612741498035065a14cc8a3916d28ea0b1462380c91262177404386b3189614c49c280e3121e482428d8c0a83ff07fc89d912283ff4cf408394750c02506c02b80bb0c3e12748a3916d006a0b14133808780ae17fc08380350f9600d43168087235e281c0d7408781ce007c05d86b3020e191c30d87a707fa019c0438c4b006a0a4c1468249021a2744389820509c607fc90991b706c632544b680410a9d08b6073801f0e96242a05dc0e7017602a41618035054648c411642a380ae50ec07380bb01520b0ca3f81f5006a0c0430083d305461d442d6430181ce02ec05482c3006a08b2151c0e7058651fc02b81f5061e180415185c1078e24143d2826e858751fc02b81f5006a19641618533000e49b407086b101a90b0e07380bb0152015c31681af00b604fc936859684df2b245a789b715a625345654115822a001a05dd47f00ae4b0c137803500160f1c909811b023a177c161879f0cb2449418080ba8587046c01a833884df51fc02b81f5000e50ec498839501c200d498c92352606445c8bd84a284a3015c47741f584e63d6412f825119ee1acc62580e703e9094612f82731eb21a1c0738f1700820c6a117c61d283506be6708173845e015c0d781731fd63ec42308006845f05cc26541af8c0a06bc2ab81730996015c26580071fba3ec4073806d1fca5044272926d015a0f8c9538465089a370c7e489d527163e8c2c58e090152097c143883c835f05cc26580571f6210340d78dc282e718140b98ab101ce081c03984810f3e1a843a483f282e708bc0b9825104de1d3c3a483f301ce0ed2137c26f01ce0d62137c22f02e609466718dc308d2001a0b9c00702e61d4412880e700ae1624137422f9fd615cc003822f19c63f1c2298dc084a310a409b41af88ca001a0cecf9f07b63e5209bc61d0bf9048e296800d14d503e661480d681d74c8466040af826e0d52022c299008a002c2c640458532002c07382990aea09445cf80af035e2a142d083a9008a0b0c8d381ef0d3e21941dc40af936a2afc25680af15822afc1c5836118ee0f4455a85a10a7e14f45618aa30f3e03e4250865901d502be55f8a930f3a26d42568143003e06ac2d0838b07a2022c1b08ab51d5e4a0c2d3886914e602bc29f8aa70d7a0a9c0ce8ac300b2045c014812285330a642ba940086ff35f46e385091b6904c615c8131021909f6106827c82473ad41bf40c589ce031403e81230339103607c86d6880b46bc88284eb09e10f460a185c4878f0b3403389ce87670b9c71742d185a237ca1d7c959000d0ea61be83a1835604ac1e880a1192d0e5e24f800687130d5c003437180160db607380df000d0cfe701869e865b00d4294431f8ef21552185c79b0b6d0c1e2c780a88603039c4b242cba27e266a163c25f063d0ace0208300856300b445542af85121a7a11bc3970741084e2438a5483f32ffc6df41cd940e1b5a0e5c29524e107067f18d2d1da20e347d7418193ee001a0abcec519d6107476941538d021a1449b4147875e0b1c1658ed6827b039c4e3410d8c8e2bea081c3091acd03f61b0830681eb416400f84e681d71b4c3579441173e36b41e583c72511038e691853881bb039c22c40cd81be3084248408d89c6037427c4075a63e0f5a034c2d3199901965ac922880a30c5c37f404f8fb2188c246402597ee122437586ed0279001e0038025235e013c7288d2700ca3f64003860b00a201a46a5873712a63e2c0278fd51d9617bc71d8039004a3f442128b511f6e45ec03a8f4280d338ec0328fd9000e01a42878fcf01de138c0278fd51d9617bc9b4804f1ca101a602880651fb2001c3058dd080a33b2c012804f1faa01947ec80070c1638ec7e88c5f1ef603b416980511e86072c0468d271ca201a4212863115ce13a434b87eb0fe23f3c7db87fb01d21f1486d86eb0c521f6454584c300d636ec2f2829505d600140258049033e02440a9866d047e0ac4159875f0301023627180699d96013c7ea8e3b1ca23b8a028cf7b009e3f547e88051084a349a028ce3b05a6013c7ea8039042621ec3f887c5067e349a012c04f00a208c40128ccf000d0146034822500a101a67658025041a013c7ea80651fb2001c3058e3b1fa237447bd8ee309d225847e74025841a013c7ea80651fb2001c3058e3b09c6143c7e780ef00d2009476582370bde3b8c9b48f7b021a1bb417b8df7069600646a586130d6e) (ReplayFast.packedGroup 6 0x16ea006c01b008a00340098015291e181c03680df000e002c1ab40158026025c02a8607008a3404009801507962214350811f065603c400d80e7003e005448f93010139015608f80550156049400680451a02221402b806d002a004c01a80e7000e017463c85c718fa030c20a8491231a44f2055c0451a02221402b806d0156005400980350282017406183f71a9a2baa02ec05d139d0506022888500da02ac00d8013002a0c3c565803501ce35341fb80bd28be09ba092c0451a02039c00a812502823c442eb414180aa2d3c0228d01110a015c08f8015002600d413b4125802a004c09280352821049602a8b4f001a0114680888500ae047c00a8013006a18e4036814f01ce083416584e10eee210c1bf8f6b1dae27541308aac823f004c00a8045220a01b408f401b824a01b400d4125808a4414009801507de07f4680913b11d903c600a800d22ca004c022910507de47f401a8430818700340618845188e032c0a0860e8187004c06f80c30c1243fc00880130d62005401a92a7122a003468086a10cf62ecc0b7832b1909030e00980df002a00d435886db08224a9c48a945f01560fbc199888504160bdc06140df8cfa30948a08bb28187039c2ad88f1067a022466b89b9136e2a3419040ab801a0464909405781ce007c8d183f127f5015619b8014801b0034022c9e10037025c009400d801a005402a8012801b0054198806d220a004c00a83ef002a0cac009801500361afc0368035122a351c88280e7060e181c00f948f1a020034022800708624e4488b80df01c101161e48bc10a1614ac218400d910a01b430386a1291e004c00d84bf0d7e351c88280e7060e0f5c2cb80eb25d200341058295222e037c0708ca2803701b40098607258d004e2b6836d0026172c19f40138d3e278400d83d30026278400d926f230e23cc07893c917da0fc200ac0570156006c02281b701ce4cd42dc918708e60052055c0570d3d01ce709821f1c85015e04b8589008b001c073804500e609b402b80ab008a01b40738bbd0d6211d4220405780ae1b2402240ab81ce081c022405780ae039c022807300da02ac23a91170185037e19e9237031e061c0b883848187039c022806d08ea01cc30391af01c22ef4a4788a102e6364202bc0e7008a01cc03681251db5011607380df008a039c06f805701ce030c06f41758a42246a0b9d26b000e05cc2328c7882e7098c303800727f2114c7af41378c0210a432e40d3800e15ac6bb80d3153a0ba46c6405d88f6257c157828901ce3c4412180a304d2059c2d48d0105820be40dc804100da0172064c0970dad030e36b89e1025e025e02b805d812e03048a787a500b90306936838880bb011402e811f03de039c00382df0d161c846348fa31a3e4dd4881842301a627ba04bc04500ba047c0f780e704fe025c3be87a5000e0d5c16f923503121f64064848d0182063c0c3861105ee33ca04bd14f03b6001a022d26d236e221468080e700ba02a402b811f24d607bc00f913b008a0b7c1ab8bb31a8e0f0ca088bc7133a146c075829a808b02a4935830f0186011445086571346025c4e04045910a02a4935830f003e0d141c888d10c0e0f3c6a3948f008a1d841c285770b2605d2061c29f17422b740d683871481017602b80e7023e06ac00580c300ba46dc442800705be0d5c98c86550311017608f80570016039c02e80070cf60b7c5c681888187047c34a817300bb002c0d580e7000e0b7c1ab83e3082204dc0c48b8d00ba18a487680c282e7002c003835707c6035208fc0550356002c08f8173000e0d5c1f181cd07de035490c81f2839b4dd414292d482e7047c02a800b03560cac073801f000e22141ab8173243218820b9c885013a4c6435085cf0c120fba08fc055001606ac0c6818f0286152c5d9838880ab00d419b832b03de1b04073811f0efa1e94003872102e6079c4f781cd070a303414480550b0a03541ab41e782e6001c01a80e7282210140f384a913ad079e42684230ad505ce08f80070f4a1df419b832b03de039c00f86050e2637d45ef8173074e079c4f7841f06c9079e00387210712311c48f83ef26ea335c02a8384823f047c00386b103b748041ab41cd841a3e9c68f8fa31c6644f401685eb09c618f42228f3b044a3b0a02ac3ef050a335a027c20300aa013a0a9c1011439051607383e082633724003410d83b609547d741078c1a1fb207bc4b1000d038e2fa820f280d03361de81e70909028639186f8813b172c2ed867b17ed020614680ba80bf00d43ec832c80a7015c936803500a625e4914805f01760a3414980870bba4edc0408533139e1f6400380e7042a1ac444981f728123d4c39086a88103001c040803500a625e4914805f01760a3414980e71c161cb40664081926250ec01a805300be02ec1468293010e17749db8bbb01ce007c071809d2586028419c8547000e230415b8081019902762cb808700be02ec149828d00a650ec071803501ce001c075809d05bd038e01a8979245217749db80e728ea15a4196890f06b6282c10a8d7f222215ec2c881e880a702ec1d081ef1262017c05d8293010e00d40738053014a1c2402d80670a8d014e071859700a5038e01a81ef067224c402f80bb051a0a4c04380e7003e4ecc44581310e49014e38986510c8e017c04380bb01ce007c01a91b7122e)) (q (ReplayFast.packedGroup 6 0x312136c0e70ca509ae073828a84d3039c2cf426781ce110a131c0e70a0902b607380ac80f3039c03c426181ce0c3212ec0e70e510966073872084ab039c528425181ce2a0a109c0e7042506e607381b88393039c0e4424f81ce2ef2126c0e71361092e073897a8493039c78b42438f1230f2119c0e70d5508b607383ec843b039ca44421781ce3c4210ac0e72551029e07380a6841f039c46d420781ce275a102c0e71381080e07389dc84031e242f241ff81ce27120fec0e713f107de07389ee83d3039c50041e781ce27620edc0e70a89073607389b48367039c4ed41af81ce28620d6c0e7142d06a607389de8337039c4d1419581ce28520c7c0e71411062e07389e2830b039c507418381ce060a0c0c6c30b4905ce6a2819d1bb504f62f7821d132504ae03d8ba481a325742b582e922e502ce2e88c1b224e0e2428b85c909ae123a058c0d1016202cc9ca40a981ce0a0c05441238bf63984154411f807e274a08bc50b26f504563058d4a81fb04b43d2914681ef04b436b40a3844a048a04ec00d19c1023e049809c80f704b4262406d89fa154a027c0e7093d007e00f812f066e46bc04791fb00465164073806d000e03dc0c08c1308f6013c012818880db007c0978337011e47ec0738c1702e5007e05186d1025e0cdc8d7800d011e47ec011945901ce007c89d80fd008230f403d8bbb047601b4012811481fb008c0978337011e47eca2c80fd004a10c4545806d866e039c03640fd814604bc19b91af066a039c07e81b3022b04bc073801f0046028c064812b066e46bc19a808f28b20e043b4818b000e0f2423d84f9112d03f6011812f066e023c8fd945901ce10c4545806c8193026495040a3800e04bc19b80e7004651648d7808f06a204bc19a833701ce008ca2c91af011e01840128373070a31a41668b34811f306404786ed1435023e60c802322a6145c18e802328b2039c5eb8bd9000e12dc5004023825e0cbc08a802300520af408b921280db06241d74023a826164c097832f022a028c0368337235e0cd400680e70046222c06480fd011e50f409e827315f90326a09836c8147028c008817b00da0a72051c11500da04bc1979097014612f4064411581ce007c0978115030a047c3cf800d00da1b520c2c74f0a22182c48683d51076179208fc007282604bc19b80e7081646bc23d411580da3ca428881150efa149c0309201023d04563c18787025e039c00f86b1022a12f49368b9712c205ec263800f0c55045603680c9025d01b60978337235e0cbc00680e70ea60094300920100da382c0c288fd0c321ab43598115000e11ec10a4115858e0454127828f04964fa20c6c1ab0c1e0c8a0c2c12f126e0614006943a830b04bc300806d22760cdc073801f0f1a144c6b881738c92001a036c12f0ea648040128337235e0cbc073801f0cb210a489d8173091a24dc3b485e100d9060e1a8800682e71e0c32584290cb20ff4300812f004a1d4c3a58337235e039c00f817308aa18ec2f286f90f06001c900833701ce127c4ac840b26320da4a0f895d11a615ac37f917304220a5c7664173885204bc89d84890cb21d4c900802682e3122c7194089811208cc781416f87020d8c719415984f63e820a0c41b1c4606642a8413180620f12096c00d025d007600e8d9e824b3b547fa8ff10216391208fc5110b2d029607380a481e31fac339847e8177039c44540aba8b2527c73a409d892e4b72044ce011c2e1404785403d807a0772033c00d052602ea012c751015617fc08f924d066203c401289e50e26144489d808900ce4c0c150846f03560f72033c089024a1d4405585ff023e493401287130a22138c2ab8067066208344f280c3001a0c4c12c838504be027427a812c81131d4405585ff023e49340128713236e1444271806706621e0c07883fd01860d6c2a7808907420d8a092d34b023f03c40128751001a48a43898bdf023e2e44288847d0b0e44ec08c871d0fee45a467040f181561d4403240258ea202ac03280ab01ce0094a008396804f039c1cb4025a8e6030c073801f001a17fc0128183030e06ac0da80f1024a1934184802712e61fdc21d828f070a09aa013c0f128e6030c01285410bfe1d4405589e5030a1ad40da81ab0306039c00f800d192a009c0ac85bd070903c601281ab030e51cc07385ff026205043758515085203c20a0c01f12e621643fb41318bfe039c00f9473079214543758751040202ac09841038b02376a012c5ff015651cc073801f004a00441e49219236e040c098c64d03350096a3981310256039c00f85ff031a065408b811d128a01f43fb86b9020610a401241318da217fca3980c301ce007c0068c33024a19341958331025648648db913b1bd6045c081842901aa1e0c0c58158824b02ac0cd411f81561d4490e861b06621eaa078c88b091102ae03381ef006a1d4429d8751006a17fc0f78339023630bc05592290e26191c073801f17be3104374800d070a0e040a491b723720dbc122870900be27a44958d9281bf06940d489bc818717fc2a6822b0fda18b40d740ab8ea2014a04ed41b1d66085c5e88d351f6638d40718d20812f06940d089a081030034040406d893e32d4098405d81ce4faa009c013025d015e2c18055834e166a022c11d1451006e3b787730d95005612f8d0308f6361a009c1b7266a) (ReplayFast.packedGroup 6 0x97c7a98393096a15fc00a403980723b4c6758ebf1dae4e9c767403983ae00e4074407187fa00bc10681c30506097c10e805d0802003403880bb04de010403780af0462044c05e8f831c8a3b547f384ed024a4dfc04640bd8802017410e81c3050600bc05d826f00de02bc1188113041a097c00680f1017a03b47698ceb1d923b3c75f93a71dae4dfc88940ed8a06435205ec0bb043a03b40e1825f04de01bc3f587fb0e360cec1418431017a0e0201cc0390fe21f140998117277a3ef2099c03912123df40ea8fba822f00e43f887c5008210249ee8fc11ef24dfc04684ec81e302ec0998e38815f083412f800d052a02bc08b8e13199a38ac72180f11995045e08b94248267114400341178a0600e40ec87eb0ff638a4076cf5f08a23d82057cf691c8a3b547e585030072419a038c3fd005e08340e18283043a00340388295246a08c407680051f660ee40574005852a08740e1825f050600bc10680a10c720c4c7628f5b1a42076433987eb0ff608fc002892481db070c141802f041a097c10e805d01c637dc37b8d5f0bb647947028d5b17a203b2089c1131a71038e10681c304be01740068fb31daa2f4442a8d5f046102be722816509fe3f9a038c02f03860a0c496403d83de19a2017c1c30506097c02e803d00e202bc017813305e20034281831303b21fc441980e3022e10bc6af8a1d05fe29e40808d431a6904ce01e81c300e202bc017821d282204cc3ec843307e904ce12f8117801a140c08581170263333471382ed1c85045e5e884ff1a5626fc7a3410b9a4226fc79e40e387263d4c25a8d431a4238d42048fb4805f003403880af0a0600f40e081c30506097c10e805d080202ec137804102f601dc071810b005e0ff494d91270a16005c86a87eb0262045c69984171a5104c67f48f471fce3d8c7f283b71fb5045e2128ff3082e3f72017c25f022e33347238e271c7e390c01783cc822f003412f80e9000e03dc56081171f8a11447f341178a0604944df86c31e95042e11d87d9246a2a5c560822d000d03a66998d2f021634aa071c0af038201040bd8071007a070c141825f01c60bc453c856b109a27fc46940e3886202be01e805d015e02ec0208e0b0852001c07a8269230e16ec32c8aa7092a2b02057c03d0386097c038800d004a314c141831303b21fc441981c100ba50240578f531a863484012825f001a314c18981d90fe220cc7a98d431a16038c7d940af804a00347228e3508ae2f4471c91e500fa03a2050c463000d01ce6548fe880e300f40e18283043a10047098073004a3b5c0508ec5015e3aa493880711d7e19bc1fe83f514c902be7628ceb009a02bc20d8ece815f009476b830510dd028600680bb284d01ce0e1828319d6384c016821d1d6e00f40e0808b1da601cc020817b1d9e3b5c10c93a7273a3aa475f917b1d8d01ce6758ec502ae01cc27f8ece80e73b140068ed51da617a43398c430aea097c1b088a91d9e20d43e3882b0ff6178c261806b000a0124025819f015e090201ec1c103860a0c10e805d0802003401e8ed519d6384c0398ed7004a4dfc31c81891d9e3b1452d8e2309fe20ac42784571d922adc2558de080e7070c141803d1c26087402e840100e60624050826f1d8a055c3378a5b1d7d0286769818900ee09f417582f71d7e3464767407383860a0c006803d1daa17c46758e13005a087475b86730382097c20080731d5204c4037807d1d92045c76680a101de1b84705842909aa3b1a08bc11708ae3b12098c1c3050600f4200825f0382087475b8e1300e61bec0068ed500ba09bc76280a101d203b622b8ec881d34e142b185db0cfe0a9431d805b14a5028676283b10df633ac0768ea9001a3b542f88673038a097c76686e101421ffc3dd81f1100e3b240dd8519161902867628ceb10663bfc09840738c5a003476a86730aea0c3c0f6927100e251f411182951d7e0bac3fc85211036202c40488570ffa201c11f823d1d92465c03786710972157c766403d8382070c141825f043a017420081cb007a09bc09980e9199a45cc0508072826723544ae80a1822e0282074c07704be220c3f580e90266045c050941f082e3d141088d2881431804020927100e251f46e78a9707561e0c0508e748267062413e82eb05ee05d201ec40100ba070c12f82830382072c01e40eda2e604cc284895c807b3d4c01e8d2b1a4215aca0c8cb2807b3d4c0ee800d18a6087c068803d0fe246a45ea831304f629bc099810900e203b47bb41dd999a38d413d8e3e839700949bf940d280606245378d5f1236072c27f88f6839709ec0348cb28383070c141825f043a0174200800d038209fc05d826f00ee0a240e580251a2a143c0c4850304fa12ac6af82eb05fa0bfc131891b00720e8c16981dd0fd603a44298e648397003414582110526072c7224293800e119c3a2428ba88634c20e5cff51ed23d447e58f4d0396345a144c00d1daa3b4422d8ec884ff0034140427b843e106c65980d1004a06246af8d4e81a30344426807108f507060e1828304be09ec0868299038109ee14c8041011a09bc03781c30506097c10e805d080200347208ed11eca3fb469685f509da43547bf87eb0ff6296c38d8f49067626fc40a910907fa145c94d40e79f6a11b47f740df81ce037a04bc0e7012d09de073891c84df039c24140c58f12))) (q (q (ReplayFast.packedGroup 6 0x4bc07b926d006a001c08f82591a3e04b40fa8ec31f3e3e9479d85f5084226fa085c0bb2069041612f81c281d710cc1c4409f81d6027a080c38506e6347a07fc46b000d03ee03e852281e32cdc452406d8e7238840cc806c81db12bc00340e98eba421c3ba86f481c702a40ef907d0a450386002812e81bb34cc1738ccc811f067c04740d9801a0412061c00d0965026e061809a81a7097c2ce40d185ae112a03bc2b3017500d6068802501b206ac01a832f0cb2007c7a98077023e00a40d5913b013205340c981be80ef00d406886590356007c0968ce0806b01dc005853b006a02140034077804a03741e3921302360014069807681bb08ac29d40d987fa03461b880c783de034429d916524260464360812b006a504417884f1018d034600583890f3e04b489d86b122c612348db818c819f12dc1ef80d8804308cc1fd802104d903160ad817d00a902ce35e9310807300e472140af857a0afc00c88b880df04bc03780af018a10ca037d13b234a04b449a806f025a24d493680b303de10cc01a853b0b2e070c09f40b3a4da04b449a8007098a129405780f7019e04bc01280b300b6076c256853b004a165c9048bd6819f047489d86cc816703dc057812f01660316012805a816703dc05784a5025a13149368935025e02cc4e9803f027e14ec2cb40b381ee02bc097802504be0ff468e40af825a24d489d91a500df04dc07b405980ee461c03b806f116606cc02c81af032a02cc49381ef035a18dc0e683311f1901de0c5806f116606cc02c81af00ee065405781f70a92249c3e4862d019d02be03b8195035e031429f818f023a02bc0c386cd032a07f42498006819f03dc0d640af835e01dc0ca80af018b062c03b8195036601641b085af1f1a15d41308005254101de1b0818b035e06cc005819b034201bc1c0838500ee031493681ad0c6a129c32192f103fd03160fe81b300de062c0058381070a01dc0d78361033649b40d686350d4e126c33a4077840e06bc005819b00b201dc0f48713042a04047234077836e07dc2df81ad06c2002c0cd81a106322084408884b00ee379493c817f031e13440e381fd030a1254393407783ee06dc2df81ad06c2002c0cd81a106322084408871f0222207440288250fc2212c43682ab00ee063c17a81ed018a4c0c90081ff0ef23a0c0a481cd025e090c0388542818b0aac0db84e30b7e06b4005819b0342212c43681fd092a1a9c4b3812f018a06145db8587087d03160e686a7092a097c0d0820f0afa10dc751815d026a156423c81ff09da03fc28f86ef03c233ea03bc4e303ee06842d584d1038e07f40c284950d4e15f421b815d0ab211e416b84490e8501be0d98059035e0d84413806f03160e7441481a1032a002c0cd406f9032204c3f181b300b206bc1b0806f032a1e54062837d06ee01dc103819b0406379493c834322b2068c1df817f021e063c3b9818503d207bc26481ad0a5e0ca41ec81f707ce07f40278261108d03160378195036601640d78207040a02cc7c6833103de07340d681d30c6e3b3ca4d8fe4816706d4057c53f2432063a03bc377040e0ab4101406f8366002c0cd87a91032204c3f18059035e0d8410383ad066201bc1bb8203055a4c246f2818502f20d040de81e90aea466a037c1ef035a0734005819b100608140e9827480b306bc18a8206807337f4003402fa332002c02e937f004a1004a08803900b21e94219802e80734dfc012805d080201bc2c3803908663a1a037d37f001a01bc74391b728d63192037d37f004a10ca02cc5ab06c605bc68f80390a1a161c219864f1f2e033c7cf403990764f5c21983f91f2e3e7c7ca8f9d033a0bea017c00d174a33fca1e4021834a0bba002c005002a05b413f4015800a05840b68167001a010471680150c5a0094705937b0c0210a428b8075000e00bc01a943b0cb200e41278021039209ac12480e1214624cc0bb80d1284d00e601a8191001a0314892832d01f62742017c0070306013c07d80c522a50056716800502da0324002800b002a00140b3804103724e3c1248231005e00342189391000e48d406e40158072005402c83e9000d0166002816102da059c0c4805901920624020824b049206e403b82fd04f900e6206800503de14ea017c041000a05840b6816726a200541b683890d6202cc12140158016001602e821d0386097c141802f00e200141378e0b224e01bc11885cd1bee005407682f0802b01ec705823103da4d4489380170bce0834045830f08f600e42c283f5064a2c0458f8251024e3952002c1c30506097c00680af01e2001476a8ff11a6227fc7df4005805e0cac057807103860a0c01780e901c600540028231041a097c10e8401041617242e985d50e2e1c4459784e3195a34d45db8bd108ae45a476440e383860a0c01780e9015e08c402e840101c600140894015805e03a40e18283015e083423d801481e301c40e18283005e02bc118821d01db0cac2c240e9a82202bea04802f03860a0c0068025073608a4106825f01da00940744071805e08340e1828304be00341fe8071004a08a4057839b01d200941fe80ed9c263b1476b8ceb1d5221bc026830481d33d4c05ecbd1021502be01780710cbe08a401283fd041a070c141825f001a02ec09b8007284e314c0578d3108a23492057cf3f124902366f78e12802b) (ReplayFast.packedGroup 6 0xb3c6d940439b8606246d1804d098501066df86e1039d00fe031800f0d1601dc01f8043008217a402e807501fe371c0fc80071b26060420f8455174a36f46be8cb7080e0ac203ac0ff00ee010c6df405d80ee010c02e80ff1b7d017603b804300ba03fc6be405d80ba01dc0bd801100861a2c07f8dbd156e364a02ec00f00ee144401f804309d22f640c0800680874dfc03d404188ba00fe00780770d161804003846b007e32dc6be8d931b7e00b422a84211b7a03bc27480411b1a17d416e8db1004a371c01b844f115613cc106873723de368a020cd7d196e00b46df8043141a274c0bd8db71b62371c1708302807f00fc007937f1c1610a4020800700ea00140b6895f01f6017407a824c80eb003c9bf8041000e180405289cf00ea021203bc00f0526001c23584671b8201dc12a407b801e04bc01f8005014a01ec0068001074205aa01fc009220900de1748014805700041b089cf002a0b6c01b82e7014635f401f8e271c8603740158006807f08ac8d7803e80df003c0968087000202040298691035a02540058145070a01ba043c08100a608140058145070a195c0374081a30e014a03ec331234d01ee00289ce80df371c6d982e71af9014608f809c807f030c08f83ea807700eca08812f001e180c1fe822b045e199201dc0151a1615ac20d89ea802b00ec00a8fb500a20b6c00680010efe002401f82c928f501460288063825a0002028c03b002a1f0c054816d01cd00ee00a803b12be1fd40068ed7139e11ec7da8fe91ea634cc3bf88d5071a0e7c028403b802a3ed401d89cf12be00340008471000a371a028c26500a2311201dc0150c0600ec3f6911f0f860004061828505b500ee00a822b044e0b6c11a8d490c061f0c000828527f1005601d8015008644144e9800905b6371c1428062807700ec00ac9cf12be003400a403b9c8e34cc8d7820d1fe604b47f4803b000218940338f4f0c6604ba033c4250c2a013412d863e80771cec0338633007634ca033c73b025a273c00ac0151b8e018e07f8000807700ec7f98fe9084a391c0c4812d000200b4312863d0d86001a023c31708f6273c19c83a5069100ee7a384771e9d00e617b80ae8063003c1b6402f80120a32013c0bf169d0026007803f006203ec0138009005e4c7c373836c8063001c143800127fa009e003800f025e18cc0049499236e44ec14183a121ba280c01784e304f20a1c0139401240206dc28880e3029a099c7d3816f0ac23e7c7d182191e75009e05d80270fee1e0c1ae810b0ae209dc0ac4027801e009a004c00f020e0a0c143800900720b6c50380a303122b040188006807346bc14380010072028471a4039820e0a1c000803901423ed201cc03f00120a1c0238039005e00ec03e831a8077148c0a7803a808f274c0518189150900ee2718f89007603c42e1403b8e7a3eb201cc28701420002004c287020e00bc27182790506097c8d787ed140e057c2e58009006e146428d80171a7e4e1401d8419036220ac3fd80391f4e2a542b38f74807300e47b58f8519863f3201cc4191cd500de6f982d107663e12017c053050e0a0c13c802f006e002c0239458806f1c4c01b402f805e333c086402f806e0a0c0db812f243200ba01bc039050600dc02d8279007e0a1c0238ccf01f60332023d199007e13bc07d80470b2900de007803717b2383c02d8279011607a45eb84b700c64c8402a406383d202d405b8b0d246a2eba02dc00b00a7003c12a8006808f0d9c632403989de3d4a01bcccf1ea500c600086c321c200dc01c4001800200c469840039bba3392000c12f1c8a34c400080c301b218cc7f88ff51e9a08647f34001825e3914698802d1daa000c7f885031ea2000417482e307723fd47d286ed022a3f9c305871712c21cdc2718fdf02422d440778fbf00a60ad4023804d1e9a0bdc34991fd0166184a029ced51c8a00041748ff505c63e941dc81631fda04bc0aa80151b89000676a80031ea23fc47228d31005a21ec3f891a90f8a014c7fa8fe7084a265c035800109f63fb49bf84de80a73b546988e4500063fc42048fe68007003c722812f004a3fd41748c530c0234c400182d51c163d3426f804d0422018a001c00f00063fb4722812f004a3fd41748c530c0234c41fe869d1e9a008c4f24003801e391409780251fea0ba46298d310aea141c00183fd09ee1a74003820d1e9a02ac0424003801e391409780251fea141c17486011a620b547a68211087a1fc48d4800302aa382c6e240319fce3ecc0298ed50bf6106c7228e23106a1fcc018812300b64ca2018ced50bf600c40ec88d91ea2086c7fa80251f21016e12f8123029e070a029cfb319c20f04140803f00fa03ec21583a1014d003e0078053025a364a007c12f01ee003c02d879f0a69016e00786b100b604dc06a405b801e01bc003926d018e00947a980ad1786164c28d400f825e07bc007803501ed003e0f7812d0f72003c029828f01ee0e14033400f825e01ec0078447235e49b41c4808100b618ac5ef408180f631cc04080c900f646bc029812d013d02061c4812f00f607bc8d78433006a165a007c07b235e003c8ee84330181017e2c180f880a704bc00280f700be1964029405f825e001402f80fd025e021c07b405f821e04bc03d80f723a60bdc02f811f025a020441f8e0b0635043e0f7812f000a)) (q (ReplayFast.packedGroup 6 0xbdc3c78dd100a90106001820d000e04bc01b81d1008e0094481804102960e3468f404783a2000c1068007025e00dc118897108062f4402382e31c69011e0018dd8806f074401b812f004a000c02380491a961c4c2b484e3282200ca024c047000600dc0978025000e1bb409681d10e9e5044197909726ee0d2c72480190866185c209835f031200cc17f837b02a5011e01b81d1025e009437682311abe0bdc67280f3068e0eec6a5878f246a11f4075403781c204bc0238007001a000401b83e4808f001c0e88d0a808b0c4c01d8d0b1ea60f12020c1d10f7900f61cc868d012d00be01f80508053231c0034023808203b40ff401d800e11ec4f689ce80270124026818b0026069c00e80471932130443b87cd004629145b6808f0a6e2dac057804516dd008e0268013003a2db429b916516dd004e0118b71009200fc0c5804d034e026c035802309a616c4438884112822a4c06d805d008e004c02c80290b2629145b58b070272216c1b08363260614548db812f0dee22d2014c1a700d616c443888670052018428c84bb02762d6a011c18b009a01ac04d8059005e326c5228093007a01246c2817d160e21cc1b08dd706c500760268013004600742bc85931fc5008e0c58023003a01340238a930b6621c4420886700de2dc4269894116d61af403b843500bd01de8cb802916b5017e06587f68047017400180a7074246dc0708022803b0134057801d00062b8452281430132008a00ec05f009a01ac0238a930006053c024818b15c201bc067817d10b60d846eb801c80df01ac024818b160e16cc25b896880bf017c0c580931489017e04581430047011c9318023013a10ca026c01316e9011e5bc801316ea011c29d8a44808f004c8558049152601740268233031618dc2c180470126017c01e87e90b621b1c062817f0eea21d43478811115a04bc1878c0501d21d045b780d126da0bcc5a9405f834e017a026c01300de026c026406f8136004c25781a880bb004c01840478316011c5b5405980062b8202bc0a90c6e027a02acd3d120605c2025c12f0386012c1bc8009064e0152025c04b06f2070a025c1c300960c9403e8055800e307c4e78217212d012e8e681c2808f023c8d58792805f1684070838a800f012c0178006804f0914013403d8126015a017c4af040d009e0178290803b1cdc1b189f5004d000e00180e1003a04b412f8f59007a0004097913b008e06ac04182cd0141011e00e812d020a09ca01ec25f003a04b44e780a10001007600e812d0002097c03780a0803b000c12f81ea8007097c02c812d0ade000405180950122011c00e8d41000643cc99380010e7a4cac1988327007a01d41fe82c700ee19bc15d4047812a000c879932700024cb439c80a2803b000c04a90f3264e000404881b5003a4cb4097873906622d3c56180470311007604a8091036a000c87990c7264e000402c825f0c02007439e932b06620e9402e807500aa01fc1a785b4803b0254048915b026e06d400190c700b22d3c05683311586074c00e40ad825219ac0a3409180b2097c0488385013b00d409740918006025487990c7264e000402c825f265a1ce45a7880d08f5016604a812d04e5000e04a825f000609cc19e8605291d000e12f856f012a04b409780250576000402c827100050166863825f17be0d346fa80011b1a0164048926313d211c46a04091804a097c1c28331036a0c9c10481891449016612f814f01220e141938058812b097c0979105013901de75f82711b5d00766c690c70002097c0cb845f0f723b2200dc01d051d003e097800f015a2da43cd80af1742002c524895b03ee255c18785a31042209440887cf016a2e9c04a801b016618dc5aa871f165e044404980d70162091a00dc095001a00040568b6903ee003c18785a3104622040578ba1001629243df88e700362e04585923500ee08e4122881f16b902d60579413174102ce007832f065612645d340ad801e02d455180b3066a2e9c31b803d015e2e843d4800b149207dc04980ad240902d605792a3174102ce05783ad174102be2d58030801300248d340ad800a370a007c00f1749007e007801e812f003c04b40ab801e2f62054c00f0b39029e0078afc80cb003c03240a5801e0c2a051c00f01a50286007816a80c3003c030409f801e219204dc00f04b902560078212809f003c0274087801e08da042c00f0f1902060078d8080f7003c3624077801e235a03ac00f0b3101ae00788ea80bb003c9264055801e198a026c00f16e5012e0078b4c8093003c5bb4043801e2fe2020c00f162500ce00685f3031202f2001cdbf1b8632dc020800300861f1c41a88a90065010627f8033807e36d2001cdbf1b8632dc21280031b7a00cc6c688a11a263b8c6d886f71b5d00ce0018dbd196e370c019803f0dd636fc65b8c1d1b6a01046d8800d28da143409f4041805a06c441688891062218c41a87c70bda109439f822110fa154c261806b0bc61e640d18049009612dc1b5815100a900ce6df8dc31b8e4e9c6d780a3025d000e001803f0065000e0778dbf1b8632dc2128d8d114204f42048ee31b62371c0968daf007e1bb40018e9a806736d46e18dbf006606c4415883110fe01046e388350f8e1f6c3d7812f01de12ec6df8dc3196e13340848db70086089405187d90c4e07cc9738daf0136) (q (ReplayFast.packedGroup 5 0x5a2023c00506e90116002838480870014973403d800a526a01dc005220900ce00281ea805f001488f4027800a078a011c00503c900860028204803b001456c400f95ca0016002802309e20074010800500ca50440074023807e0014028804d0072106c0074021800a003c00e83bb000a008401f8085010217fc117820080430eec0108055009a109401c401d800a00740074021a35e504200ec007007e00ea002c12f000a0cd402f802f00be0014198802500f60c9c00e400580be00d41fe805f007e0094002820d045608a44f0839b000e006e1898039008a41a4013400580be00bc02f8025000a273c003400580be00bc187801b00260d8401e882311022084408805f0e6e001c012803f13c20ff41cd8005009a00540248051007200cc02282d7028220c493c88630aa61e741978025007e18b41a59153126e146435280ab1856079a00dc00700be006c01783c68037017c017805f004a27840038339023611f4010807b00ea11ec18b802300e2006a011c30f0026021c01188231102009401f862d000a44ec02c86a5008602ac03c856480870d84012830f007e18b428d8575014a013c89586cb008500ce0288033009219bc023406180aa0624033802680bf00fc219405d800201540268039009217a42f1803f00a1006e14a801a800b00140444023a606008a02cc2a7004501560028ed280a30014762404d800a3b3a024c0051c25011e0028ebe808300147614039800a33aa01bc0051d8100ce0028ed6805300146c64027800a3aa200ccec7000b04b409780050032001a002c007006600fc00280288033009c012801903a200dc48d821f00d100a601480378032074423d80251a9d00a600181d1062633243f888330bde006469a800108e200a465b40338032074416640298032074469a80011212388c1f2402783a211ec00cc03f03a200dc0018007025e00340198025003208340c48c6922f60b8c17f4019825e00340e88033004a17cc0038003006e011c00c80410052298c8bd842e8033011c097800d03a200cc01285f3000e006401b8027007200a2023c12f006600940038019006e07440fd915300060744020817305c638fc71a8dd5011900ce01b800703a2273a00cc03703a204bc00383c7000e04bc00680010bea074401b8019008e00a6001804100520b8c0988e348053000c68f89bf1e7500660148007025e00dc00c802504a600cc00181d100920b947da895d17a1012600181d1020500ce26782e500e500660018029000e04bc01b81d1139e01040198cd10032357a020cd4505c61aea014c12f006e0744020804703a208c4012832b0051011e27180070dee) (ReplayFast.packedGroup 4 0xa00f400180010051001601f8063000a000412b40038006016c02f400380060082002c0090016001c02b8062800300140258000800b016c002805323320002005d41300a5002694f8000800f000c03240018036001c00080590086002401591af001614ec02280b88017000400d800700860054011802f002e0b5c09785cd00b2009c0088009065e0b045ab40018002002c03840018036000c003804f006e004c0008035001900060008007003614ec009800d80ce01140204001803600e40038003009e00dc006800100aa17a40098737065e0124007802d009a0184545842f0032007c5a881ab00d6019c634400f8036000c0278037065e1cdc01c800d000201542f48065002601a4921882110220124026842500c200740f68a8b05ea0394007401b8036002c038803d000e006c0058045008e01c401d8f9500de16ac7d18d45025a3e7c0368fa7006602e200dc007041a04bc018803f007a00941148051009a00e489f841b003500c602e803b086600c202ec12d041a01c40a7805c80e3001c022804700810016002838280af001402b404b800a012a037c005020101ae002819280d3001406f4067800a2bd2032c005014d017e002865680b30014935404f800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30277 : (runProg 6 (evenMask 217) (s30277,get4 s30277 0) p30277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h62 h68 h74 h76 h88 h90 h102 h104 h108 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30277 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R Z7581 u104 104),(R u1 Z3 1)⟩,⟨Z961,(R (R Z4888 u62 62) u126 126),Z961,Z961⟩,⟨Z1820,(R Z5955 u68 68),Z1820,Z1820⟩,⟨(R u113 Z2570 113),Z7014,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3771,Z7757,(R u65 Z233 65)⟩,⟨Z1112,(R Z5231 u90 90),Z1112,Z1112⟩,⟨Z2016,Z6519,Z2016,Z2016⟩,⟨(R u113 Z2739 113),(R Z7150 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z478,(R (R Z4250 u62 62) u126 126),Z478,Z478⟩,⟨Z1377,(R Z5421 u90 90),Z1377,Z1377⟩,⟨Z2152,(R Z6762 u68 68),Z2152,Z2152⟩,⟨(R Z2986 u62 62),Z7251,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4692 u62 62) u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1549 u90 90) u126 126),(R (R Z5767 u62 62) u126 126),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨Z2361,(R Z6895 u74 74),Z2361,Z2361⟩,⟨(R u127 Z3253 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,Z7643,(R u65 Z30 65)⟩,⟨Z990,Z5069,Z990,Z990⟩,⟨Z1836,Z6063,Z1836,Z1836⟩,⟨(R u113 Z2632 113),(R Z7050 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z290,Z3843,(R Z7788 u108 108),Z290⟩,⟨(R Z1176 u88 88),Z5275,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2039,(R Z6655 u108 108),Z2039,Z2039⟩,⟨(R (R Z2804 u102 102) u126 126),(R Z7170 u74 74),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z551 79),Z4438,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1409,(R Z5535 u90 90),Z1409,Z1409⟩,⟨Z2212,(R (R (R Z6796 u24 24) u68 68) u88 88),Z2212,Z2212⟩,⟨(R u63 Z3037 63),(R Z7275 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4765,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1631 u24 24),(R (R Z5785 u62 62) u126 126),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6917,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3296 127),(R (R Z7518 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R Z7698 u104 104),(R u65 Z68 65)⟩,⟨Z1048,Z5138,Z1048,Z1048⟩,⟨Z1912,(R Z6163 u74 74),Z1912,Z1912⟩,⟨Z2672,(R (R (R Z7091 u24 24) u74 74) u88 88),Z2672,Z2672⟩⟩,⟨⟨(R u79 Z335 79),Z3895,(R Z7833 u108 108),(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),(R (R Z5311 u62 62) u126 126),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2105,(R Z6728 u68 68),Z2105,Z2105⟩,⟨Z2859,(R (R Z7203 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z647 79),Z4546,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1465,(R Z5573 u90 90),Z1465,Z1465⟩,⟨Z2250,(R Z6830 u68 68),Z2250,Z2250⟩,⟨Z3093,(R (R Z7312 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4798 u62 62) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1712,(R (R Z5831 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2509 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,(R (R Z7538 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z160,Z3726,Z7729,Z160⟩,⟨Z1081,Z5197,Z1081,Z1081⟩,⟨(R u38 Z1935 38),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2694,(R Z7126 u74 74),Z2694,Z2694⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4126,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1304,(R (R Z5372 u62 62) u126 126),Z1304,Z1304⟩,⟨Z2135,(R (R Z6745 u68 68) u74 74),Z2135,Z2135⟩,⟨(R u49 Z2920 49),Z7224,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z705,Z4634,Z705,Z705⟩,⟨Z1500,(R (R Z5692 u62 62) u126 126),Z1500,Z1500⟩,⟨Z2327,(R (R (R Z6864 u68 68) u104 104) u108 108),Z2327,Z2327⟩,⟨(R u63 Z3140 63),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z903,Z4856,Z903,Z903⟩,⟨Z1787,(R (R Z5856 u62 62) u126 126),Z1787,Z1787⟩,⟨(R u113 Z2537 113),Z6988,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,(R (R Z7556 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3557,Z7587,(R u1 Z12 1)⟩,⟨Z967,(R (R Z4893 u62 62) u126 126),Z967,Z967⟩,⟨Z1824,(R (R (R Z5975 u24 24) u68 68) u88 88),Z1824,Z1824⟩,⟨(R u113 Z2574 113),Z7025,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z244,Z3794,(R Z7761 u108 108),Z244⟩,⟨Z1122,Z5237,Z1122,Z1122⟩,⟨(R Z2025 u104 104),(R Z6551 u108 108),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2750,(R (R Z7154 u74 74) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R Z483 u12 12),Z4294,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1390,Z5466,Z1390,Z1390⟩,⟨Z2156,(R (R Z6772 u68 68) u104 104),Z2156,Z2156⟩,⟨(R Z2991 u62 62),Z7255,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u79 Z745 79),Z4710,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5772,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2378,Z6901,Z2378,Z2378⟩,⟨(R u127 Z3259 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z35,Z3620,(R Z7670 u104 104),Z35⟩,⟨Z1005,Z5076,Z1005,Z1005⟩,⟨Z1847,(R Z6083 u108 108),Z1847,Z1847⟩,⟨(R u113 Z2636 113),(R Z7066 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3854,(R Z7799 u104 104),(R Z297 u102 102)⟩,⟨Z1181,Z5292,Z1181,Z1181⟩,⟨(R u38 Z2043 38),(R Z6675 u108 108),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u63 Z2815 63),(R (R Z7174 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u76 (R (R Z612 u68 68) u74 74) 76),Z4458,(R u76 (R (R Z612 u68 68) u74 74) 76),(R u76 (R (R Z612 u68 68) u74 74) 76)⟩,⟨Z1427,(R Z5545 u90 90),Z1427,Z1427⟩,⟨Z2231,(R (R (R Z6800 u24 24) u68 68) u88 88),Z2231,Z2231⟩,⟨(R u127 Z3051 127),(R Z7285 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4774,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1654 u88 88),Z5817,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6932 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3300 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,Z7708,(R u1 Z89 1)⟩,⟨Z1053,(R (R Z5156 u62 62) u126 126),Z1053,Z1053⟩,⟨(R Z1922 u102 102),Z6203,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2680,(R Z7098 u74 74),Z2680,Z2680⟩⟩,⟨⟨(R u79 Z344 79),Z4006,Z7841,(R u79 Z344 79)⟩,⟨Z1291,(R Z5329 u90 90),Z1291,Z1291⟩,⟨Z2110,(R (R Z6732 u68 68) u74 74),Z2110,Z2110⟩,⟨(R Z2883 u24 24),(R (R Z7207 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z658 79),Z4564,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1479,(R Z5581 u90 90),Z1479,Z1479⟩,⟨Z2259,(R Z6836 u68 68),Z2259,Z2259⟩,⟨Z3101,(R (R Z7316 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4816 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1753,(R (R Z5836 u62 62) u126 126),Z1753,Z1753⟩,⟨(R u113 Z2525 113),Z6959,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,(R (R Z7543 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3735,(R Z7736 u108 108),(R Z165 u12 12)⟩,⟨Z1085,Z5204,Z1085,Z1085⟩,⟨(R u38 Z1939 38),(R (R Z6387 u24 24) u88 88),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2698,(R Z7131 u74 74),Z2698,Z2698⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z4190,(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1308,Z5380,Z1308,Z1308⟩,⟨Z2140,(R Z6749 u68 68),Z2140,Z2140⟩,⟨(R u113 Z2943 113),Z7230,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z712,Z4656,Z712,Z712⟩,⟨Z1505,(R (R Z5716 u62 62) u126 126),Z1505,Z1505⟩,⟨Z2339,(R (R Z6869 u68 68) u108 108),Z2339,Z2339⟩,⟨(R u127 Z3165 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z914 u90 90),Z4863,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1797,Z5860,Z1797,Z1797⟩,⟨(R u49 Z2542 49),Z6993,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3465,(R (R (R Z7560 u24 24) u88 88) u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z7604,(R u65 Z21 65)⟩,⟨Z973,Z4898,Z973,Z973⟩,⟨Z1828,(R (R Z6011 u68 68) u108 108),Z1828,Z1828⟩,⟨Z2593,Z7036,Z2593,Z2593⟩⟩,⟨⟨Z261,Z3813,Z7768,Z261⟩,⟨(R Z1126 u88 88),Z5266,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u38 Z2031 38),Z6571,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u38 Z2769 38),(R Z7159 u74 74),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4384 u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1395,Z5499,Z1395,Z1395⟩,⟨Z2179,(R Z6784 u68 68),Z2179,Z2179⟩,⟨(R (R Z3013 u90 90) u126 126),Z7262,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4720 u62 62) u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5777,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2397 u126 126),Z6905,(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3264,(R (R Z7510 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R Z7690 u104 104),(R u1 Z39 1)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z5104 u90 90),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z6103 u74 74),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2656,(R (R (R Z7083 u24 24) u74 74) u88 88),Z2656,Z2656⟩⟩,⟨⟨(R u15 Z302 15),Z3862,(R Z7819 u104 104),(R u15 Z302 15)⟩,⟨Z1256,Z5299,Z1256,Z1256⟩,⟨Z2047,Z6695,Z2047,Z2047⟩,⟨(R u127 Z2840 127),(R Z7181 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4470,(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u76 Z1437 76),(R Z5559 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R Z2238 u108 108),(R (R (R Z6804 u24 24) u68 68) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),Z7291,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4781,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5823,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2478,(R (R Z6947 u24 24) u88 88),Z2478,Z2478⟩,⟨Z3319,(R (R Z7528 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3699,(R Z7715 u104 104),(R u1 Z104 1)⟩,⟨Z1063,(R (R Z5177 u62 62) u126 126),Z1063,Z1063⟩,⟨(R u38 Z1927 38),Z6227,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2685,(R Z7104 u74 74),Z2685,Z2685⟩⟩,⟨⟨Z360,Z4026,(R Z7846 u108 108),Z360⟩,⟨Z1295,(R Z5334 u90 90),Z1295,Z1295⟩,⟨Z2116,(R (R Z6736 u68 68) u74 74),Z2116,Z2116⟩,⟨Z2896,(R (R Z7211 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z678,Z4576,Z678,Z678⟩,⟨Z1483,Z5606,Z1483,Z1483⟩,⟨(R Z2266 u12 12),(R (R Z6843 u68 68) u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3112,Z7340,Z3112,Z3112⟩⟩,⟨⟨Z864,(R Z4821 u90 90),Z864,Z864⟩,⟨(R Z1760 u102 102),(R (R Z5842 u62 62) u126 126),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2529 113),Z6973,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3758,(R Z7741 u104 104),(R u1 Z200 1)⟩,⟨Z1095,Z5212,Z1095,Z1095⟩,⟨(R u38 Z1943 38),Z6411,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2706 49),(R Z7135 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4210,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1356,Z5399,Z1356,Z1356⟩,⟨Z2144,(R Z6753 u68 68),Z2144,Z2144⟩,⟨(R u113 Z2953 113),Z7238,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z719 u74 74),Z4668,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1512,(R (R Z5746 u62 62) u126 126),Z1512,Z1512⟩,⟨Z2345,(R (R Z6876 u68 68) u108 108),Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z7488,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z924,Z4876,Z924,Z924⟩,⟨Z1808,(R (R Z5865 u62 62) u126 126),Z1808,Z1808⟩,⟨(R u49 Z2546 49),Z6999,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,(R (R Z7564 u24 24) u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,Z7622,(R u65 Z25 65)⟩,⟨Z980,(R (R Z4903 u62 62) u126 126),Z980,Z980⟩,⟨Z1832,(R Z6031 u74 74),Z1832,Z1832⟩,⟨(R u113 Z2621 113),(R Z7044 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z276,Z3830,(R Z7778 u104 104),Z276⟩,⟨(R Z1154 u24 24),Z5271,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2035,Z6591,Z2035,Z2035⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R Z7165 u74 74) u108 108),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R (R Z4420 u62 62) u90 90) u126 126),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1401,(R Z5522 u90 90),Z1401,Z1401⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6791 u68 68),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R (R Z3017 u90 90) u126 126),Z7268,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z753 79),Z4751,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1627 u24 24),Z5781,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2401,(R Z6912 u108 108),Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R (R Z7514 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,Z7694,(R u1 Z43 1)⟩,⟨Z1023,(R (R (R Z5114 u62 62) u90 90) u126 126),Z1023,Z1023⟩,⟨(R u38 Z1874 38),(R Z6147 u74 74),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2667,(R (R (R Z7087 u24 24) u74 74) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u15 Z317 15),Z3875,(R (R Z7825 u104 104) u108 108),(R u15 Z317 15)⟩,⟨Z1274,(R (R Z5306 u62 62) u126 126),Z1274,Z1274⟩,⟨Z2055,(R Z6720 u68 68),Z2055,Z2055⟩,⟨(R u127 Z2849 127),Z7190,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4500,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1442 u90 90),(R Z5566 u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2244,(R Z6817 u68 68),Z2244,Z2244⟩,⟨Z3085,(R (R Z7308 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z792 79),Z4789,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5827 u62 62) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6951 u24 24) u88 88),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3326,(R (R Z7533 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R Z7724 u108 108),(R u65 Z128 65)⟩,⟨Z1072,(R (R Z5189 u62 62) u126 126),Z1072,Z1072⟩,⟨(R u38 Z1931 38),(R (R Z6358 u24 24) u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2690,(R Z7118 u74 74),Z2690,Z2690⟩⟩,⟨⟨(R Z377 u24 24),Z4042,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1300,Z5342,Z1300,Z1300⟩,⟨Z2130,(R (R Z6740 u68 68) u74 74),Z2130,Z2130⟩,⟨(R (R Z2909 u88 88) u104 104),Z7218,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z691,(R (R Z4586 u62 62) u126 126),Z691,Z691⟩,⟨Z1495,Z5643,Z1495,Z1495⟩,⟨Z2317,(R (R Z6851 u68 68) u108 108),Z2317,Z2317⟩,⟨(R Z3121 u108 108),(R (R Z7400 u24 24) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z887,Z4831,Z887,Z887⟩,⟨Z1765,(R (R Z5851 u62 62) u126 126),Z1765,Z1765⟩,⟨(R u113 Z2533 113),Z6982,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3762,(R Z7751 u104 104),(R u65 Z225 65)⟩,⟨Z1108,(R Z5225 u90 90),Z1108,Z1108⟩,⟨Z1998,Z6503,Z1998,Z1998⟩,⟨(R u113 Z2731 113),(R Z7143 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4230,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,Z5412,Z1370,Z1370⟩,⟨Z2148,(R (R Z6757 u68 68) u104 104),Z2148,Z2148⟩,⟨Z2961,Z7245,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z727 15),Z4680,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1529,(R (R Z5752 u62 62) u126 126),Z1529,Z1529⟩,⟨Z2352,(R Z6883 u68 68),Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R (R Z7492 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z941,(R (R Z4882 u62 62) u126 126),Z941,Z941⟩,⟨Z1815,(R (R Z5870 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u49 Z2550 49),Z7007,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3514,Z7569,Z3514,Z3514⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R Z7583 u108 108),(R u1 Z5 1)⟩,⟨Z964,Z4889,Z964,Z964⟩,⟨Z1821,(R (R Z5959 u68 68) u74 74),Z1821,Z1821⟩,⟨(R u113 Z2571 113),(R (R Z7017 u104 104) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3773,Z7758,(R u65 Z237 65)⟩,⟨Z1119,(R Z5232 u90 90),Z1119,Z1119⟩,⟨Z2019,Z6535,Z2019,Z2019⟩,⟨(R u113 Z2743 113),(R Z7151 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4262,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1382,(R Z5424 u90 90),Z1382,Z1382⟩,⟨Z2153,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2153,Z2153⟩,⟨(R Z2988 u62 62),(R Z7252 u108 108),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u79 Z742 79),Z4694,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1551 u90 90) u126 126),Z5768,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u38 Z2363 38),(R (R Z6896 u74 74) u108 108),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3254 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3617,Z7646,(R u65 Z31 65)⟩,⟨(R Z992 u24 24),Z5071,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1837,Z6067,Z1837,Z1837⟩,⟨(R u113 Z2633 113),(R Z7051 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z294,Z3847,Z7794,Z294⟩,⟨(R Z1177 u88 88),(R (R Z5276 u62 62) u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2040,Z6659,Z2040,Z2040⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z7171 u74 74),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4448,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1412,(R (R (R Z5541 u62 62) u90 90) u126 126),Z1412,Z1412⟩,⟨Z2214,(R (R (R Z6797 u24 24) u68 68) u88 88),Z2214,Z2214⟩,⟨(R u127 Z3045 127),(R Z7277 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4767 u62 62) u126 126),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1644,Z5786,Z1644,Z1644⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6918 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3297 127),(R (R Z7519 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,Z7702,(R u65 Z71 65)⟩,⟨Z1049,Z5144,Z1049,Z1049⟩,⟨(R Z1918 u102 102),(R (R Z6177 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2673,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u79 Z340 79),Z3934,(R Z7834 u108 108),(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),(R (R Z5312 u62 62) u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2107,(R Z6729 u68 68),Z2107,Z2107⟩,⟨Z2871,(R (R Z7204 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4550 u62 62) u126 126),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1470,(R (R (R Z5576 u62 62) u90 90) u126 126),Z1470,Z1470⟩,⟨Z2253,(R (R Z6832 u68 68) u104 104),Z2253,Z2253⟩,⟨Z3094,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4799 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1723 38),Z5832,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2511 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3729,Z7732,(R Z162 u12 12)⟩,⟨Z1082,Z5198,Z1082,Z1082⟩,⟨(R u38 Z1936 38),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2695,(R Z7127 u74 74),Z2695,Z2695⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4146,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1305,Z5374,Z1305,Z1305⟩,⟨Z2136,(R (R Z6746 u68 68) u74 74),Z2136,Z2136⟩,⟨(R u49 Z2921 49),Z7225,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z706,Z4638,Z706,Z706⟩,⟨Z1501,(R (R Z5704 u62 62) u126 126),Z1501,Z1501⟩,⟨Z2329,(R (R Z6865 u68 68) u104 104),Z2329,Z2329⟩,⟨(R u127 Z3162 127),(R (R (R Z7406 u24 24) u88 88) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4858 u62 62) u126 126),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1788,Z5857,Z1788,Z1788⟩,⟨(R u113 Z2538 113),Z6990,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,(R (R (R Z7557 u24 24) u88 88) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3560,Z7588,(R u1 Z18 1)⟩,⟨Z969,Z4894,Z969,Z969⟩,⟨Z1825,(R Z5991 u68 68),Z1825,Z1825⟩,⟨(R u113 Z2575 113),(R Z7028 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z247,Z3797,(R Z7762 u108 108),Z247⟩,⟨(R Z1123 u88 88),Z5245,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2027 u104 104),Z6555,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2753,(R (R Z7156 u74 74) u104 104),Z2753,Z2753⟩⟩,⟨⟨Z484,(R (R Z4310 u62 62) u126 126),Z484,Z484⟩,⟨Z1392,(R (R Z5472 u62 62) u126 126),Z1392,Z1392⟩,⟨Z2167,(R Z6776 u68 68),Z2167,Z2167⟩,⟨Z2994,Z7256,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z746 79),Z4714,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5773 u62 62) u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2381,Z6902,Z2381,Z2381⟩,⟨(R u127 Z3260 127),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3632,Z7687,(R u1 Z36 1)⟩,⟨Z1011,Z5078,Z1011,Z1011⟩,⟨(R (R Z1865 u104 104) u108 108),Z6087,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2645,(R (R (R Z7068 u24 24) u74 74) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R Z298 u102 102),Z3858,(R Z7801 u104 104),(R Z298 u102 102)⟩,⟨Z1235,Z5294,Z1235,Z1235⟩,⟨(R u38 Z2044 38),(R Z6679 u108 108),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z2826 63),Z7176,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108),Z4462,(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108)⟩,⟨(R u76 Z1428 76),(R Z5547 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2235,(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R Z7286 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4776,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1656 u88 88),Z5819,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2454,Z6942,Z2454,Z2454⟩,⟨(R Z3316 u126 126),(R (R (R Z7524 u24 24) u88 88) u104 104),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,Z7710,(R u1 Z90 1)⟩,⟨Z1057,Z5166,Z1057,Z1057⟩,⟨Z1923,Z6211,Z1923,Z1923⟩,⟨Z2681,(R (R Z7100 u74 74) u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u79 Z346 79),Z4010,(R Z7843 u108 108),(R u79 Z346 79)⟩,⟨Z1292,(R Z5330 u90 90),Z1292,Z1292⟩,⟨Z2112,(R (R Z6733 u68 68) u74 74),Z2112,Z2112⟩,⟨(R Z2884 u24 24),(R (R (R Z7208 u24 24) u88 88) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z659 79),Z4568,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1480,(R (R (R Z5583 u62 62) u90 90) u126 126),Z1480,Z1480⟩,⟨Z2263,(R Z6837 u68 68),Z2263,Z2263⟩,⟨Z3106,(R (R Z7317 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4818 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1754,(R (R Z5837 u62 62) u126 126),Z1754,Z1754⟩,⟨(R u113 Z2526 113),Z6962,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3393,(R (R Z7544 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3739,Z7738,(R Z166 u12 12)⟩,⟨Z1086,Z5206,Z1086,Z1086⟩,⟨(R u38 Z1940 38),(R (R Z6391 u24 24) u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2699,(R (R Z7132 u74 74) u108 108),Z2699,Z2699⟩⟩,⟨⟨Z406,(R Z4198 u90 90),Z406,Z406⟩,⟨Z1341,(R (R Z5381 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2141,(R (R (R Z6750 u24 24) u68 68) u88 88),Z2141,Z2141⟩,⟨(R u113 Z2946 113),(R Z7231 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z713,Z4658,Z713,Z713⟩,⟨Z1506,(R (R Z5731 u62 62) u126 126),Z1506,Z1506⟩,⟨Z2342,(R Z6871 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3166 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z915 u90 90),Z4864,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1798,(R (R Z5861 u62 62) u126 126),Z1798,Z1798⟩,⟨(R u49 Z2543 49),(R Z6994 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3488,(R (R Z7561 u24 24) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,Z7606,(R u65 Z22 65)⟩,⟨Z974,Z4899,Z974,Z974⟩,⟨Z1829,(R Z6015 u68 68),Z1829,Z1829⟩,⟨(R u49 Z2597 49),(R (R (R Z7039 u24 24) u74 74) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u38 Z262 38),Z3823,Z7774,(R u38 Z262 38)⟩,⟨(R Z1128 u88 88),(R (R Z5267 u62 62) u126 126),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u38 Z2032 38),Z6579,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z2775 u62 62),(R Z7162 u74 74),(R Z2775 u62 62),(R Z2775 u62 62)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4400 u90 90),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1396,(R (R Z5507 u62 62) u126 126),Z1396,Z1396⟩,⟨(R Z2183 u108 108),(R Z6785 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3014 u90 90) u126 126),Z7263,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4726 u62 62) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5778 u62 62) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2398 u102 102) u126 126),Z6906,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u63 Z3269 63),(R (R Z7511 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,Z7691,(R u1 Z40 1)⟩,⟨(R Z1020 u68 68),(R Z5105 u90 90),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z6131 u74 74),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2657,(R (R (R Z7084 u24 24) u74 74) u88 88),Z2657,Z2657⟩⟩,⟨⟨(R u15 Z305 15),Z3864,(R Z7822 u104 104),(R u15 Z305 15)⟩,⟨Z1259,Z5301,Z1259,Z1259⟩,⟨Z2048,(R (R Z6713 u68 68) u74 74),Z2048,Z2048⟩,⟨(R u127 Z2841 127),Z7185,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108),Z4476,(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108)⟩,⟨Z1438,(R Z5562 u90 90),Z1438,Z1438⟩,⟨(R Z2240 u108 108),(R (R (R Z6805 u24 24) u68 68) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),Z7292,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4782,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5824,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2479,(R (R Z6948 u24 24) u88 88),Z2479,Z2479⟩,⟨Z3320,(R (R Z7529 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z113,Z3701,(R Z7716 u104 104),Z113⟩,⟨Z1064,Z5179,Z1064,Z1064⟩,⟨(R u38 Z1928 38),(R (R Z6239 u24 24) u88 88),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2686,(R Z7105 u74 74),Z2686,Z2686⟩⟩,⟨⟨Z366,Z4030,(R Z7847 u108 108),Z366⟩,⟨Z1296,(R Z5336 u90 90),Z1296,Z1296⟩,⟨Z2119,(R (R Z6737 u68 68) u74 74),Z2119,Z2119⟩,⟨(R Z2906 u104 104),(R (R Z7212 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z688,Z4582,Z688,Z688⟩,⟨Z1490,(R (R Z5607 u62 62) u126 126),Z1490,Z1490⟩,⟨(R Z2268 u12 12),(R Z6845 u68 68),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3115,Z7350,Z3115,Z3115⟩⟩,⟨⟨Z875,(R Z4822 u90 90),Z875,Z875⟩,⟨(R Z1761 u102 102),Z5843,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2530 113),(R Z6975 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3759,Z7742,(R u1 Z201 1)⟩,⟨Z1096,(R (R Z5221 u62 62) u126 126),Z1096,Z1096⟩,⟨(R u38 Z1944 38),Z6455,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2707 49),(R Z7136 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4214,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,Z5401,Z1364,Z1364⟩,⟨Z2145,(R Z6754 u68 68),Z2145,Z2145⟩,⟨(R u113 Z2955 113),(R Z7241 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4670 u62 62) u126 126),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1514,Z5747,Z1514,Z1514⟩,⟨Z2347,(R Z6878 u68 68),Z2347,Z2347⟩,⟨(R u63 Z3238 63),(R (R Z7489 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z927,Z4877,Z927,Z927⟩,⟨Z1812,Z5866,Z1812,Z1812⟩,⟨(R u49 Z2547 49),Z7000,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,(R (R Z7565 u24 24) u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7626 u108 108),(R u65 Z27 65)⟩,⟨Z984,(R Z5059 u90 90),Z984,Z984⟩,⟨Z1833,Z6035,Z1833,Z1833⟩,⟨(R u113 Z2622 113),(R Z7045 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z281,Z3831,(R Z7779 u104 104),Z281⟩,⟨Z1167,Z5272,Z1167,Z1167⟩,⟨Z2036,(R Z6611 u108 108),Z2036,Z2036⟩,⟨(R Z2801 u126 126),(R (R Z7166 u74 74) u108 108),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4426,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1403,(R Z5529 u90 90),Z1403,Z1403⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R (R Z6793 u24 24) u68 68) u88 88),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3018,Z7270,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z754 79),Z4757,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1628 u24 24),(R (R Z5782 u62 62) u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6913,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,Z7695,(R u1 Z44 1)⟩,⟨Z1025,Z5127,Z1025,Z1025⟩,⟨(R u38 Z1879 38),(R (R Z6151 u74 74) u108 108),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2668,(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),Z2668,Z2668⟩⟩,⟨⟨(R u15 Z320 15),Z3880,(R (R Z7826 u104 104) u108 108),(R u15 Z320 15)⟩,⟨Z1280,Z5307,Z1280,Z1280⟩,⟨Z2083,(R Z6722 u68 68),Z2083,Z2083⟩,⟨(R u127 Z2850 127),(R Z7195 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4502,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1447,(R Z5568 u90 90),Z1447,Z1447⟩,⟨Z2245,(R (R Z6822 u68 68) u104 104),Z2245,Z2245⟩,⟨Z3086,(R (R Z7309 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z793 79),Z4791,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5828,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2503 u108 108),(R (R (R Z6952 u24 24) u88 88) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3327,(R (R (R Z7534 u24 24) u88 88) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3718,(R Z7726 u108 108),(R u65 Z129 65)⟩,⟨Z1074,(R (R Z5192 u62 62) u126 126),Z1074,Z1074⟩,⟨(R u38 Z1932 38),(R (R Z6363 u24 24) u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2691,(R (R Z7121 u74 74) u104 104),Z2691,Z2691⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4045 u62 62) u126 126),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1301,(R (R Z5362 u62 62) u126 126),Z1301,Z1301⟩,⟨Z2131,(R (R (R Z6741 u68 68) u74 74) u104 104),Z2131,Z2131⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7220 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z693,(R (R Z4587 u62 62) u126 126),Z693,Z693⟩,⟨Z1496,(R (R Z5662 u62 62) u126 126),Z1496,Z1496⟩,⟨Z2318,(R Z6852 u68 68),Z2318,Z2318⟩,⟨(R Z3122 u108 108),(R (R Z7401 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z888,(R (R Z4837 u62 62) u126 126),Z888,Z888⟩,⟨Z1770,Z5853,Z1770,Z1770⟩,⟨(R u113 Z2534 113),Z6983,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R (R (R Z7552 u24 24) u88 88) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3763,(R Z7752 u104 104),(R u65 Z226 65)⟩,⟨Z1109,(R Z5227 u90 90),Z1109,Z1109⟩,⟨Z2001,Z6511,Z2001,Z2001⟩,⟨(R u113 Z2732 113),(R Z7146 u74 74),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4238,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,Z5413,Z1371,Z1371⟩,⟨Z2149,(R (R Z6759 u68 68) u108 108),Z2149,Z2149⟩,⟨Z2965,Z7248,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z728 15),Z4682,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1534,Z5761,Z1534,Z1534⟩,⟨(R u38 Z2353 38),(R Z6884 u74 74),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3249 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z948,Z4883,Z948,Z948⟩,⟨Z1817,(R (R Z5872 u62 62) u126 126),Z1817,Z1817⟩,⟨(R u49 Z2551 49),Z7008,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,Z7570,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,Z7584,(R u1 Z8 1)⟩,⟨Z965,Z4890,Z965,Z965⟩,⟨Z1822,(R (R Z5960 u68 68) u74 74),Z1822,Z1822⟩,⟨(R u113 Z2572 113),(R Z7020 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3774,(R Z7759 u108 108),(R u65 Z238 65)⟩,⟨Z1120,(R (R (R Z5234 u62 62) u90 90) u126 126),Z1120,Z1120⟩,⟨Z2022,Z6539,Z2022,Z2022⟩,⟨(R u113 Z2744 113),(R (R Z7152 u74 74) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z481 u12 12),Z4266,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1388,(R (R (R Z5430 u62 62) u90 90) u126 126),Z1388,Z1388⟩,⟨Z2154,(R Z6767 u68 68),Z2154,Z2154⟩,⟨Z2989,Z7253,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z743 79),Z4696,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1552 u90 90) u126 126),Z5770,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u38 Z2366 38),(R Z6898 u74 74),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3256 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3618,Z7652,(R u65 Z32 65)⟩,⟨Z998,(R (R Z5072 u62 62) u126 126),Z998,Z998⟩,⟨Z1838,Z6071,Z1838,Z1838⟩,⟨(R u113 Z2634 113),(R Z7052 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3848,Z7795,(R Z295 u102 102)⟩,⟨(R Z1179 u88 88),Z5288,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2041 38),Z6663,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2806,(R Z7172 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z556 79),Z4454,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1425,(R Z5543 u90 90),Z1425,Z1425⟩,⟨Z2229,(R (R (R Z6798 u24 24) u68 68) u88 88),Z2229,Z2229⟩,⟨(R u127 Z3049 127),Z7282,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4768,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1645,(R (R Z5787 u62 62) u126 126),Z1645,Z1645⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6925 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3298 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3683,(R Z7705 u104 104),(R (R Z87 u68 68) u74 74)⟩,⟨Z1051,(R (R Z5147 u62 62) u126 126),Z1051,Z1051⟩,⟨(R Z1919 u102 102),(R (R Z6179 u24 24) u88 88),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2678,(R (R (R Z7093 u24 24) u74 74) u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u79 Z341 79),Z3982,(R Z7836 u108 108),(R u79 Z341 79)⟩,⟨Z1287,(R Z5327 u90 90),Z1287,Z1287⟩,⟨Z2108,(R Z6730 u68 68),Z2108,Z2108⟩,⟨(R Z2881 u24 24),(R (R Z7205 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4552 u62 62) u126 126),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1471,(R Z5577 u90 90),Z1471,Z1471⟩,⟨Z2254,(R (R Z6834 u68 68) u108 108),Z2254,Z2254⟩,⟨Z3096,(R (R Z7314 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4812 u62 62) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1736,(R (R Z5834 u62 62) u126 126),Z1736,Z1736⟩,⟨(R u49 Z2515 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,(R (R (R Z7541 u24 24) u88 88) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3732,Z7733,(R Z163 u12 12)⟩,⟨Z1083,Z5200,Z1083,Z1083⟩,⟨(R u38 Z1937 38),(R (R Z6379 u24 24) u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2696,(R Z7128 u74 74),Z2696,Z2696⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4186 u62 62) u126 126),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1306,Z5376,Z1306,Z1306⟩,⟨Z2138,(R (R Z6747 u68 68) u74 74),Z2138,Z2138⟩,⟨(R u49 Z2932 49),Z7226,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z707,(R (R Z4646 u62 62) u126 126),Z707,Z707⟩,⟨Z1502,(R (R Z5707 u62 62) u126 126),Z1502,Z1502⟩,⟨Z2330,(R (R Z6866 u68 68) u104 104),Z2330,Z2330⟩,⟨(R u127 Z3163 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z912 u90 90),Z4860,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1789,Z5858,Z1789,Z1789⟩,⟨(R u113 Z2540 113),Z6991,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3462,(R (R (R Z7558 u24 24) u88 88) u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3561,Z7591,(R u65 Z19 65)⟩,⟨Z970,Z4895,Z970,Z970⟩,⟨Z1826,(R Z5995 u68 68),Z1826,Z1826⟩,⟨(R u113 Z2576 113),Z7031,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z249,Z3799,Z7765,Z249⟩,⟨(R Z1124 u88 88),Z5248,(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R Z2028 u104 104),Z6559,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u38 Z2756 38),(R (R Z7157 u74 74) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4366 u62 62) u126 126),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1393,(R (R Z5493 u62 62) u126 126),Z1393,Z1393⟩,⟨Z2168,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2168,Z2168⟩,⟨Z3005,Z7257,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z747 79),Z4716,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5775,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2387,(R (R Z6903 u24 24) u88 88),Z2387,Z2387⟩,⟨(R u127 Z3261 127),(R (R (R Z7507 u24 24) u88 88) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,Z7688,(R u1 Z37 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R (R Z5087 u62 62) u126 126),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z6091,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2647,(R Z7080 u74 74),Z2647,Z2647⟩⟩,⟨⟨(R Z299 u102 102),Z3860,Z7806,(R Z299 u102 102)⟩,⟨Z1236,Z5296,Z1236,Z1236⟩,⟨(R u38 Z2045 38),(R Z6683 u108 108),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2834 127),Z7177,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R Z4466 u62 62) u126 126),(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1429,(R Z5548 u90 90),Z1429,Z1429⟩,⟨(R Z2236 u108 108),(R (R (R Z6802 u24 24) u68 68) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),Z7288,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4778,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1657 u88 88),Z5821,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2465,Z6945,Z2465,Z2465⟩,⟨Z3317,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R (R Z7713 u104 104) u108 108),(R u1 Z91 1)⟩,⟨Z1058,Z5173,Z1058,Z1058⟩,⟨(R u38 Z1925 38),(R Z6215 u108 108),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2683,(R Z7101 u74 74),Z2683,Z2683⟩⟩,⟨⟨Z349,Z4018,(R Z7844 u108 108),Z349⟩,⟨Z1293,(R Z5332 u90 90),Z1293,Z1293⟩,⟨Z2113,(R (R (R (R Z6734 u24 24) u68 68) u74 74) u88 88),Z2113,Z2113⟩,⟨(R Z2885 u24 24),(R (R Z7209 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z660 79),Z4572,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1481,(R (R (R Z5585 u62 62) u90 90) u126 126),Z1481,Z1481⟩,⟨(R Z2264 u12 12),(R Z6839 u68 68),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3108,(R (R Z7318 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4819 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1758,Z5839,Z1758,Z1758⟩,⟨(R u113 Z2527 113),Z6965,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R (R Z7545 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3741,Z7739,(R Z167 u12 12)⟩,⟨Z1093,(R (R Z5207 u62 62) u126 126),Z1093,Z1093⟩,⟨(R u38 Z1941 38),(R (R Z6395 u24 24) u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2700,(R Z7133 u74 74),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z414 1),Z4202,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5393,Z1343,Z1343⟩,⟨Z2142,(R Z6751 u68 68),Z2142,Z2142⟩,⟨(R u113 Z2947 113),Z7235,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z717,Z4660,Z717,Z717⟩,⟨Z1508,(R (R Z5737 u62 62) u126 126),Z1508,Z1508⟩,⟨Z2343,(R (R Z6874 u68 68) u108 108),Z2343,Z2343⟩,⟨(R Z3175 u126 126),Z7440,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z917,Z4865,Z917,Z917⟩,⟨Z1799,Z5863,Z1799,Z1799⟩,⟨(R u49 Z2544 49),Z6995,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,(R (R Z7562 u24 24) u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7614 u104 104),(R u65 Z23 65)⟩,⟨Z978,(R (R Z4900 u62 62) u126 126),Z978,Z978⟩,⟨Z1830,(R Z6019 u68 68),Z1830,Z1830⟩,⟨(R u49 Z2598 49),(R Z7040 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u38 Z263 38),Z3826,Z7775,(R u38 Z263 38)⟩,⟨Z1129,Z5269,Z1129,Z1129⟩,⟨(R u38 Z2033 38),(R Z6583 u108 108),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2783,(R (R Z7163 u74 74) u108 108),Z2783,Z2783⟩⟩,⟨⟨(R u15 Z531 15),(R Z4408 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1398,(R (R (R Z5520 u62 62) u90 90) u126 126),Z1398,Z1398⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6789 u68 68),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R Z3015 u90 90),Z7266,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4730 u62 62) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5779,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2399 u102 102) u126 126),Z6908,(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u63 Z3270 63),(R (R Z7512 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R Z7692 u108 108),(R u1 Z41 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z5111 u90 90),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1871,(R Z6135 u74 74),Z1871,Z1871⟩,⟨Z2664,(R (R (R Z7085 u24 24) u74 74) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u15 Z308 15),Z3866,(R (R Z7823 u104 104) u108 108),(R u15 Z308 15)⟩,⟨Z1260,(R (R Z5302 u62 62) u126 126),Z1260,Z1260⟩,⟨Z2049,(R Z6714 u68 68),Z2049,Z2049⟩,⟨(R u127 Z2846 127),Z7186,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4482,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u76 Z1439 76),(R Z5563 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2241,(R Z6807 u68 68),Z2241,Z2241⟩,⟨Z3068,(R (R Z7293 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4783 u62 62) u126 126),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5825,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2496,(R (R Z6949 u24 24) u88 88),Z2496,Z2496⟩,⟨Z3324,(R (R Z7530 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R Z7717 u104 104),(R u65 Z126 65)⟩,⟨Z1070,Z5183,Z1070,Z1070⟩,⟨(R u38 Z1929 38),Z6255,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2687,(R Z7106 u74 74),Z2687,Z2687⟩⟩,⟨⟨Z375,Z4034,Z7852,Z375⟩,⟨Z1297,(R (R (R Z5339 u62 62) u90 90) u126 126),Z1297,Z1297⟩,⟨Z2121,(R (R Z6738 u68 68) u74 74),Z2121,Z2121⟩,⟨(R Z2907 u88 88),(R (R Z7213 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z689,Z4584,Z689,Z689⟩,⟨Z1492,(R (R Z5616 u62 62) u126 126),Z1492,Z1492⟩,⟨Z2295,(R (R Z6849 u68 68) u104 104),Z2295,Z2295⟩,⟨(R Z3118 u108 108),(R Z7380 u104 104),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z885,(R Z4823 u90 90),Z885,Z885⟩,⟨Z1762,Z5848,Z1762,Z1762⟩,⟨(R u113 Z2531 113),Z6976,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3413,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3760,Z7746,(R u1 Z213 1)⟩,⟨(R Z1102 u24 24),(R Z5222 u90 90),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z1977,(R Z6475 u108 108),Z1977,Z1977⟩,⟨(R u49 Z2719 49),(R Z7137 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4216,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,Z5404,Z1366,Z1366⟩,⟨Z2146,(R Z6755 u68 68),Z2146,Z2146⟩,⟨(R u113 Z2956 113),(R Z7243 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4672 u62 62) u126 126),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1517,(R (R Z5749 u62 62) u126 126),Z1517,Z1517⟩,⟨Z2348,(R Z6881 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R (R Z7490 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z935,Z4878,Z935,Z935⟩,⟨Z1813,(R (R Z5867 u62 62) u126 126),Z1813,Z1813⟩,⟨(R u49 Z2548 49),Z7001,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,(R (R Z7566 u24 24) u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,Z7631,(R u65 Z28 65)⟩,⟨Z985,Z5063,Z985,Z985⟩,⟨Z1834,(R (R Z6045 u24 24) u88 88),Z1834,Z1834⟩,⟨(R u113 Z2623 113),(R (R Z7046 u74 74) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z285,Z3832,(R Z7782 u108 108),Z285⟩,⟨Z1168,Z5273,Z1168,Z1168⟩,⟨Z2037,Z6619,Z2037,Z2037⟩,⟨(R Z2802 u102 102),(R Z7168 u74 74),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4430,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1405,(R (R (R Z5531 u62 62) u90 90) u126 126),Z1405,Z1405⟩,⟨Z2189,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R (R Z7273 u104 104) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4758,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1629,Z5783,Z1629,Z1629⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6915,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7516 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,Z7696,(R u1 Z45 1)⟩,⟨Z1045,Z5135,Z1045,Z1045⟩,⟨Z1897,(R Z6155 u74 74),Z1897,Z1897⟩,⟨Z2670,(R (R (R Z7089 u24 24) u74 74) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u79 Z331 79),Z3881,(R Z7828 u104 104),(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),Z5308,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2084,(R Z6723 u68 68),Z2084,Z2084⟩,⟨(R u127 Z2852 127),Z7198,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4510 u62 62) u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1452,(R Z5569 u90 90),Z1452,Z1452⟩,⟨Z2247,(R Z6826 u68 68),Z2247,Z2247⟩,⟨Z3087,(R (R Z7310 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z794 79),Z4795,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5829,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2504 u104 104),(R (R Z6953 u24 24) u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3328,(R (R Z7536 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,Z7727,(R u65 Z130 65)⟩,⟨Z1075,(R Z5194 u90 90),Z1075,Z1075⟩,⟨(R u38 Z1933 38),(R (R Z6371 u24 24) u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2692,(R (R Z7123 u74 74) u108 108),Z2692,Z2692⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4046 u62 62) u126 126),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1302,Z5363,Z1302,Z1302⟩,⟨Z2133,(R (R (R Z6743 u68 68) u74 74) u108 108),Z2133,Z2133⟩,⟨(R (R Z2911 u88 88) u104 104),Z7221,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z694,(R (R Z4588 u62 62) u126 126),Z694,Z694⟩,⟨Z1497,(R (R Z5671 u62 62) u126 126),Z1497,Z1497⟩,⟨Z2319,(R Z6853 u68 68),Z2319,Z2319⟩,⟨(R Z3123 u108 108),(R (R Z7402 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z889,(R (R Z4848 u62 62) u126 126),Z889,Z889⟩,⟨Z1785,Z5854,Z1785,Z1785⟩,⟨(R u113 Z2535 113),(R Z6985 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3452,(R (R Z7554 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3765,(R Z7754 u108 108),(R u65 Z227 65)⟩,⟨Z1110,(R Z5228 u90 90),Z1110,Z1110⟩,⟨Z2002,(R Z6515 u108 108),Z2002,Z2002⟩,⟨(R u113 Z2733 113),(R (R Z7147 u74 74) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z455 u74 74),Z4242,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1375,(R (R Z5416 u62 62) u126 126),Z1375,Z1375⟩,⟨Z2150,(R Z6760 u68 68),Z2150,Z2150⟩,⟨Z2980,Z7249,Z2980,Z2980⟩⟩,⟨⟨(R u15 Z732 15),Z4686,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1540,Z5763,Z1540,Z1540⟩,⟨(R u38 Z2357 38),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3250 127),(R (R (R Z7496 u24 24) u88 88) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z950,Z4885,Z950,Z950⟩,⟨Z1818,Z5915,Z1818,Z1818⟩,⟨(R u113 Z2568 113),(R Z7009 u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3521,Z7572,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3553,Z7586,(R u1 Z9 1)⟩,⟨Z966,Z4892,Z966,Z966⟩,⟨Z1823,(R Z5963 u68 68),Z1823,Z1823⟩,⟨(R u113 Z2573 113),(R Z7021 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R Z7760 u108 108),(R u65 Z239 65)⟩,⟨Z1121,Z5236,Z1121,Z1121⟩,⟨(R Z2024 u104 104),Z6547,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2745 113),(R (R (R Z7153 u74 74) u104 104) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z482 u12 12),Z4282,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1389,(R (R Z5463 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2155,(R Z6768 u68 68),Z2155,Z2155⟩,⟨(R Z2990 u62 62),Z7254,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4706 u62 62) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5771,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2375,(R Z6900 u74 74),Z2375,Z2375⟩,⟨(R u127 Z3257 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,Z7661,(R u65 Z34 65)⟩,⟨Z1000,(R Z5074 u90 90),Z1000,Z1000⟩,⟨Z1839,Z6079,Z1839,Z1839⟩,⟨(R u113 Z2635 113),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3849,(R (R Z7798 u104 104) u108 108),(R Z296 u102 102)⟩,⟨(R Z1180 u88 88),(R (R Z5291 u62 62) u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2042 38),Z6667,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u63 Z2814 63),Z7173,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4456,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u76 Z1426 76),(R Z5544 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2230,(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),Z2230,Z2230⟩,⟨(R u127 Z3050 127),(R Z7284 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4770 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1653 u88 88),(R (R Z5788 u62 62) u126 126),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6931,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3299 127),(R (R Z7521 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z88,Z3684,Z7706,Z88⟩,⟨Z1052,Z5150,Z1052,Z1052⟩,⟨(R Z1920 u102 102),Z6195,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2679,(R (R (R Z7094 u24 24) u74 74) u88 88),Z2679,Z2679⟩⟩,⟨⟨(R u79 Z343 79),Z3998,Z7839,(R u79 Z343 79)⟩,⟨Z1290,(R Z5328 u90 90),Z1290,Z1290⟩,⟨Z2109,(R (R Z6731 u68 68) u74 74),Z2109,Z2109⟩,⟨(R Z2882 u24 24),(R (R Z7206 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z657 79),Z4561,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,(R (R (R Z5580 u62 62) u90 90) u126 126),Z1478,Z1478⟩,⟨Z2256,(R Z6835 u68 68),Z2256,Z2256⟩,⟨Z3099,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4814 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1752,Z5835,Z1752,Z1752⟩,⟨(R u49 Z2524 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R (R Z7542 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z164,Z3733,(R Z7734 u104 104),Z164⟩,⟨Z1084,Z5202,Z1084,Z1084⟩,⟨(R u38 Z1938 38),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2697,(R Z7129 u74 74),Z2697,Z2697⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R (R Z4188 u62 62) u126 126),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1307,Z5378,Z1307,Z1307⟩,⟨Z2139,(R Z6748 u68 68),Z2139,Z2139⟩,⟨(R u113 Z2940 113),Z7227,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z711,Z4652,Z711,Z711⟩,⟨Z1503,Z5710,Z1503,Z1503⟩,⟨Z2338,(R (R Z6868 u68 68) u104 104),Z2338,Z2338⟩,⟨(R u127 Z3164 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z913,Z4861,Z913,Z913⟩,⟨Z1796,(R (R Z5859 u62 62) u126 126),Z1796,Z1796⟩,⟨Z2541,Z6992,Z2541,Z2541⟩,⟨Z3464,(R (R (R Z7559 u24 24) u88 88) u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,Z7597,(R u65 Z20 65)⟩,⟨Z972,(R (R Z4897 u62 62) u126 126),Z972,Z972⟩,⟨Z1827,(R Z6007 u68 68),Z1827,Z1827⟩,⟨(R u113 Z2577 113),Z7035,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3800,Z7766,(R u38 Z256 38)⟩,⟨(R Z1125 u88 88),Z5258,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2029,Z6563,Z2029,Z2029⟩,⟨(R u38 Z2765 38),(R (R Z7158 u74 74) u108 108),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨Z512,(R Z4378 u90 90),Z512,Z512⟩,⟨Z1394,Z5495,Z1394,Z1394⟩,⟨Z2170,(R Z6780 u68 68),Z2170,Z2170⟩,⟨(R Z3012 u126 126),(R Z7260 u108 108),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4718 u62 62) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5776,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2395 u102 102) u126 126),Z6904,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3263 127),(R (R Z7509 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,Z7689,(R u1 Z38 1)⟩,⟨(R Z1018 u88 88),(R Z5103 u90 90),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6095,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2655,(R (R (R Z7082 u24 24) u74 74) u88 88),Z2655,Z2655⟩⟩,⟨⟨Z300,Z3861,(R Z7808 u108 108),Z300⟩,⟨Z1238,(R (R Z5297 u62 62) u126 126),Z1238,Z1238⟩,⟨(R u38 Z2046 38),Z6691,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2837 127),Z7180,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108),(R (R Z4468 u62 62) u126 126),(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108)⟩,⟨(R u76 Z1430 76),(R (R (R Z5550 u62 62) u90 90) u126 126),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2237 u108 108),(R (R (R Z6803 u24 24) u68 68) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),Z7290,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4780,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1659,(R (R Z5822 u62 62) u126 126),Z1659,Z1659⟩,⟨Z2477,(R (R Z6946 u24 24) u88 88),Z2477,Z2477⟩,⟨Z3318,(R (R Z7527 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3697,(R Z7714 u104 104),(R u1 Z92 1)⟩,⟨Z1059,Z5174,Z1059,Z1059⟩,⟨(R u38 Z1926 38),Z6219,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2684,(R (R Z7102 u74 74) u108 108),Z2684,Z2684⟩⟩,⟨⟨Z353,Z4024,(R Z7845 u108 108),Z353⟩,⟨Z1294,(R Z5333 u90 90),Z1294,Z1294⟩,⟨Z2115,(R (R Z6735 u68 68) u74 74),Z2115,Z2115⟩,⟨Z2886,(R (R (R Z7210 u24 24) u88 88) u108 108),Z2886,Z2886⟩⟩,⟨⟨Z671,Z4574,Z671,Z671⟩,⟨Z1482,(R (R (R Z5586 u62 62) u90 90) u126 126),Z1482,Z1482⟩,⟨(R Z2265 u12 12),(R (R Z6841 u68 68) u104 104),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3110,(R (R Z7319 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4820 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1759 u102 102),Z5841,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2528 113),Z6970,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z194,Z3756,Z7740,Z194⟩,⟨Z1094,(R Z5208 u90 90),Z1094,Z1094⟩,⟨(R u38 Z1942 38),(R (R Z6399 u24 24) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2705 49),(R Z7134 u74 74),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4206,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z5397,Z1355,Z1355⟩,⟨Z2143,(R Z6752 u68 68),Z2143,Z2143⟩,⟨(R u113 Z2952 113),Z7236,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z718 u74 74),Z4664,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1511,(R (R Z5742 u62 62) u126 126),Z1511,Z1511⟩,⟨Z2344,(R (R Z6875 u68 68) u108 108),Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R Z7470 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z922,(R (R Z4867 u62 62) u126 126),Z922,Z922⟩,⟨Z1800,Z5864,Z1800,Z1800⟩,⟨(R u49 Z2545 49),(R Z6996 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3493,(R (R Z7563 u24 24) u88 88),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R Z7617 u104 104),(R u65 Z24 65)⟩,⟨Z979,(R (R Z4902 u62 62) u126 126),Z979,Z979⟩,⟨Z1831,(R Z6023 u68 68),Z1831,Z1831⟩,⟨(R u49 Z2610 49),(R Z7043 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u38 Z267 38),Z3829,(R (R Z7777 u104 104) u108 108),(R u38 Z267 38)⟩,⟨(R Z1153 u24 24),Z5270,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u38 Z2034 38),Z6587,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2792,(R (R Z7164 u74 74) u108 108),Z2792,Z2792⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R (R Z4418 u62 62) u90 90) u126 126),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1399,(R Z5521 u90 90),Z1399,Z1399⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6790 u68 68),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z7267 u108 108),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4732 u62 62) u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1606,Z5780,Z1606,Z1606⟩,⟨(R (R Z2400 u102 102) u126 126),Z6911,(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u63 Z3271 63),(R (R Z7513 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7693,(R u1 Z42 1)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z5112 u90 90),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨(R u38 Z1873 38),(R Z6139 u74 74),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2665,(R (R (R Z7086 u24 24) u74 74) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u15 Z309 15),Z3868,(R (R Z7824 u104 104) u108 108),(R u15 Z309 15)⟩,⟨Z1273,Z5303,Z1273,Z1273⟩,⟨Z2050,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2050,Z2050⟩,⟨(R u127 Z2847 127),(R (R Z7188 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4498,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u76 Z1440 76),(R (R (R Z5565 u62 62) u90 90) u126 126),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2243,(R Z6816 u68 68),Z2243,Z2243⟩,⟨Z3071,(R (R Z7307 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4785 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5826,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6950 u24 24) u88 88),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3325,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,Z7722,(R u65 Z127 65)⟩,⟨Z1071,(R (R Z5186 u62 62) u126 126),Z1071,Z1071⟩,⟨(R u38 Z1930 38),Z6287,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2689,(R Z7116 u74 74),Z2689,Z2689⟩⟩,⟨⟨(R Z376 u24 24),Z4038,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1298,Z5341,Z1298,Z1298⟩,⟨Z2128,(R (R Z6739 u68 68) u74 74),Z2128,Z2128⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7214 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z690,(R (R Z4585 u62 62) u126 126),Z690,Z690⟩,⟨Z1494,Z5639,Z1494,Z1494⟩,⟨Z2300,(R Z6850 u68 68),Z2300,Z2300⟩,⟨(R Z3120 u108 108),Z7397,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z886,(R (R (R Z4825 u62 62) u90 90) u126 126),Z886,Z886⟩,⟨(R Z1763 u102 102),(R (R Z5849 u62 62) u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2532 113),Z6981,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3417,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3761,(R (R Z7749 u104 104) u108 108),(R u65 Z221 65)⟩,⟨Z1107,(R Z5224 u90 90),Z1107,Z1107⟩,⟨Z1978,Z6483,Z1978,Z1978⟩,⟨(R u113 Z2727 113),(R Z7142 u74 74),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4228,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,Z5406,Z1369,Z1369⟩,⟨Z2147,(R Z6756 u68 68),Z2147,Z2147⟩,⟨(R u113 Z2958 113),Z7244,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z723 u74 74),Z4678,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1528,(R (R Z5751 u62 62) u126 126),Z1528,Z1528⟩,⟨(R u38 Z2350 38),(R Z6882 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3247 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z936,Z4879,Z936,Z936⟩,⟨Z1814,Z5869,Z1814,Z1814⟩,⟨(R u49 Z2549 49),Z7006,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3506,Z7568,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3615,Z7632,(R u65 Z29 65)⟩,⟨Z986,Z5067,Z986,Z986⟩,⟨Z1835,Z6051,Z1835,Z1835⟩,⟨(R u113 Z2624 113),(R (R Z7048 u74 74) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z287,Z3842,Z7784,Z287⟩,⟨Z1171,Z5274,Z1171,Z1171⟩,⟨Z2038,Z6623,Z2038,Z2038⟩,⟨(R (R Z2803 u102 102) u126 126),(R Z7169 u74 74),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z550 79),Z4432,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1407,(R Z5532 u90 90),Z1407,Z1407⟩,⟨Z2191,(R (R (R Z6795 u24 24) u68 68) u88 88),Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R Z7274 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4764,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1630 u24 24),Z5784,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6916,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3295 127),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,Z7697,(R u65 Z67 65)⟩,⟨Z1046,(R (R Z5137 u62 62) u126 126),Z1046,Z1046⟩,⟨Z1911,(R Z6159 u74 74),Z1911,Z1911⟩,⟨Z2671,(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),Z2671,Z2671⟩⟩,⟨⟨(R u79 Z334 79),Z3885,(R Z7829 u104 104),(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),(R (R Z5309 u62 62) u126 126),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2104,(R Z6727 u68 68),Z2104,Z2104⟩,⟨Z2855,(R (R Z7202 u24 24) u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z646 79),Z4538,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1464,(R (R (R Z5571 u62 62) u90 90) u126 126),Z1464,Z1464⟩,⟨Z2248,(R Z6829 u68 68),Z2248,Z2248⟩,⟨Z3091,(R (R Z7311 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨Z811,Z4796,Z811,Z811⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5830,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R (R Z6954 u24 24) u88 88) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3342,(R (R Z7537 u24 24) u88 88),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3725,Z7728,(R Z139 u68 68)⟩,⟨Z1076,Z5195,Z1076,Z1076⟩,⟨(R u38 Z1934 38),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2693,(R Z7124 u74 74),Z2693,Z2693⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4122,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1303,Z5371,Z1303,Z1303⟩,⟨Z2134,(R (R Z6744 u68 68) u74 74),Z2134,Z2134⟩,⟨(R u49 Z2917 49),(R Z7222 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z695,Z4630,Z695,Z695⟩,⟨Z1499,(R (R Z5686 u62 62) u126 126),Z1499,Z1499⟩,⟨Z2326,(R Z6854 u68 68),Z2326,Z2326⟩,⟨(R u63 Z3137 63),(R (R Z7403 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z902,Z4855,Z902,Z902⟩,⟨Z1786,Z5855,Z1786,Z1786⟩,⟨(R u113 Z2536 113),Z6986,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3455,(R (R Z7555 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3769,Z7755,(R u65 Z232 65)⟩,⟨Z1111,(R Z5229 u90 90),Z1111,Z1111⟩,⟨Z2015,Z6518,Z2015,Z2015⟩,⟨(R u113 Z2738 113),(R Z7148 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z476,Z4246,Z476,Z476⟩,⟨Z1376,(R (R Z5417 u62 62) u126 126),Z1376,Z1376⟩,⟨Z2151,(R Z6761 u68 68),Z2151,Z2151⟩,⟨Z2981,(R Z7250 u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z735 15),Z4688,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1548 u90 90) u126 126),Z5764,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u38 Z2359 38),(R Z6892 u74 74),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3252 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z960,Z4887,Z960,Z960⟩,⟨Z1819,Z5947,Z1819,Z1819⟩,⟨(R u113 Z2569 113),Z7010,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3524,Z7578,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30277 ok30277)
