import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s37682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 1099000918718709842) (lf 57349)) (node (lf 516123) (lf 15033720876) (lf 7969840207837843128358) (lf 516123)) (node (lf 2105533) (lf 7527172387765978988572) (lf 2105533) (lf 2105533)) (node (lf 123709890977997) (lf 1008926176989364300) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 79790579942186610048679940) (lf 3457327) (lf 6051198665889813790732) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 1117005970372755534) (lf 990893079265935416) (lf 31338833174537)) (node (lf 119310502109321) (lf 1116994970222805032) (lf 119310502109321) (lf 119310502109321)) (node (lf 16711999689) (lf 1004411577682149384) (lf 16711999689) (lf 16711999689))) (node (node (lf 1187857) (lf 3408215) (lf 738671708118220820) (lf 1187857)) (node (lf 1482805) (lf 8043708236831480463376) (lf 1482805) (lf 1482805)) (node (lf 62127843434573) (lf 981896874993221676) (lf 62127843434573) (lf 62127843434573)) (node (lf 112434528969722038816768052) (lf 1004406082002976804) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 48929945329673) (lf 107212048302096) (lf 747687703466000420) (lf 48929945329673)) (node (lf 31339772813353) (lf 981894675969933336) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116066455) (lf 123157382823988) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329235005) (lf 1004423675531460664) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597575) (lf 3178773) (lf 6936642379230459625480) (lf 1597575)) (node (lf 1826959) (lf 95668451278894) (lf 7969822195638356869162) (lf 1826959)) (node (lf 97926681079912863791333380) (lf 963856087936303132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 981897975981359182) (lf 1826911) (lf 1826911))) (node (node (lf 5033271307) (lf 3391803) (lf 9002749775282748817420) (lf 5033271307)) (node (lf 837765199679471754) (lf 15033720944) (lf 8117540273311982485564) (lf 837765199679471754)) (node (lf 129207314784459) (lf 117653516222504) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772246187) (lf 1004400582834143244) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 3514795) (lf 7231925398996240449556) (lf 1204243)) (node (lf 64325255864341) (lf 810733698323546136) (lf 64325255864341) (lf 64325255864341)) (node (lf 102158438020455122562727954) (lf 119854284357676) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 1004406082137194534) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361547) (lf 117658683621400) (lf 801730898994544676) (lf 10537361547)) (node (lf 1531963) (lf 136347495596056) (lf 1531963) (lf 1531963)) (node (lf 66526426767385) (lf 9150503897146556252218) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980549853) (lf 1004411581708681284) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 747672310303211528) (lf 4630683653)) (node (lf 1368227) (lf 123157517459510) (lf 9002839868166017318962) (lf 1368227)) (node (lf 118211393167559) (lf 102258474057768) (lf 118211393167559) (lf 118211393167559)) (node (lf 876645) (lf 136354475212884) (lf 876645) (lf 876645))) (node (node (lf 42333143965709) (lf 3260743) (lf 7231952416195958210572) (lf 42333143965709)) (node (lf 11142328850567594852366) (lf 1008892088101863440) (lf 9002983993249698086980) (lf 11142328850567594852366)) (node (lf 51132458688525) (lf 136347495825448) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040714415) (lf 1098955282677751820) (lf 16040714415) (lf 16040714415))) (node (node (lf 46730922074131) (lf 3342709) (lf 7453331363877431509012) (lf 46730922074131)) (node (lf 134702859493557) (lf 136347495235608) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327672045651) (lf 95665028497454) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872496543863466033208) (lf 93464864358442) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 85835946946058649289785356) (lf 927848736091652124) (lf 8117414159328276348964) (lf 85835946946058649289785356)) (node (lf 846779546229620890) (lf 918820090991149084) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 51133398278219) (lf 1008919579651063880) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 108858027147334) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4765048839) (lf 3375401) (lf 8117396129536604045320) (lf 4765048839)) (node (lf 1368103) (lf 1117002669690388552) (lf 9002857885863061717048) (lf 1368103)) (node (lf 48933703852103) (lf 837768490630152232) (lf 48933703852103) (lf 48933703852103)) (node (lf 1597603) (lf 1117012562409291866) (lf 1597603) (lf 1597603))) (node (node (lf 918820095555379338) (lf 3539279) (lf 8117450174931155845132) (lf 918820095555379338)) (node (lf 92487031319406406334308386) (lf 7600869285471334072336) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14832738445) (lf 98963563118636) (lf 14832738445) (lf 14832738445)) (node (lf 16443662515) (lf 909808494965243924) (lf 16443662515) (lf 16443662515))) (node (node (lf 98966046916740) (lf 3506557) (lf 7969903248337021779988) (lf 98966046916740)) (node (lf 93696104730989123407855654) (lf 900818886352863256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400518164) (lf 1008918478797242420) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445854497302812229816) (lf 1004418177570586674) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121508719763613) (lf 102265520603176) (lf 1098968476817162276) (lf 121508719763613)) (node (lf 12685107381) (lf 123155771654172) (lf 12685107381) (lf 12685107381)) (node (lf 1810525) (lf 1117015866312949832) (lf 1810525) (lf 1810525)) (node (lf 17249050849) (lf 1004423676739420234) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 90119) (lf 3326217) (lf 1099000919121363032) (lf 90119)) (node (lf 516111) (lf 810743601377476654) (lf 9002893904764476096550) (lf 516111)) (node (lf 565315) (lf 8043681221830785957916) (lf 565315) (lf 565315)) (node (lf 121510733389981) (lf 1117015866581385292) (lf 121510733389981) (lf 121510733389981))) (node (node (lf 79791760605869320014209030) (lf 3277107) (lf 666609716033650700) (lf 79791760605869320014209030)) (node (lf 1333088032240467976) (lf 15033720916) (lf 9002983986652628320312) (lf 1333088032240467976)) (node (lf 1663051) (lf 123158724673576) (lf 1663051) (lf 1663051)) (node (lf 16644882632) (lf 1004418174752014344) (lf 16644882632) (lf 16644882632))) (node (node (lf 82209907356971112272592904) (lf 3211609) (lf 6936723450620822208532) (lf 82209907356971112272592904)) (node (lf 64325255864371) (lf 123154966675472) (lf 64325255864371) (lf 64325255864371)) (node (lf 62127843434513) (lf 123159127375916) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905641320629) (lf 1004413778584485924) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 84626873552489231146975240) (lf 10939105304) (lf 6936741473815424745508) (lf 84626873552489231146975240)) (node (lf 66524279136281) (lf 963882476215304216) (lf 66524279136281) (lf 66524279136281)) (node (lf 9076798002144061472918) (lf 9298276004821570879540) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 14020102025499227422780) (lf 891816086688284732) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1335443) (lf 3326229) (lf 9002677715489687502856) (lf 1335443)) (node (lf 2214797329) (lf 878301994975412276) (lf 8117414162626811232298) (lf 2214797329)) (node (lf 112163609419970) (lf 8043744272225569259548) (lf 112163609419970) (lf 112163609419970)) (node (lf 1843423) (lf 1117015866715603022) (lf 1843423) (lf 1843423))) (node (node (lf 10403029131) (lf 3522875) (lf 6789167508031340363788) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 138553498820732) (lf 7969885260326791331908) (lf 8633913991695749628042)) (node (lf 129207314768011) (lf 136347495596072) (lf 129207314768011) (lf 129207314768011)) (node (lf 1917132) (lf 882782499154460684) (lf 1917132) (lf 1917132))) (node (node (lf 10134659219) (lf 3285391) (lf 9002812830075578630164) (lf 10134659219)) (node (lf 64324987297813) (lf 123155771523096) (lf 64324987297813) (lf 64324987297813)) (node (lf 133605092909203) (lf 138553498501164) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 91265841102886) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111123) (lf 136352529055768) (lf 6936804524210208047140) (lf 14698111123)) (node (lf 94902964506261946789871642) (lf 117655261069336) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 103972048106303450790821912) (lf 1135009369000935482) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9445872513900345000124) (lf 107758515519556) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074084997) (lf 3490079) (lf 6936741458422261956616) (lf 11074084997)) (node (lf 29140078370853) (lf 1135014320695902262) (lf 882803388868755506) (lf 29140078370853)) (node (lf 118210990497927) (lf 5637505064) (lf 118210990497927) (lf 118210990497927)) (node (lf 942183) (lf 1008926177660452950) (lf 942183) (lf 942183))) (node (node (lf 81000834017446539126980612) (lf 3424585) (lf 8117396131735627300876) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 79170474672144) (lf 8117540278809540624454) (lf 16040452267)) (node (lf 51132458639373) (lf 819750793317302316) (lf 51132458639373) (lf 51132458639373)) (node (lf 202317723713616) (lf 1004393986301149204) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 46732801155093) (lf 3424633) (lf 8117414150532183326740) (lf 46732801155093)) (node (lf 103915996881045) (lf 109955994976280) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158293) (lf 1008923975952810030) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554777) (lf 1004421475568648234) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127663780156267462668) (lf 123158389817372) (lf 882795692287361060) (lf 85837127663780156267462668)) (node (lf 1126002723126591642) (lf 1116978477548240924) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 121510733439179) (lf 981894675970031688) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 1004421477447696454) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355786375) (lf 3162411) (lf 9002857859474782650376) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 112163272949836) (lf 7748515317645549535288) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 123157382332456) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 666607518017028104) (lf 6778560549) (lf 6778560549))) (node (node (lf 3154255887) (lf 3342673) (lf 8117477196528920117260) (lf 3154255887)) (node (lf 100617462112403) (lf 9150395787665754980368) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644900102929465358) (lf 100063074762796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 945837291984273428) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838675991) (lf 3441023) (lf 990873288056635412) (lf 5838675991)) (node (lf 101717107957911) (lf 981883680853491736) (lf 101717107957911) (lf 101717107957911)) (node (lf 103366625961301253300994070) (lf 927840486801653812) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8255135803) (lf 1099000916571226162) (lf 8255135803) (lf 8255135803))) (node (node (lf 6936696433977169445004) (lf 15033720872) (lf 9002983975657512042532) (lf 6936696433977169445004)) (node (lf 139100906021045) (lf 7527055294175667142684) (lf 139100906021045) (lf 139100906021045)) (node (lf 68725718605901) (lf 1008919579919499340) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105569) (lf 122609640030288) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1106053) (lf 3293453) (lf 6051162634893771505672) (lf 1106053)) (node (lf 1319063) (lf 900827139535339566) (lf 9002956955159259398182) (lf 1319063)) (node (lf 1614019) (lf 1008918477186629660) (lf 1614019) (lf 1614019)) (node (lf 139103322218653) (lf 123159127425102) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 79174032212100) (lf 3424567) (lf 6567779557548658819084) (lf 79174032212100)) (node (lf 32438747504683) (lf 138551552344148) (lf 7748515319844572790844) (lf 32438747504683)) (node (lf 99740291233317385855918146) (lf 123158993141800) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1958123) (lf 1004423672310235144) (lf 1958123) (lf 1958123))) (node (node (lf 10035389081661512712200) (lf 3440987) (lf 7969741118750436147220) (lf 10035389081661512712200)) (node (lf 29140480991253) (lf 9150548910053085855760) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843385361) (lf 15033073708) (lf 62127843385361) (lf 62127843385361)) (node (lf 136355885498548) (lf 1004418176631062564) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 84628054252200188107210760) (lf 107214597963800) (lf 7969759141945038684196) (lf 84628054252200188107210760)) (node (lf 66524279021593) (lf 1135019264605519896) (lf 66524279021593) (lf 66524279021593)) (node (lf 66526426882133) (lf 1008918478931460150) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105067245789) (lf 122608163618876) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 872488965) (lf 3473689) (lf 6789140484234552836104) (lf 872488965)) (node (lf 1319057) (lf 981891933230809140) (lf 990885382684540970) (lf 1319057)) (node (lf 112163408068740) (lf 1008926173768138780) (lf 112163408068740) (lf 112163408068740)) (node (lf 141302345474265) (lf 123159664312404) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13624270987) (lf 3195205) (lf 7748398199865981878284) (lf 13624270987)) (node (lf 33538124849165) (lf 918813493921251344) (lf 945863679390908484) (lf 33538124849165)) (node (lf 8634058123378647646346) (lf 1117010363385823272) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211023) (lf 1004413776973873164) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 3457393) (lf 7453313349478921994260) (lf 12013723795)) (node (lf 103915996995749) (lf 98959536488472) (lf 103915996995749) (lf 103915996995749)) (node (lf 1089988771729391762) (lf 9150395804158429397038) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9150697582724241866934) (lf 1004421475300212774) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8043618171440365453450) (lf 107212853051420) (lf 828752496758816804) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 1135026961187029016) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043081) (lf 123157785477178) (lf 136903762043081) (lf 136903762043081)) (node (lf 1056863) (lf 972885278027612228) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221601413) (lf 3227941) (lf 9002812823478508863496) (lf 13221601413)) (node (lf 88255274414894044227608610) (lf 927851487487967304) (lf 972875381953134642) (lf 88255274414894044227608610)) (node (lf 7896134315035445444742) (lf 138546786959400) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990887) (lf 123159664525398) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093899) (lf 3260747) (lf 7453331359479384997900) (lf 112710479093899)) (node (lf 131403384971407) (lf 810727101253910544) (lf 972892974139195472) (lf 131403384971407)) (node (lf 13758980293) (lf 1116988373152940076) (lf 13758980293) (lf 13758980293)) (node (lf 1990771) (lf 1004403881905946644) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840614172431630340) (lf 3539321) (lf 882786896194338836) (lf 83418980840614172431630340)) (node (lf 6936804533563976614036) (lf 117653515894808) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 9150422829054728552500) (lf 64327403610181) (lf 64327403610181)) (node (lf 17249018101) (lf 1004403883919212594) (lf 17249018101) (lf 17249018101))) (node (node (lf 121506572230805) (lf 1116999920441557020) (lf 9002893903664964468772) (lf 121506572230805)) (node (lf 68723570860085) (lf 819740897712635932) (lf 68723570860085) (lf 68723570860085)) (node (lf 121510733373595) (lf 8043744296414825070664) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023647) (lf 1099000917913403462) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355901063) (lf 3375405) (lf 7969876220142187741192) (lf 13355901063)) (node (lf 127005875364007) (lf 112161125695564) (lf 891813886658396216) (lf 127005875364007)) (node (lf 12101460473106039078920) (lf 918834384642424872) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2023655) (lf 1004393985495842824) (lf 2023655) (lf 2023655))) (node (node (lf 9731956871) (lf 3277139) (lf 1098955282677628940) (lf 9731956871)) (node (lf 133603213631667) (lf 1008908580776525840) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717199) (lf 123157785034796) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867093) (lf 990873288258060308) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159239) (lf 89619861700624) (lf 9002956945263654748180) (lf 12282159239)) (node (lf 135801968418983) (lf 918834384642424856) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 98963563380788) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598971) (lf 1004411580903374904) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414155484147122316) (lf 138551552344104) (lf 9002812839971183280166) (lf 8117414155484147122316)) (node (lf 16980091037) (lf 810733700471226396) (lf 16980091037) (lf 16980091037)) (node (lf 51132995575837) (lf 123158993207372) (lf 51132995575837) (lf 51132995575837)) (node (lf 3227907) (lf 122610311200848) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 630578719991365640) (lf 1597573)) (node (lf 1269903) (lf 963865988708352046) (lf 9002812842170206535722) (lf 1269903)) (node (lf 1613893) (lf 927827290783072284) (lf 1613893) (lf 1613893)) (node (lf 1135030266232520860) (lf 1008923978100293710) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 109960827576454) (lf 3211577) (lf 738667310071709708) (lf 109960827576454)) (node (lf 90068884532266470469812234) (lf 1117010368419266646) (lf 8117477222917199183932) (lf 90068884532266470469812234)) (node (lf 99740291233317385788735498) (lf 113255335444520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 1004384090159480844) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940489) (lf 3195229) (lf 765693305882492948) (lf 9731940489)) (node (lf 33538930286613) (lf 123154966904848) (lf 33538930286613) (lf 33538930286613)) (node (lf 50033618231379) (lf 123159664312364) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 1099000915631702052) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 112163272884248) (lf 6936777502612443775012) (lf 6107144219)) (node (lf 136901614297269) (lf 117653516222488) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882073) (lf 1008926175512969270) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249050869) (lf 1004423675799896124) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 738665111048454152) (lf 1409392645)) (node (lf 319523) (lf 837769597188259894) (lf 828760193340211250) (lf 319523)) (node (lf 98530627489893313900199942) (lf 1135030261869674524) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9445746397716005191840) (lf 123159932780628) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 801717704855011340) (lf 7453250302387237781643)) (node (lf 1351112876580175884) (lf 702640709660016656) (lf 7969939303522319876164) (lf 1351112876580175884)) (node (lf 51132727140427) (lf 1135026961187029032) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943823) (lf 1004418175020449804) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161436819) (lf 3178869) (lf 8117396136133673811988) (lf 14161436819)) (node (lf 134702322573477) (lf 5637472280) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369477) (lf 927837186387722286) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528305946681) (lf 1004400584847409194) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 33537050976269) (lf 819744752848519196) (lf 9002839860469435924516) (lf 33537050976269)) (node (lf 102816351084699) (lf 1135043453861691416) (lf 102816351084699) (lf 102816351084699)) (node (lf 136354006221000) (lf 8043699260418551283784) (lf 136354006221000) (lf 136354006221000)) (node (lf 974959) (lf 1098986069003329604) (lf 974959) (lf 974959)))) (node (node (node (lf 1105927) (lf 3162407) (lf 7453313342881852227592) (lf 1105927)) (node (lf 12080947362) (lf 981894680869027912) (lf 9003001997752602951730) (lf 12080947362)) (node (lf 1646665) (lf 95663149137960) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 9298276023513268551766) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093893) (lf 3359055) (lf 9002857861673805905932) (lf 112710479093893)) (node (lf 1466419) (lf 79170474704912) (lf 9002984000946279481426) (lf 1466419)) (node (lf 13758980237) (lf 927840484519739436) (lf 13758980237) (lf 13758980237)) (node (lf 7718199347) (lf 882786897200971796) (lf 7718199347) (lf 7718199347))) (node (node (lf 99516339626117) (lf 3391869) (lf 9002893894868871446548) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 918829986595848216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995510293) (lf 1008916279773954100) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641107641) (lf 1004411580500721714) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 88521223348365) (lf 98966985670696) (lf 8117477209723059650596) (lf 88521223348365)) (node (lf 33538661785629) (lf 927827290380140572) (lf 33538661785629) (lf 33538661785629)) (node (lf 8191345281055680184474) (lf 1008926176720928840) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067577) (lf 1004418179181199434) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 22541666230281) (lf 3522861) (lf 972852292208951304) (lf 22541666230281)) (node (lf 1035927981061849222) (lf 963883583041880142) (lf 7969903268128231079992) (lf 1035927981061849222)) (node (lf 14564270279) (lf 918836583665713192) (lf 14564270279) (lf 14564270279)) (node (lf 16040911015) (lf 1004406080123928584) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706443) (lf 3391829) (lf 6567779561946705330196) (lf 13892706443)) (node (lf 8929061901273753084066) (lf 7600977371862391160848) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1071978770998050958) (lf 109958679560236) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727329169461) (lf 1004393987374891044) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13745439023113) (lf 89619862028304) (lf 6272640672762163413028) (lf 13745439023113)) (node (lf 1107986675685277846) (lf 102260219002904) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 135804250415255) (lf 1008923976355463220) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846250171) (lf 122607895183416) (lf 16846250171) (lf 16846250171))) (node (node (lf 270351) (lf 100066497314860) (lf 7748461264554416341030) (lf 270351)) (node (lf 516151) (lf 9297969746852769595420) (lf 516151) (lf 516151)) (node (lf 12839352759550854397980) (lf 8043744298613848326220) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3326211) (lf 1004421478253002834) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3227913) (lf 990910671653404760) (lf 90117)) (node (lf 778267) (lf 15033983020) (lf 882796791798988838) (lf 778267)) (node (lf 1515681) (lf 7600959364060951412764) (lf 1515681) (lf 1515681)) (node (lf 139103322218715) (lf 9150566957436944203852) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 79791760533807327459983364) (lf 3506479) (lf 6789068428839538032652) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 1135020368882270286) (lf 1098979471933440056) (lf 31338833158153)) (node (lf 13490495625) (lf 927851479636181032) (lf 13490495625) (lf 13490495625)) (node (lf 16644882632) (lf 74773166686216) (lf 16644882632) (lf 16644882632))) (node (node (lf 9346855575561) (lf 3424599) (lf 7969732111551181389844) (lf 9346855575561)) (node (lf 33538930286643) (lf 1008919575892967440) (lf 33538930286643) (lf 33538930286643)) (node (lf 44535523155985) (lf 123158993141804) (lf 44535523155985) (lf 44535523155985)) (node (lf 112434676543674628493180980) (lf 1004410480049553444) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 48932092846101) (lf 1116999919636250640) (lf 7969741127546529169444) (lf 48932092846101)) (node (lf 31339772813337) (lf 123158724673560) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571270) (lf 1117015864970772532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227619420) (lf 1098979471933562936) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1204363) (lf 3195157) (lf 7231790284410349322248) (lf 1204363)) (node (lf 999887088542466190) (lf 1116988376039227438) (lf 9002839863767970807850) (lf 999887088542466190)) (node (lf 97926681115941660810297348) (lf 123155771981852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778331) (lf 9150566958536455831630) (lf 778331) (lf 778331))) (node (node (lf 2885804043) (lf 3440955) (lf 6272640659568023879692) (lf 2885804043)) (node (lf 1053944579064422562) (lf 15033983088) (lf 9002983988851651575868) (lf 1053944579064422562)) (node (lf 120410282221707) (lf 119852807913512) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980467917) (lf 828739303625916428) (lf 16980467917) (lf 16980467917))) (node (node (lf 3422724115) (lf 3162467) (lf 801722102901522452) (lf 3422724115)) (node (lf 33538661720085) (lf 918820090991050776) (lf 33538661720085) (lf 33538661720085)) (node (lf 102158438020456222074355730) (lf 1117012562409111596) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 882796792805621798) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550643867) (lf 117660831105048) (lf 7969795170742057713700) (lf 12550643867)) (node (lf 33539064487979) (lf 138546787287064) (lf 33539064487979) (lf 33539064487979)) (node (lf 12691900403601495457864) (lf 1008919578711539770) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16980549821) (lf 909834883244310596) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 7969741112153366380552) (lf 4630814725)) (node (lf 1400995) (lf 123158390030390) (lf 846774591849726002) (lf 1400995)) (node (lf 127007486189767) (lf 109955994976296) (lf 127007486189767) (lf 127007486189767)) (node (lf 942181) (lf 138553498501204) (lf 942181) (lf 942181))) (node (node (lf 42334217707533) (lf 3293511) (lf 7453313345080875483148) (lf 42334217707533)) (node (lf 11142328850567594819598) (lf 810727101253877776) (lf 9003002007648207601732) (lf 11142328850567594819598)) (node (lf 51132727140421) (lf 138546787516456) (lf 51132727140421) (lf 51132727140421)) (node (lf 1076488969238724782) (lf 1099000914021089292) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46731190509587) (lf 3252619) (lf 846758099175309332) (lf 46731190509587)) (node (lf 101716973625493) (lf 95660598984728) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995624981) (lf 1116988373153251374) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259286072) (lf 122606955659306) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85837127537679366701088780) (lf 107212853379100) (lf 9002857874867945439268) (lf 85837127537679366701088780)) (node (lf 1126003273486450858) (lf 85767544438812) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 104576584825608357357961290) (lf 9150512912042392404040) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105591) (lf 122608834707526) (lf 2105591) (lf 2105591)))) (node (node (node (lf 9597689991) (lf 3424553) (lf 9002839845076273135624) (lf 9597689991)) (node (lf 30239724216359) (lf 1135017068199903304) (lf 7305793459875714990136) (lf 30239724216359)) (node (lf 44535120453641) (lf 900818886352863272) (lf 44535120453641) (lf 44535120453641)) (node (lf 1089999768120737954) (lf 136354475212912) (lf 1089999768120737954) (lf 1089999768120737954))) (node (node (lf 918820095354028164) (lf 3178833) (lf 891789697402585100) (lf 918820095354028164)) (node (lf 92487031301390908245950482) (lf 810727103401459728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 990904631520952460) (lf 1116991671687872556) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 1004413777510744084) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733704834072708) (lf 3539325) (lf 9002920916466635718676) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 918833285130780696) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 9150503893848021368884) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 972875382422962226) (lf 2056315) (lf 2056315))) (node (node (lf 103914386137229) (lf 112161125400616) (lf 8117513238520078680100) (lf 103914386137229)) (node (lf 12685107357) (lf 85769423519772) (lf 12685107357) (lf 12685107357)) (node (lf 51133398294605) (lf 1135030264822464584) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105597) (lf 1098989367538212938) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 155655) (lf 3178765) (lf 1098999263142862940) (lf 155655)) (node (lf 778255) (lf 878300895061114926) (lf 945847186716491814) (lf 778255)) (node (lf 581699) (lf 1008916278163341340) (lf 581699) (lf 581699)) (node (lf 139103053766813) (lf 1135030265090900044) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 79791760605869320014209028) (lf 3309875) (lf 7969660049559096819724) (lf 79791760605869320014209028)) (node (lf 1333096278779019272) (lf 15033983060) (lf 9003002001051137835064) (lf 1333096278779019272)) (node (lf 50033081294923) (lf 109958679560232) (lf 50033081294923) (lf 50033081294923)) (node (lf 2031816) (lf 972852292678778888) (lf 2031816) (lf 2031816))) (node (node (lf 10035389073414974177288) (lf 3277145) (lf 7231871355800711905300) (lf 10035389073414974177288)) (node (lf 33538661834789) (lf 79172354080784) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843418185) (lf 113257214492716) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104933028021) (lf 90165322702884) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054144109948558278664) (lf 95668450738200) (lf 7231889378995314442276) (lf 84628054144109948558278664)) (node (lf 31339638497305) (lf 123158993141784) (lf 31339638497305) (lf 31339638497305)) (node (lf 9076798001593970114710) (lf 1008908583326662710) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675216444) (lf 1004411581171810364) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1597587) (lf 3375385) (lf 6125057697579801018376) (lf 1597587)) (node (lf 10805813393) (lf 837768497676632116) (lf 9002857878166480322602) (lf 10805813393)) (node (lf 918844288368394372) (lf 1008923974744850460) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1827035) (lf 1135030265225117774) (lf 1827035) (lf 1827035))) (node (node (lf 11476770955) (lf 3350935) (lf 7231889365801174908940) (lf 11476770955)) (node (lf 33538124898341) (lf 138553499082876) (lf 909834882237677636) (lf 33538124898341)) (node (lf 8634058124478226456770) (lf 138546787287080) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16913350860) (lf 1004410478438940684) (lf 16913350860) (lf 16913350860))) (node (node (lf 10403094675) (lf 3375473) (lf 6936804515414115024916) (lf 10403094675)) (node (lf 101716973740197) (lf 85769423388696) (lf 101716973740197) (lf 101716973740197)) (node (lf 133605361344659) (lf 136347495825452) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 122606687223846) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627467) (lf 89620666974236) (lf 7231952429390097743908) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 1117010363385823256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691900403601495359512) (lf 8043744288718243676218) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1056891) (lf 122608700489796) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13221568645) (lf 3522847) (lf 765686708812726280) (lf 13221568645)) (node (lf 24741763391493) (lf 123157785894970) (lf 9002893911361545863218) (lf 24741763391493)) (node (lf 127008023109831) (lf 15032746024) (lf 127008023109831) (lf 127008023109831)) (node (lf 942187) (lf 981902374027870294) (lf 942187) (lf 942187))) (node (node (lf 81000834017453136196747268) (lf 3162443) (lf 9002839847275296391180) (lf 81000834017453136196747268)) (node (lf 11745419407) (lf 123154966315024) (lf 972888576092667978) (lf 11745419407)) (node (lf 12249052440094493458444) (lf 95663149137964) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1657395039200723024) (lf 1004396185324437524) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 46732801187861) (lf 3449251) (lf 9002857866071852417044) (lf 46732801187861)) (node (lf 134702859460773) (lf 112155286667288) (lf 134702859460773) (lf 134702859460773)) (node (lf 51133264076869) (lf 1008926174976098350) (lf 51133264076869) (lf 51133264076869)) (node (lf 136905775554745) (lf 1004423674591936554) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 85837127663781805736230924) (lf 89620667564060) (lf 7748515306650433257508) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 1134992876326158364) (lf 1548349) (lf 1548349)) (node (lf 138003542139091) (lf 123158724771912) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 990900776048754758) (lf 2056431) (lf 2056431)))) (node (node (node (lf 11208351879) (lf 3195179) (lf 7305793433487435923464) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 981896879892283468) (lf 7969876246530466807864) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 98963563118632) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 1004384089891045384) (lf 1892455) (lf 1892455))) (node (node (lf 5301739535) (lf 3162451) (lf 945832893065330700) (lf 5301739535)) (node (lf 133602945179827) (lf 819734302656217104) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929432590) (lf 1116992771199516716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 1004418175557320724) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838921751) (lf 3506559) (lf 1098959680724140052) (lf 5838921751)) (node (lf 135802102669491) (lf 123157382332440) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151126) (lf 9150512901047276126260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980599027) (lf 1004406083345154104) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117288054694580748428) (lf 15033983016) (lf 9003001990056021557284) (lf 8117288054694580748428)) (node (lf 139100906021021) (lf 783712102706954268) (lf 139100906021021) (lf 139100906021021)) (node (lf 51133398229021) (lf 9150512914241415659596) (lf 51133398229021) (lf 51133398229021)) (node (lf 3162371) (lf 118753631862864) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3326221) (lf 6272523563778688778248) (lf 1138821)) (node (lf 1319055) (lf 918829992434565166) (lf 8117540261217354580006) (lf 1319055)) (node (lf 1630403) (lf 918820093407363100) (lf 1630403) (lf 1630403)) (node (lf 139103053652125) (lf 113257214541902) (lf 139103053652125) (lf 139103053652125))) (node (node (lf 900799099506311300) (lf 3473719) (lf 6936714439023520940044) (lf 900799099506311300)) (node (lf 32438613270539) (lf 981902379597906006) (lf 7969876248729490063420) (lf 32438613270539)) (node (lf 99739700883462732043010058) (lf 112157702848552) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056427) (lf 1098953083654496264) (lf 2056427) (lf 2056427))) (node (node (lf 9731956877) (lf 3490139) (lf 9002758786880050085908) (lf 9731956877)) (node (lf 64324987412517) (lf 9298122862643030704144) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396716465226540220488) (lf 7516880940) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 138554908754100) (lf 1004421475165995044) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 84628054252200188107194376) (lf 102265520603160) (lf 8117333094534983532580) (lf 84628054252200188107194376)) (node (lf 11511308765289750364184) (lf 113255335444504) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 48934106603545) (lf 1008919578443104310) (lf 48934106603545) (lf 48934106603545)) (node (lf 139105067245757) (lf 1004418178241675324) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1409359877) (lf 3490073) (lf 6936714436824497684488) (lf 1409359877)) (node (lf 15100813457) (lf 123157383241780) (lf 1098971775352045610) (lf 15100813457)) (node (lf 1630279) (lf 9150566931048665137180) (lf 1630279) (lf 1630279)) (node (lf 123709890961569) (lf 117655261069396) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11476885643) (lf 3227973) (lf 7969759128750899150860) (lf 11476885643)) (node (lf 11068316684945203691532) (lf 927820693310210064) (lf 972885277557784644) (lf 11068316684945203691532)) (node (lf 8634058124478159274122) (lf 123159932780584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584210991) (lf 76972189941772) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 3482023) (lf 828743700665794580) (lf 14161207443)) (node (lf 103915996995733) (lf 100059182333976) (lf 103915996995733) (lf 103915996995733)) (node (lf 1089990970752647314) (lf 819750795330633774) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2039929) (lf 1004423674323501094) (lf 2039929) (lf 2039929))) (node (node (lf 1286173) (lf 783715955829489692) (lf 7748461263454904713252) (lf 1286173)) (node (lf 138001394393267) (lf 15033303064) (lf 138001394393267) (lf 138001394393267)) (node (lf 136904298930377) (lf 7600977402648716738632) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007735) (lf 1004421477313478724) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11074183301) (lf 3260709) (lf 6936804508817045258248) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 109962102210632) (lf 1098976173398556722) (lf 88255274378863047984037892)) (node (lf 8486430125394151096454) (lf 810743593928343592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 1117015867252473942) (lf 1892547) (lf 1892547))) (node (node (lf 86321394720901) (lf 3293515) (lf 846753701128798220) (lf 86321394720901)) (node (lf 1071952929991475342) (lf 900799095143497744) (lf 990910671452045392) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 819754091852234796) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852679251) (lf 846758098034458644) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840616371454885892) (lf 3187075) (lf 7748515297854340235284) (lf 83418980840616371454885892)) (node (lf 9002857885867424759972) (lf 15032746008) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 7600959377255090946100) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303956283609) (lf 1004406082942500914) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 103914386186381) (lf 1135014318951071772) (lf 891802891542118436) (lf 103914386186381)) (node (lf 33539064438813) (lf 837755296490553372) (lf 33539064438813) (lf 33539064438813)) (node (lf 138003407855819) (lf 1008923977697640520) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 111057050402890) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13356032135) (lf 3391789) (lf 9002893888271801679880) (lf 13356032135)) (node (lf 819750800901554310) (lf 1117004868713644108) (lf 7969885253729721565240) (lf 819750800901554310)) (node (lf 119310502125765) (lf 100061195714600) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892551) (lf 801715506838388744) (lf 1892551) (lf 1892551))) (node (node (lf 11745239183) (lf 3293523) (lf 7969939272735994298380) (lf 11745239183)) (node (lf 133602945163411) (lf 900799095949033488) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405532684431) (lf 102262098051116) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867061) (lf 1004423673115541524) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642887) (lf 878300893047848976) (lf 8117540251321749930004) (lf 14429642887)) (node (lf 135801968418967) (lf 100061195714584) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 1116991671688134708) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315739) (lf 909828286174543928) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615890572) (lf 95668450738220) (lf 6936804525309719674918) (lf 8117414157133615890572)) (node (lf 139100905971869) (lf 1008905283046899740) (lf 139100905971869) (lf 139100905971869)) (node (lf 68725718556701) (lf 112157702914124) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 134148203995216) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 7969624018563054534664) (lf 1138823)) (node (lf 1826971) (lf 981880387217866798) (lf 6936804527508742930474) (lf 1826971)) (node (lf 46734412161093) (lf 7896134290838605381660) (lf 46734412161093) (lf 46734412161093)) (node (lf 9298167940976811278492) (lf 9150548944137946316878) (lf 9298167940976811278492) (lf 9298167940976811278492))) (node (node (lf 109960827576452) (lf 3277113) (lf 7748371178268217606156) (lf 109960827576452)) (node (lf 102816082649227) (lf 123159933378650) (lf 972880879511273532) (lf 102816082649227)) (node (lf 120410416455883) (lf 981897974504865832) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 1004392886252634124) (lf 16040943787) (lf 16040943787))) (node (node (lf 10805715085) (lf 3244381) (lf 9002776801278559600660) (lf 10805715085)) (node (lf 64325524332597) (lf 1117015862554853392) (lf 64325524332597) (lf 64325524332597)) (node (lf 102158438020456222141603906) (lf 117655261069356) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 1004400584578973734) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959644179) (lf 113262784528408) (lf 7231925407792333471780) (lf 3959644179)) (node (lf 16711622839) (lf 119852807913496) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 900822185693216826) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304224719069) (lf 1098981670956818492) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 7969732104954111623176) (lf 2483134469)) (node (lf 352291) (lf 900827140072210486) (lf 7748461271151486107698) (lf 352291)) (node (lf 98531217785703672605851654) (lf 95660598984744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1153045214564941984) (lf 119854284357716) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1155085) (lf 3162439) (lf 7969795157547918180364) (lf 1155085)) (node (lf 1433647) (lf 6641530507245635469328) (lf 8117513256112264724548) (lf 1433647)) (node (lf 44535388921869) (lf 15033303080) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943791) (lf 972854491702034444) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 3195253) (lf 9002839851673342902292) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 117653515862040) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610195) (lf 1008919577906233390) (lf 64327403610195) (lf 64327403610195)) (node (lf 13872528070710259515480) (lf 1004406082405629994) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 51129237020685) (lf 878301993364799516) (lf 846766895268331556) (lf 51129237020685)) (node (lf 138001260109995) (lf 85764860084252) (lf 138001260109995) (lf 138001260109995)) (node (lf 1117015867454570696) (lf 1008918480139419720) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 974943) (lf 1099000917779185732) (lf 974943) (lf 974943)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 828737103596027912) (lf 2617319431)) (node (lf 11074289796) (lf 981894683016511560) (lf 846777890384609336) (lf 11074289796)) (node (lf 44535120453701) (lf 95665028186152) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 123159932960858) (lf 1925283) (lf 1925283))) (node (node (lf 702640716170477700) (lf 3408207) (lf 7453367388276404027404) (lf 702640716170477700)) (node (lf 32439284441139) (lf 123154966347792) (lf 9003002015344788996178) (lf 32439284441139)) (node (lf 14832738501) (lf 98961684070444) (lf 14832738501) (lf 14832738501)) (node (lf 16577896691) (lf 1004410478975811604) (lf 16577896691) (lf 16577896691))) (node (node (lf 810733704834072708) (lf 3416479) (lf 7748524305053594992660) (lf 810733704834072708)) (node (lf 9002857885867424645268) (lf 95663149137944) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327672045589) (lf 900818889037381684) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018073) (lf 1004413779524010034) (lf 17249018073) (lf 17249018073))) (node (node (lf 103914654638229) (lf 107214463729704) (lf 945846087204864036) (lf 103914654638229)) (node (lf 68723570810925) (lf 85767544471580) (lf 68723570810925) (lf 68723570810925)) (node (lf 9224371956933029675162) (lf 9150566955237920948296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 972888576562495562) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 40133852274697) (lf 3359023) (lf 990866690986868744) (lf 40133852274697)) (node (lf 8486322024707295297670) (lf 981897981551394894) (lf 8117477220718175928376) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 102260219002920) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 882780300131205128) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222791) (lf 3490133) (lf 6789140490831622602772) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 918813494458548240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978770998018190) (lf 1117002666804314156) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 112434676557187077582389332) (lf 1004396186398179364) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 31337759301641) (lf 107212048072720) (lf 6567788577942053109796) (lf 31337759301641)) (node (lf 1107986675685179542) (lf 123157785034776) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135804116164807) (lf 9150548929844295155764) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 945857083193573432) (lf 16846119099) (lf 16846119099))) (node (node (lf 778273) (lf 102265520603180) (lf 7969822193439333613606) (lf 778273)) (node (lf 516143) (lf 7527091322972686172188) (lf 516143) (lf 516143)) (node (lf 12839492372788972978204) (lf 1008923977966075980) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3350935) (lf 990907373118521426) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3260681) (lf 1004423677678944344) (lf 155653)) (node (lf 188431) (lf 10939662380) (lf 7748515307749944885286) (lf 188431)) (node (lf 2105529) (lf 900805693018800156) (lf 2105529) (lf 2105529)) (node (lf 123709890977949) (lf 9298140910026889052236) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 79791760605864921497911300) (lf 3162419) (lf 6936642381429482881036) (lf 79791760605864921497911300)) (node (lf 10920724715757726105608) (lf 117660831105108) (lf 8117513249515194957880) (lf 10920724715757726105608)) (node (lf 14564270217) (lf 109956800512040) (lf 14564270217) (lf 14564270217)) (node (lf 2031846) (lf 122604673957896) (lf 2031846) (lf 2031846))) (node (node (lf 44531361882121) (lf 3490135) (lf 9002749779680795328532) (lf 44531361882121)) (node (lf 31339638579237) (lf 963849490866536464) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434569) (lf 112157702848556) (lf 62127843434569) (lf 62127843434569)) (node (lf 112434676557187076642734132) (lf 891802892548751396) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 31338296188937) (lf 89620666875928) (lf 6567806592340562624548) (lf 31338296188937)) (node (lf 31339772715033) (lf 927853678659469336) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191327264458147414166) (lf 1135030263480287284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 14020102025499227619388) (lf 1099000916973879352) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1335435) (lf 3277077) (lf 666607517010395144) (lf 1335435)) (node (lf 2214830105) (lf 1135002774548742190) (lf 846770193803214890) (lf 2214830105)) (node (lf 97926681115943859833552900) (lf 85769423847452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778327) (lf 9298140911126400680014) (lf 778327) (lf 778327))) (node (node (lf 5033517067) (lf 3473723) (lf 6936723446222775697420) (lf 5033517067)) (node (lf 1053937981793255562) (lf 136354475565176) (lf 9003002003250161090620) (lf 1053937981793255562)) (node (lf 129207314800843) (lf 15033073704) (lf 129207314800843) (lf 129207314800843)) (node (lf 16913350860) (lf 1004403881369075724) (lf 16913350860) (lf 16913350860))) (node (node (lf 5570207763) (lf 3195235) (lf 7748434233061047418900) (lf 5570207763)) (node (lf 64325524299813) (lf 927827290380009496) (lf 64325524299813) (lf 64325524299813)) (node (lf 133605361377491) (lf 15033303084) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 1004410480183771174) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698127515) (lf 15033720856) (lf 8117369123332002562084) (lf 14698127515)) (node (lf 33539064487963) (lf 981902372551442456) (lf 33539064487963) (lf 33539064487963)) (node (lf 12691760790363645214744) (lf 123157785247802) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139104664395965) (lf 1004413780731969604) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 9002758780282980319240) (lf 9463472261)) (node (lf 1466531) (lf 107214598438966) (lf 7969840214434912895026) (lf 1466531)) (node (lf 113812943986823) (lf 112155286667304) (lf 113812943986823) (lf 113812943986823)) (node (lf 827427) (lf 136347495825492) (lf 827427) (lf 827427))) (node (node (lf 42334217805837) (lf 3342663) (lf 828739302619283468) (lf 42334217805837)) (node (lf 11745452199) (lf 900799095143464976) (lf 972886377069412422) (lf 11745452199)) (node (lf 44535388872717) (lf 1135043453861691432) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657395039200723024) (lf 1004392886789505044) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 29139004497941) (lf 3375481) (lf 7748479269057321205780) (lf 29139004497941)) (node (lf 134702591025317) (lf 98959536521240) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 1135002771931168814) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710125068344) (lf 1004418177033715754) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 85837127663781805736280084) (lf 963877533110681628) (lf 7305793448880598712356) (lf 85837127663781805736280084)) (node (lf 1126003273486450842) (lf 123155771621404) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 104576584825608357357961242) (lf 9298086864632337252424) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 1004418178912763974) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 846751502105542664) (lf 10134560903)) (node (lf 30239321546759) (lf 927853686511222860) (lf 7453367412465659838520) (lf 30239321546759)) (node (lf 48933166964745) (lf 927840484519739432) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564549) (lf 138553498501232) (lf 7852564549) (lf 7852564549))) (node (node (lf 918820095555379332) (lf 3211601) (lf 909804095912099852) (lf 918820095555379332)) (node (lf 92487031319405306755432466) (lf 1008905282241593360) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1695823) (lf 963870381587218476) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 81370236452884) (lf 16577880243) (lf 16577880243))) (node (node (lf 98966516703364) (lf 3359103) (lf 945837291111841812) (lf 98966516703364)) (node (lf 93696104730989123407757334) (lf 98961684070424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 927840484922605620) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 1004421476105519154) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506572181645) (lf 113262784528424) (lf 9002956954059747770404) (lf 121506572181645)) (node (lf 16980091067) (lf 1116978477548273692) (lf 16980091067) (lf 16980091067)) (node (lf 68725718605909) (lf 927853679062138956) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018081) (lf 1099000918181838922) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 155659) (lf 3195149) (lf 1099000919389798492) (lf 155659)) (node (lf 86441664369572614215221262) (lf 819750800632234030) (lf 972868784883367974) (lf 86441664369572614215221262)) (node (lf 614467) (lf 918820091528314908) (lf 614467) (lf 614467)) (node (lf 139103322218701) (lf 9298276018015710412876) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 110510650499207) (lf 3359031) (lf 9002677717688710758412) (lf 110510650499207)) (node (lf 1333096278779002888) (lf 13087146068) (lf 7453367414664683094076) (lf 1333096278779002888)) (node (lf 58829174317131) (lf 927853678659469352) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925227) (lf 1004421473286946824) (lf 1925227) (lf 1925227))) (node (node (lf 10035389081661512728588) (lf 3359067) (lf 747678907372978196) (lf 10035389081661512728588)) (node (lf 33538661834773) (lf 1134986279256752144) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535388905489) (lf 1117005965339246636) (lf 44535388905489) (lf 44535388905489)) (node (lf 138555110105330) (lf 90166329475108) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 84628054252200188107210772) (lf 98966985670680) (lf 765702101975515172) (lf 84628054252200188107210772)) (node (lf 66524279119913) (lf 112157702848536) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 8043681236124437119030) (lf 1777753) (lf 1777753)) (node (lf 14020102025498824769596) (lf 1004413780195098684) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 7158066364012550996100) (lf 3408153) (lf 6272631650169745866760) (lf 7158066364012550996100)) (node (lf 1319069) (lf 900827139937992756) (lf 882798990822244394) (lf 1319069)) (node (lf 918844288368394372) (lf 963856089681149980) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1827031) (lf 1135020364117442638) (lf 1827031) (lf 1827031))) (node (node (lf 13624254603) (lf 3547567) (lf 7453250294686092181516) (lf 13624254603)) (node (lf 24741897609229) (lf 702640708586242064) (lf 7969903274725300846660) (lf 24741897609229)) (node (lf 8043708269824413548682) (lf 123159664312360) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2064588) (lf 1004411577950584844) (lf 2064588) (lf 2064588))) (node (node (lf 12013707411) (lf 3408241) (lf 7231952420594004721684) (lf 12013707411)) (node (lf 101716973740181) (lf 1116978477548142616) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089990970954113218) (lf 138546787516460) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 1004418176765280294) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111115) (lf 107212853018652) (lf 7305739405685070168100) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 123159932780568) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709622509769) (lf 1008923976758116410) (lf 123709622509769) (lf 123709622509769)) (node (lf 1056887) (lf 945863680263340100) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10000375941) (lf 3178789) (lf 7969759126551875895304) (lf 10000375941)) (node (lf 55528357437477) (lf 918844286085726280) (lf 9002902918560800620594) (lf 55528357437477)) (node (lf 118211393151111) (lf 7516553256) (lf 118211393151111) (lf 118211393151111)) (node (lf 106994141370981130044981282) (lf 9150566962934502342742) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321394720907) (lf 3195211) (lf 7231970430594467725324) (lf 86321394720907)) (node (lf 16040452263) (lf 79172353720336) (lf 990902974870585418) (lf 16040452263)) (node (lf 12249052440094493409292) (lf 123156979630124) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1657395039200723024) (lf 1004400583371014164) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 83417800140907063963435012) (lf 3473785) (lf 7305793440084505690132) (lf 83417800140907063963435012)) (node (lf 134702859460757) (lf 113254932512792) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327672078421) (lf 819754093865517108) (lf 64327672078421) (lf 64327672078421)) (node (lf 16712130777) (lf 1098971775352168490) (lf 16712130777) (lf 16712130777))) (node (node (lf 86322065875085) (lf 107212853608476) (lf 7969876235535350530084) (lf 86322065875085)) (node (lf 33539064504365) (lf 783712100156801052) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733439131) (lf 109958679658568) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056415) (lf 1004423676470984774) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13355835527) (lf 3244331) (lf 882780299124572168) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 981896882039767116) (lf 8117450199120411656248) (lf 88859811120682653817520134)) (node (lf 48933703852041) (lf 1116991671687872552) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 1004392885984198664) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301985295) (lf 3195219) (lf 972854491232206860) (lf 5301985295)) (node (lf 102816485367955) (lf 1008906381753237520) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405532717255) (lf 918836583665713196) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224480056519836713138) (lf 972858889748545556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159251) (lf 95668450910254) (lf 7969939277134040809492) (lf 12282159251)) (node (lf 101717107859607) (lf 98963563118616) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215052822) (lf 981883680853753908) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980599019) (lf 882806688410271800) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939732) (lf 13087146024) (lf 6936741474914936373286) (lf 8117414157133615939732)) (node (lf 12685058205) (lf 7379508363183486566428) (lf 12685058205) (lf 12685058205)) (node (lf 68725718605853) (lf 9298086866831360507980) (lf 68725718605853) (lf 68725718605853)) (node (lf 3187075) (lf 122610042732624) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 6789032397843495747592) (lf 1204357)) (node (lf 1826977) (lf 927837191689322542) (lf 6936777505910978658346) (lf 1826977)) (node (lf 1663171) (lf 9150503880653881835548) (lf 1663171) (lf 1663171)) (node (lf 1135030266232520908) (lf 1135020364117213262) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 900799099506311300) (lf 3506487) (lf 7231862344203410636812) (lf 900799099506311300)) (node (lf 58827831877675) (lf 123159664943190) (lf 8117450201319434911804) (lf 58827831877675)) (node (lf 99740291179273090748661770) (lf 1117004865827602472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925323) (lf 1099000913752653832) (lf 1925323) (lf 1925323))) (node (node (lf 9731956873) (lf 3539291) (lf 6789167512429386874900) (lf 9731956873)) (node (lf 64324987412501) (lf 1008926172962832400) (lf 64324987412501) (lf 64324987412501)) (node (lf 12396576851988690042896) (lf 138546787287084) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 138555110105268) (lf 1004423674189283364) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 1269787) (lf 109964249595928) (lf 9002776810074652622884) (lf 1269787)) (node (lf 11511308765289616048152) (lf 981897974504865816) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882121) (lf 123157516812342) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599005) (lf 1004421476776607804) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 2483101701) (lf 3522841) (lf 7231862342004387381256) (lf 2483101701)) (node (lf 1843361) (lf 123158390014004) (lf 8117540263416377835562) (lf 1843361)) (node (lf 47834058006599) (lf 123155772211228) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214564942040) (lf 1117010363385823316) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624369291) (lf 3260741) (lf 8117333081340843999244) (lf 13624369291)) (node (lf 1351112876580225060) (lf 79170474541072) (lf 990899676335702084) (lf 1351112876580225060)) (node (lf 1679437) (lf 119854284357672) (lf 1679437) (lf 1679437)) (node (lf 7449960527) (lf 122604942393356) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013756563) (lf 3506545) (lf 7748461254658811691028) (lf 12013756563)) (node (lf 134702859460787) (lf 109955994943512) (lf 134702859460787) (lf 134702859460787)) (node (lf 8929206034056095482002) (lf 837765193840148526) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393785) (lf 1098969576328912934) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 51129237069837) (lf 810737553593761820) (lf 7969822192339821985828) (lf 51129237069837)) (node (lf 103916399583387) (lf 136354475212824) (lf 103916399583387) (lf 103916399583387)) (node (lf 123159866687688) (lf 918844280784126024) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007727) (lf 990899676537126980) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221666949) (lf 3309861) (lf 7231952413996934955016) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 109964249694280) (lf 9002956961756329164850) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 918829986595848232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 1135030265761988694) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787525) (lf 3342667) (lf 7969840193544191967244) (lf 112709673787525)) (node (lf 1433745) (lf 918813493921415184) (lf 1098997064119550032) (lf 1433745)) (node (lf 14832738507) (lf 900818886352863276) (lf 14832738507) (lf 14832738507)) (node (lf 7852679219) (lf 846758100181942292) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980840616371656237060) (lf 3219847) (lf 7969876226739257507860) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 7516553240) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 900818887158333492) (lf 64327403610133) (lf 64327403610133)) (node (lf 16712114393) (lf 1004410480989077554) (lf 16712114393) (lf 16712114393))) (node (node (lf 121506572230797) (lf 10939105320) (lf 7969885242734605287460) (lf 121506572230797)) (node (lf 68723570860077) (lf 900805692213264412) (lf 68723570860077) (lf 68723570860077)) (node (lf 120410684874907) (lf 9150548940839411433544) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058960071049438) (lf 122609103142986) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 7305658333200028598407) (lf 3457325) (lf 891787498379329544) (lf 7305658333200028598407)) (node (lf 1035927981531652258) (lf 1117004870861127756) (lf 9002902921859335503928) (lf 1035927981531652258)) (node (lf 13490512069) (lf 123157516566568) (lf 13490512069) (lf 13490512069)) (node (lf 1892519) (lf 1004400582565707784) (lf 1892519) (lf 1892519))) (node (node (lf 13892722831) (lf 3342675) (lf 8117540246923703418892) (lf 13892722831)) (node (lf 133603213598867) (lf 8043681215233716191248) (lf 133603213598867) (lf 133603213598867)) (node (lf 1071978770998051014) (lf 109956800512044) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528305913909) (lf 1098959680724262932) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429905047) (lf 900827137522073616) (lf 9002983966861419020308) (lf 14429905047)) (node (lf 828762948696850582) (lf 123157516566552) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 135804250415303) (lf 1135006070466052148) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315707) (lf 1004413779926663224) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 98966985670700) (lf 7231952430489609371686) (lf 270363)) (node (lf 1135011022429913244) (lf 810733702350274588) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 68725718491165) (lf 1117004865827668044) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293443) (lf 134155384815696) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 6051198663690790535176) (lf 1204359)) (node (lf 1237135) (lf 123156980588590) (lf 7231952432688632627242) (lf 1237135)) (node (lf 97926681115943860034904130) (lf 8043708243428550230044) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1135028616763637916) (lf 9298122896727891165262) (lf 1135028616763637916) (lf 1135028616763637916))) (node (node (lf 1138699) (lf 3326265) (lf 7969732107153134878732) (lf 1138699)) (node (lf 129205167055019) (lf 123159933640794) (lf 990895278289190972) (lf 129205167055019)) (node (lf 129206509478091) (lf 123159127375912) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846250187) (lf 1004393985764278284) (lf 16846250187) (lf 16846250187))) (node (node (lf 10805715081) (lf 3277149) (lf 6789203541226405904404) (lf 10805715081)) (node (lf 31339638464533) (lf 1135030261064368144) (lf 31339638464533) (lf 31339638464533)) (node (lf 102157552558725185994768402) (lf 1117010363385823276) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 828753597277077542) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107389979) (lf 10939432984) (lf 7305712384087305895972) (lf 6107389979)) (node (lf 16711622837) (lf 15033073688) (lf 16711622837) (lf 16711622837)) (node (lf 48933972287513) (lf 1008916280176607290) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249050845) (lf 1099000917242314812) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 6567788562548890320904) (lf 4630618117)) (node (lf 417827) (lf 927848737836482614) (lf 7969822200036403380274) (lf 417827)) (node (lf 98531217821732469624815622) (lf 98959536521256) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214564909216) (lf 1117012562409111636) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 24740957888523) (lf 3211591) (lf 9002812825677532119052) (lf 24740957888523)) (node (lf 11142112669538808283150) (lf 7526974222785304559632) (lf 9002956971651933814852) (lf 11142112669538808283150)) (node (lf 51132458688581) (lf 136354475212840) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 1004421473555382284) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 3277173) (lf 7231970434992514236436) (lf 1220629)) (node (lf 103916265447589) (lf 15032713240) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369429) (lf 963865983540953134) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070710259515448) (lf 1004410480452206634) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384569877) (lf 837759151358033948) (lf 7748479277853414228004) (lf 51131384569877)) (node (lf 138001260109979) (lf 810733698323644444) (lf 138001260109979) (lf 138001260109979)) (node (lf 136354476007624) (lf 927851480038883400) (lf 136354476007624) (lf 136354476007624)) (node (lf 909407) (lf 909835982755938374) (lf 909407) (lf 909407)))) (node (node (node (lf 4764803079) (lf 3260711) (lf 7748461248061741924360) (lf 4764803079)) (node (lf 98967120789636) (lf 123158725419080) (lf 7969840217733447778360) (lf 98967120789636)) (node (lf 48933166964805) (lf 1116988373152940072) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 1117015867520909402) (lf 1990851) (lf 1990851))) (node (node (lf 7526974222789667537028) (lf 3440975) (lf 882782498147827724) (lf 7526974222789667537028)) (node (lf 32439284424723) (lf 79172353753104) (lf 9003002018643323879512) (lf 32439284424723)) (node (lf 121509793800333) (lf 963869282075574316) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846332147) (lf 891794096455729172) (lf 16846332147) (lf 16846332147))) (node (node (lf 85771907383428) (lf 3441021) (lf 9002902902068126203924) (lf 85771907383428)) (node (lf 1499191) (lf 123156979630104) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 9150485879449511854132) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249018041) (lf 97862910869554) (lf 17249018041) (lf 17249018041))) (node (node (lf 121506840682645) (lf 100066497314856) (lf 972867685371740196) (lf 121506840682645)) (node (lf 68723570810909) (lf 963856087935975452) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224371956933029609626) (lf 9298140907827865796680) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034801) (lf 1004421477716131914) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 40134926016521) (lf 3408175) (lf 1098953083654373384) (lf 40134926016521)) (node (lf 31338833174565) (lf 123159128072270) (lf 945857082321141816) (lf 31338833174565)) (node (lf 13490512009) (lf 123157785034792) (lf 13490512009) (lf 13490512009)) (node (lf 16577781927) (lf 1004410478170505224) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706439) (lf 3539285) (lf 6936714443421567451156) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 1008918476381323280) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8781650092016033906830) (lf 112155823800364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389300) (lf 1004400584444756004) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 18143619751945) (lf 123156242235408) (lf 6789149506826970382372) (lf 18143619751945)) (node (lf 1107986125593821334) (lf 109956800512024) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 118211661586583) (lf 1008926175378751540) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 1004418177973239864) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 221207) (lf 109964249595948) (lf 9002839861568947552294) (lf 221207)) (node (lf 1548473) (lf 1008906382558543900) (lf 1548473) (lf 1548473)) (node (lf 105181121517887267174711324) (lf 9150548943038434689100) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3482023) (lf 1004423677276291154) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3293449) (lf 1098997064119607384) (lf 286725)) (node (lf 778263) (lf 136350381572140) (lf 7969876236634862157862) (lf 778263)) (node (lf 140750106329248) (lf 7896107269240841109532) (lf 140750106329248) (lf 140750106329248)) (node (lf 139103053766861) (lf 123158993436748) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 79791760605869319544422404) (lf 3227955) (lf 7453151215494289850380) (lf 79791760605869319544422404)) (node (lf 1333096278779019300) (lf 119859854393428) (lf 9002956965054864048184) (lf 1333096278779019300)) (node (lf 972888033719779464) (lf 981894675969933352) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1884360) (lf 945830694914506760) (lf 1884360) (lf 1884360))) (node (node (lf 10035172900632860393480) (lf 3178841) (lf 6789149498030877360148) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 981863889644453904) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523123217) (lf 113255335444524) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104933028083) (lf 1004411579561197604) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 48932092846089) (lf 107212852920344) (lf 6789167521225479897124) (lf 48932092846089)) (node (lf 66524279136297) (lf 112155823800344) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061571222) (lf 1116991671688364084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 1004410481660166204) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597579) (lf 3293461) (lf 7748299118475156291592) (lf 1597579)) (node (lf 2214830097) (lf 819754099167117364) (lf 7969840210036866383914) (lf 2214830097)) (node (lf 112713432342661) (lf 1134992876326518812) (lf 112713432342661) (lf 112713432342661)) (node (lf 778319) (lf 123159127654478) (lf 778319) (lf 778319))) (node (node (lf 9597722763) (lf 3506491) (lf 747674509326467084) (lf 9597722763)) (node (lf 1053944578863022218) (lf 136354475827320) (lf 891820483728162884) (lf 1053944578863022218)) (node (lf 120410416439435) (lf 7516880936) (lf 120410416439435) (lf 120410416439435)) (node (lf 2064618) (lf 1004406080392364044) (lf 2064618) (lf 2064618))) (node (node (lf 5570453523) (lf 3309923) (lf 7969795161945964691476) (lf 5570453523)) (node (lf 64325524299797) (lf 85767544340504) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410953375891) (lf 136354475212844) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 1004413778718703654) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627475) (lf 15033983000) (lf 9002812838871671652388) (lf 12550627475)) (node (lf 67624059232299) (lf 123159664312344) (lf 67624059232299) (lf 67624059232299)) (node (lf 12691900403601495457816) (lf 102262098264122) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16980353213) (lf 107757508788287) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 10000343173) (lf 3473695) (lf 6789167505832317108232) (lf 10000343173)) (node (lf 1351717) (lf 1116999922186387510) (lf 9002857882564526833714) (lf 1351717)) (node (lf 127008023060679) (lf 113254932512808) (lf 127008023060679) (lf 127008023060679)) (node (lf 876647) (lf 138546787516500) (lf 876647) (lf 876647))) (node (node (lf 81000833945388945089052676) (lf 3375433) (lf 7969822179145682452492) (lf 81000833945388945089052676)) (node (lf 11745452175) (lf 918813493921382416) (lf 1098987168514834502) (lf 11745452175)) (node (lf 51132727140365) (lf 810743593928343596) (lf 51132727140365) (lf 51132727140365)) (node (lf 202318730371182) (lf 747678908379611156) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 46731190542357) (lf 3408249) (lf 7969840197942238478356) (lf 46731190542357)) (node (lf 134702591025301) (lf 100059182366744) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 8043744282121173909550) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130805) (lf 972870984376451114) (lf 16712130805) (lf 16712130805))) (node (node (lf 85837127663781805736280076) (lf 123156242333724) (lf 7453367401470543560740) (lf 85837127663781805736280076)) (node (lf 1126003273486385306) (lf 85769423487004) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 104576584825608357357895706) (lf 963880277192114248) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105567) (lf 972886377539240006) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208302727) (lf 3522857) (lf 7969840191345168711688) (lf 11208302727)) (node (lf 56628540153895) (lf 112161125466188) (lf 882806687403638840) (lf 56628540153895)) (node (lf 48933703852101) (lf 98961684070440) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564517) (lf 1135043460572610680) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3244369) (lf 7969903243938975268876) (lf 1171471)) (node (lf 102816619602099) (lf 810727105280507920) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523139655) (lf 123157516566572) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315731) (lf 122605479264276) (lf 16846315731) (lf 16846315731))) (node (node (lf 3691192343) (lf 3383707) (lf 972858889278717972) (lf 3691192343)) (node (lf 101717107957927) (lf 963869282075574296) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 1008919578308886580) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615675) (lf 1004423675128807474) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730837) (lf 119859854393384) (lf 8117540260117842952228) (lf 121508719730837)) (node (lf 103916399665309) (lf 1134992876326191132) (lf 103916399665309) (lf 103916399665309)) (node (lf 51133398294557) (lf 8043708269816829296716) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105593) (lf 115455096930384) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 5460866824533992112136) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 837765199141748782) (lf 1098969576328790054) (lf 1319067)) (node (lf 680003) (lf 7896125283639350624284) (lf 680003) (lf 680003)) (node (lf 123709890863261) (lf 963883575726997582) (lf 123709890863261) (lf 123709890863261))) (node (node (lf 110510650499205) (lf 3408183) (lf 6125057699778824273932) (lf 110510650499205)) (node (lf 1400875) (lf 136352529055828) (lf 882808886426894396) (lf 1400875)) (node (lf 50033081278475) (lf 112155823800360) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 990866691188293640) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035389081661512728584) (lf 3391835) (lf 7748380189865518874644) (lf 10035389081661512728584)) (node (lf 64325524299827) (lf 1008923973939544080) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843418129) (lf 117653516222508) (lf 62127843418129) (lf 62127843418129)) (node (lf 1135043461982863540) (lf 122606553006116) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 84628054252196339615170568) (lf 100066497314840) (lf 7748398213060121411620) (lf 84628054252196339615170568)) (node (lf 66524279119897) (lf 1117004865827602456) (lf 66524279119897) (lf 66524279119897)) (node (lf 48934106603593) (lf 918834385179476022) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599029) (lf 103360469008444) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1089541) (lf 3424537) (lf 6567779555349635563528) (lf 1089541)) (node (lf 15100813469) (lf 963877534721294388) (lf 972870983906623530) (lf 15100813469)) (node (lf 109964384813188) (lf 9150548916650155622428) (lf 109964384813188) (lf 109964384813188)) (node (lf 1827023) (lf 981902372551442516) (lf 1827023) (lf 1827023))) (node (node (lf 11476787339) (lf 3178821) (lf 765688907835981836) (lf 11476787339)) (node (lf 33538124898317) (lf 810727101253746704) (lf 8117477227315245695044) (lf 33538124898317)) (node (lf 8634004080183119200394) (lf 117655261069352) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 909804096918732812) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3441009) (lf 7305739396888977145876) (lf 14161191059)) (node (lf 134702591025331) (lf 2953117720) (lf 134702591025331) (lf 134702591025331)) (node (lf 981902380672499858) (lf 810743596075876398) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 972868785353195558) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 89620667007004) (lf 7453313358275015016484) (lf 14698373275)) (node (lf 103916399648939) (lf 1117012562409111576) (lf 103916399648939) (lf 103916399648939)) (node (lf 136904298930391) (lf 1008926175781404730) (lf 136904298930391) (lf 136904298930391)) (node (lf 1056879) (lf 1004418178778546244) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11074117765) (lf 3195173) (lf 801715505831755784) (lf 11074117765)) (node (lf 88253503491431971867082756) (lf 918844288233209928) (lf 9002920932959310135346) (lf 88253503491431971867082756)) (node (lf 8486466157489772093634) (lf 136347495268392) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925351) (lf 9298140915524447191126) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787531) (lf 3244363) (lf 7305757406889440149516) (lf 112709673787531)) (node (lf 16040452239) (lf 1116971880478474256) (lf 8117540281008563880010) (lf 16040452239)) (node (lf 121509793849541) (lf 95665028186156) (lf 121509793849541) (lf 121509793849541)) (node (lf 202318730371152) (lf 828743701672427540) (lf 202318730371152) (lf 202318730371152))) (node (node (lf 83418980840616371656237074) (lf 3506553) (lf 7453367392674450538516) (lf 83418980840616371656237074)) (node (lf 134702322458773) (lf 5637505048) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133264076821) (lf 1008906384169156660) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130745) (lf 1099000916034355242) (lf 16712130745) (lf 16712130745))) (node (node (lf 103914386186389) (lf 1116982328255512604) (lf 8117450188125295378468) (lf 103914386186389)) (node (lf 33539064504349) (lf 810733698323677212) (lf 33539064504349) (lf 33539064504349)) (node (lf 138003542139083) (lf 1135017065582329928) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023663) (lf 1098987168514957382) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208417415) (lf 3309867) (lf 7748515291257270468616) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 123158993854540) (lf 9002893914660080746552) (lf 88859811120685952352403462)) (node (lf 12101460473106039095304) (lf 1135006070465789992) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1958119) (lf 747672311309844488) (lf 1958119) (lf 1958119))) (node (node (lf 9731956875) (lf 3227987) (lf 990868890010124300) (lf 9731956875)) (node (lf 133603213615283) (lf 837748701165731856) (lf 133603213615283) (lf 133603213615283)) (node (lf 113813078204559) (lf 102260219002924) (lf 113813078204559) (lf 113813078204559)) (node (lf 2007157) (lf 1004421474092253204) (lf 2007157) (lf 2007157))) (node (node (lf 14429642899) (lf 107212047581200) (lf 8117513229723985657876) (lf 14429642899)) (node (lf 135802102669479) (lf 1116991671687872536) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 123157382594612) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599003) (lf 1004410481391730744) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615939724) (lf 136350381572136) (lf 6789203551122010554406) (lf 8117414157133615939724)) (node (lf 16980091061) (lf 7527082315773431414812) (lf 16980091061) (lf 16980091061)) (node (lf 68725718556749) (lf 963882476215369804) (lf 68725718556749) (lf 68725718556749)) (node (lf 3219847) (lf 120952655151184) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 6936606350433440595976) (lf 1335429)) (node (lf 1269911) (lf 95668451049518) (lf 801734197529428010) (lf 1269911)) (node (lf 1728707) (lf 9298077833243826683932) (lf 1728707) (lf 1728707)) (node (lf 1008927827197264028) (lf 8043744299713359953998) (lf 1008927827197264028) (lf 1008927827197264028))) (node (node (lf 109960357789828) (lf 3522871) (lf 7453223273088327909388) (lf 109960357789828)) (node (lf 90068884478223274941366282) (lf 123159665205334) (lf 9002893916859104002108) (lf 90068884478223274941366282)) (node (lf 99740291233316286277107722) (lf 1135019264605519912) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1925291) (lf 666609717040283660) (lf 1925291) (lf 1925291))) (node (node (lf 88520417976457) (lf 3178845) (lf 6936741465019331723284) (lf 88520417976457)) (node (lf 33538930286629) (lf 9150566924451595370512) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 981902372551442476) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 1098968476817285156) (lf 2023543) (lf 2023543))) (node (node (lf 3959660571) (lf 112161125400600) (lf 6789203550022498926628) (lf 3959660571)) (node (lf 12416639157) (lf 123159127375896) (lf 12416639157) (lf 12416639157)) (node (lf 48934106505241) (lf 1008923976489680950) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980598973) (lf 990895278490615868) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 7305649318299359805448) (lf 4630585349)) (node (lf 303139) (lf 1135014320561684532) (lf 6936804531906789441586) (lf 303139)) (node (lf 98531217821735768226848834) (lf 1117015863360159772) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1013431976714764448) (lf 1135024762163740756) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 13624500363) (lf 3293509) (lf 9002776796880513089548) (lf 13624500363)) (node (lf 1351112876580225036) (lf 123154966183952) (lf 1098986069003206724) (lf 1351112876580225036)) (node (lf 44535388921925) (lf 1117012562409111592) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449731119) (lf 945832893937762316) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 3539313) (lf 7969822183543728963604) (lf 14161240211)) (node (lf 99517816152213) (lf 112155286634520) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133264076883) (lf 900815588623450158) (lf 51133264076883) (lf 51133264076883)) (node (lf 70926621122617) (lf 1099000915765919782) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 51129505521677) (lf 878300893853155356) (lf 8117396144929766834212) (lf 51129505521677)) (node (lf 138001394393259) (lf 138553498501144) (lf 138001394393259) (lf 138001394393259)) (node (lf 136354476007638) (lf 7896125307828606435400) (lf 136354476007638) (lf 136354476007638)) (node (lf 1007711) (lf 1004423676336767044) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221798021) (lf 3326245) (lf 7305739390291907379208) (lf 13221798021)) (node (lf 88255274414894044026257412) (lf 963880284506996808) (lf 9002983983354093436978) (lf 88255274414894044026257412)) (node (lf 8486466157489704943750) (lf 927837185984806952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990891) (lf 1135024762163953750) (lf 1990891) (lf 1990891))) (node (node (lf 112710479126669) (lf 3490125) (lf 8117414146134136815628) (lf 112710479126669)) (node (lf 1425552) (lf 927820693310373904) (lf 8117540285406610391122) (lf 1425552)) (node (lf 121509793849485) (lf 918833285130780716) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255332403) (lf 1004406080929234964) (lf 8255332403) (lf 8255332403))) (node (node (lf 99516339626131) (lf 3375485) (lf 8117450179329202356244) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 136347495268376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327672045637) (lf 8043681235024925491252) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114361) (lf 891810589130145842) (lf 16712114361) (lf 16712114361))) (node (node (lf 121508719730843) (lf 95668450738216) (lf 7969903257133114802212) (lf 121508719730843)) (node (lf 68723570860061) (lf 918820090991181852) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675210) (lf 9298122893429356281928) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105473) (lf 945866978798223434) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122313) (lf 3506477) (lf 7969885227341442498568) (lf 1122313)) (node (lf 1035923583015338118) (lf 113262784577614) (lf 909828285167910968) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 100063074762792) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 1004403881100640264) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222795) (lf 3375445) (lf 6272631656766815633428) (lf 11745222795)) (node (lf 6863008549520194945170) (lf 1008916277358034960) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999912930287337614) (lf 123158724673580) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329300565) (lf 1099000914557960212) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 963870385950048390) (lf 918823943845543952) (lf 9003001981259928535060) (lf 963870385950048390)) (node (lf 1107986675685277862) (lf 918836583665713176) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 119311441649815) (lf 8043744285419708792884) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250203) (lf 101161445752888) (lf 16846250203) (lf 16846250203))) (node (node (lf 270359) (lf 107214463729708) (lf 828753596270444582) (lf 270359)) (node (lf 516155) (lf 9150395794262824747036) (lf 516155) (lf 516155)) (node (lf 12839492372788973043788) (lf 1135019264605585484) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3318163) (lf 972892974609006674) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 6789068426640514777096) (lf 1335431)) (node (lf 1826967) (lf 123158389964846) (lf 828755795293700138) (lf 1826967)) (node (lf 97926090784102505085681668) (lf 1008919576698273820) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1135030266232406172) (lf 1008926177123582030) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 2885787659) (lf 3359035) (lf 8117306059743079727116) (lf 2885787659)) (node (lf 129204361715851) (lf 1117012567442522202) (lf 1098981670956695612) (lf 129204361715851)) (node (lf 113813212455051) (lf 1117005965339246632) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 1004396184787566604) (lf 16846250155) (lf 16846250155))) (node (node (lf 720655664502898824) (lf 3318163) (lf 6936777493816350752788) (lf 720655664502898824)) (node (lf 64325255864357) (lf 85764859985944) (lf 64325255864357) (lf 64325255864357)) (node (lf 102158438002440724053245970) (lf 123159932780588) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 1004403883113906214) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537361555) (lf 13086916632) (lf 7453286336677250744356) (lf 10537361555)) (node (lf 136351858475188) (lf 7516880920) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526426865689) (lf 918836584202731578) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249050813) (lf 891820484734795844) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 6789149491433807593480) (lf 2483200005)) (node (lf 1351843) (lf 107214598209590) (lf 8117396152626348228658) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 100059182366760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843877) (lf 15033303124) (lf 843877) (lf 843877))) (node (node (lf 24740957921293) (lf 3227975) (lf 6936804511016068513804) (lf 24740957921293)) (node (lf 11142328850567594852390) (lf 702640712344371216) (lf 8117540277710028996676) (lf 11142328850567594852390)) (node (lf 42336231399437) (lf 138553498501160) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 1004423672578670604) (lf 16040911023) (lf 16040911023))) (node (node (lf 29138736029715) (lf 3309941) (lf 7305757411287486660628) (lf 29138736029715)) (node (lf 103916265447573) (lf 7516520472) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995625029) (lf 123156979941422) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445950812216) (lf 891806191083634730) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51131384569869) (lf 900827138327379996) (lf 7969840206738331500580) (lf 51131384569869)) (node (lf 138001260044443) (lf 837755296490520604) (lf 138001260044443) (lf 138001260044443)) (node (lf 1794139) (lf 8043708267617806041160) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 1004413780866187334) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 7969822176946659196936) (lf 2617368583)) (node (lf 98967120789636) (lf 123158725681224) (lf 8117414170323392626744) (lf 98967120789636)) (node (lf 40136939708425) (lf 819754091852234792) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 1135030266030424154) (lf 1990819) (lf 1990819))) (node (node (lf 918813498284261508) (lf 3490127) (lf 7969876222341210996748) (lf 918813498284261508)) (node (lf 63225878470707) (lf 7379508356586416799760) (lf 63225878470707) (lf 63225878470707)) (node (lf 13758931085) (lf 123157382332460) (lf 13758931085) (lf 13758931085)) (node (lf 16443662547) (lf 1004411578487455764) (lf 16443662547) (lf 16443662547))) (node (node (lf 98966516703378) (lf 3473789) (lf 7748542319452104507412) (lf 98966516703378)) (node (lf 31339772796967) (lf 819754091852234776) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 918833285667848244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16711884985) (lf 122607492530226) (lf 16711884985) (lf 16711884985))) (node (node (lf 103914654638221) (lf 107214597963816) (lf 990882084149657636) (lf 103914654638221)) (node (lf 68723570745373) (lf 981870486713892892) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956382669815962) (lf 123158725001288) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050873) (lf 990902975072010314) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 40134926082057) (lf 3440943) (lf 9002956938666584981512) (lf 40134926082057)) (node (lf 22542605918217) (lf 123159128334414) (lf 972878680488017976) (lf 22542605918217)) (node (lf 14564270277) (lf 102262098051112) (lf 14564270277) (lf 14564270277)) (node (lf 15503777959) (lf 891787499385962504) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892968591) (lf 3359063) (lf 7231862348601457147924) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 927820693713305616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523156041) (lf 963882476215304236) (lf 44535523156041) (lf 44535523156041)) (node (lf 112434676557187077582258228) (lf 1004403882979688484) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 31337759285257) (lf 123158389719056) (lf 6936723459416915230756) (lf 31337759285257)) (node (lf 1515577) (lf 963880277192015896) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 9150566944242804670516) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 1004421476508172344) (lf 2072701) (lf 2072701))) (node (node (lf 221199) (lf 13086916652) (lf 7305757421183091310630) (lf 221199)) (node (lf 1548449) (lf 837755298235498524) (lf 1548449) (lf 1548449)) (node (lf 12839492372788570325020) (lf 9298122895628379537484) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 3178761) (lf 1098993765584724050) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p37682 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c04a1bc423286b22dc49f52118246502a887d10f242150ce16380af054921869c98860a863209c49f542f80e619fc22b542d848a1dc43b582fea85703ec07b802c8847102421154298032096aa13c65300424e42902d2050a7615542a89152a40b48142a4854522a948168b6855d257144463b7860b0f5114c620b8530a217442c903855d2221442e2aa85512215443ea13910f0aba4812a13c5490a8a442aa12c23f0cea096c0088278a847065c0e254218a924aea420c8ad1081507e0ce87690a321712a0ec771078510be025842ea83719d434454198b3e16445d3494992962522a0bc6750d0950560339413808e0242a08c2c50545503e8ac92c10a7a4af2a06d1772586151c96d540b881201040a893cb084514c63758530a81318b439584470b11484688992110a8e4822298c1390a61026e026809aa80f194c01082788863014421854058092019c0485403825e14caa00c019004202429ffc04702ba4ff600e8090a7f34fe478a53fb8c5a18a42db53f99e2214dc78953f780ce09e29fac62b0c5a14b29f9c67d0cf21f52171c23d05c54fc620b812f0a614fbe3b883c4a7db1f8c20353eb882e14c2403c91f100d4fa60238096a7cf104c23c867308a54c5e120867504e921ee98b887aa7cb1dc41e353e3834607ba9f0c6a1016e0a9a9ebd3d705314f7e35f86bb0cc5107e204841e853308ec04f82989a47348c61980bf162d4f762d08dd2a7b716642cb8de0a7b34f640c3818121054f66863817f21154abe26384c509764aba9ebc8691015411e8239115030248829eac7db0f0d1fde206868f0fee4f4e11d80a50531097e11f825e916f247c45b425d80ae0972413c91f104d4f461c8870084bf013c12f53cf8f461c3a9e6c7a50e294f2e45c8829915620a29e4c05704b54f1e32786510ef94c1e33f9306a78b052c0e253c38cea03929e0c7cb0f9209c41be93bf843a0b4a27cc62901ea13e29dec7e9046a101a9ddc7e90c754ee635983fb01d20b029dbc95912b624b29d2c23f069e4e929dac86910994ece4428820a76303943ef87d4a75f104c317862d08ad18f63f4863ca75b1d3c3ae87d4a75706042aa8150a753029414b488592a622129d3c23f06864e96029825c8c7b18a411a863ca74703d408f53a1827214d21b1c3f906c54e7e40088b0a73b00dc210539b882601b407f845684ef090403982cd04ed4e661b3930685e700b498582f306f14e5e05684aca72b18b4986802d033e088a9c9c96710f520e64ad88388edb1c6c9be40e58eda1dac33140e181c2004c0725391848209da9c7c0ad095d4c1e1209306a71b1d5c342538b83fe04329c4c1990b8d4e1e35986cca70b1acc13182c2a64318bc07f9320a70702b425853818d2a1aa29bfc04f04b54df61fc82630d660b0c1028364a6f70134991802ca6f318ac3bd87d4885b015421653778dd604e417d41f38db6198c390871083e307c410781f2a6eb0c542ae812302a54dce336806108794dc6042936f909e20064aa8800a6db0464048536b825a4da602681e302b54d9e47f896710554d963f688aea6c708dc19282ab04ad4d8606d81cd03b2088a9afc2bb02020b5a9aec11901b51fce3f9893d0e054d6e397817506f1232e4658953115d4d660138013085d094e01e823b055a19a412953578cca01042ae84248863137421853558dd21dec17e53538a9204940a953518cce0ca412b534f8e5e05d42c3534d90a620964948824a6971d1c3a887d4a6930144216534782d21c649a2c19126871d0c9a0c8331242253a99fc6970cc6009c153533d890a026299dc3f902ce1c6c1b293398e864cde4468967128905963b785da82bf059400a815e813702ac06d40998136004404c53358c5218f2999c74d0eb61f52998c67506da01bc13c532fa646056a996d32d22960d14895532d86960cf489d532b86960cc48945329882211fc217531d8cc61b0c36e87d4800f001c002931ca64f02ac16282a4a64b056c01193230236036a991c12b0252088a990c6c109f14c7e31786c109f910ae208842aa5f7091419d92faa63b1b54171531b8c5e13e2461c91f11854c663df86cd12ca4c5e4b3892a9177254c46547ed8fda22ea98ac411086121a64a98868913b1fbc46647fb8ff62272478c7f311e122f626d843091131fcc44447ef8fde22f2989c8cf128623ba469c411085d1fde24a87f710dd216e4aa885a910f04b40b147f78fee234a435c85b12aa21aa42cc95310b1096e11f825a90db221c4a1886ca62308fc12f481b9266206a987c22b01a607aa986c16f02e600b2985c17102da00b2984c76f034a176a983c07304f14c16315849b09f1082610481ff0ece0eb4981c7892603227c4b389568ffb1ff449886caa5ff0cb409682faa5fb153429d91e2a5f704b437082faa5f3084410b81eea4f74be493684bf24f54be626084c924c94bde109821903dd4bce2ab853f250d4bc611b8252a5df4bc497992eea5d74bac97b8303062e468297bd243060a46ea979d2f323860c1492352f1a5e20c6c1818317234d4bd60d183c4a5e70c2418f9198a5df4bbc978d2f1061e0c948cb52f1a3720c2c92052efa35248dc1899260a5db14146f452eba47246c4185925aa5d301ac0378222a5cf39742c88e48a5bf014496f52e5809a058a971c5390a9645ba970c4090aa6107a96fc4d30861) (ReplayFast.packedGroup 6 0x18ea9a8cd8328e6361c15b8d890fb60f2c11a86c9125a24a431d85e10c024d443c4547397ee361c15b8d89079651cc6ae85050a2235ac6c18ae9046618ec2f086011afe0664a3ac7650fb61e244b0895f115624c42e386c709121abc27c547397ee0adc1e588491b0551c624d9469835e1dec2ee545d888213da424cd89046a18f45b7863b109216b411286011ae651746bd8d7f106e2434a2a545d8c0235fc6b981990f5f051c0e246cf831620d448a42b7a8ba1ab4a388c6d1b0e35746b1850b19c603143648935103a0adc574822700fa044215bcce307ca35441e58d871ac6357428586c9125a21cc15b829128d11b2636787af0d915176a2e8d82a8e30fc45fb546985aa34c2a2ecd631b0e31b4356945d28b62fdaa2ec3cb28ba2ba411380c10a1e51c440b883907ca08d46a8884928d151c6088946f80f22dbaa2ec233109251745b7546d8c0a18eaa2dc61128b551ae99082d6a8d3065c0e354678d6210d42755465846a18eaa31c2330c75518606282b8a8bf20e4416545d844a08cc99a863b0b1a16b43018d731af635fc0a38169033214640e2883b106e240c486856b0f661712a2dc22f0c7511be21a846ea8b307fc1d654578ece1e22a2ac1990eca514e28c85c4a8a3207c087544f8be635caa26c6b70585512e33a93f6a89319cc344544790ce24da9d4d3a9021d511647888b4a87f1d942e254398d621b129dbd3b70f1150ce06b81eaa83f08bc99a541180a64c42a07c079017e04429e1c06300ca088a424c5e10c751fd63fa8848a77708343df53ab821a4ea6365881f903e24da9cec04501b64e2600d8090a70f1994a1c5375888216229b1c0eb021d4d860249310a6a31d946bf534782721bac17e533f802200740b15325809a4c9299dc04d26c14cae120943e8edb0e1c3b653278b324d1a970d205281d25ae01993aa92d31f6c9c3496787124cea4b2c243267d256e311941e8fef02943fb4959848250424aac6292775254e12093c2929710249ce49438d1e4ea249ec623271124ce01f93509243199c9b1491f80824dd2489c349265512661219326849f08dc12742c187f60b0214bc23b052d10de20684988817102c21b443d881610f21b2c3f906c909b611c826c84d708e41354269847209a2137c23904dd0b0e1fd82c2857b0fec15e4495881a12521b0c3f906c10afe1fd82be84ab08dc12a4251846e094212bc23704ad0b9611e82e485c308f4170442188121082456c04125c11076204841c884b1024212451f881e147a21cc40b087110ee205843a887f102c21f451b881e146a291c40f0a451476207851c8b8f188c2e344e98c4e13a22e1c6230b85210e4568842915322b44544897915a225a43cc8ad10f1219e4568866906b22b441a481f915a207a106c921041923ee49088fa907f248441f48d79242235a46fc92111bd22ae4908912903b248440e4833924220ca007c8ab001d215e4558856902722ac4094809915620223fac91f0fe9204648f881091e7247c4794931926624c2440c933110121d6499887490cb24cc43249039296240a464c94b119124a64ad8958921f256c48748f992b623e2450c95b114121ce4ad88729247259c49147f992ce1fe2486c967121923fe4b388fe91b3259c46c489f92ce227a446c9671119249e494893c923b24a448e490b9252242a44dc9291135246e4a1891a91cf250c47348cf9286233a407c943101d24264aa890891cb2554472489992aa2262425c95310951fae4a987ea91d7254c47547bf92d61efa492c9690f7d248e4b287be8c9b2494326484b92461932424c9270c990836424820c908f211c1064843909608323fcc8430419003e3fc800e8feb1fd400747f18fe2003a3f5c7eb001d0ea61fb83a887570fdc1d543ad87ee0eb22e2c6230b8915ae312856a8ad318942b4456d8c4a15b2275c62709d54bb628592ec892710342494497881a125a248c40d092114862078520a5c7154c971542f848650ca45ec411117910be208842e82cb18ac0b253f784824fda218c4110861500e20b9402a73319fc9cc53d38d1e4f4a9cbc415272d4e8637593a0a70710549c1535788124d5a9aac24526a94e3e20a938ea6e7102c9b9442d882210b29a4c41126914c26305930884b308fc12c44fd8c5e13f2150c24305410a9612182a48547090c15152df882a4b7a2ebc62b0bad10a620884288967105425944ad882a12b2255c41509554bfe12292fe89ef18bc27b44f58c5e13d227dc62f09f514b620b852c84f3090413c4275848209d213dc24104f50a9e12182a685ef091417b42fb848a0bea29ac4170a6914be20b852e84e709041394455882611522c5c62d0b15162631685888b0f18b42c342ff848a0bfa17cc24505f10bf612282fc8553090c15444578826115a229c41308a5113e209844e88a3104c22844af882a12ba258c415096114ce20b85328b0718b42c145858c5a161231cc6290c71177e31585de8bb718ac2ed45d98c5617622eec62b0bb918de31486368c6b18a431a463b8c5218eaa03c413285d4fd620b93f4a7c3090c9f046618cc2501a12ec23f04b94d3e316934ea6ef09149bb533184824cc2a21c055262951060f3815e905f252c417543f8cea09e213bc67f04ed2116422820ca87b1a14328870e90c7252c431490592422412448c94b112150eea1a8700a873)) (q (ReplayFast.packedGroup 6 0x4bc2294c5290b151b9637486e4aa8744cc94183292361093e01f824eaa831c642ca873aaa7f1acc28886ccaa7b084c98d553b842e177aa47d31b09f61294a47553981ae08ac0f75537806a0a0c333831f26df021c9b78254aa6b4e7c20f5533a6860632a98c1af0ef6176aa97c0ef01e200b2a96c7e52a4951be3f0946eaa57065c3b383aaaa5308d44aa55278e5a0df2a92c22f0c71548e1199334aa431c740b58364aa3f0f7c14894baaa3b05a438c856a91472244451551b8bea35aaa8cc669084535ae1eb8d6aaa2f4c2c01682e906f14dee055824326f554562f685e71c85544e1c481670e360d929eec5990b3e38c29edd3db176a2e0c2ca8ba6a7b74f6c9ee8e52aa2306f40df908a91fb05d42c548f78e321cfa099c1370266088a41ac04702b907f62af88f711fa243441a85c503fa062aa87c1a3044554360d183c6a9a3069425085dc9cc701eca684c6d854a1ae46364b1b9cc62c6c2848e28aa171b0407f84faaa1319942109507a86a1beaa49c2912925541602a8160aa0702aca80c697054953fe0d193eea9fb1b8438854fb8332179c9e254f9843250bc1e354f7844e1f6c06094bea717089c40e883f271553d602280daa9e7016c13654f18d3e0a9aa77c1fd075953b60a28225038953ae3b28788a93b52740e54d7b9af60712a74c7c90e521cbc9f885daa9cf011c04954e582da0dd2a71c12d05ed53860ba858884130a4410453b9882e10542ec4d7385224ee46b983aca9bf128c0d685dca967126c6c45495a8be0702a3fc7db044e02fc9d548dda9662372470c84311c1206640c81889b131f043e28d878bba360e10c931a9aff258c0e34d7b907e229a6b9c8a110f935ae0cb8767292a071a6b1c9630f0d357602680da9aa30eb42e388ab114d338e10c85dc96df0324574c8131171132e0f892f703de132c08f484980d24fa2265c047011a534a15bc2b71092360c1178954856f2124a708ae90456537c6b184cb056e361c2808d831ad618a4a2d80f51b122dbc67183d51aa20b549de81a304460e7c1b483c507821f2c3bc84f9016e0a925b7c4cb1092537c6b18d871b06516c6c487db29c22ba42808d6b01ea142c6ae863d28b636243028d7f0eca17843c4895d120635cc2c685ad16de35ec28c816928fe15a4244843309ed5386a6f8d630996143c6c354df9092183c6c154dda6460582a6cc047278600b2a4dd2a3228e15749495475a78602429a8c04b085531b6350931a97ef19ec22a49698ede4d42424cbf709960adc4b482311b0e31b405d8d83277a1fa431e863b06fe16342f08849295a180c6b18d7f1ae6142c0cc8d5d0b5a2dbc6bd8225028e05a4a4e81c2909325a45fb88491b05513e22284f69a6324c43634c6d92d20adc6c3823117ee132c6c193bd0fd218f431d837f0b1a17846718849295a180c6b18d7f1ae6031428081991ad64e8c5b78077044a051c0c9945f038521263568ce31b0e36241ef87e9099608c431d85e10c0221246bf8d5d03321414a3a8d6a92d32fdc5748d87044e132c15b850f0a22360c6b18d5d046a4ef43f4863d0c761834300837f0b1a16b42f08d891afe35cc5b78d7b028e51540b4949b1221235e02381608997132ca6f8c6d099608aca6c44cd835e0f12265cbf71a62358c6718d8312d21f84636944f023618ec3018d7f1ae6178499a8113018a361c364858d125e24d448188d7099a132c20d8489091635746b585ad09ee2dbc6bd843302d214642b4544f99c634c46b18bf7018a35cc5b7815f028e42229dbc6570e2134c66368969295a360a4b4cd890d5a25a45fb82b719c60f7ca2749698bc22fdc6368d830c0235fc3b28ce307be0b546988d870fb64edc4b44c6d98da5374a6fd45b1b055376636822d29b3360c3f4863b0c1e1ab2a37c60d0c7531b6a6c8d890fc6338c5748bf7017e089c6368d83046a18eca3785e10c0604446b98d7f102e066441c8b6f29b7051c0e154d999c62ba45fb80bf056e0f7c86980e1056e338c57480bf07be434c6c187e9046a138431d544fa89e4a72a6bd4ab0845535635880eb2755516e3f0945aa72b034c9ca54b9832e52e29c2c6b3270a21ec36554d3833e068401654b987ae52e2a68c1670321533e0d281eea99b1b7c9f8481f80fa1b2440f811091b7243c46d54cb92561b2aa64c07d2751531e39387d48dcb1b943ea54c58d6e0b02a61c22d27c5530601e80caa97f03a435993aaa97b1f3c16954bb832e52e63b383aca96f1a5c15154b585220eb2a59c9030ad952c603d810ea95f06949a854a9817e52a2a56c7e10c1a518a40cc82f103152ae42b88b8a95303a4148810d27724e4c40a54a7a6160deaa52c0ed09d5528e3bd85dea943051c0c6549f809a037217ac775034e0bd41e4549d9076526e417818ca933243441b549790722112a4ac78912c721044b15493833a1da41d654918cea5232a47c4430cc552360339390a7174e2c0e3548b8cea4e42a44c1690321521e0d285dca90b1ac427442b788020adaa41c67f08a9520610c811ea8ff17843028d7f1ae61d9428c87890b8651f64558960a8cb51f43c453518936177215bc2b726a251946c1547d8f6a1b1aa32c60d28c94d4615b935128e6360aa3dc49b264151e62198486a8ef1d9c4b486b3052251664959393113e516416042098ece1e24104895727260b02a39c22f0c1e) (q (ReplayFast.packedGroup 6 0x142435884eaadcf08d431b564d80865932b72c0ab054d5b8e11580d727455b861168406ada714f42aa85532da63eeab0bd6171d555b7e36a82e2adbb0ca418a8efcadb714dc71756d9a72e3f72b6bc5652aa95b56210894b008639b2b69d6131f5d5b463148ca4ad9f4f2c0a956cd9d3606ec78a56cb8d2e5abab64d51d2d8f23dcb62c8ff12895b0e18e8254a79f4f3c3d196c18cae1a9ab5fd6bf1dfa0c8c7a956bf86220c3478056bd858a0a82b5dc62d0c5614bc00a88d2a76b00042114933846e24cc9da8942ad730b141e356b78a023272b1cc4d12c715ad62ad854f20115ace0f48618ab2700ccac956698c5a18bcb3456658c5a18bcb3256b188e6599ab57c7a30d4d5ab60f18d5cad57116446955bd824a14f4ade55f5910a08f442582e50d1a57d21a2c34526c15aa60f1815ead4f0d1c0f2815e9ce318b43178e81280e39c2b52c62d0c5e3dc4a038f1ead470cb4b1656a190b21ffab4fc12d2d3b01340b0559580865652b4dc0ab05495a6634b8498ad2f3d9c9b58f98ad2b1d649fd5693ad260c1418b8f52ad273dac1858f50ac37586c5b5569180ce5a3e022936cad1b0144469568b8c5618bc2699396ad130cf498856878046004c0ae5685855e06fc06556838bda38e2b40c6d30e0159fe28c8e10acfb0c040af567b8f4658aab3cc30102c159de2738842aceb15947b85673808e4ff40b0563f836658fab20c1e70c5218acb20567186924c42b05c6290c56582ab37c697054d59b6314862b2cd71e8430a56699df2501c783555f8dc20cecaaf4ae995d21082454c6290c5622a43d28614accf18a431685b491c3238427456278c5a18bcb1356659e4a501c7d05663ac323ebab30c62d0c5e3cc4a038fc8ac3b18b4315961cacbf04b417e56539d22594c7e6565d9e66501c7e6565b8f463e62b08c6290c56179c70055cf8d2e1a9aab9c34b262152ee370812d06760bf29d7c6692b9d244626a96028c3718a431584e10f42186a454c4310c52085410d862b28865842421c0610cda10ea36bc0512ae51716316862b0a5e4fd400e8651275d003e36a88290cca102418a891f02461c0c380822503321b5c17282e30bda17141eb81671222245444888a91086544c00794baacb30e4499356538c5a18bcb2947f38fe622d2b2bc6290c561e842708614acab137ca21565380d211dc228565189b6510ab27c4bf0849593621294ab2b9d14d632b8534aba7574c45c564b869a1c4ab24c6291c85591e315862f016e1a8425956458dc20bf2b21c4cf2c7159063d28618ac7f1dfc30c563d8036036ab1dc10509ce2acab1cc62b0c5e12b4b1bc013262958d610a821b2822097c0f556338c522e72b18c62d0c564e82b17c4c9084958b60968160ac571b8438954c581da5312b14c4c10376303ab13c47b2bfd5896314862d174d588e2d29621921222c2b0fc5392c323ae2b0ec12f0a69586e2cc8d78ac3318b4315960eac2f151475c56158aba151c7618eb92c271b7c9fa561183d2185ab07c12f0a5d583639985b6a743105c9d0560b8f4e079c30c56098092096ab03c32904a958161a49410ac0718ac31796018d2a12aaaffc06908a157f63f086112a4957ee4a48742927f1dec0d783c6800f199449c893f110a22dc00384228daf1b5c3b382e4a90701cca4155f987d24fbaa40c20f290157de3f29462abeb0e8415355f380c209aaaf8c75f0d11575633a95d4abdf19cc22955ed8cae0a9aaf5c4e715fd23ce479888a84af0c941588256abd31dbc2eb55e78d2e1aaaaf2c6970d51578e1629500abc31cac33155df8d2a12baaeec64f2721576e1629390abb306942ef55d787d60bf2aeac36704f1574e4148150aba3147c38085630e6616e247ec72f11f9573e0218256a9fb0ceca7e47f5809a058c133c02301c5099611c826504ce1fd2ae6c4d927011efeac387beab970604043557d89b255aa051c7590e29017e26b957c801f08e4051805f001d572602695c7825e0572ae2c6570e194ece091804102a24ecc17155c390b209aaae0c0150046037aadfc6510d11561626c9584ab7b060c0a855bb90225642adcc89d092956de00888d2ab6b1b7c9f555b3830e54daad8c25529561082ad7c7550d0556b69cf8422ab57158c9f555a98c9e1a92ad3c70d0cae1a92ad2c64f0d51568e09682feab434d040c6559f8d2a4e3aacec7a10e19566e4938700a4231574908559980ba021a9b7c03f02fe0a0c9b75597802200740b05595a9ae0952ac9c05d02fe021aac8c09f01910aa635080b70551563e3478494ab1b004498a558b8a3e562647888c0ab0f189c076820cab0b1a549c1558388ee10baac0c069012d55fe0c38086aafb17249c1557b8ade55e60348454892f02943478496aaef11fc345557590a6249c37e557389be4c52ab8c6df0e1955be23f8428aadb04e437582feaad71a54352535189064d42ab4c0512629559e02a9328a7a3014c12d48278daa048cab382e311162214413893927a20542ab3c385070e50c60a894310e0121464078850aacb079497255638f421c52ab0c6df2abf1e84389555d89b610a2aadc56f27e155662b784792aaf19cc22a55558db2049c28f5553825e0582240c481085d554612b8701124e214aaa7c483085d553636a8700aa971b7ca01551d8b325472aa4c3f70ece248aaa3cddf1b82142457b5545a956) (ReplayFast.packedGroup 6 0xc9c92d572d83465cb41e2581992622292c0bc7d302625db2beac4132fa96056929830b23c1604e8dd924306264a7ac08c6e105f55f5620a97d5301f03d427b47f787461fdabf5c6f52fd503c60788074a58b01bcbfb5077a0ee41e4959845f258960360bf9166b01719dc2275809861a4902c03d26122560c5491b580582962e82c01c6f52f3e2e8abd4d7b52f51600609692e4afab194cbea57f78f961f4c3e297f6afff02a40538222affb04d41d882f6aff71a6c15257f98166088abfbd3f304f55fd610b8378afe7004400d80e2afe339042ce8de0afdf05d4bd9837cafdb0134071802302b95f9e1c497e6afcb1f2c3e785252fc91fe63fc882aa6034c04a2b57eb8a32157abf4c69b05455eee0b487190b3e0e3cbdd57e78fb208942cf81470de25f7297ac7cb0f8a13843d442ef87ce0bbc97a57e585de1bb2bf1c66f0d0d4cde99b972eaacb04b4ab257e18a4a1bb23fcc1990ff15f7e32886570d855f760b3871b2b415f6e1088586899b0bbc26657d986f20ddc0b89390afaf06ac152579d8be65e723a2cd270e8a3442beac6590d854f160cb83cf27895f4e2d99522afa31a4435348f9848209141bb455f8b3e54742af88f912015f3eaa4876707ae255c3c357cd8cde1a12be5c5f32f9354ac1eb81971af55f1e3378682af8b1a4435456f18d7a5bc2be1c7d90de21cfabe0c60f28c55efe3e997bda6460572bddc1490dea5682bdcc04d02b95ede2c3858302e6114abdac4170826160abd9c245082e1bac3314a039402280c33157b185d60de2bd7c32723d15eb618a91a28e131f143e7870907321d82bd5d733168a2d3c0a58b1eaf534c342c457a785b21bb23a2c59f16a51d063a287ad0e815e9637a86f319555e0e2c497830b055e8e05782a4af434fac2ef48dd8bbe085c2c5416b81da05ac46e579f8de21bcc5b2579d8f0e258e4b181c4af371be415b48fb8de61bc463345618bde106c0a486f90f16158447d8960aeeb0314bba48dd886a1c7446e57998bde106c0a486f92f3206323c6c0c507be051c3c657998ac223e441657978c16521abbdd77b0e7d517ea2f8188ab43568439f5795875e0a8a3c6c5f50326258c3c65513aa26339abc9c17506f95e4611a946eaf1f05ac2b5578d8f4e54a25fad78f2f1a2fd2bc7c145028e35c2bc6c14918495ccebc69733179d5e360a2814719b55e2e1f283ef05f940de81b95f2af13083c2ed48dd91ba13aabc3c5190ad55e160ca82d927dd5c963ee9724af0705bc299578185ce57e2b86c1672e195dfe2ee85d703524faaa4ac14529295df638c856caef724a44a35495844a52540c657798c061772bbbc89106c95dd60a28192aee7010c21257718e360e243a1576f88821b0abb6c135044510fe336843eaed706bc0d38532a68306449a0873eaed305d41bd576780860952bb2d5c310995d8e00e8092aec3166c37887449ad3141c6b4485180862142af9c66d2be54ce699c9520aebf08442c4575d84224cd2badd26720b6117c9385741ae82349aba6c1352e995d66099853290a35514b8d41f78076564442892f083eb06646bf94ea83971d7c34541c9aea217720c9c1c903ea072a0c7c19303ee063a9d9c55d06be1b549d9575780de09e243cc879126d4d0e03993909cc71c6c9a18e62aeab016cb94573fa0725cfc8e457538de623daba8c1af034a0fd2ba7c0710aee1152ba6c3b105f95d2e3ff8084ae93004c00d8096a7771c6c0b393baac7b0044b1e5747a3c20c248d05745871e30f2ba1c50915b55d062cc8d18ae6f4c1c24351c5809a5cda435c86b04d540de42f88c326e540d6ba091c5206a117481b51c588ca11ac8e25741a076473422f91d4ae7f117c8e948c7886a11bc2b688ff118d5cf61da82a6ae7710d42b65739825a0bea3fec7fd12995cde0f1815b2e6b008c06d549d844a5272b99c14917b55cc63ac85bcae5f1c6c3a155fb8e3657eab96c32d03d15ca601b9728ae5711f403495eeae5302149cfd39f12955c9e04e80c8ae4b1b143a19723929224ba3fac1e50fe95c860348452ae3f048cb6f48278642209aa07c227281d0bce32e82f2ae2b1c9cb8a5685813e5a129b7c31d26dd398e1148e62a9ef143ca7b547787aa51dab8cc5512e315c063379700ade75064b79564d8cd25932a7ac11929e95b0e01f96c2ac9f00f4b27571d8c26510ab17c03d2c5d561e1fd9586a8cf1414a3354558bce5152b8dc6692e3558462f896108a531c9c294552b87ae54aaa36c22f28d9534630494d092d3181c4b454af8c1252ba4aac23112a9250e11d8942a61318ac984571b80861082b8cc66508d6108ab8bc5c909615c5632f865d261a00b42248588899708ac2655713893e03e427b53e980d211ec9f454e18e5e5382b88c755090a506ab87c66f0ce21f52aedc6752bb55c3638d8362aa8f5c0caa3570b834a176ab84c22f0c6d5c163b99704a55301c42285077a0ee11a423192a8a0ef41dc22d9070ae0f085c10881eaae0b069429286090bb55c0eb8185070a22389ab81cb030a0a2c62b80c6910cc55bfe0368222adfb5bf458c850b15f95bf6288850d1c0d5bee11580f104455be637282fcadef18bc07a822293470904209867f01c926864d089a30cc55bd63128e52ade72ed42c98e52ade31ae433156ef8c02126ca5996ed8c76083c10985dd2dd71f2c98d56e981d6)))) (q (q (ReplayFast.packedGroup 6 0x6424070409b8cd200dc3118421116a24748e28f9b07b20aac1ed8f4d0bf6026cc84c1e52015641e334990504fe016cc2a9729060212d426284c31d821fd4805590588d211b47dc9567200d640e0188084b20311d4267980eb1ff14246b342a9afd20aa498d58fd8c0654a2c7dc7072de163e639287d49cc716847315771845201e4b2c52e98b425dc233fc0730cfd43fe974827a96c343fc194831322412b0e561807b16612b7e5b0807915bd19fe33f845280fb01fc03e8aaeaaa31cac2c454f1876e53c287fd0ff062a466aa5cc6672aa135ee0cb8d7b297163de26d956eaf371bc4bcd46e38dce1b8c3ea51cb8a82472a8f1c54523c5093e040813f049d63d619e8258b1e71b7436d87d4a79b0d043ab93ccb1e3089c1ef80bf038d23ce36a81272dbe23cc28f5383a70663be3bc86a1078d63b63b285e50f0551360ab815928554d9e076944c9eff3dfc111456b828e164c0c693670ad563ae390871f0cc55b9634b96e4b1d31f9c1ce98e2a7531ac428493a8b1cf1c642cc8742b1cb11049ba821d09f55df60b485992ef9638e1f696e0b1c31a0407258258882542a045c7dd0fd2022c36387b90f6a1cec31d89470bc26092045c92f125a252449487410e760dfc3d993bd07961e12044c7230b1100060458001011122ce1a5825e8bfb22cc2fe550d87ce5432c6fc7e50b6618d2c6ec4592d1a41dac6dc5892f52034497c58d982b203640f858d78d2a12cac6ac67b0fa96346b878682af4b5e94c6858d391a6138ac68c2b719521be466258cf84820b4ac66c5110a12354ac65d3e105a552f6a5e837cb193183cb8455418a764a12228c06d08a11ff635987fd2a8121ee35986cb058721ec161534d8fba1b320a6c03f04aa4d340a655c5ab8a1a9ac63c6590d4d631636f852cb187193c35358c18c1e54a2c5fc44f08aa01b498d58bd80d202520fac22707be02fc0fa58bb8d261a9a0aac7e52669053e0aa8005029d62e626893808d8b19cc23e86868bd3193c34993ad0d09171e24586b10fb617a43b286c5126a22ac46f85c703fe13a2c5bc66f2b5d62be20998aeb16b32cc65f85ed178957260f295c8aef31dbcbbc57b18e525ec2b86c3892e1913363bd84cca94b1adca525719806e5c62be9c7e52fa50bbe3ba82eeaf2f1dbcbcb57698e5e5da29a1c67f268514a60b78528a9a31ddca6854ff87d653fa470c62711c14e161fd9384a9931444a6458b386a21e8c1ab58b18f4e1e841ad5741ae822d4ac57c6770cc5487e862921f055a46c2c56c015003a025a9eed6f327ba3902c55caa5134a166454a53dda7ba2e72bf7d7ef269d511ea23828cb15343b496584bf2565629e33786c2b14b219441858a3a5c248142a9853922e162862a6854b256d627e9f084e2a5db4bb427f8e06af7f011cbdf44ffa5da13fc713518f8f961f3c2c582170bb542de2fb88b3923622ca858c4bd21c942862f58e38a13742ac858918f055e426c2a290a0a1630ac415590b10a8a42daad8c2ad2449462e33480432b61423e84782af22f142ae8c582ab056242aac33d867220962760208043220109be030826eb1371994020855d286e1c12b5bccbb2d6e3242071c0ad09b2038ac4cc2332745625e900906704fe46fac4ac37b05fd624e173941cb123164c656588fade63292c46c4bf10a1622ebd494df2f05622603f8190b10f155c212558f814a563ac42c53d0a9e4b6ac41c5550a9a14ec8b7587bb0f619bc342839d30a562061d18bd2a317462c1579094a1470ac415590a2a44f43548df82ad244d404e1559012a31f46548c58545231d61eec3d987f846261f61f793ecb0f71d7cbe6502d855e40b2c3cc09f0376031aa6bd3af0cd2010ca6b5877a25a44ec2a29134b0eb04942a3940ab0e74ebca55971ab0e30d6cc1e8352b0df15149c346798cf24e42c36c679059a4e42c35c181173961a6be2866f0d0a1c2c1f792f4a0ff00dc9c3506f8afa177a813d0270aba151c9435027a4de15249345023a0de408c8138545205141be837855d0a8e41fa837d0730a9241bac33c54723c9615613f985484cf005413358658da61c0ac31c8cb0929618682f91b504fe47eac2fcdd30b262e0ac2eca6f0a162a82c2dd07923ba09fc9065859b0b24106c2d90412071616e1408283230161668fb91b104fe416ac2bc6b92706603a820c27d2081615602d9370b0a71f143e79836b0a3440c0bf91b4a6e300d49b88254b02f0914c0b584f808215749c3584d8da61bf2b9fc6eb2e7d612e3e797b50b0614949ef5849914a2204a6258478b3e3842c22c1330a5d610e14894c4b08345bc2a29156afe35fc45c18b9d0b362ed2c1fc66910a160f6096815cb0770d94c1682bea9b70894a6d5723ae461b1ac1cc4e1023d60de3858760a8334f74a0c8b9c83ef0ab40fb57d7a83a5f5c9f758358422087408f58338826104424358318ece065c4b1c9630f1149de25f9276aedf19dcbb7426d80c209b23d7c5f30f5d4c0698094b8b05f502433154878c0a521ac16c881112560ae2818e26b0530c8c8b558278d221a92c12c9290f05605ec0b802cae7f04e429952c7ae7e0c7c95b92c708be41f2bfac2e72fea0f12bafd75f266910fe030843eb04701140495821841e18eabf8d7f10b42167c6e5581f802e009406e581d84220deac06d079301a49fa46ec7cb0f9e2372c0dd2832266) (q (ReplayFast.packedGroup 6 0x142c728591f8ce6113ac8ec6732af1646e6ec8e010a16396ac8cc5af0d15645e33984fab22b5f8c27d53458f7607ec10387b12689644e3e784ed0b1537766e48ddd0de2376ac88d7c709f5643e26a9380b21b5c3c331590b802e00a40ae585db0ba29726f6cded0de237aa712ce230de23892c84c6230c4a38ba027c04f01b5000e31386230005641e09786070a5d64163f28634b05f1a4c34a85d6adb73a2c2aa8e68ac6f3bc42aa9002ac5b15342ad8eecaaf71a543314fd7807a238c46584209d5f11ecabd4db79d5e3f7c6db8fd6abc30cdcb1654458c4e188c052868f086d402e31386230c4a39242208e1ea00f1f84a914fff8e4e57827f1c0492b013f3e3f086349f73113cb908e8b0ade3a1a7c1cffb0ade400a7a6c01d02b93cd631186090c1e376278bc1e70666057a77ac013012136e66dc8db50b5a37c2760c4d91d2702b406f4db98c4a37ba001c8bf0fda233c4578493000610826dbd5c91dc123a62d6863c91cf011cae348e589aa1ab2471c6270c466412460c1e51ab922c615d82d68b5706ccae341178c461894369851a80b3019caed400180b2116400085ab1f71000602c8459000212d4310846908ce116c26284c3096e3a4c8038fcf1d82402c7f186732e5613b4abc86952b0a15d42e787d50f3a1a9202cc00100b23bd43118625022e3ee402084c5098612dc760900b1fc61a5402f8fff024a151c28e88f1116a108c334937f1e2d045e00084b500b23bd49a88e932ad23b04263811720163ffcc7b8515200d1cf63f684388b57000425a84288a2b18940c0853d0b4a3e6c4758906822f000425a84bb098e3f8c80580e38d2a58dcb8b4001822e3ee4000954f1d2500060718f83022e3ee4b6d80591dea189c31180010a2a0414760937f1e2e0a0c2d588c511aa1cf4400884f2d86190424898b91fc51cf6ac98fcf08ea1cf2000c0e31f06045c7dc800105064f2478b400191d2202447188bb01c63e0c02c8ef502fe00cc08b8fb92db6189c31195930002021c7e78105001211d476084932692134c7f145ab90120a0cac98fcf08ea5a32289c0a7015a4c6a071c1171f72016477a85131d2600ccb6d862701c6231446088bf1012242c47385ab0a2a041434594171d8211fc23a8f3526fe401c7e78f17030209fcacc40e38a263a4c08b8fb92db6189c31280e32db61cf22d5c6250e661d7c80381810b551cf6c83982e8a27045caa78fb8822f5b6c02c8ef50c4e18946dc8117200e154c45688b51162242c47285a30a261ef43dd87b12e461cf208bcdb700b23bd402096db0c4e189408b971b08423c5c31f8479090a3f3c749937f08163b0445f810511ce145208bcdb72db6189c31288af0fda11e424281169b73016477a96db1e9a36e48034f4d8c4a154c45681832c4536e66db80591dea0104b6d86270c4a11e42428fcf1d2601740bf8439118a1fb440488af01065c6c0828f4d1e2d36de6dc8db7200d36e6b6d80591dea189c3128553115a22d4458890b11ca169428a8181020202647494db780b23bd4b6d94451ffe01046db900b0ab2107c45787ed0c4a641c7e7856f1b8d36de02c8ef52db651147ff86230c4a36e445787ed1b6e641c7e7856f1ba618046e859078c4e1894205866b0d0d641605084929b73016477a96db288a3ffc02086270c46189421086410c7e36dc26a84e11fc63b0424888cd0fde239420585151f9e0414339856f2af23a4a6dbc6230c4218946dc8dbb1b6e172c31885af31a151160208547083e51147cd56db80b23bd422c96db1f720104234846708b63a4c8038fcf0ce601a4abc856f1ffe151c7cd88f1116a10943348f170092025ab6dc4592db63a4c231982f9f9e5ef63398686adb7116421756ab837617e27cdc6230c4a049428e409b892622ec48b405980b23ee402a96ab00b23ee404d8f9b1fc65b6c47186270a2a01647dc954f0dae3a4c0828ec081c711d4071571589be0382b6dc6270c4622ec24980a10dae3b027cdc0591f723e6c26794429f3701647dc8055262a402c02c8fb900aa104431386251f36128c250849b2db629f47088e19261a5c5480385371ffe14944699789882260bab6dc0591f720154ab386352e1218dc3e095c72f113e6e80580591f72015431186251f365c5480386352e1218dc3e195c704223ffc2c396daae2b0164ab38fb89f37402c02c8fb90c4e188c3128e491c3e38e424f956700aa401c29b8fff025e500cb8a88d2822f3a4c071cfcf01bb017421c409d80aa134498a409b896a0164a218fb880b3189c31293d11e2e19a402c8e93320a026c7e7805d08721fb4457809d1295026e04e809b01c6401a04ec4b701ba3f8a04dd3d11e2e0164749809b1e6a01cc2098241320a189c311971b115e22c445d88eb11ca14540828ec1009a045c016809d015a124c7f141178c461894090812f1ffe14e428e40e3a7a23c5c02c8e9301363cd4c8284792906072c3458f830b5e0a0c64440dd898a130c760900b009a079407140599f36016426280dd1d81016602393d11e2e189cb8d88af11621fb4472851502020244313862500b201a421c8fce81bb011c31084b5098612dc8058fe303ca1a54056938f01ba03d408b97bc9f37119c22d900727d23f3a7a6d37f1d81026ec82827f0cd2641c08081051d82026c7a68850813764147a6918b0602026a7a6c4b50986) (ReplayFast.packedGroup 6 0x2e96313863311ba643400097970ede2e943038de91752177cab781a914e7189c60f8b9714e6051c7d18ed9097605740268ea89753189c3198001321a23745d286071bd25e5c60f8ba908fe2e5c53981471f463b6425d95c91d512ea631384ff9bd213fc6e04ba58c4e5e5c60f876f0bae177410786250c4e38642c68b97028e2e942d88e290dea54cc6b3837f30f92e9631286271c3214942b8876f14fe29f431085bd0eb62986b8087d491bb18cc3138e110c6618947188ba514c218ccc8688dd1512372c5458e431b8a1dbcb788e3f0a4a142c2eb86071be12e963198a6b8c4638e2530c6330c46298471c4a638c4664b46594a618c66189c708990d0c66298453184f508262a246e24a638f961f3cc86863314c21edc3d88a8915165bc429285d72bb2177c37685e1184606bc16c8da52a560f5c98148dd8c4e188c7088a891c722a2c2208dc511ba1494b784a618c66294e3128e308c676434313862514a629842d9863314d6298c7078dc72dde37bc2858e3294d729ac31386251bae3874b778dff0a16395a531c2350c6629842d987e514a6189431d860114c62e245bf850b1751298e53087e50c76294c2d9863328da180453181470bc21edc10181fb0f621d7c20383cb12c5298e3128c0f180e142c616463394c216cc3f28a53321a000431386230c4a385c6e88e2f174a4c845318d471bf264bc30785e10c6618346148e4f028e1be46bb862303f618941ce840707c20f2c6d58d17052235ea530ca530b1a0004311862514c23934c848ba50de21bd47278d7728b61f8461481472a660dfc11a8a6d87de101a530ca53321a00043128a6b14da5bbc5308bae94db189c312992894d71f845364a6194c26434535847f16222c4e7d184c31fbd2c4625b84b91f6929ae5308a53000264ac301990d08f2609c27a4a6194a6643400086270c4a29843188a6b0c02180c5d78b111c1e6494ca584f896232c4400086f116252c4631386251c363754ca5850d09f22c42589c0010c4e18946eb8e1d0a1a652c27c8b12975f37f46ff86f11bdd29ae31186251c9a37445318df90c1a38bc3788e4e94c71894311992694c3294cc97990d14c23624b764a6194a6000431386251c1e189c3128e1b0c421bc4c9e8e1c94a754a45d880010b1a64342d685af14a62984bc886230bc218043078ddd14c613e45358623040607ec1038baf18662c5c0a3807b031620b441c8d2303852ec62d68b918b5e5f1a535c0010c461bc45d8992d1971298e31386231c49298652985af0b5a64342148a610fc2298cbe38a6b14db180cc10977894d7189c311862114da379c53584f50aea112c07287d494c764340008a6314e7130c2a284c5096e15746db4a63b21a18847d184b91f6a1e54c684a618b5a10a452985af321a00043138a6114c61f1431886830ce613d46f6850b083638b42f78fb494c7298452985af321a163400086270c4607ec5318dc328da2e446f58b8f14e629d460a8e0d028e5e6c2f98dc50f9e1f2cb7897e50a4a1bb46d08e0385b25f226e2c4f5263615bc2258219329a177a5c8c6f1172264b464b4dc39c061bc47024a6394c216b42148a530b5e643400086270c46106c7d184bb09723aa47da97c714c618740f28ed90a923eb42b784f51c49298e2d684290c4251b435597ed0eee3b643ea85490ae23eb2530c5ad14a616bcc8680010c4e188c6ee8dc314c23624ca5953d0c75298600085ad0b5e294c3118ddd0c62189c0008dc3321a653c5308a633296654c27a87770896198a6e1cdc30de23712ca9d90d0c42652c27a85750fa9653e20b841314a264fe46e84f494c71884393877332961f52530ca630de22982529c5af0b5a643431386230c4254a4318993f1b7a37245298a55329613d42ba844b329d64fea9485af0b1a188cc9f86011c7a2e6cca8d92d1945652658385111c7564fe2d7858d329264fc5c3992d191d64fe2c695290c6264342d79949327e16b4286994b0c46188427a84f9082615d42258b0712f2653e3ea994d8ee61ddc331593f8c4e64faca5c6210f966342ca4cdf50a163912c86d90d2701643e312990f072232b2c87c7bb0f621d0c4a68931321d64e603c8cacb21f1ef43d886250d8e3942c86d93909361894c868627321e54a470c590db21a16bcca0c5ad0d156436ca0993909361284c8780010c4e188453e8e290eb63844ca4990d1ff615142a48fb52ace3bc2c86c415321965263139939093665047148e110b6237043ad8a7d0942105400086210aae15042ad99331f5a64362e9852532196506c9c849b321e163400086273282650c23f8e11172e6514a99994787223272ca2c55d0ab63ed2ca1c7330d156506c879528b27f2e4cc968c98b27b1f843b798d0b273643ca949938aa671eec0fd82070f6254ca7c1c55b0a923e0c7e559398c4664e471c592d80fe64b2c9cc62332723974c8780010de21bd472f8d7d327a11e431186271c3e542c3f183ef0f521f2c27d80f505ad64f6c9c85bcb27703d427d5939b21e64bc2d885af326f188c6ec86271c3e396c2888b1501ea64d634397e3322d64ce24095671cd23ba4231856f1db964c602a88d2b25f188c31295291c9164b61c89344b257189c3128e190b66180cc94ce0f1c361bc470e59278a16392ac91c625324637ea589cb130de22c42c92cdc70a1a2c12c91cdd33243))) (q (ReplayFast.packedGroup 6 0x63a40ae4dd787be342269dc6250c4e386468b8a730a4e29f453f8c2d09fe1bdc24386730a4a198c0008e112f2e1a8c6f04a738c4e000427f8d170dee30b424386730c4a38647088a7d14fe65342eb85df042e06a42c387231c521bc46f58e2a8def000427f8d17185a120c3138a7f14fa189470c86211c225cac6d586f70b0a160c6198217042205bc7ff85df0952536237bc6250c4e386468b85271c22000427f8c2d090629f422c862129c2364c6d58a73011e011c0228b03172e3274a25962d22160e14b1b82630b9234ec6f5984b1c561bc437b8e29275a389c7b98f6d1d46143c7eb4a738002345c61686271c2213fc2418dab0c4a3864a708d930a4a29fc53e8dd7042e4c345cb8a73328a177425486630d0238a46f6c3891b1136ae3138a7f14fa1dbcca68e2b0d0236aa539c6250c4e386453f8a7d1c22375c9868173043a085c00084ff1a2e30b424194e10a4a149c2e48deb1c561bc437b8e290d02198cbab809114e6033434b80b894e7189c5cb8e11185a116427f80010c4a307c0ae8a73028e442c76c8ee11dba000c9b94deb9a2e000431386070c1637865398de89baf13fc61686250c4e386404494090d0936ae3788e28985b13fc3138c2d1b8236ac6dbcdd5085e36dc230846d1cfd36de7e384631d1536ae3398627185a37043128e1909fe000422980111b565edc3918e290c4e370470888d30b363fdc2a28fb09b57114c008972109fe145c4698dd71f7211a47d84c2d9a2e13fc00086211b6e105c61685251b5629746e596f11bce15ec225994d0cc6129498d821901ea1f5457b8ddf0a1e36ec4b48de30de21f9c6f04de7ade213d427d84a5043a55443314dab9b6e345c6168525082e13fc6d58dd50852234c24d80172de213d26eacdd51f62116c7e34dd588c2119c7cf4dab9b5630b668b84ff0c4a374cc91849b185a375433995791bb937563128dd31a2e648c24d8dd5185b18946164dd58ce656dc22a4db79a2e36dc6ea849b324537766eb8fb108d23a2a6ebc46d08ce39ea6eacd171baa177c10c97e32635375668b86251b6e2a5454b87cb329a19cc27a4dd1842e0874b7585de9b871f2c276953b0b0d36de27f8dab1b4536c610c84ef0bbd345e6bd862309fe345c3128e490c4e387c6d1900b1b57112c3434da38b0a160c10e87cf09f536861c48e629b3b055439197da9b13167ca994d83828e030474b4d179a2e35ee27f863c9aef65246e44d178c4e188c70f86251c9235dc2258d170d0d35de3118d171bb2189c70f8417322a188c54d86271c3e189472484ff043a03d4aa88589162a1f3c393850d09ea198c24e8e009a2f188c71c86230c4e387c805950b1a9613fc3128e4929c236640008d171c02396c2878b15301e03d427d87cf0d32162425892c500264c5465982631e5e15447914d178c46189c70f900b2a16352c3128e4929c2366454d84172e26345c10e930d02e613ec21397f7090e011c6598d4784c6442a68bd55126ea1f3c39384f50c67127433144ff8c4e188c312990d0c6613fc7248e1f2642345c2b7980f05ad348e2888e5a986730cc7d6855d1dd130ce2a28c329a2f188c31984ff321a189472486271c3e2ebc8059936975f13d427b87cf11bb08742c544ffb21a13fc5d788dd08f232e627a84f70f9608642ef48dd89fe643465c84f5321a13fc65c8c07301e105c31988dd0c0e30a42928ce3ade22a844be850f14dd30a63128c291ca132e623c8bae98531894c078c0715532c3c303850f1bf5237620b8baf09fe2374319990d000218945548a951caa5bc437886f92dea35e423c86252642603c27b8b0f043a03f43128ba71a921d7c24297b1195a19e46cb807904c639ba554c4170a4a16c4b788aa50de22aa25d7d90d09fe18cc5d78c292fc6189498d84f5043203d42b78b0f1caa374c28689691bf530a65d784ff0c666434614993f08265f8c98d8dc504322aa43b785de9867152476c4c29974a189472a8dd30c0e64846fd4baf8c6616d4c868c33176218cc46e84ff185264fc2098cb92636371407a8a5d149625f428689a514de2ebc30489c69973643427f8c33327e15d42098bb111ba18cc0fd87cb2bb232e452e8c0b1b3a5bc43768b8305b2051cbe54cb98c66237427f990d185217846198bb1327e104c2ba87cb2bb232e43bf861f0bbe11342888ce31a2e292c4e38baf1349345e0d481ad041e104c01680d50d8a4e8a65cc7cb03f62a846d88c352de232e45d94ce38f9607ec4be8ac115e25bc455b8cb98dda051c7014c33b21a18cc27f84170b6a15bc29284f5301e5bc452e897d0a222a82616d80f161e14447284c29974a301c2b785b4980f13d427b87cb19c52e962eb85d90f96360a27fc8dd0c66643400086270c4a386453e8a7f174a38ac3788e290e4613fc60385d70bb2653410b86730b15301e00086250c4e18cc70c88dd174a38ac3788e290b6213fc5cb8dc1321a163428b8c07090264cc2ad8f8308c63a3a603c62728d2368c6e08baf183e4bb4aa380d709c52ebe2f98bae89ff189c31986251c32000446e8ba51c561bc471485b10c4213fc2e5875b2e1e1a1a5d7c147175d13fe2f086270c6623745d28e2b172e64340fd87b109fe182460f814717622ea46d14bb1835e528a5d7c1fb0f622ea61eb983089ff18cc31386251c32000446e8ba51c561bc471485b109fd) (q (ReplayFast.packedGroup 6 0x4c243c18e0a9a2f1d542de45738b9a00043aa8d17185229342e685bd0002110427b84fb0ae6197c55087110a1e61ec4be4573882a00042b999130dbe5bc22b9c76f0002085c2b987a10bb5345e25a85cd000229642d895a69973197c3864c2d8be6358c3d74c29949a17342d685af1852180c31d820f02ca15bcc884c298b9a16b42d797c7000218845c8d8f30e1929362e68a4d18524c6c27b8441172230b2619c8d3002e198a616c6b90c462a6cc574c29949a1734311841514b216b42208a9b2de213ea520c37f14820e3c6ab8235066a101a554c6bd089613ea52cc5cd14b25f1c27d844b0b9a29643444a7383a20572538c5bd14b31d540004a4d8b9a000437787bb0c461ec436f8a4d0eaa56fa526c58d0b5a16c42208bad1cba542c47e8d4b1cb636641c4873f128a4e4c446937d196529061bf838926b63632319c6230c4a3e8c7d68ea9024e148c98988e28b9b000431186250b9a18cc3e786b90d82290436886e10dbe368c2c3844109da084499a8dd91cb62eb4285859d1fb63fdc7b181270a4623bc467944511c63d1cb4d8eba94831f3cbda86b92f0611042268a4111a6005cc574a4194825bc2319c5cd0002188498d84fb31e61104225844d0c66290400084150c42198c34e934b0d112906311801714b22a6c6ee9523012518ce20a88d30852005c3194979882a55ea2e6c0010c42173498d84fb082a126c2528441089663cc331985d0c6a17246ce959c92ef105436f85c90cc618d453745cd80021c2436f87cf2f6a1ae435e85cd0cc51c263e78dc31b45173635c86bd0f9e0904bf785cd096a1c2431a8603304d1c2612086c10d7a000450e8a41134a4e344f4838504c63c722e6c7cb0b9a085c108933514de126c83784f68b9b005c3e785890b0e4dd427688d30e125bbc52e8aa10a2237744be82312dee173408c84e28e1329bc5388a4d2a4614444bb452592f625e425487090f9e5bc429285868e1365343ea931b0e4e129433146f788ea10a2293cdd52e56377227fc7c50f866392254c6510caa112c6f340019af6345c27f80010f6e080c3128c2d0952149c5398d3b26422aa420b87090882110c54a8d49329a30a498d87c51ca230cc72986f10dea39546bc987b0dee143c6fd860728e21ea46d683cb1ae63462619c4410c4a1f143e78d3b264235243b08cad268630cc88582630736365a619c62518660e746bc4c338c4a0c0437c8e552f2e057a614cc2909521894616870908822aa4279862127e21b8c5d38c330fce5bd2619c4a9185a1c242208a730b3e643a614c4ff1a2e30b42548aa9082e03d437b8a730e121104000847d0c4a5b6cc9c8ba68e132aa420b84a9000213fc68b852714e634ec9908c2d0c4218942438c0709ea13dc2e687cf0426087407c937518522a546a48e552de21bc437c852b2dea35e4a6c8709195a512c6a38d969553000427f8d170a4e29cc69d84a91972000427f8d170a4e29cc69d84a9174a1784619813d185a18942098441088a110c23e8a95329a36c42ef95d9035a06a4615802d1bd639440268e5529022aa2539c4a9185a18945398daa9bd7189454a81fb17624c6c6d687cf2de25e9cbe44dab9bd612a427f86251b5537ae2548d1709fe189420b8e03095230b43128a728a4f12a46168d1709fe18942938deb14e610443128e039c6214945448de69bd7189427f84a9185a149c23a8dab9b4638c2539c4411c61149e6168a730906149a539c00109fe345c2548a73082230b423a84f5301e13dc3e786f7043a03e407e9375095210446168d170c4a2a54b788e510a5600b428784271bf51bde312897d161e11042928de68a4f000427f8d17095229cc61686250dee2e9421894430a4e37ac29d8dab1d0d37ae2548c2d09fe18947458dab88ea64040828da3161d29ce24d931500aa58b4b1b85c90def1bdc2aa85491fed1bde776853b1dd1149e75b853b1d7512a66168d1709fe000431386251c321bdc53984a91c22149c6d594091c06085c21885dc8a4f29cc61684750c4e13fc68b86251c3229f453f86f709521164ca68e050a4a198c2938fc71d163f6c02e8439117e233ca2286971e8d149e3138a7f14fa189470c8d17000213fc6168a7309521bdc708994d1c0a15346f596db0a4e3a3a6f5c62709fe345c61686251c3229f453f8a730952384400085550a9a653470285250cc61a3423a84590c4637ac7ef8fcb2c6e017421c8055117e4c5446784b5092137ae3138a7f14fa189470c8d17000213fc6168a7309526534702847508b210c42938e971dba3b8425d88e300ba227421c45278c4a189c70c8527288601543038deb1c5538162ef821708ea1612254c627095238426ffc1a9005912a653992df0dee189c53f8a7d0c4a38646168d1709fe00046ff85251c06198c25484a12b19380e31286271c3250243409835172e38a464e8b030b3e01e47454dff8002345c6168a7308ea4b7c37b862714fe29f43128e1909fe16142c198350e463ffc5cb8b031c521284a21859f2db6041475d44a98a4e14942e48663095200b402a962d2c6d29ce3138d1709fe00047088a731a7734ec2a8854d0a763ed42e48fac9a773ec42a285571fee17248014a738c4e000427f86f7185a121c3128e191c2229cc2bd8d3b1c561bc437c8e291ace0e746fcc7e70ec137ae3138e110de21be47148d671bc3) (ReplayFast.packedGroup 6 0x1f143e186230c4a392425384411bb2174c2bd8587042e084410e816f175a4c6c24f86330c46188471c859d1fee3a2cac194d91f62151c77646338c4601dc03d8ddd162a4b7cc1a457b8ae6188c04587c30f8a000436f86251c9215ec25345d38ae6188c04587c30f8a000436f86251c92129c220991a8ae7022c3e087c500021b7c2b9849b0cae1e64352457b88821d4c2de457389ea36c498d44f38fd2022a253c8dd09f5022e000808b09e615cc2bd86dd0dbe1b6c2538baf088229ac6e88db10b0e62dc98d44a789e6022c3118e390936129c000857b0dbe197c32e86330ae613cc04586ef03f61ec46f8878d09da13c4c8987091c7e23f41088173261a1634287850b1b2a2e745848dcb0b62023c720811f07124e54bee861f184661a40a28d6e8af715cc279808b0e9625a42bd8a892de23714252849b0cc61cac2e98aa88af715cc3a5896909e6022c3108a890af525a620b8415082664fa2bdd6f10952379cca68663094a4c6c2bd87d48e9713cc0458a6a8c6713cc04586231c7215cc279808b000218cc5d28c07082e1b7c2258a890e9665346c3474b8d7262ba319c57309e6022c0008621093618cc10c84f109de63cc2e987c90bb615c45448aa48c67126c25286330ede1aaa319c621000215cc3198aa909e6022c54489788c671b7c2ed8217322663ca2b9c4f30116294a292c39b2dc113ce27995290bc2022c00086ef0f761edc31187b10c4a38bcb7786031bde38dc719850b0a1e1e0c6e38b0512ba5f4ca918949173238d42c6873f07223282279c08b0c4613cc080863d0b5a1494b778d768a4b13cc29285110a1a022c6f945258c7a16b4279808b0c463724b778db90a1e3732279c08b0c46188427993352a4608441098525160d13ce04586230b1a16b42d784f317363724ca88e3c89e700042d695290c0616bc31097c71721022e045863300021e84a94408b8ae61ccc00086210e1a1b7436d87d50c4a022c27986330c46393cb779826811700042b987330e1a1b6c36e863301165bbcc1386210fa9022e00085730c6613cc37786230c4a08d499a858d0116392a39dc397277918ce2b9873309e600043a586330e751e4636e86df2e151cee31286231c92569c24d9571174918ce27986250e9639543118e490ae61ccc00086ef0f761edc0fd87b10bc256743c186d10dbe25744ab8949113e1e44615861f096a126c26d84e1176236b41eb98312a5618cc2a9873a8f231b7432b86230c4a3924a5786aa8b3706bc5d885310b351d2e27985730e6600043c887a10c461894724876f152a2a5c310874b093612946fd8969185617c47cb897702ca54c41078dad079e35e42038ba72de616dc1a381471dd925de31294cd1de2051c5d349698ede069498486df299a198cb7881ed0426635427d47918f4600023a5d77f0dbe2e922e6c1af0b371dec1e245738ae613cc3128ba709e615ccb7a86230c4a392400085cd18561d2c6bc81490f22395498494cd0b351e463bf86250ae613cc00096f50e96173461586231c921c4c36e878d295e609a3c6c62131e51d2e31285cd31d230aa2e6c6250dde1edc10181fb0f6217346bc870b1caa30b41ef8d188b9b18940a381b30dde1edc10181fb0f620c040af859b1caa0f74616459b8c4a2a5454b86231c9218843b798fb31f21f546cb874b07063b3a2b9c4f3000215cc31e86230c4a16cc7268bab2dde51b46fe8c2f0be2051c2cd86030c763bc410794cd02c9166e3128c2f17561bbc3d88e590f1a34722b9c4f3000218f43aa85b889e7188c2b98213043a03d42e684f30b364cd42d685af1bb62c5c2888e608b37188c58a8e5d0aea348c6ec45758e4616c49ba44f38b9a188c27985750b3e2eb22bac6230ae6173427985751bb2110407a8b1500021bbc3dd862303f6081c3d88bad0f2236641c4859a8f231bbc47e973f26b60dfc2cdd34100f232ca2bac5cd09e6166c3118a63175913ce39985730426000499a85ad0c7613cc2ba8429099e1834ab88bae8aeb13cc2b98213266a16342d685cd01ea15d43c8896908b6026473f4969813239ea3c8c46908c63e7a2bac0010dde1eec31181fb040e1ec45c08af514824d0403c8c8689e715cc10993350c761ccc000862109e615d4c7987d50f221c322e6c5730426000431085cd31e625a499a85af0c76180c38649698ae617344b485d314b215c42bd84f50b92129439587230c420004c79897714ba29bc552c4151bcd29be552859f1349297680184c3098e3ec496f8eba94b317342b989690ba615ec27a84a5082a1cac3918621000263cc07a870d0cc64c24537897d134a271cc85981f1b0529366dd8af70a1e377a2bdc7c90af636c22e9c0f5043a18843ea85d30826112c2208a4d3299174e2c585d309e929365378a5d0a1a25f24b4c5cd0ae608644b48621000263cc38685cd093613d42258441082615ccb778621000263cc07e80f5043a1c8c3ea877718661d542c385cb09c6608c3318ddd14b917362b9821d00021f3c27985890eaa1f3c2b9821d09e6162c00086df043217344b4870c8b9b1f3c2b9821d09e6162c00086df082e162407a8ce30b5a5f1a2b9c0010dde1eec3db81fb0f6217342c68aa9149a30a42b98a590b62110427b84fb082a126c2528a6f1716382469d86df0cc534ee47e918f1b2217841c497dd0e7e051c4a38c111252))))) (q (q (q (ReplayFast.packedGroup 6 0x3afc7f895851fc2296625b84e72e3622bc3f688bb10863ccc33a80672722563c1628f4a94a723745208fb6949b1164316862f08be647c7e64a418c5e3fc422d84691f9a5cac748486b90d6212a46ec84b0dae3afc435c2ad05623d2cb658f98909740344358f4b05560ab47cc8ebf10960c0419483131de64dac7b3484b9e9618acac28fe10d1e02947f8900d0c5a18bc4258f33280e3f3427388dd008a0464033809508b225a42418fb692d312dcc31971a91bb3fc431595851fc2139c33382471d22118c36b8fb7096e618cb6a484b9e9618acac28fe10d1e10347f8900d0f76199c11b893911163edcb4684831d2200d412a884d109619ac520488b8c5a18bc25b918b08b2116c2348fcd2bfe3a42435d00d0f76199cb238fe110d625a4194888b1d7e028434b88dd1f6e1574b2788b5124e1c0c4b5c77f0d4d237634b8329007e1edc3dd8667046e2374426825512723ccc4acd5e30036576a49cc27d12712376b238fe1081a22143f588dd12b23ccc030805b2ca523761d083af05ca3d9a445d00d12d20ca43db886b2c8e3f8420687bb0cce02ac44588dd1ece25ac44295f505ca19ac52083a12d7a3cca4b5c329007e199c426825512d6293424c8f3292d7199c194803f109a095441088dd0f6e087c3e8864f149a3ccc162948d04ea3a441bc896b200a1d7c23f941a949b09fcaa78e9091bb02ac194803f2c8e3f8420687bb0cce08dcb1883af1ffa0a9c150868d0c9e0b147998a4110962084426935304aa06cc13f88dc948318b4317866d1f9a11d4227488b815621ac7db888b1ece0ebcb37488b92d240343db87bb111524e61fe8f8091171574194803f0cce59bc1d082e51116221445b893926ae108c3818701096a11643bf87332b521a224bcd6191ff925de2a2964f286a61924b4d00d0cce21ac77986970d5225a4353877f2c8e090c3dd87cd0fa2138c20896192ace3ff4802853b12ee0924c32893911d625e47b386ed024e198c28f86730aca3f324bcc3af0666597c4ac86511e661a1c13f84831d2125de34b86a92c8e199c4b484e32c323ff4ab390050a765b424b4c4b50d2e02ac0f1849909be53d46ae8ff11e663edc748810100b609fc234972891bb53d4748486b8f9a1f1c3d495ce8ff30aacb2d47b7824a048c3db47bb8daa1b4c3dbcf672c623ff23cdc79b22521514892479b8aba151c92a4791813e1e44320863f10d60a5a3c8d2f10f2221343238869052d1e46bb292f08f1b2cfc5e3814518d51d2e1fe91988db70694117860503d91afea7f81a327c65a7c0f646378bce53eca4c895a8c671c8c2c14527921e2402279c39d14d9080e3fc818c81171afc3ea40018c4e0004045862309e6080c3128e170b5a36fc2c685af1c462e54c968c9a8003080c00086012a51000600095290405000627980010eaa080c30195a70001081e25486370c6a083c3f29571040d13ce31e820289a71814b8444a98fc2180c31a42078bb61f0431a42038116000431384a909e6134c23c8b970c4e384460f86ef0f6e080c0fd87b1028e081c3ab8c9d0a4e38ac3858d6702be0e2c76745279bae30b2103c6271c2238a43128e190dde1eec0fd82070f62051c36d859f06fe149c7768d9329fa4d6a0d6c1ad1bfd134e27986270116370431984d300021c263aa94488c67022c279857b91a60044af744f38c4e022c2798dc11b6e29c4279c08b0c4e12a460f800109e615ec31386251c323844a708d93183e1bbc3dd81fb040e1ec45cb86330a4e38a436dc1470b3e5682319c6270c4a3864a708d93172e149c60f808902de38440a386210eae3b3a310c05502b915ee31286271c321bbc3dd81fb040e1ec42bd44f38116189c2548c1f0c4a386400086ef0f7607ec10387b109e615ee2c685b11c2238a45cb8147328e5682279c08b0c4e188c70f8a7f14fa12a460f84f3329a121c03b86251c3253846c98001172e149c2bd87231c52611c9a2457b8c4e2e5c60f86251c3218842c48211043a38440a38d891c521d5c9a597bf1d9d149e1c28c9c89e7189c3128e1929c2364c3408b971c5238440a38dec89a7022c29344a98116189c3118e1f0952182430586ac8953000404586270c46387c3128e19095213cc0d284d311a60154987954689a729f453f84d30f225344331872b084e111c2bd858931b618ccb83457b8f2216c438684d12f2d134ea68879109a601440689797261a234c38685b12f1113ce2549569000212a4a2186270116188c70f8791034a29fc53e84f30c9e07c43d186aa895312a4313808b0002188c70f81a50af618cc11681ee8c671e442e9c7a32c9515ee11681ea8953189c04580010c46387c3c881a50952189c0458a7f14fa188c70f8de9162213cc327938f162513ceca689790bb912a6000808b0c4e188c70f879109b25e5c38698e90e25129e6bf87868117174c04587c30c665ed427f84f30af6129c3e284a90db6617433184a5263603d436ed6fd14991b6e045857b094e1f143e080010c4252cc3cd934b0e1918ce2bd84a70116000431994b30f361f9c38646338c4a13cc54a8a970af6129c04587c51bf63944287850b161e374c07a948e8ba700040458753094e174a2bdc08b0af61ccc25380010ba71f8c386457b89e6022c3e287c10002188c310934b1cb915ce1198636894f022c3f4857300021b7c32f865d0116) (ReplayFast.packedGroup 6 0x13cc1cd872502be2d949f6824907ca218443c82590f2521e615082a3004629ba3c9cefb21ee461cc7c83210f264652430c2bd164e0f945bc819716722d3c5b2824907b2057c392839b16b626744cf97e90cde0964bec90f7230e0b6419083a9232a2294c7d8881298a2e4a292cba1050e2ce45cf87dd16b61acc5a78231057a2c9c29293ed072e2d941ec82b48a4b2ce43ee8b5b0d662d3c1e583ef057f2d9415ac249056a21e43634287973e24dc5d18b4f0fc62dcc118852509e62d9459c838104922c4c58387b91622098c15f8861050d2c4e3f1823109e62d9416c82db16f20f949f7941d01660b54a804b07926e2e8c2928b3916e61f8c11884f316ca0e045838b1185aa2d6a583c6b304c62c1c15f452597421f7429242c385861fa45ce4937973e1f6c292cb7316720b545ad826316210b0e2f082c283ff098c0ff42c3a8c62e7215ec2bd17421f9c5c082c2857b14941f682bd11474ef45ce4897912e24da15ec525173e2c4c5d1839716e60dfc3ec8405057a0b5455a88a30d9224bc4a4972f0b1a507c5ce48a38a1e0b0e1618b9c8a4b2d3c5898ba316ca5e7c39987150a4a2ce4124838d04b246e2292cb4f16262e8c5b283db2f3e1ccc38a8b3904920ff412c91c2858751cc5c342bd973e0dfc5898ba30fb22d6c3598b3904c60af416186c6875b1f9c29242bd8e36098c1028365112624c45cf86b30d8d07fe1ea876705220af40ff8205075a228c1b24b8196262dbe25a86ac962f03fc37197589627516c5ce4b118d660afc9c988a192561b1a43ec2a1015e5fe215ec3d505221d9c15e887f10fa224445094ef06c92c1ec16836095eb0e5cbb44ad78f961f4c3e2970f271920661c580790452051440c940e954b089ca544a95a04e61da538d45b0d5929be327865705fa5f62536d73f11f929aea2d87e92f821ab2531c6510d0926664cc89970059297652e90c1218a12dc8614a5d94ba499c25d926494bb131493b4a59b1ae138a529d9410c7929361238b6124960c448ac4a41948229346fe8593171d29362c8859f171129065c38def0b3237d24bcc64f0d0924e6273896890d7194c34248518caa1a12425c65b0d491fc632c86a48f6f090cc6743eba9c24d0cbb442e982da5db4135c72506f108f6174837482d719cc23a8688827f1adc0b540bd9fe204fc78a89391f6e21ac1f58ebf007a214474881050fe222e441488131096096c12c8053060209ac77987b7047a02f40a94851827e582478a47f192723edc1f58ebf007a21ac09f8f150fe2252c20f866504d64034b09941110a121ae7f884c510d63afa49cc13f27923c5246ed609023d1fc622c813f1e2a290402b8fb68f7708ec04f87ea847b09ac1808409027e3c543db823d201a19943dd9357115e22e445a88851052249c0a881530e0206e47cc8331067a3d9c7c083892dbd08f63db8301027e3c5419c834b1ece3e6411e81b902a620843f587f12c123a42135c13f1e2a09ac806834f2c26214677985471ff90fae09f937f1e29015e02b88d284d318b43178475323d04fe09f8fb70dae09a209fc269027e21ac7f8413f87d63a44526866904d204fc4a58851117209fc14188571e663e049d7867506024e348068329064a0c4cb4b8ef290d718ac31784b5096e4e5c7f043eb84d218ac1f595851fc110b62848d0887d729047f8862f2e5629647e642698c5218bc75f82691d225cac7e6886b1f6e3fc426283eb1fc2138c2738de887d73afc01d813f04d23a442168ff110d63edc262866907d6116421188b91026212c080862f0c56635c445c01b1de9212e064959101423d2cb238fe0885b3afc01d813f10d63edc1348e9107d618bcb958fcd0cd23edc75f862b0c5e3fc452084c51096108c45c98d7085a204cb93486b8c5e09a4748813f2e563f34b1c8ff110973f84314862f09ce3422216c6290c5e0404aa343eb8c5209ac80696131ffa14e480284851a2d09ae2ae854512f23bca134cebf04d640342168fe104d258e47db4269ac8e3d2c04f8667007604fc526826907d61fe65b7894a885b09ac80686671d7e18b4317842d04fe3ccca038fcd00ee3afc1108629042a18bc1348ff1023e139c581442d814210343f8803b027e08dc97887f9109a21547db87eb100e20443db8ef304d202140648459096a10b2135c7f104d51fe609f8669149a62323f8c62d0c5e016c02e965c84d73afc13583eb1fc212ec7f843eb896a580a135cebf0f9a086c3f88fe12c8e3d2c04f87f91f6e584c7fe840f04d604843db812707d63bca3f8cebf027e103405087f91f6e09ac3db884a87d73d9c02a94bb0dc20cec0b183c707d61c4a135c03b027e08dc3f8880f04d5212e03b8ebf044208543178ef300aa234c23a8ff1023e3f3408284e715ad1fe601d813f0cd229344a588b9102609ae0648269820a3fc209fc13f10d63afa09fc13f2a060aec3fc8fe114ba3a4452988dd1f6e19a4021884b058a3ccc7f8827f00b612dc445894b115e22e442c880904d609a4043866b07064e347c0413f8ff23f8452e8e9114a623747db86690086102411b862d0c5e3d2c15582ad014a1a3c7cc8ebf1fe212dc4b4894b09ce22bc45c8fcd1012501c799893900b6222cb9480870fd60c04080813f238a3bca3fcc84b2c8e3d2c15687f92afa3afa52ec62f14ba5cac7e64a5d94a623747db862b10d6)) (q (ReplayFast.packedGroup 6 0x1afc4db815b135a01e41c5901f20620c8c19490530f4a418a702c9d10c222a9a701c73310d5290e03c82290fb2596240cd8c70cc237fc70188190366009c00c80db0cba19643298a0313d60ff42019401148601e44d34a43817e1f8c80b83d9146a13cc43548198366009c00c80db1c061f8c6ff8dc90cba196432994290f4e101c1079401140629fc55189a713d602fc2848e0500f2206480a8de7146a0e14153978114853816209841702ce05a452188fd152d380e3068db09bff19644bf98c70c1a1aa26fec20f080d36de32986868cc319846db4ded954e1f7455146618cc2631c35fc22d07e24fb2330c22d0056009c32c865300320ff4c63886b073663a433086bf02c20a9c0f881ed271a037c10c92f505a536de013801901b636da6f5c39d2779379e80b90132021377e3ee97709bbb47ac8d28309236d376e20a84172bd124f64e485f31515236ea4288db1279071e06081c69baf1c8cbda4dd582961be4bce4b798b662de26e9c7230b5e5ed26e8c3d728ad37263608413082a03fc27e4dc7842e08440f64dc584260b4a6e1d2d7257e151496e4dc18822105c96b92bf0a8e45ca6dfc7550e2136ee0d293b89b730bfc1a94db7882210542718db18cb21aa26d5c0ff263d364ec74886a92ef19944bb4d918fc61ea26c6c325234505c61cd872506f20ddc10f817130da1f526c4c72506ee19d4bec4d83833e055c0f64d7f8dce14b26bdc6f10b3e5f726bbc22d07da07b26b1d28323c20c5c94f4d579aae0c9443c4d579aae441418790f89aaf0c3419391a69a971e743ca87d49a930f5c9804d47a5664b542ae916696c302d42594a4d96c2293269dc23302a934c634886930fa930be3348c2e9157111c39797ee8b8722ac2e14d238dbe1c4a5b6d17522060c4c8934b2b97ea2cac0a58b6c92674b548b392cb23ba24cc91742c38586440a68bc1e52e11338e530813982724d3a64dc16f1721321e36f853298671c1c3314c2f808655142114c2d99820e3c6354c29a9362eae5d5913d0aa2452a5d5c5530aaa4a5a5d2d2690a7649ba5d1d1590a9a455a5cdc69f07892e56262803d08412e4ea1b870297231c8c2c34b8989b2567a064c0a101912e06053931a96f31f84306863496b72d6c25b84bf21d92d6e96584c521cd2d3e3349594964f00f404f80c91016204c43488b9052e19042104b138f421a92588d7d30121220eac388828b8f14042e34b078fca16bca9142bf857e1e0a530c72f2f25293652691d0933b016c140957e926f1a742e784b08d4302dc35082a4914b1b8c29948a38dbe223e2e4853291030c4c1928329223d21e643c83110646491a43cd14b061644a243ac3012f4921ce2c887428b2b1c642ca8742838f065c1eb81c6903f144440f42a9854203e415448618cae1c4a3c4c1ed086207a2292c5572c5d126631694c687631b9417f43ab8be24f121d4c19707510d86369812528610bc61d882fe84af199c12b4111858a577424c410b821607e408842c38586156c2a791e8858747ac2aa91e6821b2e7c0868b4e857b16cc31e42858f660eaa086c285156a0af459380bf021a2e843f3822705862e8c3ed82f1173a08d459c881f16fa16cc99a42c3857a2c9c0868ba10fce2e7411a84f316ca0f6459c8249058651bc5c342c3846a0a1455a82bd164e02fc0868ba10fce089c287881f16fa51842d988770c7217849c5410d973a2e7c3ee8285156a2d3c1b082bd164e02fc11382c3297e2d6c3648935103a04340758b9327024c82161c235173e1f745a78285156a0af4593952928de178430082c317450d865ce8361050a2ad411a946f170e143c5cf4361969e2e8c3ec8b9f05e30a1455a82bd164e143c2848b9d170e2e4cb778287058707d45cd42878bc254a2142cb4f05aa0a145d08287051e0af45938b5b05222de43c4893f173e2e6c3ee86b305e20d845d182c307be0afca754361973e1acc1428ba10fba0a1c1478231312650749f68b7305b20dfc59c82630e360d84698889285e31e241438b5b05222de4142828f046226744cf852527ca507410d93ed0ee21f8c1cf82f106d629823c4c28716b60a445bc83e50a4b0a1415cd8c30d090a1614382310fce0a1416a839d16b6101c5a7829107c22de2142c2d516722d941428ba3169e092415e8b2707b20a1c147823116b60a445bc83e527ca50749f681a707360bec5b9865104c609d412c917e850b0a145a742b58fb6515a142cb9f16722d9412482bd164e0f7411882b506fe0e6c5b982b91622098c14242b98fb62d9415e8b2707ba0b0c143828f28ae53ac5bc8b9b07fa24fa15acb390fb62d9412482bd164e0f74161877f0fce0a1c1478231080e0fd416a8b5b056a2dcc1c08263050a1e24a7587b30ec62e6cba883c905b24ddc1b08bb1111e224c439888128c24d9c5c3849b17250a164ae895712be218c9c98875050a4d9c15c8077172602ec9d142b584621f9c16a8b5b0d661dfc15e840707ea1f6c5938b6507ba0b0c143828f056a0afe698895e856b1c943ed877f133a267c3c494eb0ec62e6cba8937907920bc4b8042878a4a2e8c16182d516b60a1c1e58b4f16722e7c3ed86b304122de41f082be850f2d3c16a8b5b173e1acc2928ba30fb60a1c15e8b2707be228c1cb8b65056a2ce2292c2d50a491e4e76296dd1e31149614387e316722d3c11882bd0a4a) (q (ReplayFast.packedGroup 6 0x1d940cc87db12c50ece1128417082a2ec420988fd132221ac39283e11b621f9c3308653146e28c45058e3513ee28bc2f6819902d224e44b994272fb20dec1d9821f2faa63e249cc0e9292e63c248aca3f070a0e0c4ed484187c65b8213dc37f1b6221ac20b8415176213f401584110032057413d83e1277a2a7430c893d1082051c8b791570a8a1d54a06484187c24ef44e4427b86fe36c43308417082a2ec4209827b11fa21040a4838b005600640ae865d0e26009c32c82a5262227c42088413082a105c37c915922c645c48ae911b30ce2a3434780a5150e24e2420ca37136e28c451782250332515448a8a3510824ef41e587ae84f719741bf8db10e2600ac00c815d0cc200842088653082e0bec13d910f13760e0c1af89b70f36051c89049bb8cba00ac17d837f1b621c4c00c815d149226ec51486f9028e44a41829311220936c643587e70cc2009c32c877107ca101c10782a5078d36861bf86be8407188c1014a9d9392179c54e4ba5806e36c2101c14704052aae49498ec954f49ec8644a998f921ea22e3c6270b8d2a5e86684bd21a12a4e3ee8da0935b43744d690ea9337104420a860d1336138a548d0a3211d2a3e28c978e951b45ac2a29150950f151422d916a950b1044209915d0a8a4532540c413082a105c8af916509ce456a4d6c54521e1266e013801928b652b406d496f92de26b44cd47fd8fba1ff2534c3d92ee9291e1f18e22943f38bc91349d1855a431a4e2c38b07220ada4d0d4512a7d042640a8108932318943118a92930f0fec704498387ae508a3dfc20f078d1ade3e084068b8f1adc3df44fd8b1a104c20b85c70b0a084427e97b50f8618e44c145c789fa163432e86590ca6171c4d08a97130e54b44e849878b8e271432c86530cba268427e802b0822006420b8a8502ba051c97191570a6e454a2e3c4fd0b1a261cc828e4e89fb171c27e8e4f1ca5171e27e89911ca513f627e858d0cba104420b8dd7143e07945238a812bfa1c3440c85c714d12a062c689839bae260a523ca1f0b1a375c3078982943f163420984170b0a0844bda87c309fa009c2088019266a287c9ae8486943f395c52f49d19532167c54249a9974a154429c9286933f1b644364999ac42107a27ec4fd1c9e13f44c8c991133226542c7899e9333164c2cb8a5493232a3c4d4858d14e9261e54789a889fb16347298dd7148e13f44c1898713a1260e55389a70b3e2a2a27ec4130b1a5ed43e78415082e161410e82170f92177c4c88dd70366260c54089a71bda2a9c1128413082a13f41fc8a9d14fe2a8c555862303321ac43b293bb01da198450f4983805600840138019130618344cc8e5d14d1260e4d389831515291e72984b5148e2a2c2c68413082e161410b84152f6a1f242ef8e588b8f104c2c697b50f9e105420b8585043a13f410b87c90bbe2a1c53b8a8d0b8e2a42523c58d148e394a72ec58d0826105c2c28217082a5ed43e485df1306187272cc6151306269a72bc58d1bae269c2d08aa69ca72a5c542858d0cba196432989a10b3e167454c8a5714eb5f4c54f49d193a2183c53a4a8f8b3216444cf49a9951e164c4d44e4f9516164c4d34e4d8562535a54fc4110826500424349878b1a5ed43e18a9f005600840138019130e183c4cc4a9f8b3e29a4a3989c295031634523d7b50f86104c20b975d0b0926462c68413082e375c47e8991148e167c51f49838826163420b8585043a1054bda87cf09fa085c3e485df0f86375c01580190b3e2a7c5408aa72bfa1834a91815d13a229d44c181470182122c8434e4b8e4a1d8271ed1b924460ab48654e3587f619845054e2f9c1a38bc15882ab216538bea148e0d213a0abc8c84dc184361f5249ec411082e24f46e085430ab24ae2716c7a70d4d24f62088415082e45548b0916d22e6170429f893c9c5319a4bb34e258e4a0dda436c12707460b9443693d29c47068c1e04ddb862e4eba6ddc6250c46148a49ec415082e2a1c6ed93b91b76175c548820f0f8218e449e4b5b96b662a495684bb21bd3876192832322e9386e91e83132511383e31e86189c1b197432c86530c7a280a3c8c03b0f2138263308a109c0b60cc6db4e0386264e1a6ffd365084536c69cf80869b271f243e0876094f31f7cc1b4a458cc20b5a51ec5c1092d09b6336826c93a745d42a392d89363117c87149ad88261054c0748198b1a628a104c3d504111f5e3018dda8cc30b5433088190fae26c44d649cd910221e24d8c6590d52184cc6349ad8cba0d7401589cd05f600644db9311136226b41248db1139226dc32e802b0822006420b860d13a6270c0b187130df2619c52649cd947a37fc6e48a451b2627044e989cd0fb638344d64a459b26261a51ecd93130e37fc11487e31b92364c4e089cd148a26b4279807913a227963ee8e088faf20643308dff0cb2380c70287d70fc60fbc7078397148a101a3ebc413082e28f447e83970fae27341f693bd15451f5e6e487d71c36270453c89e531d25dc45404e1b8fae38344d683ed1c2f4ef44f54e0d845201e470447d78fae1f6cc7189d2948b08b411a89c8947b08a46e489bb147a2924c748a470fb2277c03c8a451c1303ac9d44e058cc2206470298c69c07631c7018e05930e19647064e039bfe1964c638e0328023814704839b1c1f26ec706c6130d51382600c93110056) (ReplayFast.packedGroup 6 0x9c50782450482389450682db13e6275c330c245047e0e0412491968757275c1248027141e091411f839b141a0b6c3a541c586c628240e289b3004e283c122823f07e2275c42889f3075a092450682db23310d8e0e289b30caa63a4342428589f628520e2c8510cc2289437786b5141207140a2898a838b285c00b81b300521bbc3308a250d6a058c5048027141e065c122823f13160a1411281c50756155c5098a1d149a2de44694285906e227c41d88911412009c5078197036600a400b898b02b61d241bf839b141a059c16d828506c51ad6122823f073a0fbc1a946618366198435a8a168e93091411f82411c4a0d5c5068a0907060b6c0a2911c8d6b1bbc122823f0df2642c504839d06ad198651186f1142d1936112945f1305009e1228243148e26cc01383e10782083c1e187c1080e262c12082170f920df4506864d144a0e7451197e7142d009e1228243148e26cc32f8a09004e50741e08a25041e086410d83dd0cc21ad43898245047e21e48e146b5802e4cba330c9b314120f741228029047e005c4c5815b028a220487e4027941209141218a471366009c50d819907960f9451285ed0eca262ca76883f12c228945048a170df21e2a013c1af004d1936122824307d25072281c6bb05a513ae1cb98e2891b0a4435994590d8d10d63e487c307c237f41e242e1886a236447f84eb0f725cea11cc14702922fba0cdc66908d261520c2c6d508be19b433280370812016c11c830906be09b442f885d10b6230c40388b7111219344219599010a1084b6f82e10d6a123428180eb030a05ec0cd88e0800f1b5400387008cbb010433288268cb30f141e0869f2d35194ec7396c52ef913f63a487530fa9105e0f280ad293d104690292e11032274a13dd077082209ec233845d20e9105615587f688270c4ca5c441184f641ac230906c84f71194236846b254d080e2a8853b2575025e2a6854b0a6e4af204ac5e70be6397a015d0d3253a06ec8a14027848a090c3bd83c8804352040f44019804e27fc435827b0056104400c841700420e74c74815d152a009c4db8e0c8043009c01089f6804f009c4358db70b662a2c0108a3504f600ac2088019082e02543aa8de1152902564e48026812719942114027804e196404982a7148a196435498c709fa50a47028411082a046471784e30f4e489a049d8c709fa50a470280270cb2198415282d707ca046450f40218042269c0108093012a0c04015801902c21f5c545409389fa008404a80190602194c98889eb04924772010c86b004216cc53a402180420064101809701260064015830102c2025420989950fae2952209c7f11321025e00c8203012a008404b865c840721ac01080191c0a34ec049409590d6008400c80951c0a080c69d8a9f0125080e27e809500320c043299311082610541018a9f301e27ac53f824923aa139c8eb420392fe297a04ac93d012a09ec43584fd0826105449c896f0fca374c2d98a57130e26544ba8a5502d21424287822914a2293cb7784f728e6296c0738203137d25be49c89a712de29fc6e482d6927324f432e893912de269a49cc93d0cba104c20a893892df0c0413d886b005600642098161151605244ed8a8109ce44bc3ac8a848cbb104c20a980f060221ac01580190fca374c2d9946314ae26545288a5502c219740a489c314b524f618080950056196400c8413082a142c282851112fe05844bd980f14ca266c3534653812a194c49e89730a0a14444b7497f92fe02524b9c65308b238343f88972927b194c22c8e0d0042006449e80978fe2025a49ec01900560c04706865302c202544358413082a142c282851112f624f4c0787e528c629dc532860f0c02266c4e08a7b1506066411287db07ba1d946ea497b84f621ac208841713be25ea4bfc511127a25fa3f8c27b10d610443af89bb08be499a3ebc14904f621ac208841722ca44cc3ac8a8c8cbb16d43eb86010fe1194e4fe8e0d10d6197432c86530b66280a4efc7550ebe2a524edc27b10d6104420a841722be453c89885450eb2458a4c0c263207d25ce0108019012f025c4c840959b6e02544c0886b2fa62a8a04ac1012802025443589db1c09025608089df004225cc00c809513ce264451d49e780320084080809513da277c4b9865304f209ec4f389f1207e098c70449f18032008408080951c0a194c13c886b0cba00ac3ac866114220e7413182fb262228b4822902b062640f24f3c9df0032008408080951323381413d886b0822104c3af899093bf01dc702886b1b6e276e2d98aa293931d7c43549c38a322a024b9c86b073625ca4c8d0551322415a4ddc27b0822104c931846924e126de3aa886a9323116c82d497390d61f9c33087250cba00ac32994272fb2245410884072f16631a44cc71d151d09ee13d84591b6d09ee13d886b0042006444c89950b662c447024899934e09ee13d837f10d61974015865312e60bf444c87250cc25f624b9ca4506fe61fcc63493d882610542828939b01e29fa44cc89913b60e0c4ef489987160e14514484f9132213a1d9c7cb0f5109ee13d837f0766385a13dc37f0cc221ac3f3884104f60ecc2038211070a509c51f89158e4a0dea1d9c37f10d61f9c420827b1386105c20a8bb106fe36c443587e7108209ec1f08915079608941d9838b028a27c44f389ed0bda)))) (q (q (ReplayFast.packedGroup 6 0x4c2a32ac019261900b600c802c8827006433143adae820924b0d82b685bf1354b00424d8daa104a014c029002e05820adc98b02b5092e23c8686847f18044aa415b849a056c4fa838104960b7432f824504820ff411f91ef05b60c4c4fd91fd07ca1c4a126c15b05bd092e0ad8241048a007c13189f9130e3894428423f803e08fc1208263070245f20adc01f05ba197c1228029047e196c1208655002e262c4c3897f0b1a1a9cb5787a70d0e1a143bf83f10fbe0f943b084590e6638940ad898d0e462614131897d27d6553c81f917d220e47f48fc8249049609340c083ad06c125fe4c589870482091432a86851c4a1ccc343845905ba007c014865b002e1a9cb57877f07e20f940ad898d04c625fc4be847f23f5263600f823f0486289c4c78a3904920e2c148918692fb007c122824104c625fc8f7910723fa25f48fa8311313525f600f823f0482090c8be9179052225f24c5c2dd0cb626261f786a6930f0ff416e498592fe263c1c58a2692ff0e141c0898c92fb28e41c2899292f7176c52c4975807a107a15ac3d50569080e2a6820292e70f2c6ab41718fce05c22cac7dd0b2925c625f8fd685e7197c179496f869a5102178c13505e1095e01d82568a4b199429244f38fce13ca11ec16d047925b6268956a92b70004772493d80023ea249cc0011d05248e0008fee91c3000479448db80023dda461c0011e1922260008eb2910300047e9487980023f9a435c0011fe521760008fc090b700047f5482780320aec00f942a801f188c00745618b3a15823fbc59d2f311fc6c2b993a8f5f08943d743e787ce5cb23c2c30130051d263ec976085e71ca417943c38be242821d6c55531090b761e18827003e0914120824305ba1fdc14891ed242a098c16d874913b10b7616e8785075a21423c2c3c3104e007c11f8655048627e44ee8291231209243f843c38a4e0914121941d104e19544f083c30f0a27ea413c2dd0fee149ca2d82450486507452583cd0e9228ca3fbc2dd0a4e516c50047d781ea4c6a16ec2dd0a4e196c32694ad0d511ede0008f408f1700047ae42dd85ba280216fc2df13f10b7616e82450486149ca0e801f0522292a3c2c2490fae28aa1e1c2450486149ca0e8241047e45fc00f89e104c628e416fc56710a10b763c289d50f0a09141218527283a007c15d824105ae281411886b327da0b7c16e91ed0786098c4fc42df86fe007c16f83971312281c3c589f88f0b09141218527283a292c12182410f0a0f4c8f6864d0a4e007c11893ed0f6e098c4f447b7848608fc8c486550f6e09241e187f1944e1f5e16f86848f6f090c11f9189048a4854014801713ba0e5c4ec815b0622445a3c2c64d048a090c293941d003e272c359878505ba0b7cc3f8397130a273c1bf89ab13721e2e13181670e3660ea3c2c01f0482090c8f689ab04c60f0c4dc47538bda53b23a5c0011f1d1d2616f88508acf09141208566878708fc1208655048647b48c4827d0786486a35ac211080d198611694ce8c9b22c400f4567873638921e8c75f0c790f0e1cd868487576064a9543758502460a16fd8e9048a08fc1ce990b06a10b7616e82df13f60f644de42df879a0f3c4d742dd93ea28ac1e989b4804f09141208a611c4a62aa00fc01f05be27a200fc2df004e19541d583d105ba159c1ba83c310a24e341ce839b003e28cc122823f049246ec8d0830f23c1007e00f8017012209144b889fb13ea27e44c482db00f2413a1e1c01f047e090400b83c28acf0eac1e882dd07fa159a16ec2df12fa0b7c01382dd0a1229f22b3c2df1402091411f852707de1e8c2b382492342478418491b08acf0b7c51945278cb61a9a1e8c2df15410f0e048985887570b5401342df8fd20b7a1bac24504860f041e182190f961eda16fc2df004e0dd41d5847f0c790eae1ba82dd10a2197c014801f0caa005c2d98b110c6a121c30084570a6636721bac6550d0d0d8e00b88d285bf196c35442dd81fe1b043db42958a4e256a149c19707ee089c31387670fb637444b0895711be083449185672dd10a1624588da84cb56c486941c58ede1ea2013c9f313ae262c1428a0d06c607140138a0f12da00a411f8243070a214414983d104ca2824c7489b3052a1d24bdc8e3c852b0a14506898b070a0a54c7489b307de28940b38027141e09041a68a17028e17cc883827f0c990a56c7489b31316071411f91b9069a1ad487d429390a20d8c1ce83ab14110996122823f0482090c8d49237243609948f94285850a0e6c4284285931609141208a61143205a41b18027141e00a411f8243002e38941bb837514461c5c3e187cf042208742cc8407050a289435f83ef1366056c50489f3032e05141c790fb292a0ab488a428594460d8c0e28027141e1d9c3ec8a210526262c3128027141e0fdc4ae89571206248cbbe86b108660a12149c7db0f09099614a829305be0b74126824b04c90f4616d866086c7009c50783d106c6282235ac147142d0f463a583cb004e283c122823f07a228241a983510d6a28941eb89b331d232e235ac6bf32150f460138a0f079e0f444d986bf14490716122823f0dde07141e586b525de0d4c50446b58d6a28243a5c39d10a10626114807903111ad60e28027141e0d8e1e689f2838b0d8c50481c5144a1bcc51186b5075627ca35ac3631412071451286f31446) (q (ReplayFast.packedGroup 6 0x281c0f596131166150c2ac8fd92d163eba459c5e10436085450381eb05de22cc2fe8a2914120f2c31484d90f461c4c78486e1143235ba2fec5fd145e28c451485e10436085450381eb0c5218ac6b78e390b82285c51b9635142528de12f8792945f28c42f0821b042a281c0f582ef0a86287cb0988b31e21287e5188a2f2d69285e2fe84890bc2086c10a8a0703d60bbcb0988b3142d17f651485fd0c5218ac50f8a370bca35f41248cb2946f28a42fe82ef0c520fc46c28249197d287e51485fd0c52287c6b74a31940e28dc7758a310c5218ac51c8ee30b8238e251cca070bc2086c10a8a2303d528de5188a291412178410d8215140e07ac06c86290c5a18acb1898c5262228446b74a319412178410d8215140e07ac06c862d0c5628d477598c51dee28b65188a2c946b14dc29f8eef26523b6a519c66528765dca517ca071462156c2a18559200228bc7dd4a319dee15042ab8eeb1db628be23f96ba945b15347774a2b8da21b4c36a93f51ec128863b093dc942b4fec75e4a0785de58145034a0d8026008c0b04a078c52281c17783e31b4a0fb46b796190c5638e4506821f0fa20ff435386570d2a2184b2f8a17142a0de42e08d9505b63d6a50fc2491949281e50382ef143e14dc2a0853f1442559c3d18fba94431e8c8044a1fac320bbc5108ff90a9a287a510d6192ace3ebc2ab8a1f8f464002503ca292c3218a450f8a071b0a28847be8a2b200215342ab8ff92ace3eba515d619274a1c4c78886e1060a3d82512c5571f5d288631686291caa28845128ff90ebe399a50fca292c320bbc2fe86290c5617946be86f907c636bc5168a1f14560e6ca718d991966096416d82491df928b6b0c8a2d200214dc29f90092ace3eea516d6190bc24e9438a94bb0eaa4fe41828f610a6e3d92515c221043e085410d8f7d1f0a14dc3aa8f7e94530fb417745fd85de0fc42fe4a258b221bd47fc9695200117f62fe8a250bca18a46944a278ebe16da510c62d0c5239542c8854d1442399a512c6290c56347a510c7572001287e314862d0c564b9c38a85b7201128361f882ee8bfb18a468842ef941a287c2fe82ef1f2117f6314862d0c56346468f85191a210bbe2fe8a1f140e178410a821b03da1f3431483db07aa0bbc2e085e5144235bc6d296472a190bbe3e687c70c52086c3158d7d1b5e13acc7182ef25fe0f1250fca0d0bc2085410d81ed2c323fa2506c5fd0bc2085410d81ed2c3228240f795390f8e18a450f8f93144e28346888e4307b61e045128d6e944f1f1c314862b1a3e397c1ed87811afa2896800834731c5283650486290c5e17947158b1d0a0e378c5118fd909ce3f1426f8faf0a9611e45064a238c5e2e2250fc6290c5a18ac3178a1f1c3e59fc70c4a1f8bfa086c2f08a092a7218a450f89f716112886314821b0bc2085468881ed0f8e3e343c083d507b63f946d28d6f068e210250fca070c5218ac2f28b150a12396a503c6290c5a18ac72a8e5f0a32390a2feca090436178410a81ef09be13640f696190c5218ac2fe8fd51f563fa42e0853f1c7117f60d9821b0bc22824a9c821503da58643bf81ef0f9a1f1c26c84df0f524e942fe8a1f14423ecc29f8a06944317843e687c70f522876314862d143921b6155886c943f5864314862d1ff228763aa85b68bfb17842c685fd140e14dc2a58fae940f1f1c314862f1c7e281c50dc5091c2117f650484b51faa3eac7f48f0f0cd2010c2a585c10bfa109250ccf8d1eb6078c1888ee2942f3c242e08f10942b40041898f60941b3f742e08ff88f2718b431596192c6263143c94a09941218a4506862b1c02285470585e51be128562f087cd0f8e0fc435f87a90d52193c9c64a13a0020ca47884a1194223bdc76283131d992846b6e8f6906223c62507c6570d512836b018a0d097212f47d59603141a130425c86d71d6928365068fa509863f52506cfd5098e1b5c7584a0b8da61b547d796311ea92826314862b1412308c60885e318612826314862b2c220f0c6f84a079612549455f45338a661b7c3b587a8821308a40844a058d8218bc58b4a038c06518a4ffca9123da4294156917e8d6b0e5c21a97f506f21f0435a49fd8fce1ad413549fb8d4626ba4fcc39d30fd27de2848e3e93eb0114a3a49f3967a32f42cf8ca493e304b419d816093db0c840bf83608a3f04942a3851e8f6b19a4021854517250b0616087b5296927ae194911c93cf1c8c3b0475383321d4a0e3c2270bea071a4f1c15b13c5278614898492a3d27560ad89d493b318240d289d893bf34445a985931a31277603896fe93b71a0420941f58bda07d24ecc22b2865275e8e183152331274e3ee887a939f03f401649cba8b632b24e4d343264219fa4e1c5091595270626886950ce611d421580110026114c22a84b109da26e44dd87d50d061f7c4b64521824a14824dfc31704a10426075816900f60b8408449bd8066572a33bc67731a90a5614a88988033006461949bb803265324dcc0191ffd06b600c81ac936f00649ca49b58032534a4d9c01931c126be00c98ea93570064a2649a78032529a4cdc01931f5265600c981693270064b7844cb8032132a4c8c0192e01263e00c952e931b0064a8b498b80324dea4c3c01927bd261600c94d892a700644a9497f80324ec20f9c01903e5039600c80e492fb006498e46638032) (ReplayFast.packedGroup 6 0x3b44c7a8a11a79a2842540ce6d1d36025405e8221042a18bca2184cf04d23c3c08f8f091e0e0414af54a559f0a4e9c78c4a51812a02f40f3967c945b058c7b58ed714a228b49d38f0094a3058c7b596951f2a292e314862d0eae4f7251cc6290c5a623a0b1c16313970c0412c416382c628e450e8a4b012a02f40b1961313960dfc10f862d0fa218bc5288a55142e2a2c18b8a812c823e4c1bd8565280e3e2a545c1632c2629444e58a55142e0c74316862f1522501c77585651dbd2956317828104fa3c4473685652e563c1a528c9cb0716589251cc16306fe025405e87c7042a5904203416386022a3c528812d11ae058a50bcf110aca59a20b1ca8f14a204b44e5838d0602025405e8a551e3239b418d82811e02079c04a80bd0c5218ac30c861702c61dfc25a802f00aa28e450b4a55863e0a0c74a4a17ac323c4478c8f03142e1514a8449cb8602025405e89cb151e295478c831b28823c0252ac9cb151e0c7c18b8f9d012a582c05e4a5194a229547b449cb943a025405e837f0602087c3e88a8b06f21b844e5813d14b61e9438949cb86fe1f4410f8a8b06f2025405e89cb2abe3b124e5c62d0c5e0dfc3e8821f15160deca0383790dc20c0418b8713012a02f4b0983010c5a1e9452d8f951f163e4c2b289cb02bd2a2e54596130c5a18bc5408a91280e512c54e8eef1dd63b7c7358565030e2cea54eca8b15022a44a25837f2c2618b418e8f131e2259a4459856516752a46764831d1df12a2e1bf8301012a02f45458a5b151e1e94548831d060a58ac7664a9186fe2a2c52d8095017a2a3c3d283011d8a0c1cb158efc951f2a3c78c83211d892a3e18e831f1ded2a2e1bf87d1043e09841bd8095017a2a04545831f062e582c7ce4a8b9502025405e8f190636582c7804a878ec22a16314862d27b92a0e27087a70d592a061bf8095017a4becb2096931dfa0c0c7804a7fa7b63dfa53ec315242129d67c28a751ded29ee0828aac94ef1dfc37d4a65a6ae22bc442812314c929d60bf8e9494cb1b54b8f866526ae281c45a83892b35297e9bf8ec494b7296c52f8ed1062e3b5a52fc31d06463daa52dceff1d8a0c6478045bb943e18a4316817f0b7612147404a578cca0d7c0034a4f8c5a18bc5274a55863e3bf2528c309060a3c62527c67308ad29362b28a312b1255522e0c221043e085410d85c0948b2914746845f1f65292e789831d1ddd292651d8e8d08c63fb2523d3a11f8928b65168f9d06163da2522c46508ba39f251fc6750d0d28ee23284611d0914d629a84b2947359a4736845f1e0528de316862f323d28d6790827f1cf1054e02081532796107a518c56526e50eb6314862d075a623a517c03b297128b618983251ea528a608287f8944b12145124a138c5618b450893a114263baa512c6290c5a1d7c2dd4a1f8c5a18bc23c991e94131b4c36a8a091e212866316862b1eb64e847ec4a178da21b4cb0e8f10941358c477e4a07a6ae0104ae94793a7ba3c4a2e0cf7f1d1a05fc77745379c5219a4a55977285df4e9477f40958b8214dc17786290c5a0254b4a8757140e1c441a0834727ba3bbc7ca81bd0f2502562e080950f8e08543d18406940f1704328938c93ef18a431693dd0eae22cc76881871cd522ce0c081831ced21b62738fdc8c4311fcb3345c59eb63d7c2738f588a6f0bbc45985c12c26282429b85c51f5e13447ec8fe909ce09a47e245c5812a17043d196130a6e1f1c10a854b13ee3fe229bca09012a1a8c2e087a305de22cc3e6821b0a8614dc29f85c50c4200540118a35274a04b41e282a7140e3e1c7d28fb31e063d5479e96952d261b644364a0784d24ca47ee8fed09ce3f22310c5430a7e171417788b3140e09a43108ee71dc6139c76f4a078a7e14dc04a85c10f461f1c10a8fb313ef5a5420345c5812a17043d182ef0f9a086c3179647171258e41e38f3d1f0e3b6c75594bb055e06fcc408f548b8318b4315862f0b82635cb1c80230a5e17144fb90010a7e3eea4fbc5411449171617787c70f9a178404a85c12c8e18bc5c487930c56635c3d482210c5208547088d110b8a27dc58488dd2da25a1c503824907de35ba503d6cd1d8917161108629042a3d0c75a80bf055a2c2446e8f0e812b0bbc04a8a172c910256314862b012a17142f28c388b8b18ac31480951861170617786290c5617042e28e5b0bce30d2459ca1f0bce18a4315862f1c3d17162e08a070c5218ac3178a190bce387c2848505162a376445984e70b8a150429b853f1fa240242398fba916728247f288b30aae137c7d24a198b82281c17786290c5a18ac50f8505185630c460585190b8a139c7f28fd92c3228622e2c5c50a9a155c50c96191ff23f142398fae8b8b40042e28fd0943f18a43178c1e940f281c7f496191fea28662ad8a2c940f15047fa45c18b82281a3c9c6291845170650b96490f9a1f1c2f087a90c5218ac71c83ef0bfa17043148d1104b2329412487931e21281e3e687c70bc2285cb2487a907de281a50bc2ef0c52308c314862b2d05281e1778fe50bfa281c7588629184606ec0af8ee2940f097c784832906263b8cc008f5a916728242f08221042a138c241811e8bfb18a46b742ef8c5228a44598a1f1ade17f44598a391fca28c450485e10436085450381eb01b20bbc19483211e125a247ba48b38bfa28c42f0821b042a))) (q (ReplayFast.packedGroup 6 0x2f4a8c8b4f29ae4e1c45a86d10daa1b4c493870502b61dfc4ed83fd1166393415586ad0d2e138474f48b39f2658c47a9482182c63eeca6b8a5107fa3e72402d6d3100a3eec77b85392c324002402d6d30aa214ecb318eda8fa7058c04a80bd0442085431782690fa63f447fa964308623f94761811f09ce041457047d38fa617f60b185fc8fa7025405e85552c865944314862d0c5e3b7c7738ee30fa6139c2c98e188c8b0f1419c8163012a02f478c8a090c8a3b14b0c8f110a7641fc7818431150119160b1862903022daa26ec3c509ba18a4316985e89bb18a46e5448f8d2e38b2232c4dd26910f1622c846508da28dc7e1421b8442087c10a821b1cee0f1422c96671efe119451b8f70878b085410f8645044218b410d848f2cce3dfc1e288b32c262dfc7be8a372ce9123e10a821f0c8a39dc19c8eff02c60884316821b0c5620144598f7f08fe3dbc50e8f8527f61ccc2474805806a058c110821f042a086c4108f6f13962014412847f1efe27dc7be81250a7a05424fbc7c70c5218b43e896131441272e01a8095017a021cb52805d01063de408284311d4920860b1866930ea3df4b0996311f0a14847a8464586723bfc73b8221043e18a4316821504363b443228f7f104216da460c01b1181208676896191efa00d40b187330eaa287cab38f851ee23dbc369845f30dd191604a80bd2c323df419c8eff0f8e18a431687d10b1a4f743b096411ed617047b785391426058c04a80bd1c9a595c75245c1812a594405e45218cca29f21e2c221043e1f1c314862d042a086c3e8876114fd0d2e0c385c086731914a08864502c618a46b78339078a0d2c53a862d0c56191441086290b6a4c4400a852f08fe2a54811852102fe151476d434b8c5a18ac32283c5104218a42da9311002a14bc23f833902c62d941a58521152920861e286450672058c3e386290c5a1f443b093dd20123bbc2e08b650aba09747d947899d2a3a242a28e7c8c8b0f143e38215080e0f143e38629012a02f431583ef31c61862290d0011dd63ebc744817f0aba58ca247d84f0da21b4c2968f7c86730f14110821f042a086cb0983391efa123c1a78a1d1da23dfc4598520891f0ce41e28221043e085410d8a1d1efe1f4c9d289f68673287419c86452c260f147fc834b274a17021a5c1630c5a18ac5b28b690a322d9a19cc6452c260f1410f87d1069e0ce450e83791eca3a347778ff90b8200cc410845906963ecc2a3848f06be2dca1a5c3c5069e28742e08eef1d1a0d2c7ca8215012a02f4110821b08621e2475e811f1fda06e453d4821878a28742e096131ff23bbc51b805713963ecc2a38b7c8c8b025405e86290c5a085410d862b27ba19140c393a50fa60d2c385861926fe07a23e9c1630c522daa322d3a52c263a244fb8e6b0a4314f4086448f881e058c04a80bd0c5618bc77785c12cc20494a05805d02a21914321863f10421fb447587eb05be10ec290848f1fb91f369bf8215012a02f4314821b0c565aca1e2d37f145a096419e87cd04360cac1e287d30442085412d801312f2505c15382d3023e0b5a516c39d04b1284e22c8a37139729143c98fc891af058c73e93871d290bbeb188f3882c70bbc1fe81628f27116451b8e8108d63e82177c2ef02c61d5c18080952ac602f2177c9cb05de0c0404a80bd0f26284c78c8f691f3a0c8c77b812d145a402452888d71d2a293452a96511f75295629c846b185d294604a80bd05560ac47a78ec30d2e13843544a4d9426272c78c8f9d06463bdc1778f6902c60c043e6821b04fe293479b4a2d82c6289e3af93fa9427058c314862d142628b45138f94945b284c1778f5313963c041948ed7025a0c0446b8a2c946b019caea4a2d8f2614ec5098095017a088431682151cf228b47c3826908623e2c7538f91023e15940828b04945b284c4e58f0105de3d4c0b186290c5a28b41b38a350736623a516ca1313963c041948ed71cf25c6445a89270f2614ec1778f53025a199c369816306020bec1cf86570e6625ac37d4087806a016c13f808694271e4c4e5832514263c0c2a283271d8a0bbc77e816314a2296c45787ed14aa3be4aea80111459296e33282ef1dfa0c0404a80bd0c5e5c6473680472e56221c78381e508ba3a6c01e842294ab272c192832714a21e4c5098ec5145a16340088047149e3c1c81a8a3094a3058c314862d144e3c4a516c9cb145929361b393172d72538a516c325064e3b141778efd025a59e2509c325064e3b141778efd025a0c04a82479393961e4c7889001064a3e4a3c9c5172c265864509416382c60c043c98f85145a3dac19283271dfe50447684a2d82c61e4c7c289cb1dfe0ca45288ed09423008c153479382c618ac31682ef1ea24e847be87931da2086c110821f042a28747bf853d0dc20c0404a80bd0e261e9452d9361116604323c9c16305de3d4404a955f01790bbe0b1830114220c3c186830b145a1e4c1778ed0945b295477b47938eae4fec12c87570c5218b43c94a1185b20c045168a1104b25afa508ca2d06220c5416c81630602088410f821504361f4450883791f0a3bfcb098f7d143a3dfc29e8a4d1e3e2a2c9954a4d82c60c049b08e772c263df45478a4d1ee12a3e1808a4f151700449884a4d88ca2932508ca2d31ea04f416c8095142202f2516c2d902c6025405e8a2d14a2) (q (ReplayFast.packedGroup 6 0x56f477f4339829a58241cc8339115e058c0a8821504422824c2787330fda086c04a80bd0c5618bc16f8f092cee505c77c4399829a01a4527433984421bf47834151842a010410d814d02c618b4315862f08b2116c23383392bfe3f245128a1d1ee23f44332855d26ae299445c88b51eb220a449393a11f8a049436981510e021ccc2dd4221843608540a681630c5a18bc7148855116e088422c845b08ce57fc7e48339143a4d5c7e843398c5e18b40a684592bfe086c10a845b012a02f431584b705be3efa110c62f0c56025405e82df02c608547148855116e19a410d8b95169e462c2ae9615096e595c7f2421b843608847f64269917222d4414892704d1088626e822084d308542ae804102c6025405e86290c564d4cb1f98648443086cb338fec8437088410d85651fd2088410d821508ba058cb0996192c623fd47af8ee70daa14842cc984e84430534317972b1f85086e110821b012a02f44888fd4844318a4316862f1c31086e314862d27ba086c10a845d0b1a05343e387d104d20ce430b87610732512c11046178c52025405e862b0e1663a430c4339842a106440285392da6584c19c8eea84d3058c314862d1af1088610a8ff51e5619949b993650839086e245862d0c5618a47244215843605341348fb32c4e3e8404a80bd044218a410a862f1f5610c47d284e70c2e138431084592e0623745128f031ede1a1c33a8f2504fa327237ed6090299188604a80bd0c2e13840a682691f66589c7d08fab08623e9427382210c5208543178a25090a3dbcaa388dd1e06320c343827d0cea3c9230bc14d04d23eccb138fa11f5610c47d284e70c2e17f475546178c5e18a4976814d097612146d945fd812a02f4270814d0b83011408c938901bd1376242814c8863025448880bc8697194434342699f5618bc0a6972b1f4209a44028095017a0d2c27389111f490d2e314862f1c2109a610d86290c5a28747d982691db64f7419cc7c7042a025405e96410eae101a134c21b143a3eccb098faf029a18b431796d32e563e842b282690eae3dbc0c18b9884d3086c50e8a851f65086eaa7814d829a086c26e8e7c843705341a58e8d04360dfc3e386290c5a1f4451082690086053410d843104fa39c41a58e8d0672058cb098e890a72546445788b911d620a4b6b95bd1cea39ac19d85fc886305341a58e8d067209a40b18095017a13742188e7c89bb025405e8823029a0d2c26e8e8c8863462c5a784b52cda20121a5d3fb143a599c3998339029a058c74a847f1cfa0d2cb0c96311cd628acc27434b829a3a5419c8e890f121b4c46b433988b2599c0a687931d19053619c84592cce053219cc14d069655bc1a58339043609a414184310b8218a431796b71fe917060b1821b04d20a0c7148853124e19a431586290696025405e86150efe053431783c527f61ccc37e96b70da24fd47f444318c5618a41a58095017a18543bf814d0672086c1348283006a058c3168fbb1416199c12a8853124e583437e434b843609a41418163096a462c1a58fab04d2086c1418163096a462c1a583391f76199c2188095017a04142708eaa8863058c9b8985500ba59921a5c621029b086c134828302c6025405e814d096a0d2c2e0918b09b63eca1a5c7d104360dfc3e38339150d05363e8821b06fe1f1c19c876104d20a0c0b18095017a18a4316862b27ba185430b90090b8206cc333843106963bbca9b800b029910c63bf8163012a02f4b0c971d1ff23ecc1e2c6d30f690ce619c8095017a10c41e2882389b622a2218c6290c5a11642da85c0878b025405e821b04d20a0c0b186290c560f148c584b52cd50f1619c8a1d1f650ce6134821b030e0a0c3148b3c84d3086c19c8e6d08623c4c0c383c50fa6043429c8f0304d23c1c2b2962489bb086c1bf87c70c5218b43e88a20878b0ce4736803308623c4c1e2821b030e0dfc0b1862d13ee3c4429e95bd104620044ce8a17173110c619c8e6d0436025405e8221042a18bc9fd84dd02fe22ccb5884312c863c1c74d811f1e1258ec78748b38e66058c7818a1f0eaa3c1c78c845f1412613a26ed3fb0e660ce473681631d8a1f4c50f87552ace3c1c78c8f031412151422f907e8437086c51384dc90db1d7c410c9790d51137604a80bd0442085426e886d10423ecc4598431023d22ce43688211f663fb42e08e8d06723c4c04a80bd12823af445989111fb922ce08288b302c6025405e862f09b622a457c900909ce199cc2a9660928321b44108fb3012a10c405e48b3812a02f445984311d7922ce04a80bd0c5618bc25d82df1fb920867f685c11d1a0ce47898163083219a424384332cc209fcc2a918b020a208475e486d8c5218bc7f695471fda170451b8fc9012a02f41108215023e11947d9882109c218ac317939710da36ca410c62b0c5e12d425b96d88b83116451b8a491f91137610d84dd0b82292c74a45c18c5218b42e08e6b0aaa4f741ce85fc8f27116441045c18dde586474486d30a7622cc2e08e7d0f26235e19c8e6d1cfa010c46b48b38c5218b4a0c4821946e28ec7404793883211743c942e587a61b641724645890e19cc34244dd84361374542839d0c891f4e78896191d89191639983c502c61d5c32280350fa6201441086671166282c380894110ae095413f94792cc922ce39987571042199c01a8163012a) (ReplayFast.packedGroup 6 0x14c2402c1cd04351f5625e8a3c8fa7011c13447d18fa21f4c8b8855722a51f4e29f854122b11f46c2091768f9b1dc41f287a88f8f167ca5047b58166086a3c9c3910e81176e07586b1299112be11681a307c607a2256c4af095a1a742ed478992a662ea380c8610d4d1bf635398bb2fa20b944bc46e38dc61b963728187030243ea372d03103064072371d851207519deadf870c800f001c4ee465d800e51d2324c00713e9191e00386768c5f001c4e044fd800e13f2316c0071a6118ae00388a48c53001c6a54621800e537230dc0072665185e003887c8763001c1d8408b800e022a174c00705d117f600398448bd3001cb7c45c5800e63422ddc0072ffd147e00386e289bb001cc7944a7800e43fa247c0070bd110c600398f8884b001cb7d43f9800e5c3a1d6c0070dc90e66003950e86f3001c4c54133800e04ca1afc00713090d1600393c28683001c99d4339800e4fca19bc00727590bbe003897e85cb001c9a542df800e25f2134c007265d088e00393228443001c992421f800e1f5210dc007044508560cb8767094d054659e9891194905364d787608247001c0e6932e82234c8463640bd800e27742294095800e09043c787990d464fcc20940498066131c0829878801f19cc757400782220544091862f029a003c003972b042a086c262803d012a02f431582df0dfa01247838f130fa63c2420f85650142139c45787ed1176102c0b1c6470929054e39c9386824718bc0a6800f000e5cac10a821b098a00f40b18095017a19a40918edf08b6108445c8857275e0ab41588ecb091e3b5a091c11102a2087c10a821b000e13140b181232c9a0ab415881532c323cec7c98f9d0d2e25ac1e2421f842a086c00384c502c6048cb2682ad0562054c01e8669084a22d44938095017a586410f8f451e9e1e9c36987010d4e1ccc4bc421f812a123c05e4153812a02f4b208f3b0f42573a091c095017a586410a86690436001c262803d02c604440a884211172215c9d782b1024659047ca85391f250546317814d2e56086c10a845b08ce3f22091c111012a02f410a8419100a582c7ca4111829a18a43168110800f003c10a8419000e17f474c96192c3e585c75e8a1d1d85044624285b48093003c10a87d30a723c4a003c00714460124088814d008a025405e811911824db2088c2150cd2003c10d814d0c5e3b8cb9584b71dbe5dcc22d84e7115e1fb445d96772b1e3b2402c8eca8093003c10a80490cca297c04a80bd03ca4dfc04a80bd0c363c62024c21b042a0534317972b0092116c0a840498c5e0534b958a2304360854024806726fe0e647838f09083a139c45788bb2b1e044477d40498c5e0534b958123009205469bf8f0682474dfc77c404994464dfc10d821507323c2420e93652ced001e007821b042a05340b1821f0fa218bc74c96191d72012474d93a726c25cac75293a5066e3ab476183791d42116c332944b1d3a0d7c47980070aca1ccc50a4049843608540a68095017a18ac317866905be3ac4b9584b71d5a5dcc22d84e7115e1fb445d96772b1e3a7402c8e9e801f025405e8911009208542a3800f0c5e0534b9581510436048c7f28fd1096e139c1109009090a36f2091c049024a08542a381510082086c0b18095017a048c26284b71d624dfc30d839903665b3ca8c4123943a085402485470c5e0534b9581510082058c20f88af11721fb4475882902463f747df95bd14625b5c7ba8f27146a3d6a091c163042a010402481250a8e054420f88b91052215c457888502a618bc0a6972b024656f41108f710eae0d1478393af075a0d041978f8b05ca3d62110c2150092151c0208151083e22bc47588bb0fda086c2b284e707f2147a091c2150092151c0208151083e22bc45d87ed143a18bc0a6972b04363f2427396772b1e3cc402c8f488093003c04a80bd009224441104049801e09a40a88215029a012480096311ed2048c457971b2c123c62091c1230436003c317814d2e563f44273815102c61fb444288bb2cee0fe479b82ef05c5012600782690c5e0534b9581510436584c7e284e7009222bc3f688bb07f2171419c8f6087f3192c32484dc8093025405e87a12c26003c1348151042a04f40a6971b1e220124ab987cc8673048c317814d2e563f140a8821b02c61fb4442967705c63cb4177c35d289509a610d8215096e10c4110c3392c263f62007c21b042a09a411084b70862003c50c4269842a19940a880410aba09a42114221842a19940a880410aba108c45788bb0fda18bc0a6972b0436025405e862b0b8a003c7ac82df143216ecb3b82ef00b23c6a007c2150cca0544020855d084622d449388b9105222bc4428221029a01dc0b186290c5a18ac36a852102461974b6f891f309e1c0c1fc82250fb2003c9938e488b8b22ec3f6862f029a5cac0a8821b012a02f4316862b05b24e847e282df143216ecb3b82ef00b23cb22ddc21b0c5a18ac50c958f0b8a139c52344dd892a002421d42ef85de3d1219cc095017a18ac31782df1fc9088619c822102a2085402084dd083e22b49ab85470b761bf450e8f188b774024b098ff889bb086c314862f096a5ada1ccc21b042a12dc04a80bd0c5618bc16f8f0886730ce40a683992c12088478c8a39143a3c4a1ccc339117220a411082150082058c37e8f192c261d543ab8f111e26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x270c64e4e9b844a051c2f98ba89d3300549fe42c3858661cc3964e979d2e3a648e784c121293a6625e84bf213d3a5e84b91c70992476274ac32530e507a610881e8914b11a4452487d803621f24f6c54913d9042628381089af71f646bd4791855a1e422b5c2250ad5375622d8dd498671f7461947cd8fc61f32501c7e1140527f61cd89fc9d23010ca8c441789ae105a747c47d32390a4e0758292857f1f6c15f47f9806e1fe22e3c3fb0b8d35ee1c48d7a86c315241b0456b82d215aa616c7dd287122ae4e28c2c8c6f22aca7043cf879e18da247c691091d132e16e84ca931b23e44c64e8da6424d0a745d2352592484c969868f259d3a1e9ad82712f652fde191832522752e8e2a58bf68e5b3a1c3968ba29d130104ae9841e9d0f4afc960855b22a9375e8c88dd723b92fde2a88bf69427284caa14e85a4ce44cc2ae928285e30d5c178835a9c1b2dcc96690ef097e4ad25b9ce0d16e52ad62a18ab525793a0e375976b268d269e47c89a69d0300643b04e7f8caa395c2c5446188c2499c22e92709cfb0b744c74e7b8caa161a439c71910e52abea068aaf28421f4272bc1330c552dce72b92af16e5126624c821e9cf3014caf043e986ae0fa417f4e7791524e4273ac0cd01a600b25b3c1a516cd39c61318cd2936f05cc4db4e6d99ce098c6664cf799ee39b45a94e6f8ede087a736c5971a311f1e11287c69cd7055c0ac802c96cf37040d18b669cc708ac06b811e88cf4084884827f21f91186233846124c53986141827d2085397e1318365305a4d9a72cd2a91cb13976530934311f939669a19527089d395e95a92af21c1394e119811e950b111c2248a849c9f0ab48244e4da13e0abc8c94e3585620aac85a4e2fa4ba46d415890c69c5714c42084e29a17e46a4156921a9c4748a486b82ad238138663bd97a09c2f198c016821b026a0df238ed2270e3a42cc155909c8e3b0abc158919083ff38c47218da51b2a34fc38e81fe876f52049d183b69c1b131c25c84c321b528e61a28a389c0338046f885e71821274691882ad23bd14ae91089d12369059629581649c171b54369923a9c13487486082ad2355381687882ad24650f261e483f49bfb088cbdc4ded8ca21c324f6c03313d9378e2348dd89bc30c7c5a74dd98cd209fcbaa4dd7a306475434791d69b5f19543318dae9bab12dc347c68f014a139cadc96769ba7017402d91fe9b9353849ee496989ce02844b44db782ea1cbc1dfc3bf043536ce33183989b630044a4543bf877e37026d7c6710e61291e26e83ad06b11ba637483529427291c509831f22d536761148ac09acf08945d44d57ad0e5ab254fc69526352a3e54f8a8e9a9702ccb9e4d31a9c2512a503c55d140d347e1fc8686997302cc1534cb394320ae23bcc7790eea276a50cca190d09320e1fc938c98731f743a14c338fb23992395c72b079130be208810c97ef1cb48bb4b998d2e573cb6589af0f3e1d825cac68331861e7c3cb85c497271f3c3e2876096ff19a4b94413982724d6a52fca5f0c2d2dce25b90e896db1e8c5b4c62d0d4d26de06689b685471a7c1514b678c5a1df25a8c17504352cae351872894eb006c53a43b7800e115a151c3b70545127e24f931a8b032fd45958b9e89df1604277821a96931f9c2184b17800e1152588c8a904e52c16bbf852c95f31ca410f4315a372465c18a90fa95971f7c2184abb867209e255ac5590fa12abe3e8855d28191cae34987750825126624c872b08252ab65b583891a9d254e5b689532f5a47a2551c4e10c3d0bd617a83c90ef2104a550c64727352a7e9ec900f0306406a54ec9bb2fc12a4609993ea951f4f6480a4a8b951615642ad926e951749b42ae928a950f155c89c472d8aa615542a792c28e531cb43948412950b26ec540c1ad0bb929fe34e821e94fb167cbe14a7b8d2e104a53ac02302ed2996a9485b694bf0ed410d4a5b8f2e1e7c10f4a4d830e293252ad87b2fa1160603885808d571aac3b5841294a302ac32c82a0949f037c3534a4d82fe451a1b8c3ad06e218b42094a4b8432084c0f64a3d806e016c51e4a49901226f2523ca13220129163e598b70f5128f604297290ffe18fcae14a3b8eba505a51cc177043528de93083292255275e4eb929e81bf26bc177405180a2137c06f4a35afbe2642515d0d1219e139c8694a298642470a513c12d0059289608d81130435288e5118a25155e052c5564a25828e052455d4a23956a2b8c0a28abe94434f5cac84a1f968e2d0c5a48b4d027e2d4250ec6550b1528663cb83f8942f26bcc3d82ee942b04c40bb4a13863a0c848f04a0b922a0dec504c6710d0527de333803f2c0d27d634b9794819300ec064491f8e36247a4eed1dd25aa0c4c92849d78652450a4e6c3292545272e1d682fa938335646b385051b01262e9689251245e4a6c4cf92ca930b26ec2ee497f8ede06c24bec565024a1b4cac58a3092a72db4194831124ad2506188831d247906ae853827d2189069e0d581a7005916062c08bf6923f098c1c393389223263c08f48f3927e5cfa46ec9cd13ae43f246bc50505c2532a35accbb19121414565993b19390b9e17383e10d6917b60cc87db07be17b4a75947d287d23063f086030c7122ce3349772915b209c16948a980de01ac10d48a5806e1314514487d80ca023403183409053047410d4823aed2) (ReplayFast.packedGroup 6 0x250459888fb0d7e2ef46338147140123ee15b8c6f287a23ec94449419282096415c8a6f12f22144be68ee694df1afc8da9289065228024a0c259236a0ae435f8a6f12821b8497d82f9226e0f94191925c928325045004a6fa36a4a2478f8e1b06520f94a7191369403057c89b43eb804e27ca1c0ccbd071e2cf2079ccb30d0a101c1089408804f009c634838101e6096401387e714020fac35f815f167a1d1c3718317063a2db48a343eb804e0e041f58a018fce364c5c98431167a0e0c63a438181e63c543408259004e31a43f391b507021d1c5b4862d0f460b7400c486185925fea1c0cd9317263cba0e9c75116d103ce01389e901e61d443a38f150d02074c316801883a70fac079c0270fce03ca09cd283062646c2079cf330ec1009e0138f150272074c079886116d60e045ba48618716353a079c02704b204e478a81d306ea1a0407941d38d020964c3091b501e64cac98b975700d60b1491082ab055a497486381d305df0b54b1e40f3848203ca09cc139140204e478a868104b2009c82f986104824cac98b82cd003a0bbc8da87e705aa272c70d8b4500f22b4209ccf15004e218409c43759cc20dd2430ccdf07162d4a09cc72511f21a0412c986101e73cdc07982d7059a0bba079c72504623c6416a8138804f03cc430802714033cac7918b4490c3009c5378f150d0209640798b5313be3cc443086bf2e66057c371910704fe407a430c6811e62349450082590e26218417786df0c661104bb798591a120b54ba1402794de3c54079802694df1f9c07985678ec21c8c4ef4027804e277a0b6c9930fad03ce079856702da3a1a2b3c0f307020e2c5ba816d9af21d1c78a86810ace0fac38389b300322b2c4c3817105ae3c641f2978b14de05b448a4f418fce2da279ec8a9291529bea45801d14dd35e63f380f31b262e4c2188d791d0f2dac6a7c3851a9d35e63f3843107020e2c5ba40f381e62dac79e825901e63c541f586bf1ade2fcc0af8d79028e1b8c013901f0d023cc413f910687d71f9c3a38b688273522cbec88a90dc25d32013c0272ed20fac9ad8139269e3a1cb2286bb0ef20b9279ec0f316d61f9c3b087231af235ba79dc6b304c61b1c44b83649e634c1cbab808881e73c540798f3105ae056c34082ef0d7600643534f3181e61d1c3a8853b96da3c62177c7510e8e3cc2079c0f30492364c5c9825923721f9c10f871f0e46043429d855523664fc487d40f3849203cc6c98b9304b240c417787e7043e1c8c03c8b0f0b262c22177c24901e609643728b931b261f9c78c8431043e1c7c39182d52372057ca2093f10d7e210497e81fe81e7092412c815b0dca3c543a387510d0203cc16b8b6905bf1c1c4c382ee81e71a0479d87510e8e03cc07a862d05bd3cee0af822b04460584069811e9e733c6c0af4f378fce392a797d2891c3610c419483ad05f604b489b467da69e4c1c2c185850cfa5d5a78acf2f1e2a56fc3884f338e460542798c2ef09ba1c4a797cf150e8e1d44bf18ee3043d1a7634e89c516ae0e345a24f2d8b3a3292795cf2b07160e045a34f2b965e0e0c61f437586ea40ea794ceab0d4e1a1c3388a5a9e4f03ccbd14f25826a0f1a791c38519a53c8675586a6946f28dc8d44f1fa36a497419292889e3b3b7417e4f1b8fce5b8278cc2310fce101a78ac68b0fce364c68f4f13a3ba43b4158929a9e23143c5724f0f932613d25d1c2250b8d2c965c280c116491cb65d1872c9e1b4f8499045ed8a3217b2784c75f1a753c1ea858a589dd33ba422a4f03a85a1ea2780d2430622450a706c3253051275e4eb91ba991b0114b4888ac96e7143cc15449d96e6383424e8c8c945f437495b8a2f23913bfe31686a49dfb4ffc32ec04703ba074432e43c38786308a59dc59f16753bee615859316513be62d880889def193c9fb85029deb1a045274ef3a10a12ec8a04ef1829605245914dfb9bf637c2777c70b16d125ce2a8853b252123764b988dc9bf737ec2c98b8a9ddb1f6c7214eeb84321f141694ee9a78e191a773c7990f1e2be224ec4c9216107a6221849d0825078610b81e883af07840eb821a88cb1f94232863a9dcb06b42ef4ebd85ba078cc8541df92f232cc3cf86a683a7077c0e9821a98bf3b74a724387856e0e1c15b8c5f07122cc2536ca6d0b6d2ad617e97df0bd1187630e9528955f3abc35647d1955e1f442ad8ab4954f49ec5538ebd097a430a1c3c391070d3b8e316878f0d4d39467288e3e911f5c5c32b888e9dc351a49a34edfb0223b7609a8131043512c653f84b08d3b313cba28b2e8d331a6434e833712f12a3654691649db71804afb4ea997263aa2737c7e31cdd3b66bef84dc94ff1a6453f4ed78fc61e3c1fc4ed1932664ea646d0dd09824aaa563cc8d192614245634ecf9b0263fc5724ecd861e0c948d04ecb96be3292764c43115753b1699089c29af3164c6bc4ec3a2024784c2791c896bf0e2c0864387870e2d7a4f3c7e713cd3afe392862c9d7b49ec8604ebb935e29e275cceab0d513ade3ef87a89d6b4a7487781b922d13acebc193dc9d6343d40dc91729d5f61ec3144ead891e1aa24c6c72513193aae32786869d5311f4c9d4e519766164c7284e0795fa37a42848e069d4f2d5468d85931a253a969b288429d4714fc96c4ea1a52661cc8df4e9fa57e61cc8f34e9da56661cc8ee49c39976)) (q (ReplayFast.packedGroup 6 0x20c50094811b261c7c11888a883ff01ac0c481df004e24a45c986d707563ca423a8083140260d404498b908b20fb43c28d9307de5b0435684b509b63a2cbbf98b4810724a45c986d707563ca423a868108b24f243c2852b07da62e406d815b1dea1a341f9909d207646448eb91d523ba0414018809f09760174273849511aa202404186e300aa07fa1f9c28320360ab48264375aa16270a06dc37530c101ae0ef802712522e4c4e2824111f63bd40358977284901ae01389c5048223ec0ef818912520e0406d8d930e3a01ac199870480d724a45c98d9306ae1c7c03583e107e5271601381df01b624a45c98d93138a3ca43c286810fce0ffc3b0872305de0b5c1698aa1090d0bbe1db848681b724a45c98d9305de4dfc4948b931b2627141f687e707de0f8421896c10e16036a4e2c92917260b744e28a7991f61a5c77a4a01a7920fbc4b695cf14023b1416b467baed2113c954867b06f525cea80871c84cf5794be282d283bf1a2c1338027282e5f343428671057218a40ef8a631dae25ca4f3c6c113cd29be0828ac49403477487682ad245d279e07f82d287030b14aed838100360b9c150499999122cf42cb8cac836310041ff8999003606c4454499984f24f1c55d42f180223d3206dc35705e20bfc00a80230262289406d48318e520dda177c7e731d210c499582ef262d0fce41883f28b5326642d449c58fce3c642038dc505ad26a60058e88934b26bc6fc498daa160b5a4bbc7e71d7d25ce1ad8353025a1f349f6981d05fd1efe34b87e7080e3afc3df83b092c700dc04143aba79224a41ad8055075524b678c82d692531d1c3a88eee853b0a7416b48fb8d163aac75d86a6917b084c28148318fce0eb23c2c24317311c7e3f38ec88e175ee4b43812b025228946ae4705890e05c4983458f8c8a1a2a21ad87f05ad0fce3f383ff08623b7417f43eb8362001a1f4c1e3009a355c0ae81130236088a1d5d8e930e10e06162931685eb01e411489e484cf4f24322418983121a2c342867304ce4f242434267804e06244bc88510572298c4c882f50d0a19c4314867303be099c34542f58f1e1e6424c93dc84cf121c1ad86d700aa4f74c3892f9281107feb43815d003a263413c418983122e7413381ff176e2ecc1c0802731761a9cbe88eab05ca0bd41d598e916520f7c2f98bab07c21f9c5bd8ebf07d65cdc2a9855524120a0483943abb1765f4417286a71d561a545db8bb30fb6009c9e4847506ae0fa427a82d916f62e5cc7486b116520eac36342f5b1765f4417286a71d561a54c6195cf0d5a2edc5d982f531d204f4b608b9d176e2ecc59483df0be61f9c5b4872327e20fac5bd8bb107c218644b992a487d70f7c3ed8767091a2ea45ae822705aa2ada17ac7db08ea109c27a8b970d621b1c496892931d22e744d28b29307a05742f98dd102560bd45bd43e987c20d6a1e2c3df0fb603142fa8193107a20fc498896128c9099e0ff8189004e1ab4c5d96c10d4e573cbe88eab05ca099c39187e70c59099e5ce8ba7078a0fa454a8e2b27d6099c1ab43e9a7921b5c26d83571c7a14c4c4143c5a7e226a423a965107d20faa0c4c1ff1e4207fc1c08189070a62ecbe882e513ce1f9c21883c4831307fcc5d97d105ca06220ffc02714f21c8c0ff8ba707e62e0c2c78b9c87e707fc4d2802714f21c9438f87c90e161f7cc2989db13f213cc1f782d7041e084c34b82d3078e3b24a12801d1b71099e00a825a83ff009c53c872104ce1a1a0c4c2670d4e1a540c481ff13ce573c82383f32fa25b04c5d8381004e1f9cc74876108621c5c38285931c563bec72a8435044a051c2f987db175236b2382ceed1c8638c46118d9502d23cec69f82d5161202fc0fa8a8f1c722a8cbbf43f3a7921b5c37182ad151d06261338381004e06240ffc9e71ca1062635386952fa2573cb6098bb0a4e1ab40c489e7027a1a549f889a91dda390c0ff94d1305e2ec461185e11ace36920ffce431dda38e43b298e918460894a8a83df0332258a0c4d3c908ea015436b965109ea38f40c487233115062609e93f107d23bb47188e1102d21ac43638931106206245848f190fce0b541f0843103fd0fa62a6954084cf0e040138a790e461c941338385078b36542c98d9684cf009c53c87250e461c7c3e4870b07020f140ad89db0d461a546fd86ff04ce4dfc52e4267b1620d6c55383f304ce0fa237fd3c9262a0d6c00a83e8878b1c2c3bf845906024fc437289a91512276c34a86ff20c6417482c9055078a25dc818937f20291bfe03c987f16111b963858055117a510c75b86a307e6642c4ed469d8e0a190c37f43eba4ea1594943438d9d1a501a1c0c38113e507d63ed81f48703009c0a8872314f23d020a5c32524b5009e013814b0d3a0e0412387450dc90e06013814b0d3a312c1f580270e8a052e0a58b6b04b20e0401389c5071a0faea0b9860871b009c0a582b70b3e35ba0a5c0270702052c1c689c51769052e12c838104921b941f5878511f643ec35f8b29029604323c2c3810492280437283eb004e50f43c291b894030e0412486e507d6009c5008a6f0d7e2cb4124980521f529be47d8a0184922ee4a1e91b90df22e82372c25923690886089822087d70e0412486e507d5250650787108dcb1b9447dc6bf02bd1b9601382b887d70964372438198d2009c1c083eb004e) (q (ReplayFast.packedGroup 6 0x3a0e66d8bf107be35d273dc9b503dd39de430821e9cc3644c27d4cb38b6e32cc9ad4e598d2a1a9a728c2fb1e4a0be271acecf04ca337a015c02b1d6938c6a2e8441042613d43e284069c5344ac92f81bb217d32ce65985b69c3b4bcc9374e1ba36261cc9334e198f9a59ba4c5c7451315383615890ab055612f48564e0781822b62700c6972fae52da6b1c3bb043d2fde0c1818720492ef684d8e2896cb2ef461e83d318c127965f88c6715c62d946b88d65044e279209ac2fb05f204d49f2426597ee358c13241c58fc2180c0e24b51927e14c474182c716a10b4616897a29ba338d47114495892a35ba6b1c2b1055642ba5fbd099231a0abc8dd4a37b04a16da193c3271453374451b8a2921f928de18d831922090c9e51b8bf723720c9c87d414b8296358c18d831f237537e61bd852a830b0a040c2414b9ac6052c8d84dd1863a0c5c18f914a9b8b418c82a854520b927564ea98069b873b7417b49cd939a3874bd7910296772cec658859316812cee2c88b3a9b83111c2c14db9844e143c06093aa9a0313d427b87c51a0135a622186bd09e927368a389cd237d0bb61768d588cf34c849a1867895c32b84c668d6895cf264c98d4ae195c214145734aff9616141457f456d8b321c640b496c70ad9335e66b8039007e426266bd10100764222015ccd7005536b6b0781a5130936360ed81cf0689360600a976295cb273c27d42ed9b02144457241ad835a0bb26bcd6872b8e39ea24fc02d139e127a6b3c537251d0946aba82509ac3084c99a460b8c165612040c035010135765308e589aaf11e47834d4f820a07da680c2130c7533fe38c8b9899db167c5b94cd7837a06fc8444c358f1e1e6464143238f1e1e642e2430b9e020c8c185912293cb01e44f24ac196522b0461a82f5183d32ce47e8ee114d932b694a84bf2531173619685cc910f077417843c1809a4b94443812b0781328676c87108bc723744e043c38bc60f0a33cc4f709ea03f433c4985a7e2583c328898498eb15bc2984b199632381a637ca0d02c2198c096837c877b0da41b583bd1b82086a186c30d22012dce55b8b970a122eca58ccb731606140458c4bab9756087a4e7c0f9139d315e4dd965f15150ece3e283b297973b741d84a998f862a625dfc6b30d62315a5dcd24f097e42f25dac0930cca541a545ca8b302507760ee81d104352eb6530893f269d2eae19c86c297531acc5d0c71b17331f74b918c38970702e432a4b7d86b223cc2084b75a60e09dc57c4b6d87f21a125b5d2d325aa155c9594b3981ca1ea21dec21b077a3c72587c66306f92bf66128511157d2a8657e8aa1161d2cb628f93f08407080c2f985f1192d080e5e585ef1781025e04b8202961f472c8e84afda3d6478c8e74af1a6aa5c2a508c4c109924a3204bc09715e2155c5084af1812e3a8c96043c387863802576cb7d190a01e45794ad5a69e4f72568d1110a65080e6e18203258614e496d429596ea2eb45bd8295174d2aee5788aed162a0a5458745e39c02178c2f88c30954f41c4903827f239924fe49f973e954707c49f1965e927f24fc9a34aa18aae14fc8f24a8f807a4262546d1e930e64b02545cecd30290c3e5458a8d061e3632546d257061647a2545d2a3248a0c4c8df4a89986a2b042848c1e945f542c98389e69423150495c48f391e655b24ebc647082525fe4bf8d60937726ec4eb497f9e22360234fc69f12fe26ee70691e1064e44024bfce9d1d8661cc95b91510aaa28ba34fcc29251e46ec4eb94d6803709d419c877104ea09cc5888339003600744bf45df984602fc58443bb8d3e0eec50883b085db26ec2ef41af835e17341768e18950f17cc5e243eb9dd2006c00e83ea94f32bf405f8c1094035344b82841293ab27541908309223d27568a58307248d2716124867a8f6b02bc3da48fb802a5cd2454c12d0bd1213e0bf8a8c8c2b173430a47858eaa009a374c6e90a551c7e545912d150e44ea382c72930391a3e61e868f18dd1bfe187832722391b961138ab68dc70f7c1ea8bbe8d1f0f7c5de467fa4ce462c8d8467ba35a461c8d8917d0d1e46ba2bfd063203e152482e456799422ce42cc8ca889bb1374386452b86a6568c1ad4503b0be372a24ac2b70b3e2daa1f9d05b030244ca1e7cad519fe2f5c6808cfd19ae33b411383ce87570e544278254866b0cd406280c3157d0cd660680bf15f50bbe19c8e76853f15fc54840278c7a009a0ffc67f0cf5077e76e82fa836313840704139827248e20c4c673162d03ce465958e81b70a7c1694083843e0fe4361406b8d8236ac07f98ca804f020c0ef802700d6275447d868101e661fc0c482310fce2da43918c4b01b64f249bf82ee8107009c03589d511f6077c4948b931dea1a546c9808305ae1f9c10f872303624f240ff41b183be009c4948b931b261f9c10f872305ae01ac4ea88fb1dea1a5404181ff03be009c4948d9317261f9c218806b13aa23ec77a865703621a8c37286fe8363009c03589d511f603cc0ef89291b262e4c3f3821f0e4610c4c748ef50d2a195c35684db084e5dfcc3883e11896036c995801d036103ce013806b13aa23ec07989290fce159a0ffd321090e501c550850281e70ae4ba087e301e506263f382d51e324c5c39297d9066a1d82041c9291726090c53c406b83fe009c0c481df00d61b5c4948b930756) (ReplayFast.packedGroup 6 0x176684c90f106524222256c4ad0bb11a7e4b2864d0ebe1d5c3a7875d16d226cc3408459073a123c10f82590d52104c5bc86d10d3e057c1f886131d6d1a7e25a839d0e660ff416b82c91d6e4bd436086130d3e30dc767842d15120f64614469f84ca1a7a4bdc62d13ad25964bd896513171e643c78b6c92f757144b2c3fd009d24ce1e18dd091af18b45d545679676159a40cca87197d1d163ab943c8e632e0c044472d803226bc045468f8fb21e0a31bd0d5217642cc879899f21cd17966b78d850bca35f22bdc3272cbe4bba24ac4730af509e63ed82788777163439641a9825629ca084c597021103f607e944e82cb06a40b240f787c6530a06dc0f701b50b4634d82d0877309145134371848629ea1b6c6b111ad0a4e358829285871f14522429b848a0dc2091c20f024509e628494d481b31a3c3e68b64816728dc86c404f809e208440c82d70c7a1254202840301b2137c26893c91cc24c8413c8697285e573c6fc8a990f9a39bc3d4876b2cde259472b96870166370410d93dd14ea27341cb8e3484f30b5c41080d909a24c8440c8e612792109c26f8495009e18f415d827905361c74499842d02be0cb4ae389dd13150a6e3a28265186e33b458d4279a5ee505c16940d9903209e41b6881904f20a6c24a84031bf20364b438e4c8537096cae780131c31036640c8495080609e416b82c90d2e50bc06c8397080a20841ac8a470776358c5e587a905360ee4c61821b0e620a7cc12897a84f3013c13c82c3273a1912161c2d7282e279c13c80d906021254410804f0c7a206425a845905864e9c9ff86370d0a298c15c97cd0ce219cc7378eb28c6f1c7454642c38586096c00988191cc20b5ca0b89e710420ae454c8e6f14b10b0e24a80d9072e1014027863d103219341ac8b7d11e60b0c9ee82b915321ea46e080e485871c746884279892a0364201840510420b5c40c98d91b06505c45687cb16d9036624a8403080a013c31e82d7073e0b0c34b942f058a0b2413c93dd01b10db65c096e484f3338c6db85e914c1036616b82c305920b1434b942f01b2057c24a839f04b2100c40c804f104219344e682b705722a643e68e6f0c6e59bc2fe80130046025c13c89e4858703640af8495073e1014410804f0c7a0b5c40c84b508b2193416188fb16a20ae2161c39f04b2505c5d693dd139a1c741618cda81b312541cf840310322084326836d0d2e50bc57280d901a236ccb72436d892a0e7c12c8403080a2084027863d05ae2064326836d175a279c9ee8aa301b203443318aa72ce60d0463784870ce24e6a553c63d139a3b3c5b58d6e954707c497b92f9044652f45a896c115450db6201840505960dbc1b682cd0436067c5a896c116cd2a366258a8d1d423a7c5608aa71d2a06fc84e4df9a98607bc0d0966e96a33a743d493c101c9125602780272c12206424a835b282a011c048806510fa4ffc35f98e329865b043e18df8892b013c013888b2c1218f440c8e7b092a59cc5a88e4dacde2e063e682b896a3009c16b8b51273a2e025a8c1f12dc208b40f696911dd52066027882109b62064b048644903320640278e4d004e3bf41ad48199042135416b9321009e18f427084db1c6a39ec201839f10323a1c0af48199376273446e8c3716a2206273dc0272ce60c9a71ac4951d9e3c4c66f49338e3a10b44994c379c7e286c5844b81939a1c7466f449fa96e1f34ae7427984f2127a572c1f129862834b374adb924e1a72568d4690ede537cb374a37a4560ab48e14987864e5ce4977404f904238d4027437b85d61ca41bd8987277d09e62228ae4809f09e42218e61009e208451b8a990f9a39bc9bf82d7279239ea51bc44304f22084353869526fe4f24271442d9a4a10b456d4443986e0ae2027c82115a209e422184e109b2013c7308b80888720843268a371cc23a2434a86a70fc61ea4072844313193a26271847309e928de41084d528d509e623f882104f20b5c51b8ad105721f8c61b87cd07662a643d48e6f1cf623ecb72941705a622b4109804d27da0d641cb942c9cf7138c52c93e10026008ca0b88ac986f1f8c61b4e4d880a0ae461bc79516d92b065608c369c474ad48c591de9ba337447268e229707085c10e8b829cc30eccbe84cb39c5206fc0de908295a32b449bf8cb295a308b42db82791042193465984e101b203446c18655005a1124730848f057226e43f18ad10b1539861ad8e8d05ad32ce23f82790b6e08b4410864d1d12636433081f125ee4be42718d831cf607bc6598695089239845b04ea3a05a40ca746c64d13560d0213cc82104f238d6a94860d057129b61ec83dd1a2909e613c839f0c9a16dc3978e3505720ecc3f18e6f0f5203942238a6d282e298271ac279073e16dc39782b92f9a18a2718c2c905ad32cea0196c1070f1f8c299427984b220849de827909c2137c26c8e3511f64b9419382b70b6e38c44f28ecf0fa23a142b78cb3070d38d635f82b884f34ef412c864d1d1a16dc13c815f064e0ae41d98a990f9a1f8c9f68e6f043e0b5c10880e5304a111c2c58533004659bc71a427983e24bdca61822d0d7e5b84506966f0446630cb6082d70f8a0b4c0b082fd00224d6c13c4e9d87661f343f185e89d1b4ef412c882109aa136c2db8e311d12057c19382b71d9e38d44f28e8505ae0e1c16297689d132084743c6130571)))) (q (q (ReplayFast.packedGroup 6 0x25cc64d8998811311643454053876e04740448c8901120b541fe838707922cf4009804d00a63cb44b943c98112312c1dbc63d070f04740e541e1873a1a2a08ec1e1008e013402a8015306a04720f5c23127460e1c32781eb18950e1e2298c4a83c3011c0268055002e19cc23c82d504620edc2208645146a05562478a4e811302240f0847902a907ae59d86a883c30224023804d04620edc20281e10f921c8c5b641e1808e013416a8089080a0ff400a81550882111c9c698350b0e07840af862b222217f20f0c39d0d090556023804d0112004411893a32bdd0226023804d306a0ff4023804d05aa014c02a80130022055434581cb29163aac1a5839d07361d5c04482a503c218f467b899f19bd0786755871d16ce27fc3538eb904fe52b481a850282ab011c02a8015023b121c3af8979080a0ff411886a710da2db4a3787c90f2a1dbc2db85330b1502d617b82f9004657b2046c6c50119023e6638e71187902360128821004a582404680b52a9e046408e808f27023ae43548ead24f21164346927f218e49ac9398969236904769c08ead14b9023e04787df023a02d40aa80250d5218b43918dfa811f0094356408d804a1ab408e80b50232553c01281e110420554af2837f0d520b5478c86bf27023ae432d869329221e9c5ad8459011e023454083c31d15078601295e506fe02d4aa7811927021ab475c86a91042401c047865b0e623c643d3849d1bf5020e53f8082826753c473b40b5890a3aac3548025aa9e04640998025090a1a2cba4874d016a5f8c30d86290ede296205ac025090a3c82012c0250886009405a865b1c5a0b7205ac11d02aa078401280b503d63aacbf189af0c5218620f5c11d02aa078401280b502661a0430c86a301be0b5451a41e1804a07840f584a30b9218cc2c283870b0507ae0f080250c0e046435395cf0cb625e4755808f0e6107860f080250c0e047408a81eb0d4e195c32d8eab1522023c0468ee483d707acb0481e1004a181c05a853b0266047408a84a3094217441a2821b05aa10041fe86a1314e087c26e8387086228541ab83c8870f1a2c5318851070d137617284dc8bfb123c35341eb804a181c0f54387811e36ba0f5c6a70572123c78c41e1804a181cc5d4025aa9e04cc08c84e30ae6009434a82d50d4e1dbc3f183f916da1b0c06f81d782b627a2012c1192a9e138c34a80b50a7604cc52c8023004a075c4dc858305aa1a9c51a8ae5070d075e08a811d2a9e17f408c8a59004a138c34a8b61004628e4394821b2e9258242b982d50d4e28d47738a5b1dea10449f693dd072e0da41878a5117e102d629d81332a9e047408c89d903ae138c0f580b514b1075e08a96090a76046425782d50c7a2764099954f023a184c0f0821b03ae067c15c8f190fce63a40448757156a17f446e84111add0786309853b02320784200867b05721c8c5b4467b82660b5430981190a7607841f687512a9e045425795cf07fa100410b94912c1218f44ec811d0bfa10446178a331472370cc56845909aa19ec4a98d6e8cf705444ef867b1d960e146a6467b896a271433d4a338a76045408e82d529220464257813318be2ad41bb8e250ce21a1229dc53b008e047408a822315ae0fb40ae467b896a1184a5b82b909aa38f470487330cf6382c5194ad7808e047408a82230a7604644ca839d0d16295434282b90ce218a4265815c932b3c64c3f82b88d7300f457494c08a77553c08e8115023214ec3e981e709c61a5435383fd0d7d14ee099954f023a045408c82dd141a088c3e9835f034a074452c4133822a542c27d971329221ae45d68133132a5f343e787c50a75265608a84fb090a19bc75486848267045408e808d011e26543e587cf07fa2b5c16e825b1c2e00b4111813306b21bb44ed839e975b0454c8a4bab8fbe27ec3518e8084a3199c1284a1d8e462872237c59708dd206640c8ca4974702640134b9b81be1a0a479c6052a49208e41188f297070e0412c430d84b6004cb3793c92b9e1dc416a869f2fc60c325c0c4db1cc1173619f85cc96fb0e5c5bccf0306b104ee10c813a86df0dbc13a4b679bce3a8c1588e4e8387089c06081c296cb2cbc6278c41187e31445dd8c3b189a311c3ee871b0ece065c0b38ba296a34d0c6ae4b3ba95a6264c6184529637035c3854a5194a254447584a51a28e43540dd92a08f7702143dd87fe8eeb370c0ef81a30eea29441e34465afa61192224c5b7089216f222bc0ab18d90086115802088a7114c2d6845695cb1e7c3cb86a3093101c60388176827f33545a28cdd0b2e04fa1becf1d06f91c4653187108ea350f438987511db118aea0197df0c551856a7f861483bb079c73e81dc958338ac1ab4aa799720b4a30bd7a31736185a22ac64708a928be7868a2e94a35a6c528865703bd2a8e6b391ba951b11fcb464a8789b24bd498d4a7b8c5a29d63cf879714b60b345d54a7385ba039475b4a4784ca00ac4dd8bce948b555c13d4a37806e54d44b14a27806e56b24f2ce012b9d27763d3849c876f19cc1db49cda9060b4c4f3980a8fe719943f94137826e14d22eac7c90f823b8a09fccd919ba334c09f8cc68a6b02d42ea8534861b0cdc345430b8616468418691ba8277087409d89ce8dcb089437242059cda312a083c205020d0f5e5f08d2907ae33c24cfc30f25fe27324b2c4411e1d) (q (ReplayFast.packedGroup 6 0x178424486ef004a1d6427e93bd0ec6173c1e593d517be258428c85c282a32eec0f58bdd17b605445f287e9046a062455c82290e32164c03c8391291220ac41988ff129e547453e851917ce2f7c301863a831305445f28bdb021e2f340f58bdd004a2f8c35987dd17760e4432988730866253c4a6993b120a24c45ec951d0d9a14642808bdf047e2f5a0a8c18902a204a455c810f011a09cc39281dc84e704a455c808d03120544be987e517b6043c0f5802517763aac1a5821f03ba3624298827307162f3c9de82e713f20ccc3be90231db610a2139c57f326237120eecbbb179a2f4498b8385130106260948ab92fa607745ea415182523c2455c412982020b5c087c12917c6043c5f281eb02a22f72087cbe30fd208d40f580251776043c5ec80ff05aa2ae403c83d1277a18f42c685b317aa14441398bd72a164c14a37818907d60ed44e6427397b6106c23888c9046724bc364410f97762f8c087812985aa2ae2087c1eb17ba08a403c80eb0a12043c40a88d928ce04a20f5c1eb17ca088e2d7863c840316b422084ff1ac213ea0f5c19511d22f520d4c3911775065622c9942804b2f8c0f58195004a2f9435781a917aa4d3449789490fba2c7c9748bd10b42218c4178bbb00fe0e44146828b0b2a063c1308bdd06522bd45e741eb832a00945f286af03522f549a6892f12922c7c2d08272832b00945f281a917aa1f143578be117c614442858ab917ae518ca56860117b617845f38bdf0de21d9415f402583522f543e281eb17c22c7c1008bd90d7a2f8c288850b15722f5c1199523160e518c07a94ad1db600942c68bdd17b617845f38bdf09ee05a428c8433162e15a40ca8901121e50fa100c50517c507ae5f081a9163e07ac2d798b70ebe2f6c1008233011a088c5ec989908ca4dfc3858a131d0a2f3c1ab8531109e408a111cb1f17c207ac2d78bdd0b1a2f8c0d48bd50d5e07740b4846f118e23243d6892f0d99080658f8be103d616bc5ee81690b1a06a45ea8ab900f608a41008bd9044303ac9b182e11029080636082d683d718f45f041dd80fe2eea0d4c7c50d5e2c7c5f081a917b2189c0ee8be30fba2f6c2cf822117ce1bc41118ab92a4616b40f58bdd0bc208045ef860117ae1404365892f129209ce3c98bba84031c643b285192a3a2404481890f124a0804a1f4223963e2f840d48bd903ba2f8c17a8bba84432f841118ab904422f5c30681ea84472f6c0ee8b1f17c21f14a91987b0b5a280c0f58bcf2e662f745ef85e12fd508865f081a917b22f8c28081dd044224d46164221963e2f8435781a917b207745f1823501d614043e5890511be13a4244848b17be180c46085d70b5a145ca8e8bdc83d754a45f041dd83ba2f920d4c12b0351077615e8be083532f8458f8be317ba1abc15e8be50e3216645dd8391173105463ee9771177504ae22087c50f9e16b4baf4025804a04a615e8bd4804b54a458f84ed09e21b045e68be309ae18345f387db004a2ae428880e9045201ec4d04025804a394a05ccbd105ce2f4a059c053046204a43104029805202cc1fe80b9022604a697b815e81730474014c029016654a438580b900520cfc16e834305aa0d1c196839d0166014c118812914ca5a1c0ae8655044604ac07a86171896374440c8e61153239bcab38a5882530e7405c8029067e0d0c19680b300a62994ae382dd05aa08c4b43815d0caa088c09580f50c2e12b44998c4a817302ccb73839d13e608c4029802902ba088cb4382d5067e044c1c34029867e0b741a1839d016600a4029823102ae02e473a80cd039a0d1400384250caa2994b7386d7090e322205cc39d017254a426585bc817308c40f781a105aa5b9c4f989730996310a059c053027a08c41bf85e102520cfc1cb839d065a0b541a182dd0166055c0f2898f14d605444f980b918961c74a5b8e0107ce18543b1983900ee32fc65e8ca50de206a44ae8782817302cc029812902ae07741ce833f03ca0b744c78a6b0b6e15e432a81d1027a3abc1ce89f305aa0e5c2f0823106fe2abc73184d500ee02e465e8ca5296e32fc37881a907ce25743b1868e835320bc4a4818f2f861c6c59940b3816618f4118886d28de17f20a8c1eb197502ce0598129065a014c0ae812b02a206a20f5c7dd197906a665f95f9178a31f41e98c4a82a304a41cb839d0462014c0ae822301ea02cc16a877f0c3217343718b64816704a41ce89f300a600a40948301067e0e5c1ce834705aa0d0c11082dd065a08c408081510352571c588968702ba0bc432a81210446044c08a80b30c2e40cc8de909322fe4624207803100b61eea059c2310226045430b827303d6199c0598c4a83d704049b898551ba627fc0f5427396ce312a110d88f0b6e05461188101254646fc333815d05e2088c139920130aa0454833412987fa04a41db863d05aa08845068151070d08860f28220876f014caa9934f073e326c0b04387a74e25cc625412980a6554c0af96a305aa1d7c1cf8e5d0b6e1fa4be086110d5900a6029823108b200a41c3816104460b5407a875f02510e1e1ce808883c307943854129aaa60e7cb5185b916a223f208ec05304621882014c45903c20edc1c380532b2e00a40af8161136a0fc40948a2502390ede31e8c4a870f18f462583fd0d5a2c6c08ec2d50c7a4e9c22c805301120e7450681612aa6) (ReplayFast.packedGroup 6 0x1fb402a967726e628c4927856324aa04bc9f892df2b8e197c1158910810302040a0924c833700bc8d3817123e2494c0639051013a42f4234866900b609fc01f819b2e520c0425a84c30fea496202ac0c720a200fc929817123e200bc8d3804d00aa42f4925809d898a04146f1408182e247c4063905100b600bc8d3827f006a00fc92984630102492c12780850ffe1fb4b3b809d249d093e01f80812496559c92b80c720a2494c231802f234e00d40b891f1020a42f41279241133a1ffc3f6967725be493a127c0c720a2494c08290bd046f137c7564081818e4144929846302e247c401791a7007e02046ec971b020a22bc85e87ed108659dc2728b89249d05060b891f1018e414402d802f234e09fc01f92530282492c334846901025ca48c58105060242f4b5492ef0d3e5ef20a0c03f019311d4c9840c7870e00fc023808d24a605c48f8802f234e0204063971b115e1fb40a0827d007203249209257249a504cb3b884326e628c474c806300ca493c272856324aa100c29a821a828300fc0468081005e469c063971b115e2164023817123e2032492688b12be50326046847d3179031e023925308b2116c1db4081a4a6130c25b84c524b2493c20b90bc807f44a4064803f20a20234aa7924b0aa64cf492b403f819244a4929817123e200bc8d3827f00b6093c25a803f249611a414b403f849e00fc26d9258807f44a412784d1249e103425a817123e2016c01791a704fe032401f9253046e153c92b8a8d217a041405081bb018e202c40687eb10020504040424f819244a4127924f067a492c214931508fe004c00a92570a9e14f492c888f24a90cf60b891f100b600bc8d3827f2252494c234879b0ab20a5c92c84c50b92561485e424f82e247c402d802f234e09fc064912924a6093c9258469096e0a5e3348ba50292462a127c17123e2016c01791a704fe44a492984290dee116423f924d2cee495c52488c4819344a4929817123e200bc8d38297049e493c1b6905104fe016c19e924b08ea0e349a490bd020a12ec06482ad2bca48621c6c475249e19cc1c6968d21790e3625a817123e2016c01791a704fe494c08280c9055a486412186972b9e2e6c9ac886086db1b1414b424f852e093c3629050868711f404c424f849e0cf4268924a849f0a5c1279051067a492c23a842b002e18ba19ec17123e2016c01791a704fe44a4929866908d24dbc19e8b4e849f0a5c894925302e247c401791a7011a4d4423e98bd2496011433490bd098a22cc45c885706860db492040c9881a00fc11b80a10192202c40688110fd6200442a824e852f49341c6924b07a24934894802f234e553c8288409052e4902204d25308c605c48f8806122520f9c92b89bd0ffe1fb4b3b8843249e139434c84d112da12ac25496b687cf1d7cabb43d182e247c401791a704fe553c828438d805e469c894803f24a605c48f8866908b6108c45c8857068649041c6827f06da41421c6cb4f07fa23721a1c27d2d850cf646e83fd248108ee235899c82e319d411d82cd048205c40aac1550d0905c619e9051289619d40b8433d8cea08ec1668077004e1a143c4861a852f0d5c0bf831d166108ee33a827502e31a143c48170829f090416b82cd149d050e2688428805f00bc12c4039811a4cf2017c02f26fe42f2017c3010686486401782af248e244cb049051067a49040bf80392c0a027c11d80bb2792492c204814f24b21e9c47292531772041423482970f36154c92b838d12c61ffc40187eb101e050c063438d80ba016c92691f10ade0e3214bc9a9146d053eb049051067a49040bf81bb099215640a78825116a25d422c845f2f7a4932017c34324320cf4920960927a2096c828802722520d54017817f052e2954597828123e219d43428789284a1d6c2184297813e0fbc35386ad0d1a12d416b82bb052e494c43781052b750d0e34b8343248e352c12d80132cde57e4ae74343867a0f2c9e88354867b096419e924726fe42f41a182af04b64864009830c8687096419e9247068644a49bf90bd03720db41e8802100490f469bf90bd07a2494c9e4836d20a2492c34f846915a50f461b69051020a494a186c30d2a010f2623f8056877b19cc23c95f0876f62f49264387aa9e492a1b6c36d06fb023404c436d811a120c34f4115822a20a21a5c49908a90d1610f84fd276e07ca19fc6ff301244ea199c9cf28b90bd60868df31bca37d457d82f5191d0bc645682d685c30b744db92f8857f53c4168821e853f199c18f957504a909ce7038cfc83131c740c44269853e086a100c1bf004907ae029826883bb08640d18aa683530ef40ef418983e22944012412b825608020a8c39906f904a608c8648821f0664a2940b9ac12009a012cb1f17c207ac5ee81510dde04a455c8be317b600942c980b92fa654a45f287a50c061f749de8bdf06fe1464b6440b982522ae401294ad17ae2f6c5f1823502a21bbc0878bcd03d62f745ea84290a16106c3fe8be509e65ccc0af9150804b04a455c8be317ce1f6c0878bcd03d62f740b48bdb0b2600945ec80ed01725f4c1b68bd4817307ac5ee8bdb0b262f8c5f387db021e2f3435981510dde18945f287150e322eec3c98945123e552405c402597b604a455c8be30fb61fa40a886ef03d62f7401284f92a46518cc9d843303122f940d4856c8313))) (q (ReplayFast.packedGroup 6 0x2cc0e88a0d0cc610941dc81d105ba0c041cf86632dee0b7433189791e7a629ca9381548a1703340e685018cc62892018c05d006113fe10b8211043a3b741b493e505ed01963b4806488130864204440d8d36103211dc0370475043e2f3810e88a3197c22841238432048a278c697285d13b623e8fe281b71aec06d44e98e4639fa1bdc6930f7d0916122837a89bb091c70644cd88fe355a265d90b1af112ae1208b7489430c0462b449988b22b82228c65108a10dc633998be835f13340d742c384b224a441040f18ede57a42ee87a915021b7c10b89d701e1090e30687e10c7a090c2d9847f079e1dc45b642438c1a1f8431e82430b5e12642e242438c1a1f84a2d863d0916090c3d18797172a0fe43a6861b06e212341d786ed05860b2435042c395a214bc00a88fb31a5090e30687e10d2e090c1618b9b07f212663b8848dacde4d641e7448b811a0b5434b8f272bca0f0c1189839093d11be99b970c88cb186ca0b43cfadca627a0dcccb31c5243240dc913887871a5c12186a707471e3c3cc801987f200643424387af1a4ef2186cead1d72283cad293810d522084af297c50cb61a4c3ef8acb043e186c39180271d1e0234b0493f71e1e0b5c15e86bf05a62c64070821327da13cc3d383e52efe0f0c0a783ce860b1a0450b4277941e4e040b64275b17205b2104c7db041107de0728498829f27448774059808a0464760405783ee053c13b81f700b240a402b915904ea45ac082825b00260964182913b004e0d0c8a5830d22362e0ca80911305760a0451e434387de0cae20782b8861b0f2c1578b270576265416b430583ee096412d801300b240a48b5810504ea09dc02b9159006e0dfc195932d061a00bc88d83a3013e0abc1c387f884ef0164814805722b2116422f84aa84eb015c8ac84b5097e11920fbc05900ae45648b5848b220a19a4814827522760a0c13b83432e36462c4578301064e0c1445d802f08de4234082809d03ee444c88d82c513e911be02b9159150645dc22a84d922c611bca3483af22361f54b9f917088df015c8ac96e5268e446c3ea917088ab1ab450795c12bae03821a1c05722b212d426284b709861ab4846916322ee0cf630580e084ef44148b5902904ea44ec141805722b2122c3348101067a3764b94911300ba09dc8ae433da2d640a419e810100ae4564262834321190cf6080910504ea44ec814805722b245ac245802708f2457402e846f067909d613a902886870d0c75c427580ae45648b5848b0cd209d48898ead00b6027413f84b5211a5ca427081010d3e54a4644405780b240a402b845908ea45ac8ae805d091a128413a82372226423408299030ffe1fb422a44a388fe009a250c05708fe0164013448d80b2015c23f802700b240a49e4910504fe09d4889405780b240a48b5848d22ea11b402b910509421a1cbf1868b166a19cc0c3913b0eba12b45628105094512b608095230d6912368b5848d09575ef48ae448d839644ec2468429096a0164814805d08c6050c8b1803109475a34846448d80b240a4140848c89430164814827f091b28fc8894031814200c408281632e9509d624694170cea09d2246c2cd0cea0aec00f815484eb0e6c13a448b88d201648144343ad1a456423484d922c612d49bf91052e36376445791132d32272488d915d014a058a13bc0590f12505c13b82538c360cdc013405980b25824882414fa6fe423202cd54f22b245ac0468059096a131425b908d0916458a02cc08d06860164272954f22b219a4021916b22ba542c22d949108423a948894059aa9e4564334804322d65cac8ae845b029e458c25b84e7084222bc3f688bb2cee563c88980592235053eaa7915922d6053c262848d015a42320a7d54f22b245acb95915d08b6010c33484211172215c4578859011a2e2434a908d029e444c24e913b04fa57cc12982bb0d42446a24ec08d0d3e02620a7c675029e505a246c4b52bbd122e0228e9288e30c14017446f896a12dc232d38122c5115622c98b908ea458cb3b915c88a738148f044518e4e2a7221dd0c5037644ca051c3472e62057ca2d80a282c722ec3f6805d09ce058c21d4447a906279c22889cc88874e74013441b88363874945441b88364a142a2926c88374bcc2a0926885e31f0c3e487cf06890a9e36b869e833b011c0468099012221f4023808d11163a64a0a819d05e203dc20d82a685e35b843e282f08837195c35f8f1b0e190676046865c80cb06746a840639b02608c2de97b900ca018c1178804882f630c2078682857f1bec3688990815f02bc15f42d189ea0b4427b440f8eb61d345b4440d8592629a204c21714bd0f561fe802687a31f8c1db41859e1606121dbc231080d069e16e832f1dba59140d38744875b0e6c6e441a9875a06a21c6c03b055a56421c3c6411441069e0d393e486eb569426d93dd03110db63ed836c86df1f741b6c3d50ece12321b3d43d145108263598208867b0a0c5bf42978f921f0c19c836e849f1f9c1cd8e4a845705a411285e7021e051c367419b8d261aaa0b8c2d70c7a0dd20a0d35706422b6c45a40c786ce0b5498b40818d260b9202ac321140d00fe3338035063e0a0c12a402f807e0204080819b249600bc064924c805f00bc8d380c720a200d40b891f104fe0204080805b24a600fc0cd924b2ace495c23680850ffe) (q (ReplayFast.packedGroup 6 0x19a420c902100b65c6c8c58ba5115e0c0442c807322560c9c52683830eaa09b41b3913f08f20c8a039d02100e644f451f97bd0bfa072c89f8c351852117c64280b308cd01ce89e84590d3e122c0469117204201cc89f82850166033c87e91412e36029445781632285033e142869f011a40840808459227a02cc87e8dd9221228ec3c485fd1d5a30d426a87a8812b12dc9c0914080e70a147568073016643f2039d13d08b21a7c04680732042122c88b81011bb25c6c88488af117222ec409838d210a138426c914922821f548a286df012a17f2039d0210916445c08082dd00ae1994059894b21fa22bc45c8dd9110a204c884838d00e64c1c9cc908506ba447c46e80cf01aa1b5407882e2850b44f41429141096e450a142c4b5270109ce16282a307fe100420482ee846f0c5c181831921f1064e0c98e130a2236f20c9c509032508ce57e8c048327141c6e64107844e064c41d883d105e206c083818a84030ff486940d99d2e374426e80d9152d07ae3698549024a57420d3cbc7017e31320c4c38f2ea505f619a8273004905e62f5828481c7133c071413f86125532033c067011a504a09ac9cf09ed0466029936081e3048401640ef8b321482048c08d012102ce9e4937f2c12035c34f80b281b3284465640938fe6024a06bc403274601d2029c053073a58249e4858e80a70ef43af868b2f9a25e4abb869f3276014c35440b3945a1a2a047c3d3145501d67568053896a014c24583fd05ba0b54118808d091e1a9c51a8155023e5204c1a94ad0ce219cc33a80ef0c5239bc97b84b314b24f241f3858900ea0c041ce868b06ea4f7422c8029065a26147458973312e080431b407587fa0b7416a8a3502aa19cc029808d306a19c41f38589279208c408f848f0d4e18a497b8651186a122c059818906ea291c1d68681026a178a029c3fd05ba101416a823102264dfc75684e1019e035c06a946300ea07ac24786a7146a055461a8a99035219d458788dd00a60e7c34089c080eb0e5c2028ead09c24dfc08983fd046201d4196832f011d01d6202937f07fa01d408c835880eb2c6c756405380ea00a41fe84b509c2035c26f80f100a604fc4dd83bb01b22a8a09fcc350e8903c620284e100ea00a41fe8231072e03c408cc5d5190503c61ac808f9dba2de42fe4075971204641fe82dd080a0b541188075091e1a9c7568a3502aa08dca568c3509c2033c06b80d50f9a03c40478397179637f41ac408f8ce619c40d48b0f073e1d7c34084e930b609ec281407585aa101414b878911ad014e02983fd0916099408c808f080a0b54118813f09c201d4a31829711ae31a42ea8532827f1ab4be281a9061650746328b3118a63184148904b244a531490b911902fa05e41d2888280eb014c1fe848b04ca046404782dd080a0b5411884e101aa518c634853306160f0476c85d5034e0dac1b4897b00e9023e02983fd080a08c4047848b04ca0464119813f06ca1384a318c6886cb0b7413b4233ab9a19e209fd85b0ebe20842fe8c35150d023e16e89bb06161b844c981a880a70ff402980f5027e023c6708d250c7a54a408e8364811f0b5409f805301ea08cc0478cdf07fa08c4693839b011a4e8c22b83c10eae2a2a1e0cedf1b861dd41e089ba811f0ff41bf82d50c7a54a408e8365056e0e6c5838cd3011e337436488972a410d964dd87592ac508ce09f805301ea0ff41bf86c9125e252461c87410e321bbc1198cdf023a26ea119c6ef07fa18f408e89bb084a337209fc37f05aa0e741cb813f0c7a142c1198b570a5e2d1a119c37f027e145c6688c4f19d608cc0b38263105e22441b295210f5a34749c285ad03f2622467d451786fe04fc2978cc90d662e6438c85168a5f1f7436495fb125d142e1bf82d5189a333c5aa8d2b19d2059c38d826306ca224c432850b19f201fc145450b85aa333c626826316aa059c1bf871b06ca22344a28895120a18f42d68d1b1a26226453e8d21040b63f4696413f9a4a04fc5a18b5717522d1a09fcd270d9224bc44882052a25014e1bf82d500a60e741cb850b0a5e04fc6668d09040a349c07689d2827f0b541bf839d072e142c297813f0c7914be6268d0b199e34ac67481670e36397a09fc50b06fe14bc09f450b8a162d5a297c37f0a6a3434668852f19d514d61bf87dd0d9224bc4a4972f31ce145e67284258b5a072a09fcc4f177e2e8461f4053884a04fc28b8053189614ec61e413f9a4a338409f853a80a710941bf82d50a2e014c29d82b7198e336435985352e4914eea9495630a6514d6358839f07fa101416a87ad0e2e1b2c49a892b11be4e4c6508533056e1c646638cdd01da21eca5294c504c210cc14785348a670ff4299453594c205d449f858a80a7109428b839f07fa0dfc16a8cdf199a342469386b301da1f743648b9910f624bc38c8261129234643c98a610dde014a28bc37f05aa0e6c09f8ccd1a12081467380ed26ce21ec0b38516827f0e6c1fe82d50c7a0af45838759027e14ce545805380a626ea212c37f05aa2d4c5aa8b45084a2d5c15e839b160e287a212c6c9125e2524212405387fa0b740968053131e0472297c16704c603b49b393850a2f21fc3d697768a172cbc5aa8b4d16862d1c616892b095f4e4c446876c884b1d0437a810c8773210401484ae83a30c041cf83fd05ba0b5411880530a16) (ReplayFast.packedGroup 6 0xd5208bc12b1bdd02863138625087d026e05086270c46130404d8368822321ac08881c5022e24f43328459111225c4440869506b21354491896b06690d66332845912e24e044404117838a11fc08b42d9896a13444718880822f0714088886b0c46222442d82d9096a134426d84271102248c471854d11a223c448e811706d217e443c85ab12b50b6642d81111112071443598b91102028416c83590e6620821acc4590c4e188c31285a3120e242445d893b288a10dc3db86410c9629dcaf342d98aaa510c4ad41c586b224f41b5886b0cca0e9416c855712460d944ad836b074a21ac33282d90a8a25c41ba8879038a0eb41aa885c875b556c2b799072d810d5622f837d12710716435866506d60e9416c854510f212fc1ba83550c4e1ab450787a70f3a500caad81c5222237a4681980f14f10e96088888886eb0dac1ac811106ea21aa1c0c6270c4a233445d87ef115e4ed421c4375911224f442d86650aa20b621b5c35511010d961ac835502220d9443543698c461304b5543678306242c2d343659112220449e86650aba0b621acc355022221ac444888106b2557449143598c46130447188d1123a64c44ad855b2d550d56088886b11120d540a1893c86ab1a5435386950efe0cd449184d50d510cd631185250992155c85b42d9897e238c465964e8417222449184c9127907ee14489388223573436b8881127a21ac08885570a8a157449188792b92256a088c1110f6e5114468891d11e2235442b886b03f61dfc08b88790416248c54195c90e96256c02089210369082e31184bd0bed07ee31186ad096a136427084df0f6e220449e8923288a155c46888bb123a22bc2fb935711661e044ad88c32c0a1d2a000c0010f7a188c0fd820b0f62516cbcb8e5b27562c520dad37f1185044605d848b036a0b640558697285e044426c86a885b300043de862703f6082c3d88b032756389a0dad503091602ec00087bd0c4e188c0fd820b0f6206d426c932105b22c049d58e20836b29c40da42d9adca1dec2459469290e06c2144c6270c4a017422f843883a30cac01341918eaa1a120a8c1e72779047601082d6818f2c1c3454021832209640c882d51a5e316466582490512350c086838f00421c448dc86f31a8a1afc5f5815f028a43ea010c08d01ae0b540c88d2f0512350c62c8ccb0492023401083fd0e22470c3798d4512f2298c1cf8231021a044cb4d811d006223740a2836b018e13fc0a88bea80430a240c8839f07fa0b546658d2f07b20f341ed8beb1a6a35140e881a329fe00841b48a248513023414482d91e32007c03a96e304ed0b6614483d507e20caa144c19105aa2fac0af819105aa34bc086814518b20e2c665824907b200c41fe825921f507863ed951a8323078419a810d05aa27e4c74839d18b235145f58f1907c2332c69a83551a6e01fc0c8858d1a7634fa0c8cd411e320f2c11287db18b234fca948b070bc234f46a48d6b28ae05a4156895d12ae20bc431889f03220a24a95838504c20b647128d3286ab5f4c69f41e1821a0b540f085a10b3234dc69e8d3f0fd20cba0f0c2d51a7e54a42f087e905aa31641c88d410fba07841db987f07960f846a28d3528ae25744af894912621d0c3dc86c683c354a431e87e905aa31641c88d410fba0e5c1fe80391a661c6c2378b9905b21abc3588d3901ea626427d84f90a26078426b893702f6191c9c6434987aa3c6219ac2d51a850cbe2d69522862b2be44e54311862a0cbc02b8311005d0cbe18989ea865b38f41949115055a420a0c9c45903262bfa185c14500610c0e4d184aa800f073473581d9000d014ea08834900a6101a052c55901490b8e9f597df0a3d0b1618f805685471a44c534297845252c2142cbf7301909ae16489e4841b09ac99541e9836607a45c38ef116c507a60a281471abd072e0f48ae6836f15442a98056836b122c070417b86b2014c1aa4163aa161a84168415588b20df2067c077004d02962ab8056812b33e4042c07f189901ce180825f064d00c68a18031010a42149bf90fd00e6023402c849d0d8a0b5c6d5912b277a270c13e9691221101ce018913d010a421404a937f21fa4084039846922560a0c052918b221228a43c29416812b12d404a4085806244f42628085204211a4082803100e644ac810913d004e0cac06780f1057628f4884878902070b3423240f187a20b5a067c283050243f4884825b284a1e24a0b801130da2b2a042c0312c12023487e849d0d8a0b5c895950b277a270c216827d055a0924884911707023b3a018d54f2042021423a913f00ba033c9e490fd08fe451c36b908501e2015cad9912b22860b74c5c8ead0bfa450477984db076600c40aa867508cd03c6042914308ea44fc23f80cf2a9e40849e480bb317217548a08ef30062119c0138a3b190502168a180f12aba4524aa79021147e442402d93c908ce5a3484280cf21fa00d408284c7010a200c407838d0786445a078d54f204228fc884805b2792119cb469085019e43f402b80f1228e56cc89597bd0d161d74bf19143095a29ba078d3c921fa015c333954f204228fc884805b08ce5a3484280cf1da63b54c7b81cb229207c4895835b064e2fb4a9b8d5b26e206d40db817b020a040c10689350d91033eaa780ce81ab1d541918676819f116481097bd227e118c8a140a5a1fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1934097804d005a565c04095c92b8e18e400387c32f51026e00b81110dbe4fc49bf804d0002189c05680ab13e216ec2be95c91e0a3d5c7e58f3f1f7a12f420a4081845e571a006c017009a020400681d92b8d020600b81110dbe4fc4002864d025e013400080a7005a01b442e400d802e044436f93f1000a003410b80a90681003600b81110dbe4fc49bf804d0b1a000410d826902e615f426595c906f23c147e581e31e7e152c7c482ab1a210016097804d2b8e3af40e681d91cea263c0b9821a8007256c2c6862500120014040846b030e000c74888af116a23ac48585a3001a1ccc0888001002e188c312887910ba236c28e83350ce60d1cb5381210f161a0c2b992e515e2402a006c08108d600240018e91115e23ac45d8111000a061c00b804d0002189c31186250c9a21e442e88db0a3a146c19a8673068e0034090864b0da21e2c0919369086e104ca5d98ef1101000e0028081030e005c08885390005020649c809b0002217423e80808137023449c408192720004a73806910b9001600b804d0002001422c846b10ba560449c40058012010c0028878808b1894b118e90800b189429c80050b4900260da8016800b188c3128907121623ac45a851b0c86108a001c54b1ef65a9c7fd4001800212d404d8045002e189c311862509c2136449e885b1246220422e854b0006190431f8491113a102a001c6270c46189400183810872002424940018136011421980170176044400286df0102121c046938100021ab2040c0810f46028416e89908103212cad4808081430c8c3c782e48103264434180810825000600080e0800b001443c409b8222001443c87552ae204443aa898a800b0014031c93d008b1b5c00b400b802e595449e40058c4e188c31280450a721174031851d0a36001400540638c4e189447688f10fde22d420584390c7e4ed2022c85b008a14fc2a3809b066a23b43f780628137256c00b81110f16248c19d9564808b011445787ed11d63e6c05040458222188c312809b1f360cd428e851b000a048432186d10846116422f885b008a39a4739833b1b7d01164ad8017008a0444051815d03c60672050c85b00c7028400b811103f61d542429711011a018c763409b91da1fbc144885b127223b43f780a102225c44470400b8016190c6ff843880971e6435189d6802f044404d895b0192005c44486230c4a557c3c580d50e96012c43c81270286147447a885701c6189402588790c46050c088809b12b60324aaf878b024e14744768909002e1ccc06e885b0b4611ac22e84591272212442e404b8136032406a82dd02221e844ad86df2a9655c42e5804a8287026c06480d50e9604444ad955f0f16005c44486230c4a049c36c85390a46216c47a885701ba038eab18347069e236c46182b11bb503763aa811081ab04444b7895a8193026c4ad80170832044431186250416032406e874b0f460d34b0280d5118621e445988af11d6146c368871281bb032449180170832082c04d895b1112044431181bf0bf2247445a88b306b1035636f85d28193248c04d895b002e044429f88790dbe174c3a58923111206fc00b853f10f2152c42d809b12b6044436f955b10ba106410581c506b2005c44486270c4a19a4158971b0d7222bc004873c8137044404d88790dbe005c444862501920354ace88810e661d543ab84bf11c6216c46d88d10aa60d9a064c111013621e44448017007a1064311820b124615640dd80c90bf2247445a841f08b20c8cab840d589aa1a54b8b80231145026e44480170222151c7cd88ef11e2233c48d88b501aa026c06e84bf11021a5458940dd822222cc16188c28137005c2a38f9b11de246c20c88890c46082c04d40d58c4612d4471888109aa026eb558922802f24f400b84590286026a064c1110c46189439987550eae216c46d854f030617e42d389091231026e00b8459127a2224088993112b62204aae80d51246216c2a7809a8097264417240178192222449e895b01ba005c49181bb01c610a444489230376038c08886270c46189402582d9183a306c2d6820685b322244918625025658a4c5c8880809706ec5949315009624e40c0847f10b5038e31386230c4a038c21382d9183e271c6188c2b09362a1460342d992460444313862531be5e44ab888790a8630640958c2081c7189c3118c0318165bbc604401789b604444ad8627262a55bc2148015002e012c42d89390302145443c86df01c6321cada896505b212a4ab88b07164a2aca16cc1110f42187a06ec11112b6189c06e82d9262a55bc2148015002e012c42d89390302145443c86df01c6321cada84d312ca2e5a16cc6270c46189479a84cf0c12183c2138a9b1c3e392480583330a52259206ec0dd07da07c206ec1b312b60b6442d8365124655bc0888481127212d41aa89170fda037442e875502d50d5608886230bf617e43bf854306a90d96088956f1e6a133c304861308e6348c30786270c46189470f8baf1c910b664ad81110b1a0b64491836512721454ab0887886cb044431386230c4a012cac19315319218243098e1f1c92348c6d142d985b2553c49c42d98b1a1784b84895b0a9e61aa064c88905b2032449e4359a74a230a16cc85d127a510caa7893901ba22fc46782d886ab348c43c43358db2049c6dd40dd8c4e189406e41c588b2) (q (ReplayFast.packedGroup 6 0x9cc16e82d727da0b34382408b8c1a09cc3d3879d0f2a1e84047808a808b066402294da81172e8c16b800b0e9a022c343408f8f4e4fb4109820f0c26138426a860d0c0e1a8c13981b105ba1e743d085e1009e27ec0a6862908f216342d884f7081a4f94130808f04d204341c28d9484d309a414a408f98962f1464e8c7d017e023a134c079070a362c6cc8d9717fa1da4115426195762c22125d3d104b605ec00a83b083631e743ca83f90d0a1e743ca83f90f4e0b743d081b11726037c2188697004e4fdc04682d7117a4fb20d8c2690e66092c3d387950f421dfc30d98f70b6216cc23c826f04e606c4be284b50c0e09fc130815f2d0e4f44180886104ca386a13fd7c509aa09fc168840c84ff06c416b86c1085a2a2461b8b73028e01649e8960f177909ce3d383d084df184cbe242698f3a1e5468f426180b24a0c933981b3135092e3ce879508b2171422c97e308b255743ce879507f21e9c16e86290c36037c39180cf0d2a0dc42304243af56057c02c423986fe046c6ee417186360c6402b40cf819e417c0b8954f24d505c693f80cf20be1b14939845b2c1246d43348043011a05c40ef82d70c7a47eca85842d1632092425a8ecf084222bc3f6967724f2136434a89891c5d040e3bb877313b501be037933103be009a037c78900de040ca45422faeb619fa111c4792e9d0886aa784a283b7106c08d8aa0839f073c0ed821a842f2fd40af80308417186c2e2407d80fa2b0a0e2c55512f906e6c5c97c509e9000e1808003064d06d665f85ef1949046e18f8470820b023406b40f1976e39546ef8e66815701d41db409d878e6252039d7e309e9017e1ce8ba280b344cc02c912d00be420caa78a8d004d017e02f901f00b2553c896405f80be041403b8059225a62e489884bb09464f2487d8a3f220e016c13f99031006203c1c6911509165794ae7979115ed017e02c912d279243ec22c846d08c628fc89b912f220e63dc339827f227206d4263849500ae199c6a7911531724c8424f405980b2407c03990fb00be420c0dc809d222a2564883405f80e643ec02c901f0832017c08d912b05564454055886109165794ae784f12bc6090c26c931b220e09fc4e14073a6fe0164841807304b6004c0138259038a0cac1a180f12256542c1579115081a59bc3f1877104a62db2039c059203e420c08284c508d2009c12c81c506560d0c07882bb2a162c9c88a848b2bca090c216405fa1f6106402c901f08d2017cc1f987304fe009c88386750d0a046c3aa807280bf016480f846921f6106425a84b7098644c489c86951506017c5898a95064e535a0dcc09f0cd20ab4452405980b2077c88393510d8a44b4af29381225e44548988dd5226501660ef91072c1243ec25a808d2a9e1b1489682d7225e19a402182bb2266542c22d8421115e1fb442c96772be644c402c869509aa1a9ca9486bf085a2a2412481b907de3b3a0efd44b2922505c3c482cd1691056e3cc821e8237085c896811b096a1ab49c087a7226212f489c411b8416015c8968669006e01dc21088b5124e046c0ad827f004e0cac883877f0f4e1e5ca0b871f08ca1ccc15f411ba25a00dc3348421115e088488a820b048e60fc8c5830106220cb454182230d5a5f14507845514b65d34089811b144a0dcc0ef4223a27222ec89684d92262125c3ea85bf2e7e44d2110c20b048e44b4139910704fe085cae795e50f4e12d41e7918b075e0c4210bd12d08d244ca105c077040f009c3aa89792d5d07ee180871510ea057c02b41d58daa010c70141c58ce6092a0dac4792b5d06a60b49786833b028454c40d383aa034c0668500831f065c14882c082bb05a4114807b031d04ce0ce8c0f026606a40998bc118260674607815d157a377c591415d982604cc0ae819d181e1c6416a8be90d662e620d4c591181905760ae8132833b06a45fd81b5180204cc609815d164606744a88867178201fc146828b04c22bd4012824917dd06a60da8b23026630046098a93157a06a460081330712304c2d0871b1872251444693930eda2f020dac8e9182106a616a8be8831f141c1104133982a30446098bc10266088c6074133964608d40d48c1709e62fbc1c58c0d0472164c09997d3004a3004124807f051a62940c74133846a06a460b8c0d164613cc11c815f157a04cc03c82bd013240920d4c77f0d59067660885a10fba4ba43a08bfb033a305c3a48c0c833b303437a8bef02e70fbc39d415d96460e445e041338a22300415e8c10816f4c8422380b702664f841da84ee828719b413741278e66040434282b90d1619c4337898b0247296c0274115b04a0b5a088c31d0589038e3329886814f026c2f48023014e3b72035c06b05ad011641c804481bb009c06ac08d05ad032608a8026817710ec94040a986724e42053c2c70541028e2c68ad481431e3c3cc806916d9026e16497e88103023401340698eae1afa000c0012631018e00097ce808b000442240178002211a006c7711151002e02785bc80134a2c8db8313247d000e0d488dc8003000c42d800108f21c24088400588e6234a001c009000a24e400180630aa611ac0c08044800b0004034968f002d000e4ad800300150006000885c8007163400080170222000c36f895b009a4fc40068081000a16ec04d857d1f12078cae34005802e044436f93f1000a) (ReplayFast.packedGroup 6 0x341206cd21f1c35034e09c811b2e8d02ae18880ab063e034a016c64d317235a499084f709ea06e478780f90f9e1f1406c97d1096a109c26d83fd0c9a03f4016852909ee084c10c81631a02116417984a701ce11fc3b040e7a7ba16dc067824b07de09746eb8111155a0ada06cc0d917025f1206cc64d0d3e2644b608a0f01163982066c17113a902de9de82350fd202dca8540ad9b62096a029c0bf00f6041a001c5e1096a02b407383f10d7e1f8c116819d019a043c001800700a603dc0f781a10962510cb3780d8800702b407383f1045a17840f6819f03e2292c35f87e301424dfc1d9800316fa03b2087c0ad01ce516c62540ed815a039ca2d8c6881cf0a1c0da40d1a77a033611681a50cc2001c0f640ad896a02b41018bc30bea32aa056c0ad0be2329405685eb0be263f465140ad850e2f12051c10f0f6606a204bc9910c3501361c88389192e324c62a8c7106de0b9c63c4007800e1d5c0ec804d000e63a431081e3022604acaa9816119364dfc0e681292b2e5a8c68b81e50dae03b404b8d6f061e0a9c2814007809a04ac68b81e305ba07940e681d9014604bcaa98347000e033406880ad0b7636b42be8135163204a40b797f10856637483c8b6b15d9001e02680a32aa604bc09581e305ba07340ec800706be05bc34540a38d16028c15381d9039a04a409581e305ba033403a800702dd028e0ec804d0c42097c089812b1a2e0e7c05181e303b20134310937f141a5a8c16e81e5045606740738b0e84bf0e7c0ec81cd03c601343108a0d2d460b740f294e9161e0b2c79e422b8e2a0c3c2f292d3054e0bb20b7c6d7090d04ae3af812b03ca2992095c1e503c6097c095816f2d3a08ac15398e90b79097e0e68a2503b2086c026825f025e209c16b425f809a073451281d90b7608ac0f182dd04be287415385bc84bf08ac3af84790b7908ae0f2952883ef4b1cbad41e987ba1d4a0d4c593035105762cb815c82e305c419f412b842204aa05cc0b30171068e35181f682a715440a941798d220dea0a0c55d028104c62c9822a8257087417040ed88b22912075c301130d039e16582d681a70c2419090f8818b2e54bf184170e9a296a055c057005e0c1c188407180ea0262022c68b189e32f43f4804518ba330416a8acf00e233140558c9528e62f24a9481f504bd02ae5b78071997a63f465e9791192a011462e8cc105aa2b3c287945b01c2313c5e480c5195208d43f48cb700e2327c502812b03d243aa038c50f0d6203ac0bc87ab1b7101166278cbd0fd20fec9af8acf2a5202341978b410bc232a4658856702d201c4662945b2f2263f45e48c95196e031411281990a320114a6d80e701da20ec7298c9f12061fc4219856880e332f43f4935f159e0cbc6588ca91982313c0388c9528e608fc5e485ed196d01c66278cbd26be2b3ca9485e119820824640877f19522d0415d89ef096a01c43028bc9028e0f12038c7e9065e54a430e81a307c60ee451280ab0226034c32c9383026201c427b4045997a54a42f0945b31fa2f240228cb684bf180465b41e98a3232c20c7cb3f159a01ec645407d80fa2b7c63141278d5a2cdc0f48403024e2e3c279818e824f063c5c687dd03d20e5c5b8812705aa2d6435984af1141049e0938ab083d307a40fcc3d1003107a61f7818e83830fbc6f5418f831e3ab49de8b8a831f2d2c4cb83f10266063c05f8ab104ee02a20c7c3f102660f941fe8b4b031e0b54070825902662d8c59b824903d2057c840418f96ee065c1e58b6316962cdc1248b5905220acc43b8871107e4e4c44f818f30860ea40fc8b8503820aa4183918704be42a2132c05d2a6d098601581f104ca009206dc1f1148d014602886ad13c6283c13a80a880a362e435486ad2792579416b93210036036c0288261188a2b1c13283fd070e3242130c6ad31720b5c990801b279209841fe83871632553cc2c426185ae1ab4c5c93210036099c10986a9091e4fb2060c7e307e2028454c83b31b8e292c06082d2849736841f7815e84771fa411a94410c75046e08d8138808708ec021803b21b90906340864d09c61a5434f8bab2fa23bd211dca8f2391087e3ef89fb043d063e9c9889f031d08e604693a2801308e400440d78fb25dec3c3407586fa035cbf180752b9a1f5a0e5c1cb2e31088eaad865104465564036888683af15bc23c9559003a4fac37395bf2fc6186a0d7c56f26ee4e84bd9956d089e0cc425281ae839722e4404823a82b719cc111414b811a501206fd80d050a0fca00cd3ed04261f8c326801901be006c16b82670d46022c0a5868113661cb4539414b9316013a06fc01927da084c32682d70d824c6c9c086952a163bd453181ca80334fb41099935277a551c51f93ed0422282c1be87e300321a1c34597e307f21d543b8815b30b21ba40a58c6880334fb410986bf0152193400d87e305ae009c22182671116553c351808b14b21dbc00c87a88153023403a81b10f2e0e1c16a87e303ae2db451a825280371f8c12080df05aa01d411881b10d7e1e5c53d801b067202a41778b2b291a5fcca4040df83be19d406f86a31d5a19d406f869305ae0b34232802681bf0b5c166824101be1a120d8c07507a1056e1258258829b1e3c0ad40c384a625e2060c62d285e1ed4b3782c9077d023e06080c30049022e35187950f4e0b743ce808b15f2))) (q (ReplayFast.packedGroup 6 0x33f40268db5191e4ef40938b5f0722357c6fa98e907c207040998d9f1bee08941b6802115f605f440f407f824e01346da807f02262bec2888df2822701346da807f14ce37cc28282771bc901fe647804d1b6a01fc0898afb00ea023482d4113991e01346da807f19fa040404c8113022f416c1fe80b320ca0ac481c4113809a323c6da807f0216207449a86c91be501360268df0815f416c9b091b0809b323c0268b5f0fd2044c57d97d300420cbc6f981171be901366af804d0fc6049c6478df31be207040b98df5015e363c3ee8afb00420cbc1318a4112cd01366af8df11be633f409387e902262becbe982d500420cbc6fa804d022f1acc6f78a4119fd044e15e80af820237cc0938c8f1bea0bd46ef811680e75ef403940a38116208202bc5c100ae4d440468eb90d5a04149c089dd0031015e18686ac80a7077c906402981462cfc653805718ee059c0898c6b070632ec0148acd045205246bd804500a62f1c095860f19261fdc15e8c8a80af32ec02b82bd014632ec3f48053178e015c1cd884118fe1d9c094811318d62cfc6538c8b28e6158464940579976014c5e387e90146329c0898c6b0df22cfc0a4877f00522b34114804511561c543ec97bb00ae32bc0ba872f0236078c0e78085282202bc1fe8e3c823700a40898b3f194e31ac0a480a30df21dfc38a80572ce62b3411480450fb25eec657859f025232ec951811b20d104a6051811318d60f6c62641138252044c39d8cba825304a402281131bd632ea094cc770226028c59f8ca70fb21bc42cf97e70e360e245e3873f0252251c5558cb48253028c0148acd167e08a46538d7b027a1b6c65d411387da044a08dc5ad031d028e66180a302272f1c0298cba8147516c65d4053822601140428029159a329c02983cb07a60f641ef93bd18fe31ac661837f0e765e4463b8b3f1926059c0a387c7000620ac416888d10725c34bc281c280a7329c0898045036600a456681a7044e014c66187d90be61bc410a8c7f167e330c089804501465f9c1f0873b18ed014e6538113036600a456681a7010a5e4464980030c7a16340298c8b0b5a2cfc657814702d252741bf88ab07de4ef2029c0030052014c566411380522b340428235023613ccbc88c6b1926329c1ec80030225046e6538cc3010a0f7c0148acd0be6044e15e8c8b00a72cfc0a3859d00a5028e6358145036607ea014ccbb0146044c6618129178e02141ef8b3f277a00a40188147194d028e04280a3023504aea948cba814704a409583e10f1a31ac0898bc7167e04c441d88371206243465d87e9047e548c65381fb196a16bc0518cae826304a41f08c6b167e2f1c0898cc303d232d411f8cba82570b5462d8113198604a45e383df167e31fc0cb951f114e20fc3d78ca68253044c356812908025f0465d412982224ef465d411b8d5a044e65d811318d6021459f945b295a54a45e38c9305aa63f42f083d918b632d45348217106e0f9444f949318fd044ec3f8111815201d2037c06f0419005e40d8016821f195c34a8f0e820f208c958410581521a7a07ec6010c6902469ff8026808f011c0488d8d267d03e6023967081af14ac17c40a98152041416e80f9091e035c18280fc820b03e40828757020e1c52082c0f9091e1a9c07c8107091e0b747568ef525ea0412083c2dd01fb1a1453186731da206c207cc0d707a202a606b808d01da573406b808d01520f5407bc479301d03b6c1a948104625bdc05440e785ba2ce206bd7d131860234c5d82530d0903463aa8ded032102563ad9416811f04b4a8240859a4a035c0428d0501a2344c2f88b55028e03dc68d8593044a05a40478deb03820f846968cf3130620ec417818b01ce2b74be9809481cf03dc68d8b5502d203446898147044a164c06b8d25011e070469680851a0a17c46f583e119e6260c41d882f031601ec15e8cf8811f349406b80d116aa344c0a380f71a36164c0d980851a0a057c0738add01c2023c84585b301fa4222073cce11a4a035c06881b316aa5f4c62680750716090a06bcd251a562d5468980f71a361c6406881470b2608940b480d70ad6063428c88331a42253c53e820481af03e45aa40d1804a0344696945b1a49034601280d11a5663a46708b5501ce2d5401280d11a5663a46708d130292021468280f71a3605a469280d719f21fdc1148add00ea3c6411d805881af035c5aa802501a234acc748ce11a26052407b8d1b1a4a1be475387e70b665f4c4798add1a4208a43b28519189a01e40fe40d7810a03b468240d1804a3494a2d8d2d010a341406b80d101db17bc68940d79a4a1fa45aa837f071e03b2068c0251a4a516c69680f71a362d542cc8719020e181406883cb07da0f8c6708cf30de61d9c06b4107804a3494a2d8d2d1a42041c3788d12820f009469281070fd213ac674945b1a5a1f6407b8d1b16aa166447b894f120a226468941079a4a516c69687d901ee346c5aa85990e3233840c4894f120a06a468940859a4a021467c8107057a34aa083d7911a5a2d5407b8d1b0fd254a4a3985e10c02344c0128d21028e1464378855e810b6304bc88d2d004a041c69080851a25041e5aa80f71a3608fcb778add02ba342a042cb5501ee346c3b28085026103f62868cf881f30e4462640f79a4a23a4c8c863c81db638c67040e787163132047c08f017e) (q (ReplayFast.packedGroup 6 0x5824059807b282e4dfc9e8825b02f625e453197cd0d0a0054338801300fa0b5c1db9481306a1f0404e407d848a0b4c17f82130d6e53e2009c07b0d16096c0098979054a0b54027407b80d2017c78c8ba3082e01a408d405f80d23c6416b805f13fa1f9c03484070426007c16e807b004e269434b8ef680f701a408d840e80bf1a0400f82dd00f601f402f97b32ada1aec127861b0b62040c6bf405f80d2007c08d8f1900ca017c207806e80fb01a4496407b80d2007c34087e7080e083c78c806500be0b743bc83c700f60a74bd9407b80de38c430d406f8822005a032d3d1003e01941ce8353025a3c6400c81790d4d01960348f3880bf01a49e48f19003e553c11080272ace01fc193835b00b201f4aae801f20c6414c78d8f1920c21e040de801917f1007e00f86851316630a00fc01f00d2008406e404d80ae009a00fc04d0d021d1c15d801f05be074a026c069004200c61be8026805309b4b50959280431d544c5832a802f005c010811d00be3442010c0170052308c018806f004201ec72194f7009a03a4359839d0fce34440fa947f1c72286c288849b1b9601946d283e1080e166c108857480cb34441ef81970ece019203dc2bb00620e7421a405f802e00a42ef8c23006201bc08680c10042017c72181f51c721ab413c947b1c2100c6014815f002e04346118d6f028a00c47658058806305141fe803107b23442037c0171611017e1ce8108805300a4564802915b263a457187e716be092402f83e307e20ff4b60825900de01e63928b6880df2bbc5718aeb05f20b6c8cb405f80d23c6a014c01731d235bc688810d194a09245af807900d202bc02f80170042286c11698e9002e1f9c42082d70052542c99080ff0d8211149f082e905a617a4037405f802e329401080171b960434c7480790a2235bc6888b5f0d920924a234017802e01d4c6086ac802f01d411a810d0fce008404c8deb07c203f41128017161a2b64577811100f62bcc02f85af2a5217843008209056a0fac08e895f2a1624c40c986c880f71f9c07b401780ea005c03d82bd1b9d01ee00b810d01fa089404c8deb07c201d4010807b017e02dc15e8d9a816f008407e810d044a1f6c1438d6a80f71f9c6778cf501ee044200bc10d01fa089404c839d00ea008400b807b0fb602dc68385db189102de05f8279103e326203dc459021a38540ae8e370b5e2e8a00bc0210a22116408680fd013237ac1f0839d00ea005c68a8da9154a04745d185af016d005e288807b08b208940858cef07ee065c31e85af1a1e02dc0b4811d01d2005c14b4111809a05f40f0410b8a2207d405f881f0216205c41c8c7b1946071cb77804c81fb02646f583e1073a01d40868021157e309c0128bff04521f6c15e8c05046651dc08e8bc31746176c2d780b7183102660888099057a301204cc10d01fa288c03d811115fa11645f88bc301322d7c31e875f20b50446010810d01fa288c114814519b6319c05f881f057a355207ec15f00ea044402c80fd1aea2d7c65540fd8222057c02c80fd17e22d7c5e140fd80ea04341128113022e336a07bc0f70b6603f208bcae3004207d405f8d6d04f21ab4b778d648227043408893bd02be016403a8b5f0706043411287e700422b24639872518920fd416b81f5017e328c13c93790d823262088c15f00ea04341fe80310222309c5368d74822300c4741811307b6009203ac069070d01965848d731a2100a65178c368043019461280211ae200a45cf8b5f00ea0ff410b83d9010903de2d98e0f31bd00860888e4701ee3914014802116162e7c5218e3314a638fa088c3ef1c7e01a49de40f781ee38fa084c3ef023503de0328c2500422c2c15e8dcd173e017c1ce82d7010a16bc05f8e33021202dc70940659c7e630403240c787ca01a49f640658d5a516c71f40218152019401086ac80eb057c2c0805880430084054806580ea1afcc3f80291ae2057c088402184622e7c0108e471c7e630411f89550c7a309471d82250eca066403285ad0b6638cc72281690e321f642e38e130472135c07b40659c7e630403a93bd0052045c1f080c700c9045e9de8d71047604462c08b5f00b101960428e471c7e630461283df12aa178411f8e3b0fd208c40108da707d60a444f080651c261224c07410580d2009a058c1f3029901ce0db8d4680d718f42d9804e80d301a42fe97911d5901a624780730222193405985fd186a041409181270ebe0cdc77a876b0ee25ef4034806b273a5a34250827b073a3562035c48f022219340398105024e3bd4bde85fd066e1dc43b787890e9e18a4756811705ae01ac2718a59079e02c416941178bfa041419b87710ed61d3c314848f0222193477a875f0e66048c61a80b306fe553c250839b073a01f417c9079203241ec81c907d209e045c01d854d0499049e2fe8105024630d4088804f0d15048e3cf8797066e2db2082c5fd186a3ab4bf1810509b6049a039c073020a3ab42fe84db186a048c093c3fd1cc1048e08880730bfa30d4247864d1dea1a14338812280e704a4088954700e61344093412982221b72093c1052a8e0b5cbde950a82373c6400c407f86fe01fc1bf81d082270f7418540c18dca367203fc6872fc61c8452d801880d31afc034840305ae1a1c756848f0cea184c1f883b30182077400381ee809b37c46f9807f06fe) (ReplayFast.packedGroup 6 0x1bac87294690b7e264417e849706b642bc52d95ce806704f466b803300b7582480c4051861a013e35187a305ba0e8a024c7a30031001e003815e8057032c01580490dba551c268946a80935e44ab7863c80571ab426d95292792193401580490196551a024c6ad09b65b04c5d97d112da3c3c98d8d8708ea0dc40b5821d2e7e105c5c8402b819664c4002c049000a00acab780cb009e01a41ab803d2f220bb4aae968d00a203141304051aaba1f34246956e809f0124065968d011a03b2015c0690102032c0248069000a00ac6c987df1a3d00ae065968d009201a40028357007a5f1c5048a5b0c5207c47e782ed2a9e037c0158b20809325b4034800506ae00f420c85270d5a5b0426d8049009e05b402884170ae501464e0803b18d1013e02486ad09b601a40028357007a54a417686ad09b6106401d952918d1012635684df09b6573cb6098bb0a4e25b4034800506ae00f420c80a9084e54a40248115160a0262024cecf01b600ec0e485e5029e30f2002c00500a21bf2002c049317202a401e80692642016cc5987a10f460284700804f2e2a09844bf8427000a263202dc5d50152193403486a72b8a5f4408784fd016d014602480a90c9a00f403498b30f421e8c0509715009e3b3c130869704d602c2027c2bd2f222502024c069085e081c02440358baa5f4401a95c4809301a41a8842900921934aae968d007a1c04bc886a305da02c4135826080935574b46803d00d2122c1b1842f085201241a8804f05e21c0413094ad029a16f44cd89c0809f5a342179835290201a4064404980d21e8c2ea97d12b8a13f41a44005800a02da01ec09f00d2007c055402f807a02a404691a1205e00bc23197bd233900be01e80a9005e466cb469091011a40bc0349197147e45ec140805b091646148d0810101c2640c028880309b6203c8d28049326243e2017c03d011a40bc0349197015228fc8bd8281003e00bc8d081010cca11a40709754807b00f472c95cf233e4614027806b205e120c23e91a1233646746ea81df22f501ae01e86a731765f4403b80c2809f3c8401ec01f009e1a54017877f0c9a01a4ae698b9270242448cd84b5011600f433291a501c6155c45a892700d61ccc03c802f00d21dfc02798b923364e0404591a50aae12d4ae69091007a038c45a891d233206fc2ff406b80d21bec34e86d125de0214209404f8c9a01ac07291a100d201d4036835325de0bb44bf808b1d6e013a036c0752342467c01787a7234a12e404e805100ae579458c96fd233640bc8c284e50cca155c079806c813b1e9c8d2807500d600bc03480eb09be42441f8809d00d2465c87c98b301ea06ec5f940eba342467c3d391a509721e7c8cd84e30aae0fc4332864d0d46104c36880e50efe01a48cb80eb0b8a116420e88b5124e1c0c38580f481d71dfc03491970e66050438590f880d746848cf864d00d2194433886750cde19cc1bb8a5b233a3c3c075835309ce1264767806b1aa503860709091098a12ec8cd98b9233d038625a8069232e03dc05486ad1b42038207bc4b500d25a348cd86ad098612dc8d2919f04e60cf207ac069015608dc3d1919881d303149de4089803e43c2036c0370845004e09782e2800f004c003806d01ea4f9a009c00700da0b5c07f93e6800f03a4116801303c6001c0e68f1b01ee086a009c22d01d24fa408f864d00261f9c20087e3080a03dc10d8399034202242248e6a8113504438a8089009e5b042bd8d58802703ec00980fb1e36056c0e740fb81d201a4b7081cf01ef15dc2db40e980d20544a9440dd8196030200cc0a900d20062065c06904410306c988000817f2e4c6c98252816f11dc01340a38002027e034809daa9e559c013407b803e01ea01dc03b000201a49e49859020a11fc51f407ba3c241f414192828077553c000403589fa009a009c3fd00f5000600f8001245a01a434b86a70d52022c3e683ce8003000494780850d0a0004947808500d2499c01d809d003e0a3c00991c9006a077c04686c5240600e416b92a717260aec16980fb00c21e44b4790dc810b19c43378a5b318500d6034906d004e01a493380132392007c95b803f10a6249c01a87330076027418f8667081e1d6c3a6877f0c5a0a7cc2686d525625ecc924403b803e4adc000928f00d2499c00991c900761dfc3cf879707f2021439987251d7e23e43b0841300721b44836803505060a7a042c001251e00ec03cc79f143100ee15c87e700f1000601d877f0026472400f92b700d2499c18b82ab07960a3c0008085056e505c1a9920304fa09443698106810b0f2c03d4001807601a4399800101464ad2000c01323920aac00f92b70cce01a49338733282e480c13e89bf10aa204442688691f4e021400092ab2b9a4e0486e8043096a5a12000d3d312860e9c35980008077004c8e4801f05560f2c01d90dd0d5a630c27092b5013e1a24057c0a9009d027e95b8781081e4accc508d148077004c8e482ab003e4adc12b884d10d2027c9e992ab05321a3442a881100761a9447280ae813f0e8400991c9003e4adc12b88551022027c01d82ab079601a435684b5019606cc9de83d6815f12d4b4292b4813b004c8e4828304fa41b4a25920280031cd439b80008027004c05c834304b1004e00f8012813304ec573407f8f461c0203ec35b06ae0f84ab6401384b2)))) (q (q (ReplayFast.packedGroup 6 0x12e35397d1153d00de383878f009602da015c01f00d200e401b954f00025824c4e802b00ae12d403980550a6e09f4029806102aa01640a981830da21b4c1be808122ca443423e8d3127d501860ef920e80b300acaa7800100e6015c25a80550a6e582401b827d00a622cc45c87fb313a055439c815307261b4c1ae801728960adc03e920a80ab553c0008073006e5824c4e802b00ae12d48f0910123ba060c02a81550e72048409293870b52476c36895aa806f00e4b048057096a553c74280012362016c15d88b3115e21643f680592506033c0ef86c523ee49c403081430cda11741ae843d038a49f403e9377247203bc0ea402b86024d845094029806e00a2008c011005501be008806e8187004408a40178022005a04bc037012d02460088090805b004401640c1806e087a05cc011048102de008898c81670044b8a40b1806e0c52025c0370095002e008800a815b00dc0d140a9806e0d12053c0370695028601b819a813f00dc5d5409d806e06b204cc01111f5025601b8a00811b00dc395408980223b3a043c03715f102060088e9880ef004461b40718022270a036c011085901ae01b89aa80cf00dc4c840658022551a02ec03701c9016e00882d6808b00dc209404180222ada01fc011163900de008864c80675da454885310cae197c41840298e1e264c0a6401180d202a404680270d1603143ad83b6801f0ebc0534003803e43c400780330022426433484190086000c01b9019008a00a40208283007e438c42a9343100e429c04384590d161ccc1d54045803e43c40089099063e016a01bc0d5001f007c01980112132003c876803721c6117402290890aa63a4445c885721e227dc082806903be06aa02dc06b218901160078105001e00dc87182bb00ce43b40089099214e011403481aa808b00cc22e8011213257cc81b885f0ac6159445b90eb1d2253342a890f0806f003c03486c5004d003e01b875f006e1ccc022800f203200cc00890990cd2431401090f1063e00fc429892703ae0202007c47b27d2422403890c50042004484c831d006619a420c8043000643c41b0800f21d50116871803700224264001803300421d7c87890c5008200e480c404188be099201bc037007711e434540378022426400190e30d161164010848521e2406402e9537005301a486240118166582480c8029015a00a400f90f1006e43ac01993d1211219d400182cd04b6509405c8011012a5564871845f0a420a6c85c40298112429c9e89089218a00cc022835d007600e480c802921c619cc0ad8479122a1a2201dc0452ed200cc00190c527a24224853803b21720c84332804121da072c39c901906c24d84875823d05d64faa022d0a700b600cc00190c527a2422401d90b90502072c01b90ed21d60114871867308f206ba022c55d0cca117c513959280770c849d94037a18a4f4484483210066199400189ed30ea1ccc22c804480530a0422f8028800700dc001803b21da01948628739030601b48784065800600ec87693a7023242240c09018807700ec9e88002808b51244d8403ba112000c01c901902fe02cc8624003806e00cc20c9099008619a403490c507220e3c12a8855116e00ec876803900d2431480c817f211200cc01b90990cd210640218069218a0e441c7825510aa22dc01d90ed008a5c6c00190ef00ca213442c83890e6600844d6822321c609b4a0b90a6808b01940198037213219a420c804300d243141c8838f04aa215445b803b21da1ccc22c8045203205fc22f80212b7e4224871955b135901160198037213219a420c804300d243141c8838f04aa215445b803b008901960198037213219a420c804300d243141c8838f04aa215445b81951d2100ee2d0859f1d2100de01b803b008b00e487640378076406403b8069218a05fc8449099218a0a0c019866921da0084878831f007e214c49380450eb61d3401b90b9010231d4871845f1bc2155c8778f1700c902068788033083243ac4d69680806f0084878803f10a6249c18f8283006619a401b84190daa04fc14f8557135a1dfc877822321c6117c8c584b51dfd011686290990506011203bc0b3203243140bf93d1211101b69d2908880770224019855100d243140c18187211240640369099063e019c0d5803a80db01a486281872032060c844814b214e4314019855109da03e487190d308ba0c6c52b8e79217101ae1928200807705545a74033a1ba01ac876806d211200cc0c0954f203100ce036908900d643b400f90f1007601dc84c85d90cce00cc03490c50e720eaa03bd3c921b901b606e90dc80d7008486e806b07924262035d0f100764374123866700d643acab3847f211217644fb884d10a623ac49381ea80d74374878803b2ace11fcaa788d321124064008801513ee556442690e30fda216403685312e7e1bac2b1857100ee506c34490a70cd619bca79937306ba01ac17f855b26f243bc31885bc80ef4374ab3824721e200ec84489f70bb2214caa7901911361ccc3af90c502fe0e52036c2472ace0012035c4590182422487890dd11a6005401d89f7109a23ac194866710a6249c0f590eb00d614c49f590b90ca25534399868880d71164060908921e243744698015007627dc42688eb0652199c429892703d643ac45d8363048e15c4ab784b500d20014c7b84d12e7e) (q (ReplayFast.packedGroup 5 0xb3410d80332b2e05da007c6a3010a0114004800500d2022c05684512d52283426682a2801b01a4066941125dd00163cc879f0019000e0008065000600143cc800d8fbe02ba002c04d000601a404584b500120964017800c80070004026806d00d2022c008967b04b201c41ff80c704924d1c5508076800301a40028259003659ec010879f0f2e000422c80031426023c1be83ff03ee191c0ff97fd0179000e00d80210f4e54a4010801b009a1a8c00087970f3e096400480030f9e29d40128c68800711641054001803600843cb879f000a01343518001075e02d404d80868003006c01083f10042001400d8003009a1a8c25a87a70f2e1e7c3bf967b04b2002400780b301321c2c00080b1313a1f3c53a80251c46462c05291e101261b44033402580d200e2007c00500360084001804d096a1e9c12c80692a52003c06c921f011e02ec012400f8042006c026879704b2003c06082a302be0b34015904118d1003e00d80790041000e002801b2cf6008403482591426028c004808f025a1e9c3cb879f0efe013425a86a301621f3c53a83ff001e0fc438584e30086000c01cc03930b1000e00187cf00d2011c8f091df230219942ab962f115e2164041806705761b44af98bb523a61ccc01d4047b07e487c18f845280430cac004400d864e0ecc00687a88037013401096c10036001435398bb2b9e394401e8977015d00f620b800880430964034801b000a022c54c80210ed601743b880d705fa005401189a704e2016a010cd9100370014004962b003612d4017401b8f32175400497c50151001600d8009000a01a4074401b800a01a41be801b0dde096403d8c6900fe4baa00dc259003600141be806901a66164634401b947e001600280090042006c2074021a82e00160048021000900be02880d0800b0024242800508b20024034800108f209640699859007a1ab425a822f231600bc8f09039230206148e9403d80d20964c2c80d300d20e1c6344005883209740518004801301a4013800900c218f423e805b2a160224015803d008e017a01ec0690d0a0ae404281f88013013412c805300b201a497780ab010a00f4004808b03ce573c1fa808d07fe08643e98026807b01a402c805304b202ac97780612d5201a42f092ef010a00f402680b90d090186345837d00a601a405f405380fe014c380405980b2018417d981105ee01a402696c101161f32030c0690102009a02cc04d00d2016432896c1013e1a1202cc069004e020417e805907ca014a02cc01f049e0ae2018c0690061015e77b805a80ab01a410993ec809b013450795a50142025c410404d80d20132029c06903f1) (ReplayFast.packedGroup 4 0x16ca85830313cd005e239802c802b16d400840138d82016a008c00f07de0022007c019000e003c2db8030801f013402a8069011600dc53983b3322d001e0008069000d0016026806900b60014a3d8001000f0fbc0fc4005800a5b04c5d86a70d2a5dfa002c005002a096c007804d0c0e5b04002800727e214c4034803500d20d5c001400f8102001602686072d824fac00780110012004cb04801f0009004e0828011809a181c006400f809a181c006804d0c1201a40484005809a13545d8860709b601a4002800d00de2b04720400d881e16da003c04d09aa181cc618015003a0272002cc33009a18242f08005000e2ecc5ce8041174e2dec59486f10e320a4c0318b970d6651ec5ae4007800a506403487330b6e033c619839118fa2f1474d8ca4800b1ccc732803f01e232fa001c03d0012000405b84410b6e002401e80010d5a02dc239800308825b0402d947b264214b426a87d1002d000e0048001000e02da000c009065600040348003070e0222001c07500020194024800300d2003412c80ab07d20134000806500060034034825901560ffc0458005001e0044271801b0046004a00dc06900060004032804d04b2022c00884e3001a02ac1ff86a3000a003c042804514b20594009c06901560004008807703b62cb40098137059e))) (q (ReplayFast.packedGroup 3 0x55c0ac94030cfa22b2006c007000600142d880d107da002a004c0072b9e28fc002806900121f14c714009800a0b4c10c806b1aed001e026804f00d200141f793ed042601343f1808b0006039c5548006800b013400180050d460004006844b00ba113400487e30026029a006c0b7000100260618000800b0004061803c8007003c002803d00025b04be898bb0096084c0068003001213f49e74003800a003c001400d800201a420387c30fce00a40574005801e5b04007800d001e001429698c3003e0414aa7868500de0204c74883480230fb4057400f801e001c3d18011002a005c026879f0d4601a404587cd079e) (q (ReplayFast.packedGroup 2 0x573c3538057004d001603480270006001401884412e55001600380310006002400280691df21614a7095c5020a5824473807c8013016c00396c1000a00241f698e92b3a002c008837c801701a400580268013000c0028009009a001cae798c300d25f4404a800d001e08b41f68d8303e23234013400fad82) (ReplayFast.packedGroup 1 0x1a400193bd000a001c1a18000800f000ca948069000e1ab426a932100b5001e1c38002800b18f4001c003000e0caa001c007000600140ba821d00d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37682 : (runProg 6 (evenMask 217) (s37682,get4 s37682 0) p37682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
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
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h48 h76 h84 h86 h88 h96 h104 h106 h116 h118
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u116 (R u113 Z2568 113) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u116 (R u88 Z2898 88) 116) 118)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s37682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,Z6672,(R u1 Z3 1)⟩,⟨(R u15 Z733 15),(R (R Z4298 u48 48) u86 86),Z7348,(R u15 Z733 15)⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5148,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨Z2376,(R Z5807 u48 48),Z2376,Z2376⟩⟩,⟨⟨Z162,Z3540,Z6884,Z162⟩,⟨Z978,Z4644,(R Z7669 u104 104),Z978⟩,⟨Z1859,(R Z5256 u84 84),Z1859,Z1859⟩,⟨(R u116 Z2681 116),Z5996,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨Z353,Z3718,(R Z7046 u104 104),Z353⟩,⟨Z1288,Z4878,Z1288,Z1288⟩,⟨Z2033,(R Z5385 u86 86),Z2033,Z2033⟩,⟨Z2989,Z6192,Z2989,Z2989⟩⟩,⟨⟨Z580,(R Z4040 u120 120),(R Z7181 u104 104),Z580⟩,⟨Z1396,(R Z5016 u76 76),Z1396,Z1396⟩,⟨Z2235,(R (R Z5581 u48 48) u120 120),Z2235,Z2235⟩,⟨Z3196,Z6480,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3412,Z6737,(R u65 Z27 65)⟩,⟨(R u79 Z755 79),(R Z4358 u120 120),Z7429,(R u79 Z755 79)⟩,⟨Z1735,(R Z5172 u106 106),Z1735,Z1735⟩,⟨Z2401,(R Z5829 u120 120),Z2401,Z2401⟩⟩,⟨⟨(R u1 Z201 1),Z3591,Z6916,(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),(R (R Z4710 u48 48) u120 120),Z7723,(R Z1070 u86 86)⟩,⟨Z1905,(R (R Z5292 u84 84) u106 106),Z1905,Z1905⟩,⟨(R u113 Z2745 113),Z6052,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z406,Z3763,Z7097,Z406⟩,⟨Z1304,(R Z4907 u76 76),Z1304,Z1304⟩,⟨Z2108,(R (R Z5409 u86 86) u120 120),Z2108,Z2108⟩,⟨(R u127 Z3049 127),Z6252,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4098 u76 76),(R Z7220 u104 104),(R u79 Z646 79)⟩,⟨Z1447,(R (R Z5040 u76 76) u106 106),Z1447,Z1447⟩,⟨Z2262,Z5678,Z2262,Z2262⟩,⟨(R u118 Z3220 118),Z6536,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R Z6772 u104 104),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4454 u48 48),Z7577,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1796,(R (R Z5196 u84 84) u86 86),Z1796,Z1796⟩,⟨(R u49 Z2510 49),(R (R Z5848 u48 48) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z262,Z3647,Z6972,Z262⟩,⟨(R Z1153 u24 24),(R Z4764 u48 48),Z7762,(R Z1153 u24 24)⟩,⟨Z1933,(R (R Z5310 u84 84) u120 120),Z1933,Z1933⟩,⟨(R u127 Z2852 127),Z6099,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z463,Z3849,Z7120,Z463⟩,⟨Z1327,(R (R Z4935 u76 76) u84 84),Z1327,Z1327⟩,⟨Z2142,(R (R Z5491 u106 106) u120 120),Z2142,Z2142⟩,⟨(R Z3095 u52 52),(R Z6323 u104 104),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z692,Z4160,Z7244,Z692⟩,⟨(R Z1494 u95 95),(R Z5064 u84 84),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2300,(R Z5764 u48 48),Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R Z6575 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3508,Z6825,(R u1 Z104 1)⟩,⟨Z917,Z4582,Z7642,Z917⟩,⟨Z1823,(R Z5223 u84 84),Z1823,Z1823⟩,⟨(R u113 Z2539 113),(R Z5866 u120 120),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3688,Z6997,(R Z297 u86 86)⟩,⟨Z1257,Z4818,Z1257,Z1257⟩,⟨(R u118 Z1970 118),(R (R Z5337 u86 86) u120 120),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u113 Z2947 113),Z6139,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3878,Z7147,(R (R Z509 u76 76) u106 106)⟩,⟨Z1363,(R Z4969 u76 76),Z1363,Z1363⟩,⟨Z2162,(R Z5555 u48 48),Z2162,Z2162⟩,⟨Z3120,Z6428,Z3120,Z3120⟩⟩,⟨⟨Z713,(R Z4206 u84 84),(R Z7277 u104 104),Z713⟩,⟨(R u96 Z1527 96),(R (R Z5084 u48 48) u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2348,(R Z5784 u48 48),Z2348,Z2348⟩,⟨(R u127 Z3293 127),Z6616,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3359,Z6688,(R u1 Z8 1)⟩,⟨(R u15 Z738 15),Z4314,Z7361,(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5152,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2383,(R Z5812 u48 48),Z2383,Z2383⟩⟩,⟨⟨Z166,Z3559,(R Z6894 u104 104),Z166⟩,⟨(R (R Z993 u24 24) u52 52),(R (R Z4658 u48 48) u106 106),Z7681,(R (R Z993 u24 24) u52 52)⟩,⟨Z1871,(R (R Z5273 u48 48) u84 84),Z1871,Z1871⟩,⟨(R u116 (R (R Z2697 u84 84) u114 114) 116),Z6008,(R u116 (R (R Z2697 u84 84) u114 114) 116),(R u116 (R (R Z2697 u84 84) u114 114) 116)⟩⟩,⟨⟨Z375,Z3726,Z7057,Z375⟩,⟨Z1292,(R (R Z4885 u48 48) u106 106),Z1292,Z1292⟩,⟨Z2040,(R (R Z5393 u48 48) u86 86),Z2040,Z2040⟩,⟨Z2995,Z6204,Z2995,Z2995⟩⟩,⟨⟨Z586,(R (R Z4058 u76 76) u86 86),Z7191,Z586⟩,⟨Z1404,(R Z5023 u76 76),Z1404,Z1404⟩,⟨Z2240,Z5586,Z2240,Z2240⟩,⟨(R Z3201 u54 54),Z6499,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3420,Z6747,(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4372,Z7440,(R u15 Z763 15)⟩,⟨(R (R Z1759 u106 106) u114 114),Z5178,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5833 u48 48),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3596,Z6934,(R u65 Z225 65)⟩,⟨Z1075,(R Z4718 u48 48),Z7736,Z1075⟩,⟨Z1917,(R (R Z5296 u84 84) u106 106),Z1917,Z1917⟩,⟨(R (R u118 (R (R Z2802 u86 86) u114 114) 118) u120 120),Z6063,(R (R u118 (R (R Z2802 u86 86) u114 114) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u114 114) 118) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3823,Z7106,(R u65 Z434 65)⟩,⟨Z1308,(R (R Z4917 u48 48) u76 76),Z1308,Z1308⟩,⟨Z2125,(R (R Z5414 u48 48) u86 86),Z2125,Z2125⟩,⟨(R u127 Z3057 127),(R Z6267 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4116 u76 76),Z7227,(R u79 Z657 79)⟩,⟨Z1468,(R (R Z5044 u76 76) u120 120),Z1468,Z1468⟩,⟨Z2266,(R Z5692 u106 106),Z2266,Z2266⟩,⟨Z3226,(R Z6543 u104 104),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3465,Z6782,(R u65 Z64 65)⟩,⟨Z875,Z4468,(R Z7590 u104 104),Z875⟩,⟨Z1800,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1800,Z1800⟩,⟨(R u49 Z2515 49),(R Z5853 u48 48),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z270,Z3654,Z6978,Z270⟩,⟨(R u88 Z1159 88),(R (R Z4777 u84 84) u106 106),Z7787,(R u88 Z1159 88)⟩,⟨Z1942,(R Z5314 u86 86),Z1942,Z1942⟩,⟨(R (R (R Z2882 u24 24) u52 52) u54 54),Z6108,(R (R (R Z2882 u24 24) u52 52) u54 54),(R (R (R Z2882 u24 24) u52 52) u54 54)⟩⟩,⟨⟨Z475,Z3860,Z7124,Z475⟩,⟨Z1331,(R (R Z4942 u76 76) u86 86),Z1331,Z1331⟩,⟨Z2146,(R Z5495 u48 48),Z2146,Z2146⟩,⟨Z3100,Z6332,Z3100,Z3100⟩⟩,⟨⟨Z696,(R Z4176 u48 48),(R Z7250 u104 104),Z696⟩,⟨(R Z1499 u95 95),(R Z5071 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2326,(R Z5769 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3253 127),Z6584,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,Z6838,(R u65 Z118 65)⟩,⟨Z938,(R Z4596 u106 106),Z7646,Z938⟩,⟨Z1831,(R (R Z5231 u48 48) u84 84),Z1831,Z1831⟩,⟨(R u49 Z2551 49),Z5959,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3696,Z7012,(R u15 Z308 15)⟩,⟨Z1264,Z4824,Z1264,Z1264⟩,⟨Z2001,(R (R Z5349 u86 86) u120 120),Z2001,Z2001⟩,⟨(R u113 Z2956 113),Z6147,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3883,(R Z7154 u104 104),(R u15 Z519 15)⟩,⟨Z1370,(R Z4974 u76 76),Z1370,Z1370⟩,⟨Z2211,(R Z5563 u120 120),Z2211,Z2211⟩,⟨(R u63 Z3140 63),Z6448,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z718,(R (R Z4238 u48 48) u84 84),Z7286,Z718⟩,⟨Z1533,Z5093,Z1533,Z1533⟩,⟨Z2356,(R Z5792 u48 48),Z2356,Z2356⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z6632 u104 104),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3378,Z6714,(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4332,Z7387,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5161 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2390,(R (R Z5819 u48 48) u106 106),Z2390,Z2390⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3575,Z6904,(R (R Z188 u76 76) u84 84)⟩,⟨Z1025,(R Z4672 u106 106),Z7691,Z1025⟩,⟨Z1892,(R (R Z5281 u48 48) u84 84),Z1892,Z1892⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6016,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z379 u24 24),Z3737,Z7063,(R Z379 u24 24)⟩,⟨Z1296,Z4892,Z1296,Z1296⟩,⟨Z2049,(R (R (R Z5399 u48 48) u86 86) u106 106),Z2049,Z2049⟩,⟨(R (R Z3015 u106 106) u114 114),Z6212,(R (R Z3015 u106 106) u114 114),(R (R Z3015 u106 106) u114 114)⟩⟩,⟨⟨Z590,(R Z4072 u76 76),Z7197,Z590⟩,⟨Z1414,(R Z5028 u76 76),Z1414,Z1414⟩,⟨Z2245,(R Z5621 u48 48),Z2245,Z2245⟩,⟨Z3209,(R Z6508 u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3436,Z6752,(R u1 Z36 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4404,(R Z7470 u104 104),(R u96 (R u79 Z792 79) 96)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5183 u48 48),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2492,(R (R Z5839 u48 48) u106 106),Z2492,Z2492⟩⟩,⟨⟨(R u65 Z233 65),Z3633,Z6940,(R u65 Z233 65)⟩,⟨Z1093,(R Z4742 u76 76),(R Z7748 u104 104),Z1093⟩,⟨Z1922,(R Z5301 u84 84),Z1922,Z1922⟩,⟨(R u63 Z2814 63),Z6072,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3829,Z7110,(R u65 Z446 65)⟩,⟨Z1319,(R (R Z4923 u76 76) u84 84),Z1319,Z1319⟩,⟨(R Z2133 u106 106),Z5429,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3068,Z6276,Z3068,Z3068⟩⟩,⟨⟨Z669,(R Z4128 u86 86),(R Z7231 u104 104),Z669⟩,⟨Z1479,(R Z5050 u76 76),Z1479,Z1479⟩,⟨Z2276,(R (R Z5702 u48 48) u120 120),Z2276,Z2276⟩,⟨(R u63 Z3235 63),Z6551,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3491,Z6817,(R u65 Z68 65)⟩,⟨Z886,Z4560,(R Z7613 u104 104),Z886⟩,⟨Z1813,(R (R Z5207 u84 84) u86 86),Z1813,Z1813⟩,⟨(R u113 Z2531 113),(R (R Z5857 u48 48) u120 120),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z282,Z3666,Z6984,Z282⟩,⟨Z1171,(R Z4785 u86 86),(R Z7818 u104 104),Z1171⟩,⟨(R u118 Z1956 118),(R Z5325 u86 86),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2912,Z6124,Z2912,Z2912⟩⟩,⟨⟨Z483,Z3864,(R Z7130 u104 104),Z483⟩,⟨Z1335,(R (R Z4946 u76 76) u86 86),Z1335,Z1335⟩,⟨Z2150,Z5530,Z2150,Z2150⟩,⟨(R u116 Z3108 116),Z6404,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨Z704,Z4184,Z7256,Z704⟩,⟨Z1507,(R Z5075 u86 86),Z1507,Z1507⟩,⟨Z2330,Z5774,Z2330,Z2330⟩,⟨(R u127 Z3258 127),Z6600,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3527,Z6843,(R u65 Z129 65)⟩,⟨Z961,(R Z4610 u120 120),(R Z7653 u104 104),Z961⟩,⟨(R Z1844 u52 52),(R Z5238 u84 84),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5968,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3703,(R Z7021 u104 104),(R u79 Z331 79)⟩,⟨Z1274,(R Z4845 u48 48),Z1274,Z1274⟩,⟨Z2019,(R (R Z5359 u48 48) u86 86),Z2019,Z2019⟩,⟨Z2977,Z6155,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z555 79),(R Z3986 u86 86),Z7162,(R u79 Z555 79)⟩,⟨Z1382,(R Z4982 u76 76),Z1382,Z1382⟩,⟨Z2218,(R (R Z5569 u106 106) u120 120),Z2218,Z2218⟩,⟨(R u127 Z3154 127),Z6460,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z722,(R Z4252 u84 84),Z7331,Z722⟩,⟨(R u96 Z1542 96),(R Z5108 u106 106),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2366,(R (R Z5798 u48 48) u106 106),Z2366,Z2366⟩,⟨Z3321,(R Z6640 u104 104),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,(R Z6724 u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z748 79),Z4346,Z7422,(R u79 Z748 79)⟩,⟨Z1712,(R Z5165 u106 106),Z1712,Z1712⟩,⟨(R Z2397 u106 106),(R Z5824 u48 48),(R Z2397 u106 106),(R Z2397 u106 106)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3582,(R Z6910 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨Z1048,Z4688,Z7708,Z1048⟩,⟨Z1897,(R (R Z5285 u84 84) u106 106),Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6032,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3743,(R Z7075 u104 104),(R u88 Z391 88)⟩,⟨Z1300,(R (R Z4898 u48 48) u120 120),Z1300,Z1300⟩,⟨Z2084,(R (R Z5404 u48 48) u86 86),Z2084,Z2084⟩,⟨(R u63 Z3024 63),Z6232,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4088 u76 76),Z7216,(R u15 Z622 15)⟩,⟨Z1424,(R (R Z5036 u76 76) u106 106),Z1424,Z1424⟩,⟨Z2252,(R Z5643 u48 48),Z2252,Z2252⟩,⟨(R u118 Z3214 118),Z6520,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R Z6757 u104 104),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4422,(R Z7571 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1787,(R Z5189 u48 48),Z1787,Z1787⟩,⟨Z2503,(R (R Z5843 u48 48) u106 106),Z2503,Z2503⟩⟩,⟨⟨Z244,Z3641,(R Z6964 u104 104),Z244⟩,⟨(R (R Z1102 u24 24) u54 54),(R Z4752 u86 86),Z7754,(R (R Z1102 u24 24) u54 54)⟩,⟨Z1926,(R Z5306 u84 84),Z1926,Z1926⟩,⟨(R u127 Z2846 127),Z6080,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3842,Z7114,(R u65 Z452 65)⟩,⟨Z1323,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1323,Z1323⟩,⟨Z2138,(R Z5481 u106 106),Z2138,Z2138⟩,⟨Z3087,Z6300,Z3087,Z3087⟩⟩,⟨⟨Z688,Z4138,Z7237,Z688⟩,⟨Z1490,(R Z5056 u76 76),Z1490,Z1490⟩,⟨(R (R Z2292 u76 76) u106 106),Z5756,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3241 63),Z6567,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z6821,Z88⟩,⟨(R (R (R Z912 u84 84) u86 86) u114 114),Z4570,Z7629,(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨Z1818,(R (R Z5215 u84 84) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2535 113),Z5862,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z291,Z3680,Z6991,Z291⟩,⟨Z1235,(R (R Z4792 u86 86) u106 106),Z7836,Z1235⟩,⟨(R u118 Z1960 118),(R Z5332 u86 86),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u49 Z2932 49),Z6131,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z502,Z3874,Z7136,Z502⟩,⟨Z1339,(R Z4957 u76 76),Z1339,Z1339⟩,⟨Z2154,(R Z5547 u48 48),Z2154,Z2154⟩,⟨Z3113,Z6416,Z3113,Z3113⟩⟩,⟨⟨Z708,(R Z4198 u84 84),Z7268,Z708⟩,⟨Z1517,(R Z5080 u86 86),Z1517,Z1517⟩,⟨Z2343,(R Z5779 u48 48),Z2343,Z2343⟩,⟨(R u63 Z3265 63),Z6608,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z158,Z3534,(R Z6864 u104 104),Z158⟩,⟨(R Z967 u84 84),Z4628,Z7662,(R Z967 u84 84)⟩,⟨(R u116 Z1852 116),(R Z5249 u84 84),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2633 113),Z5988,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3708,Z7040,(R u79 Z341 79)⟩,⟨Z1283,Z4868,Z1283,Z1283⟩,⟨(R Z2027 u104 104),(R (R Z5379 u86 86) u120 120),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2984,Z6172,Z2984,Z2984⟩⟩,⟨⟨Z567,(R Z4022 u106 106),Z7173,Z567⟩,⟨(R Z1390 u95 95),(R (R Z4995 u76 76) u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2225,(R Z5573 u48 48),Z2225,Z2225⟩,⟨(R u127 Z3165 127),(R Z6468 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4262 u86 86),Z7337,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5114,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2370 u48 48),Z5802,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3327,Z6656,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3353,Z6675,(R u1 Z4 1)⟩,⟨(R u15 Z734 15),(R (R Z4300 u48 48) u86 86),(R Z7355 u104 104),(R u15 Z734 15)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z5149,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2377,Z5809,Z2377,Z2377⟩⟩,⟨⟨Z163,Z3542,Z6889,Z163⟩,⟨Z984,Z4648,(R Z7672 u104 104),Z984⟩,⟨(R u116 Z1860 116),(R Z5269 u84 84),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R u116 (R Z2694 u114 114) 116) u120 120),(R Z6003 u104 104),(R (R u116 (R Z2694 u114 114) 116) u120 120),(R (R u116 (R Z2694 u114 114) 116) u120 120)⟩⟩,⟨⟨Z354,Z3719,Z7048,Z354⟩,⟨Z1289,(R Z4879 u48 48),Z1289,Z1289⟩,⟨Z2034,(R (R Z5386 u48 48) u86 86),Z2034,Z2034⟩,⟨Z2990,Z6196,Z2990,Z2990⟩⟩,⟨⟨Z581,Z4044,Z7183,Z581⟩,⟨Z1397,(R (R Z5017 u48 48) u76 76),Z1397,Z1397⟩,⟨Z2236,(R Z5582 u48 48),Z2236,Z2236⟩,⟨(R Z3198 u54 54),Z6491,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,Z6738,(R u65 Z28 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4362,Z7433,(R (R u79 Z757 79) u95 95)⟩,⟨Z1736,(R (R Z5174 u48 48) u106 106),Z1736,Z1736⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5830,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3593,Z6917,(R u1 Z206 1)⟩,⟨(R Z1071 u86 86),(R (R Z4712 u48 48) u120 120),Z7726,(R Z1071 u86 86)⟩,⟨Z1906,(R (R Z5293 u84 84) u106 106),Z1906,Z1906⟩,⟨(R u118 Z2787 118),Z6055,(R u118 Z2787 118),(R u118 Z2787 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3765,(R Z7100 u104 104),(R u1 Z414 1)⟩,⟨Z1305,(R Z4912 u76 76),Z1305,Z1305⟩,⟨Z2109,(R Z5410 u86 86),Z2109,Z2109⟩,⟨(R u127 Z3050 127),Z6255,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4100 u76 76),Z7222,(R u79 Z647 79)⟩,⟨Z1452,(R (R Z5041 u76 76) u106 106),Z1452,Z1452⟩,⟨(R Z2263 u48 48),(R Z5683 u48 48),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u118 Z3221 118),Z6539,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z6774,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4456 u48 48),(R Z7581 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1797,(R (R Z5198 u84 84) u86 86),Z1797,Z1797⟩,⟨(R u49 Z2511 49),(R (R Z5849 u48 48) u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z263,Z3649,Z6974,Z263⟩,⟨(R Z1154 u24 24),(R Z4770 u84 84),Z7765,(R Z1154 u24 24)⟩,⟨Z1935,(R (R Z5311 u84 84) u120 120),Z1935,Z1935⟩,⟨(R Z2855 u120 120),Z6100,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z466,Z3854,(R Z7121 u104 104),Z466⟩,⟨Z1328,(R (R Z4937 u76 76) u86 86),Z1328,Z1328⟩,⟨Z2143,(R Z5492 u106 106),Z2143,Z2143⟩,⟨(R Z3096 u52 52),(R Z6324 u104 104),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z693,(R Z4164 u106 106),Z7247,Z693⟩,⟨(R Z1495 u95 95),(R (R Z5066 u84 84) u106 106),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2316,Z5766,Z2316,Z2316⟩,⟨(R u127 Z3249 127),(R Z6576 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,Z6828,(R u65 Z115 65)⟩,⟨Z922,Z4586,Z7643,Z922⟩,⟨Z1825,(R Z5225 u84 84),Z1825,Z1825⟩,⟨(R (R u113 Z2540 113) u114 114),(R (R Z5869 u48 48) u120 120),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩⟩,⟨⟨(R Z298 u86 86),Z3689,(R Z7002 u104 104),(R Z298 u86 86)⟩,⟨Z1259,(R Z4819 u106 106),Z1259,Z1259⟩,⟨(R Z1972 u104 104),(R Z5338 u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2952 113),Z6140,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3879,Z7151,(R Z510 u106 106)⟩,⟨Z1364,(R Z4970 u76 76),Z1364,Z1364⟩,⟨Z2189,Z5557,Z2189,Z2189⟩,⟨Z3124,Z6431,Z3124,Z3124⟩⟩,⟨⟨Z714,(R Z4218 u84 84),Z7279,Z714⟩,⟨(R u96 Z1529 96),(R (R Z5085 u86 86) u120 120),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2353,(R Z5785 u48 48),Z2353,Z2353⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6627,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3372,Z6699,(R u1 Z9 1)⟩,⟨(R u15 Z739 15),Z4316,(R Z7377 u104 104),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5153 u48 48),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2384,(R Z5813 u48 48),Z2384,Z2384⟩⟩,⟨⟨Z167,Z3560,Z6896,Z167⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z4660 u48 48) u106 106),Z7684,(R (R Z995 u24 24) u52 52)⟩,⟨Z1873,(R (R Z5274 u84 84) u120 120),Z1873,Z1873⟩,⟨(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u120 120),Z6011,(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨(R Z376 u24 24),Z3729,Z7058,(R Z376 u24 24)⟩,⟨Z1293,(R (R Z4886 u106 106) u120 120),Z1293,Z1293⟩,⟨Z2042,(R (R Z5394 u86 86) u120 120),Z2042,Z2042⟩,⟨Z3004,(R Z6205 u104 104),Z3004,Z3004⟩⟩,⟨⟨Z587,(R Z4062 u76 76),Z7192,Z587⟩,⟨Z1408,(R (R Z5025 u48 48) u76 76),Z1408,Z1408⟩,⟨Z2241,(R Z5594 u48 48),Z2241,Z2241⟩,⟨(R Z3202 u54 54),Z6500,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3432,Z6748,(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4374,Z7443,(R u79 Z786 79)⟩,⟨(R Z1760 u106 106),(R Z5179 u48 48),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5834 u48 48),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3613,Z6936,(R u65 Z226 65)⟩,⟨Z1081,(R Z4720 u48 48),(R Z7741 u104 104),Z1081⟩,⟨Z1918,(R (R Z5297 u84 84) u106 106),Z1918,Z1918⟩,⟨(R u118 (R (R Z2804 u86 86) u114 114) 118),Z6064,(R u118 (R (R Z2804 u86 86) u114 114) 118),(R u118 (R (R Z2804 u86 86) u114 114) 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3826,Z7107,(R u65 Z437 65)⟩,⟨Z1316,(R (R Z4918 u76 76) u120 120),Z1316,Z1316⟩,⟨Z2128,(R (R Z5415 u86 86) u120 120),Z2128,Z2128⟩,⟨(R u127 Z3061 127),(R Z6268 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4122 u84 84),Z7228,(R u79 Z658 79)⟩,⟨Z1470,(R Z5045 u76 76),Z1470,Z1470⟩,⟨(R Z2267 u48 48),Z5693,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u63 Z3232 63),(R Z6544 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3467,(R Z6786 u104 104),(R u65 Z65 65)⟩,⟨Z876,(R Z4498 u48 48),Z7596,Z876⟩,⟨Z1808,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1808,Z1808⟩,⟨(R u49 Z2518 49),(R Z5854 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z272,Z3661,Z6981,Z272⟩,⟨(R u88 Z1161 88),(R (R Z4780 u48 48) u84 84),(R Z7798 u104 104),(R u88 Z1161 88)⟩,⟨(R Z1948 u54 54),(R (R Z5320 u86 86) u106 106),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2883 u24 24) u54 54),Z6112,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z478,Z3861,Z7127,Z478⟩,⟨Z1332,(R (R Z4943 u76 76) u86 86),Z1332,Z1332⟩,⟨Z2147,(R Z5499 u48 48),Z2147,Z2147⟩,⟨Z3101,Z6336,Z3101,Z3101⟩⟩,⟨⟨Z697,(R Z4178 u120 120),Z7251,Z697⟩,⟨Z1500,(R Z5072 u84 84),Z1500,Z1500⟩,⟨Z2327,(R (R Z5770 u48 48) u106 106),Z2327,Z2327⟩,⟨(R u127 Z3254 127),Z6587,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3519,Z6839,(R u65 Z126 65)⟩,⟨Z940,Z4602,Z7647,Z940⟩,⟨Z1833,(R (R Z5232 u84 84) u120 120),Z1833,Z1833⟩,⟨Z2594,Z5960,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z309 15),Z3697,(R Z7016 u104 104),(R u15 Z309 15)⟩,⟨Z1265,(R Z4831 u106 106),Z1265,Z1265⟩,⟨Z2002,(R Z5350 u86 86),Z2002,Z2002⟩,⟨(R u113 Z2958 113),Z6148,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3885,(R Z7157 u104 104),(R u15 Z531 15)⟩,⟨Z1371,(R (R Z4975 u48 48) u76 76),Z1371,Z1371⟩,⟨Z2212,Z5564,Z2212,Z2212⟩,⟨(R u127 Z3151 127),Z6452,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z719,(R (R Z4240 u48 48) u84 84),Z7289,Z719⟩,⟨Z1536,(R Z5095 u106 106),Z1536,Z1536⟩,⟨Z2357,Z5794,Z2357,Z2357⟩,⟨Z3317,(R Z6635 u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3380,Z6716,(R u65 Z20 65)⟩,⟨(R u79 Z744 79),Z4334,Z7388,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5162 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2394,(R (R Z5820 u106 106) u120 120),Z2394,Z2394⟩⟩,⟨⟨(R Z189 u76 76),Z3577,Z6906,(R Z189 u76 76)⟩,⟨Z1031,Z4676,Z7692,Z1031⟩,⟨Z1893,(R (R Z5282 u84 84) u120 120),Z1893,Z1893⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6027,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u88 Z382 88),Z3739,Z7067,(R u88 Z382 88)⟩,⟨Z1297,Z4893,Z1297,Z1297⟩,⟨(R Z2051 u48 48),(R (R (R Z5400 u86 86) u106 106) u120 120),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R (R Z3016 u106 106) u114 114),Z6216,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨Z591,(R Z4074 u76 76),Z7198,Z591⟩,⟨(R Z1417 u32 32),(R (R Z5029 u76 76) u106 106),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2246,(R Z5628 u48 48),Z2246,Z2246⟩,⟨Z3210,Z6512,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3437,Z6753,(R u1 Z37 1)⟩,⟨(R u79 Z793 79),(R Z4406 u48 48),(R Z7473 u104 104),(R u79 Z793 79)⟩,⟨Z1765,Z5185,Z1765,Z1765⟩,⟨Z2493,(R (R Z5840 u106 106) u120 120),Z2493,Z2493⟩⟩,⟨⟨(R u65 Z237 65),Z3635,Z6941,(R u65 Z237 65)⟩,⟨(R Z1097 u24 24),(R Z4743 u76 76),(R Z7749 u104 104),(R Z1097 u24 24)⟩,⟨Z1923,(R (R Z5303 u48 48) u84 84),Z1923,Z1923⟩,⟨(R u63 Z2815 63),(R Z6075 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3830,(R Z7111 u104 104),(R u65 Z447 65)⟩,⟨Z1320,(R (R Z4924 u76 76) u84 84),Z1320,Z1320⟩,⟨(R Z2134 u106 106),(R Z5436 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3071,Z6280,Z3071,Z3071⟩⟩,⟨⟨Z671,Z4130,Z7232,Z671⟩,⟨Z1480,(R (R (R Z5051 u48 48) u76 76) u120 120),Z1480,Z1480⟩,⟨Z2285,Z5753,Z2285,Z2285⟩,⟨(R u63 Z3237 63),Z6552,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3493,Z6818,(R u65 Z69 65)⟩,⟨Z887,(R Z4562 u106 106),(R Z7617 u104 104),Z887⟩,⟨Z1814,(R Z5208 u84 84),Z1814,Z1814⟩,⟨(R u113 Z2532 113),(R Z5858 u48 48),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z284,Z3668,(R Z6985 u104 104),Z284⟩,⟨(R Z1181 u95 95),(R Z4789 u86 86),(R Z7823 u104 104),(R Z1181 u95 95)⟩,⟨Z1957,(R Z5327 u86 86),Z1957,Z1957⟩,⟨(R u49 Z2920 49),Z6125,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z484,Z3866,Z7131,Z484⟩,⟨Z1336,(R (R (R Z4948 u48 48) u76 76) u86 86),Z1336,Z1336⟩,⟨Z2151,Z5543,Z2151,Z2151⟩,⟨Z3109,Z6408,Z3109,Z3109⟩⟩,⟨⟨Z705,Z4188,(R Z7258 u104 104),Z705⟩,⟨Z1508,(R Z5076 u86 86),Z1508,Z1508⟩,⟨Z2338,(R Z5775 u48 48),Z2338,Z2338⟩,⟨(R u127 Z3260 127),(R Z6603 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3528,Z6847,(R u65 Z130 65)⟩,⟨(R Z964 u84 84),Z4614,Z7655,(R Z964 u84 84)⟩,⟨Z1846,(R (R Z5240 u84 84) u106 106),Z1846,Z1846⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5979,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3704,Z7022,(R u79 Z334 79)⟩,⟨Z1277,(R Z4861 u106 106),Z1277,Z1277⟩,⟨Z2022,(R (R Z5360 u86 86) u120 120),Z2022,Z2022⟩,⟨Z2978,Z6156,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z556 79),Z3996,Z7163,(R u79 Z556 79)⟩,⟨Z1383,(R (R Z4984 u76 76) u106 106),Z1383,Z1383⟩,⟨Z2219,(R Z5570 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3162 127),Z6463,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z723,(R Z4254 u86 86),Z7332,Z723⟩,⟨Z1545,(R Z5111 u48 48),Z1545,Z1545⟩,⟨Z2367,(R (R Z5799 u106 106) u120 120),Z2367,Z2367⟩,⟨Z3324,(R Z6651 u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,Z6726,(R u65 Z24 65)⟩,⟨(R u79 Z750 79),Z4350,Z7423,(R u79 Z750 79)⟩,⟨Z1723,Z5166,Z1723,Z1723⟩,⟨Z2398,Z5826,Z2398,Z2398⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3585,Z6911,(R (R Z193 u76 76) u84 84)⟩,⟨Z1063,(R Z4694 u48 48),(R Z7713 u104 104),Z1063⟩,⟨Z1899,(R Z5287 u84 84),Z1899,Z1899⟩,⟨(R u113 Z2739 113),Z6036,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3745,Z7081,(R u88 Z393 88)⟩,⟨Z1301,(R Z4899 u48 48),Z1301,Z1301⟩,⟨Z2104,(R (R Z5405 u86 86) u120 120),Z2104,Z2104⟩,⟨(R u63 Z3025 63),Z6244,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4092 u76 76),Z7217,(R u15 Z630 15)⟩,⟨(R u96 Z1427 96),(R (R Z5037 u76 76) u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2256,(R Z5665 u106 106),Z2256,Z2256⟩,⟨Z3215,Z6531,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,Z6759,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4432,Z7572,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1788,(R (R Z5193 u84 84) u86 86),Z1788,Z1788⟩,⟨(R Z2504 u104 104),(R (R Z5844 u106 106) u120 120),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z247,Z3642,Z6966,Z247⟩,⟨Z1129,Z4754,Z7755,Z1129⟩,⟨Z1928,(R (R (R Z5307 u48 48) u84 84) u120 120),Z1928,Z1928⟩,⟨(R u127 Z2847 127),Z6083,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z455,Z3843,Z7117,Z455⟩,⟨Z1324,(R (R Z4931 u76 76) u84 84),Z1324,Z1324⟩,⟨Z2139,(R Z5484 u48 48),Z2139,Z2139⟩,⟨(R Z3092 u52 52),Z6308,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z689,Z4140,(R Z7241 u104 104),Z689⟩,⟨Z1491,(R (R Z5057 u84 84) u86 86),Z1491,Z1491⟩,⟨(R Z2293 u76 76),(R Z5757 u48 48),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3242 63),Z6568,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,(R Z6822 u104 104),(R u1 Z91 1)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z4572,(R Z7636 u104 104),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1819,(R (R Z5219 u84 84) u120 120),Z1819,Z1819⟩,⟨(R u113 Z2536 113),(R (R Z5863 u48 48) u120 120),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3682,Z6993,(R Z294 u86 86)⟩,⟨Z1236,(R (R Z4795 u48 48) u86 86),Z7839,Z1236⟩,⟨(R u118 Z1967 118),(R (R Z5333 u86 86) u106 106),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2940 113),Z6132,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3875,Z7139,(R Z506 u76 76)⟩,⟨Z1340,(R (R Z4959 u76 76) u106 106),Z1340,Z1340⟩,⟨Z2155,(R Z5548 u120 120),Z2155,Z2155⟩,⟨(R u116 Z3114 116),Z6420,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z709,(R Z4200 u84 84),(R Z7272 u104 104),Z709⟩,⟨Z1518,(R (R Z5081 u86 86) u106 106),Z1518,Z1518⟩,⟨Z2344,Z5781,Z2344,Z2344⟩,⟨(R u63 Z3266 63),Z6611,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z159,Z3536,(R Z6865 u104 104),Z159⟩,⟨Z969,Z4632,Z7663,Z969⟩,⟨Z1853,(R (R Z5251 u84 84) u106 106),Z1853,Z1853⟩,⟨(R u113 Z2634 113),Z5991,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3713,Z7041,(R u79 Z343 79)⟩,⟨Z1285,(R Z4869 u106 106),Z1285,Z1285⟩,⟨(R Z2028 u104 104),(R Z5380 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2986,Z6176,Z2986,Z2986⟩⟩,⟨⟨Z573,(R Z4024 u106 106),Z7175,Z573⟩,⟨(R Z1392 u95 95),(R (R Z4998 u48 48) u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2229,Z5575,Z2229,Z2229⟩,⟨(R u127 Z3166 127),Z6471,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4266 u86 86),Z7338,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5118,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2372 u48 48),(R Z5803 u48 48),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3328,Z6659,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3355,Z6676,(R u1 Z5 1)⟩,⟨(R u15 Z735 15),(R (R Z4302 u86 86) u120 120),Z7356,(R u15 Z735 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5150 u106 106),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2378,Z5810,Z2378,Z2378⟩⟩,⟨⟨Z164,Z3553,Z6890,Z164⟩,⟨(R Z991 u24 24),(R Z4652 u106 106),Z7674,(R Z991 u24 24)⟩,⟨(R u116 Z1864 116),(R (R Z5270 u84 84) u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120),(R Z6004 u104 104),(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨Z366,Z3722,Z7052,Z366⟩,⟨Z1290,(R Z4883 u106 106),Z1290,Z1290⟩,⟨Z2036,(R (R Z5387 u86 86) u120 120),Z2036,Z2036⟩,⟨Z2991,Z6199,Z2991,Z2991⟩⟩,⟨⟨Z582,(R Z4050 u76 76),Z7189,Z582⟩,⟨Z1402,(R Z5021 u76 76),Z1402,Z1402⟩,⟨Z2237,(R Z5583 u48 48),Z2237,Z2237⟩,⟨(R Z3199 u54 54),Z6492,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,(R Z6741 u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z759 15),Z4366,(R Z7437 u104 104),(R u15 Z759 15)⟩,⟨Z1737,(R (R Z5175 u106 106) u120 120),Z1737,Z1737⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5831,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3594,Z6921,(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),(R Z4714 u48 48),Z7729,(R Z1072 u86 86)⟩,⟨Z1911,(R (R (R Z5294 u48 48) u84 84) u106 106),Z1911,Z1911⟩,⟨(R (R u118 (R Z2800 u114 114) 118) u120 120),Z6056,(R (R u118 (R Z2800 u114 114) 118) u120 120),(R (R u118 (R Z2800 u114 114) 118) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3767,Z7101,(R u1 Z415 1)⟩,⟨Z1306,(R Z4913 u76 76),Z1306,Z1306⟩,⟨Z2121,(R (R (R Z5412 u48 48) u86 86) u120 120),Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z6256,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4106 u48 48) u76 76),Z7223,(R u79 Z648 79)⟩,⟨Z1453,(R Z5042 u76 76),Z1453,Z1453⟩,⟨(R Z2264 u48 48),(R (R Z5689 u48 48) u106 106),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3222,Z6540,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,Z6778,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4460 u120 120),Z7583,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1798,(R (R Z5199 u84 84) u86 86),Z1798,Z1798⟩,⟨(R u49 Z2513 49),(R (R Z5850 u106 106) u120 120),(R u49 Z2513 49),(R u49 Z2513 49)⟩⟩,⟨⟨Z267,Z3651,(R Z6975 u104 104),Z267⟩,⟨(R u88 Z1156 88),(R Z4774 u84 84),(R Z7777 u104 104),(R u88 Z1156 88)⟩,⟨Z1937,(R Z5312 u84 84),Z1937,Z1937⟩,⟨(R (R Z2880 u52 52) u54 54),Z6104,(R (R Z2880 u52 52) u54 54),(R (R Z2880 u52 52) u54 54)⟩⟩,⟨⟨Z471,Z3858,Z7122,Z471⟩,⟨Z1329,(R (R Z4938 u76 76) u86 86),Z1329,Z1329⟩,⟨Z2144,(R Z5493 u106 106),Z2144,Z2144⟩,⟨(R Z3097 u52 52),Z6328,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z694,Z4168,Z7248,Z694⟩,⟨(R Z1496 u95 95),(R (R Z5069 u48 48) u84 84),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2318,Z5767,Z2318,Z2318⟩,⟨(R u127 Z3250 127),Z6580,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R Z6832 u104 104),(R u65 Z116 65)⟩,⟨Z925,Z4592,Z7644,Z925⟩,⟨Z1827,(R Z5227 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2549 49),(R (R Z5870 u48 48) u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z299 u86 86),Z3690,(R Z7009 u104 104),(R Z299 u86 86)⟩,⟨Z1260,(R Z4822 u48 48),Z1260,Z1260⟩,⟨Z1977,(R Z5346 u86 86),Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R Z6143 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3880,(R Z7152 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1366,(R (R Z4972 u76 76) u106 106),Z1366,Z1366⟩,⟨Z2191,(R Z5559 u106 106),Z2191,Z2191⟩,⟨(R u63 Z3127 63),Z6432,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z715,(R Z4224 u84 84),Z7282,Z715⟩,⟨(R u96 Z1530 96),(R Z5086 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2354,(R Z5789 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3296 127),Z6628,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3373,Z6700,(R u1 Z12 1)⟩,⟨(R u15 Z741 15),Z4318,(R Z7378 u104 104),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5158 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2388,Z5816,Z2388,Z2388⟩⟩,⟨⟨Z174,Z3572,Z6900,Z174⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z4664 u106 106) u120 120),Z7689,(R (R Z996 u24 24) u52 52)⟩,⟨Z1874,(R Z5277 u84 84),Z1874,Z1874⟩,⟨Z2700,Z6012,Z2700,Z2700⟩⟩,⟨⟨(R Z377 u24 24),Z3733,(R Z7061 u104 104),(R Z377 u24 24)⟩,⟨Z1294,(R Z4888 u106 106),Z1294,Z1294⟩,⟨Z2043,(R Z5395 u86 86),Z2043,Z2043⟩,⟨(R (R Z3012 u106 106) u114 114),(R Z6207 u104 104),(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨Z588,(R Z4066 u76 76),(R Z7195 u104 104),Z588⟩,⟨Z1409,(R (R Z5026 u76 76) u120 120),Z1409,Z1409⟩,⟨Z2242,Z5612,Z2242,Z2242⟩,⟨(R Z3203 u54 54),Z6504,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3433,Z6749,(R u65 Z34 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4384,(R Z7446 u104 104),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1761 u114 114),(R Z5180 u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5836 u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,Z6938,(R u65 Z227 65)⟩,⟨Z1082,(R Z4733 u76 76),Z7743,Z1082⟩,⟨Z1919,(R (R Z5299 u48 48) u84 84),Z1919,Z1919⟩,⟨(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u120 120),Z6068,(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u120 120),(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3827,Z7108,(R u65 Z440 65)⟩,⟨Z1317,(R Z4919 u76 76),Z1317,Z1317⟩,⟨(R Z2130 u106 106),(R (R Z5416 u86 86) u120 120),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),Z6272,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4124 u84 84),Z7229,(R u79 Z659 79)⟩,⟨Z1471,(R (R Z5047 u48 48) u76 76),Z1471,Z1471⟩,⟨Z2273,(R Z5694 u48 48),Z2273,Z2273⟩,⟨(R u63 Z3233 63),Z6547,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3488,Z6788,(R u65 Z66 65)⟩,⟨Z877,Z4554,Z7604,Z877⟩,⟨Z1809,(R (R (R Z5205 u84 84) u86 86) u120 120),Z1809,Z1809⟩,⟨(R u49 Z2524 49),Z5855,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z275,Z3663,Z6982,Z275⟩,⟨(R u88 Z1162 88),(R (R Z4781 u84 84) u120 120),(R Z7799 u104 104),(R u88 Z1162 88)⟩,⟨(R Z1950 u54 54),(R (R Z5323 u48 48) u86 86),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2884 u24 24) u52 52),Z6120,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z480,Z3862,Z7128,Z480⟩,⟨Z1333,(R (R Z4944 u76 76) u86 86),Z1333,Z1333⟩,⟨Z2148,(R Z5514 u106 106),Z2148,Z2148⟩,⟨(R u116 Z3105 116),Z6347,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z702,(R Z4180 u120 120),Z7252,Z702⟩,⟨Z1505,(R Z5073 u86 86),Z1505,Z1505⟩,⟨Z2328,(R (R Z5771 u106 106) u120 120),Z2328,Z2328⟩,⟨(R u127 Z3255 127),Z6588,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3521,(R Z6841 u104 104),(R u65 Z127 65)⟩,⟨Z941,Z4604,Z7648,Z941⟩,⟨Z1836,(R Z5233 u84 84),Z1836,Z1836⟩,⟨(R u49 Z2610 49),Z5964,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3699,(R Z7017 u104 104),(R u15 Z320 15)⟩,⟨Z1267,(R Z4834 u48 48),Z1267,Z1267⟩,⟨Z2015,(R Z5354 u86 86),Z2015,Z2015⟩,⟨Z2961,Z6151,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z550 79),Z3915,Z7158,(R u79 Z550 79)⟩,⟨Z1375,(R (R Z4976 u76 76) u120 120),Z1375,Z1375⟩,⟨Z2214,(R Z5567 u106 106),Z2214,Z2214⟩,⟨(R u127 Z3152 127),Z6455,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z720,(R (R Z4244 u84 84) u120 120),Z7296,Z720⟩,⟨(R u96 Z1538 96),Z5105,(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2358,Z5795,Z2358,Z2358⟩,⟨Z3318,(R Z6636 u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,Z6719,(R u65 Z21 65)⟩,⟨(R u79 Z746 79),Z4338,Z7412,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5163,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2395 u106 106),(R Z5822 u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩⟩,⟨⟨(R Z190 u84 84),Z3578,Z6907,(R Z190 u84 84)⟩,⟨Z1032,(R Z4678 u48 48),Z7693,Z1032⟩,⟨Z1894,(R Z5283 u84 84),Z1894,Z1894⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6028,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u88 Z385 88),Z3741,Z7070,(R u88 Z385 88)⟩,⟨Z1298,(R Z4894 u48 48),Z1298,Z1298⟩,⟨(R Z2052 u48 48),(R (R Z5402 u86 86) u106 106),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R Z3017 u106 106) u114 114),Z6220,(R (R Z3017 u106 106) u114 114),(R (R Z3017 u106 106) u114 114)⟩⟩,⟨⟨Z618,(R Z4084 u76 76),Z7201,Z618⟩,⟨(R Z1420 u32 32),(R Z5031 u76 76),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2250,(R (R Z5634 u48 48) u106 106),Z2250,Z2250⟩,⟨(R u118 Z3211 118),Z6516,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3439,Z6754,(R u1 Z38 1)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4408 u48 48),Z7479,(R u96 (R u79 Z794 79) 96)⟩,⟨Z1770,(R (R Z5187 u48 48) u120 120),Z1770,Z1770⟩,⟨(R Z2501 u104 104),(R Z5841 u106 106),(R Z2501 u104 104),(R Z2501 u104 104)⟩⟩,⟨⟨(R u65 Z238 65),Z3637,Z6942,(R u65 Z238 65)⟩,⟨(R (R Z1098 u24 24) u54 54),(R (R Z4744 u76 76) u106 106),(R Z7750 u104 104),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1924,(R (R Z5304 u84 84) u120 120),Z1924,Z1924⟩,⟨(R u63 Z2820 63),(R Z6076 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3831,Z7112,(R u65 Z449 65)⟩,⟨Z1321,(R (R Z4927 u76 76) u84 84),Z1321,Z1321⟩,⟨Z2135,(R Z5447 u106 106),Z2135,Z2135⟩,⟨Z3075,Z6291,Z3075,Z3075⟩⟩,⟨⟨Z680,Z4134,Z7233,Z680⟩,⟨Z1481,(R (R Z5052 u48 48) u76 76),Z1481,Z1481⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5754 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3238 63),Z6555,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3495,Z6819,(R u65 Z70 65)⟩,⟨Z888,(R Z4564 u106 106),Z7622,Z888⟩,⟨Z1815,(R Z5213 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2533 113),(R Z5859 u48 48),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z286,Z3670,Z6987,Z286⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4790 u86 86),(R Z7826 u104 104),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u118 Z1958 118),(R Z5330 u86 86),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u49 Z2921 49),Z6127,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z485,Z3868,Z7132,Z485⟩,⟨Z1337,(R (R (R Z4949 u76 76) u86 86) u120 120),Z1337,Z1337⟩,⟨Z2152,(R Z5544 u106 106),Z2152,Z2152⟩,⟨(R u116 Z3111 116),Z6412,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨Z706,(R (R Z4190 u84 84) u86 86),Z7260,Z706⟩,⟨Z1509,(R Z5078 u86 86),Z1509,Z1509⟩,⟨Z2339,Z5777,Z2339,Z2339⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6604 u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z139,Z3531,(R Z6849 u104 104),Z139⟩,⟨(R Z965 u84 84),Z4616,Z7659,(R Z965 u84 84)⟩,⟨(R u116 Z1847 116),(R (R Z5243 u48 48) u84 84),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z5980,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u79 Z335 79),Z3706,Z7027,(R u79 Z335 79)⟩,⟨Z1280,Z4863,Z1280,Z1280⟩,⟨(R Z2024 u104 104),(R (R Z5375 u86 86) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2981,Z6167,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z557 79),Z4012,Z7166,(R u79 Z557 79)⟩,⟨(R Z1388 u95 95),(R (R Z4987 u48 48) u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2223,(R Z5571 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3163 127),Z6464,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4258 u86 86),Z7333,(R u15 Z726 15)⟩,⟨(R Z1551 u86 86),(R Z5112 u120 120),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2368,(R Z5800 u106 106),Z2368,Z2368⟩,⟨Z3325,(R Z6652 u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,Z6731,(R u65 Z25 65)⟩,⟨(R u79 Z751 79),(R Z4354 u48 48),Z7424,(R u79 Z751 79)⟩,⟨Z1733,Z5167,Z1733,Z1733⟩,⟨(R Z2399 u106 106),Z5827,(R Z2399 u106 106),(R Z2399 u106 106)⟩⟩,⟨⟨Z194,Z3587,Z6912,Z194⟩,⟨Z1064,(R Z4696 u48 48),(R Z7714 u104 104),Z1064⟩,⟨Z1900,(R (R Z5288 u48 48) u84 84),Z1900,Z1900⟩,⟨(R u113 Z2743 113),Z6040,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3746,Z7095,(R u88 Z396 88)⟩,⟨Z1302,(R Z4900 u48 48),Z1302,Z1302⟩,⟨Z2105,(R Z5406 u86 86),Z2105,Z2105⟩,⟨(R u63 Z3037 63),Z6247,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4094 u76 76) u106 106),Z7218,(R u15 Z634 15)⟩,⟨(R u96 Z1433 96),(R (R (R Z5038 u48 48) u76 76) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2257,(R Z5668 u48 48),Z2257,Z2257⟩,⟨(R u118 Z3217 118),Z6532,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,Z6766,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4440,Z7573,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1789,(R (R Z5194 u84 84) u86 86),Z1789,Z1789⟩,⟨(R Z2505 u104 104),(R Z5845 u106 106),(R Z2505 u104 104),(R Z2505 u104 104)⟩⟩,⟨⟨Z255,Z3644,Z6970,Z255⟩,⟨(R Z1150 u24 24),Z4759,Z7758,(R Z1150 u24 24)⟩,⟨Z1929,(R (R Z5308 u48 48) u84 84),Z1929,Z1929⟩,⟨(R u127 Z2849 127),Z6084,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z459,Z3847,Z7118,Z459⟩,⟨Z1325,(R (R (R Z4933 u48 48) u76 76) u84 84),Z1325,Z1325⟩,⟨Z2140,(R Z5488 u106 106),Z2140,Z2140⟩,⟨(R Z3093 u52 52),Z6312,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z690,Z4142,Z7242,Z690⟩,⟨Z1492,(R Z5059 u84 84),Z1492,Z1492⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5761 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3244 63),Z6571,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3503,Z6823,(R u1 Z92 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z4574 u48 48),Z7638,(R (R Z914 u84 84) u114 114)⟩,⟨Z1820,(R Z5220 u84 84),Z1820,Z1820⟩,⟨(R u113 Z2537 113),(R Z5864 u48 48),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z295,Z3683,(R Z6994 u104 104),Z295⟩,⟨Z1247,(R (R Z4796 u86 86) u120 120),Z7845,Z1247⟩,⟨Z1968,(R Z5334 u86 86),Z1968,Z1968⟩,⟨(R u113 Z2943 113),Z6135,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3876,Z7144,(R (R Z507 u76 76) u106 106)⟩,⟨Z1341,(R (R Z4962 u48 48) u76 76),Z1341,Z1341⟩,⟨Z2156,Z5549,Z2156,Z2156⟩,⟨(R u116 Z3115 116),(R Z6423 u104 104),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z710,(R Z4202 u84 84),(R Z7273 u104 104),Z710⟩,⟨Z1519,(R Z5082 u86 86),Z1519,Z1519⟩,⟨Z2345,Z5782,Z2345,Z2345⟩,⟨(R u63 Z3269 63),Z6612,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z160,Z3538,(R Z6868 u104 104),Z160⟩,⟨Z972,(R Z4634 u48 48),(R Z7667 u104 104),Z972⟩,⟨(R u116 Z1854 116),(R (R Z5254 u48 48) u84 84),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2635 113),Z5992,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3715,Z7042,(R u79 Z344 79)⟩,⟨Z1286,(R Z4872 u48 48),Z1286,Z1286⟩,⟨Z2029,(R (R Z5383 u86 86) u106 106),Z2029,Z2029⟩,⟨Z2987,Z6184,Z2987,Z2987⟩⟩,⟨⟨Z576,(R Z4034 u48 48),Z7176,Z576⟩,⟨(R Z1393 u95 95),(R (R Z5014 u76 76) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2230,(R Z5577 u48 48),Z2230,Z2230⟩,⟨Z3175,Z6472,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z731 15),(R Z4276 u86 86),Z7342,(R u15 Z731 15)⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5123 u48 48),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨Z2373,Z5805,Z2373,Z2373⟩,⟨Z3335,Z6660,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3357,Z6687,(R u1 Z6 1)⟩,⟨(R u15 Z737 15),(R Z4306 u86 86),Z7357,(R u15 Z737 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5151,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2382,(R (R Z5811 u48 48) u120 120),Z2382,Z2382⟩⟩,⟨⟨Z165,Z3557,Z6893,Z165⟩,⟨(R (R Z992 u24 24) u52 52),(R Z4656 u106 106),Z7677,(R (R Z992 u24 24) u52 52)⟩,⟨(R Z1866 u104 104),(R Z5272 u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120),Z6007,(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120),(R (R u116 (R (R Z2696 u84 84) u114 114) 116) u120 120)⟩⟩,⟨⟨(R Z374 u24 24),Z3725,Z7056,(R Z374 u24 24)⟩,⟨Z1291,(R Z4884 u106 106),Z1291,Z1291⟩,⟨Z2037,(R (R Z5390 u86 86) u106 106),Z2037,Z2037⟩,⟨Z2992,Z6200,Z2992,Z2992⟩⟩,⟨⟨Z585,(R Z4052 u76 76),Z7190,Z585⟩,⟨Z1403,(R (R Z5022 u76 76) u106 106),Z1403,Z1403⟩,⟨Z2238,(R Z5584 u120 120),Z2238,Z2238⟩,⟨Z3200,Z6496,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3418,Z6742,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),Z4370,Z7439,(R u15 Z760 15)⟩,⟨Z1751,(R Z5177 u106 106),Z1751,Z1751⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5832 u48 48) u120 120),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3595,(R Z6925 u104 104),(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),(R Z4716 u48 48),(R Z7734 u104 104),(R Z1074 u86 86)⟩,⟨Z1912,(R (R (R Z5295 u84 84) u106 106) u120 120),Z1912,Z1912⟩,⟨(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u120 120),Z6060,(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u120 120),(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u120 120)⟩⟩,⟨⟨(R u1 Z426 1),Z3773,Z7102,(R u1 Z426 1)⟩,⟨Z1307,(R (R Z4914 u76 76) u106 106),Z1307,Z1307⟩,⟨Z2122,(R (R Z5413 u48 48) u86 86),Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z6264,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4108 u48 48) u76 76),Z7226,(R u79 Z656 79)⟩,⟨Z1456,(R (R Z5043 u48 48) u76 76),Z1456,Z1456⟩,⟨(R Z2265 u48 48),(R (R Z5690 u106 106) u120 120),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R u118 Z3223 118),(R Z6541 u104 104),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,Z6781,(R u65 Z63 65)⟩,⟨Z864,Z4464,Z7587,Z864⟩,⟨Z1799,(R (R Z5200 u84 84) u86 86),Z1799,Z1799⟩,⟨(R u49 Z2514 49),(R (R Z5851 u106 106) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z269,Z3652,Z6977,Z269⟩,⟨(R u88 Z1158 88),(R Z4775 u84 84),(R Z7781 u104 104),(R u88 Z1158 88)⟩,⟨Z1939,(R Z5313 u86 86),Z1939,Z1939⟩,⟨(R (R (R Z2881 u24 24) u52 52) u54 54),Z6107,(R (R (R Z2881 u24 24) u52 52) u54 54),(R (R (R Z2881 u24 24) u52 52) u54 54)⟩⟩,⟨⟨Z472,Z3859,Z7123,Z472⟩,⟨Z1330,(R (R Z4939 u76 76) u86 86),Z1330,Z1330⟩,⟨Z2145,Z5494,Z2145,Z2145⟩,⟨(R u116 Z3099 116),Z6331,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z695,(R Z4174 u48 48),Z7249,Z695⟩,⟨(R Z1497 u95 95),(R (R Z5070 u84 84) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2319,(R Z5768 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3251 127),Z6583,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3515,Z6834,(R u65 Z117 65)⟩,⟨Z926,(R Z4594 u106 106),(R Z7645 u104 104),Z926⟩,⟨Z1829,(R (R Z5228 u84 84) u106 106),Z1829,Z1829⟩,⟨(R u49 Z2550 49),(R Z5871 u48 48),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z300,Z3691,Z7011,Z300⟩,⟨Z1262,(R Z4823 u120 120),Z1262,Z1262⟩,⟨Z1978,(R (R Z5348 u48 48) u86 86),Z1978,Z1978⟩,⟨(R u113 Z2955 113),(R Z6144 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3881,(R Z7153 u104 104),(R u15 Z518 15)⟩,⟨Z1369,(R Z4973 u76 76),Z1369,Z1369⟩,⟨Z2209,(R Z5562 u48 48),Z2209,Z2209⟩,⟨(R u63 Z3128 63),Z6436,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z716,(R Z4236 u84 84),Z7283,Z716⟩,⟨Z1532,(R Z5087 u86 86),Z1532,Z1532⟩,⟨Z2355,Z5791,Z2355,Z2355⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z6631 u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,Z6713,(R u1 Z18 1)⟩,⟨(R u79 Z742 79),Z4322,(R Z7382 u104 104),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5159,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2389,(R Z5817 u106 106),Z2389,Z2389⟩⟩,⟨⟨Z180,Z3574,Z6901,Z180⟩,⟨Z1023,(R Z4668 u106 106),(R Z7690 u104 104),Z1023⟩,⟨Z1886,(R (R Z5278 u84 84) u106 106),Z1886,Z1886⟩,⟨(R u49 Z2719 49),Z6015,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z378 u24 24),Z3735,Z7062,(R Z378 u24 24)⟩,⟨Z1295,(R Z4890 u48 48),Z1295,Z1295⟩,⟨Z2046,(R (R Z5397 u86 86) u106 106),Z2046,Z2046⟩,⟨(R Z3013 u114 114),(R Z6208 u104 104),(R Z3013 u114 114),(R Z3013 u114 114)⟩⟩,⟨⟨Z589,(R Z4070 u76 76),Z7196,Z589⟩,⟨Z1410,(R Z5027 u76 76),Z1410,Z1410⟩,⟨Z2244,(R Z5618 u106 106),Z2244,Z2244⟩,⟨(R u118 Z3208 118),(R Z6507 u104 104),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨Z35,Z3434,Z6751,Z35⟩,⟨(R u79 Z788 79),Z4400,(R Z7469 u104 104),(R u79 Z788 79)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5181,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5838 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3632,(R Z6939 u104 104),(R u65 Z232 65)⟩,⟨Z1084,(R Z4737 u76 76),Z7744,Z1084⟩,⟨Z1920,(R (R Z5300 u84 84) u120 120),Z1920,Z1920⟩,⟨Z2806,Z6071,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z441 65),Z3828,Z7109,(R u65 Z441 65)⟩,⟨Z1318,(R (R (R Z4921 u76 76) u84 84) u86 86),Z1318,Z1318⟩,⟨(R Z2131 u106 106),(R Z5424 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),Z6275,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4126 u86 86),Z7230,(R u79 Z660 79)⟩,⟨Z1478,(R Z5049 u76 76),Z1478,Z1478⟩,⟨Z2274,(R Z5698 u48 48),Z2274,Z2274⟩,⟨(R u63 Z3234 63),Z6548,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,(R Z6811 u104 104),(R u65 Z67 65)⟩,⟨Z885,Z4556,Z7611,Z885⟩,⟨Z1812,(R (R Z5206 u84 84) u86 86),Z1812,Z1812⟩,⟨(R u113 Z2530 113),Z5856,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z277,Z3665,Z6983,Z277⟩,⟨(R u88 Z1165 88),(R Z4782 u84 84),Z7808,(R u88 Z1165 88)⟩,⟨Z1955,(R (R Z5324 u86 86) u120 120),Z1955,Z1955⟩,⟨(R (R (R Z2885 u24 24) u52 52) u54 54),Z6123,(R (R (R Z2885 u24 24) u52 52) u54 54),(R (R (R Z2885 u24 24) u52 52) u54 54)⟩⟩,⟨⟨Z482,Z3863,Z7129,Z482⟩,⟨Z1334,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1334,Z1334⟩,⟨Z2149,(R Z5517 u48 48),Z2149,Z2149⟩,⟨(R u116 Z3106 116),Z6348,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z703,Z4182,Z7253,Z703⟩,⟨Z1506,(R Z5074 u86 86),Z1506,Z1506⟩,⟨Z2329,(R Z5773 u106 106),Z2329,Z2329⟩,⟨(R u127 Z3257 127),Z6599,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,Z6842,(R u65 Z128 65)⟩,⟨Z943,(R Z4606 u48 48),Z7651,Z943⟩,⟨(R Z1843 u52 52),(R Z5234 u84 84),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5967,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u79 Z328 79),Z3701,(R Z7018 u104 104),(R u79 Z328 79)⟩,⟨Z1268,(R Z4842 u106 106),Z1268,Z1268⟩,⟨Z2016,(R (R Z5356 u86 86) u106 106),Z2016,Z2016⟩,⟨Z2965,Z6152,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z551 79),(R Z3976 u76 76),Z7159,(R u79 Z551 79)⟩,⟨Z1376,(R Z4977 u76 76),Z1376,Z1376⟩,⟨Z2217,(R (R Z5568 u48 48) u106 106),Z2217,Z2217⟩,⟨(R u127 Z3153 127),Z6456,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z721,(R Z4246 u84 84),Z7320,Z721⟩,⟨(R u96 Z1539 96),Z5106,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2365,(R Z5796 u106 106),Z2365,Z2365⟩,⟨Z3320,(R Z6639 u104 104),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,Z6720,(R u65 Z22 65)⟩,⟨(R u79 Z747 79),(R Z4342 u106 106),(R Z7416 u104 104),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5164,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2396 u106 106),Z5823,(R Z2396 u106 106),(R Z2396 u106 106)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3579,Z6909,(R (R Z191 u76 76) u84 84)⟩,⟨Z1046,(R Z4680 u48 48),Z7696,Z1046⟩,⟨Z1896,(R Z5284 u84 84),Z1896,Z1896⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6031,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z390,Z3742,Z7071,Z390⟩,⟨Z1299,Z4896,Z1299,Z1299⟩,⟨Z2083,(R Z5403 u86 86),Z2083,Z2083⟩,⟨Z3018,Z6231,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z621 15),(R Z4086 u76 76),Z7215,(R u15 Z621 15)⟩,⟨(R u96 Z1421 96),(R (R Z5032 u48 48) u76 76),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2251,(R Z5639 u48 48),Z2251,Z2251⟩,⟨(R u118 Z3212 118),Z6519,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,Z6755,(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4420,Z7567,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1786,(R Z5188 u48 48),Z1786,Z1786⟩,⟨(R Z2502 u104 104),(R Z5842 u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,Z6945,(R u65 Z239 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z4747 u48 48) u76 76),(R Z7753 u104 104),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1925,(R Z5305 u84 84),Z1925,Z1925⟩,⟨(R u63 Z2826 63),Z6079,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3832,Z7113,(R u65 Z450 65)⟩,⟨Z1322,(R (R Z4928 u76 76) u84 84),Z1322,Z1322⟩,⟨Z2137,(R Z5466 u106 106),Z2137,Z2137⟩,⟨Z3084,Z6292,Z3084,Z3084⟩⟩,⟨⟨Z686,Z4136,Z7234,Z686⟩,⟨Z1482,(R (R Z5053 u48 48) u76 76),Z1482,Z1482⟩,⟨(R (R Z2291 u76 76) u106 106),Z5755,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3239 63),Z6556,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3496,Z6820,(R u65 Z71 65)⟩,⟨Z889,Z4568,Z7626,Z889⟩,⟨Z1817,(R Z5214 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2534 113),(R Z5861 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z288,Z3677,Z6988,Z288⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R Z4791 u86 86),Z7833,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨Z1959,(R Z5331 u86 86),Z1959,Z1959⟩,⟨(R u49 Z2930 49),Z6128,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z491,Z3873,Z7133,Z491⟩,⟨Z1338,(R (R Z4950 u76 76) u86 86),Z1338,Z1338⟩,⟨Z2153,Z5546,Z2153,Z2153⟩,⟨(R u116 Z3112 116),Z6415,(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z707,(R Z4194 u84 84),Z7267,Z707⟩,⟨Z1510,(R Z5079 u86 86),Z1510,Z1510⟩,⟨Z2342,Z5778,Z2342,Z2342⟩,⟨Z3264,Z6607,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z141,Z3533,Z6851,Z141⟩,⟨(R Z966 u84 84),(R Z4624 u106 106),(R Z7660 u104 104),(R Z966 u84 84)⟩,⟨Z1848,(R (R Z5244 u84 84) u120 120),Z1848,Z1848⟩,⟨(R u113 Z2632 113),Z5984,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3707,Z7038,(R u79 Z340 79)⟩,⟨Z1282,(R Z4864 u48 48),Z1282,Z1282⟩,⟨(R Z2025 u104 104),(R (R Z5378 u48 48) u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2982,Z6168,Z2982,Z2982⟩⟩,⟨⟨(R Z562 u76 76),Z4014,Z7169,(R Z562 u76 76)⟩,⟨(R Z1389 u95 95),(R Z4993 u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2224,Z5572,Z2224,Z2224⟩,⟨(R u127 Z3164 127),(R Z6467 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4260 u86 86),(R Z7336 u104 104),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5113,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2369 u48 48),(R Z5801 u106 106),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3326,Z6655,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,Z6736,(R u65 Z26 65)⟩,⟨(R u79 Z753 79),(R Z4356 u48 48),(R Z7427 u104 104),(R u79 Z753 79)⟩,⟨Z1734,(R Z5168 u48 48),Z1734,Z1734⟩,⟨(R Z2400 u106 106),(R Z5828 u48 48),(R Z2400 u106 106),(R Z2400 u106 106)⟩⟩,⟨⟨(R u1 Z200 1),Z3589,Z6913,(R u1 Z200 1)⟩,⟨Z1065,Z4704,(R Z7717 u104 104),Z1065⟩,⟨Z1901,(R Z5290 u84 84),Z1901,Z1901⟩,⟨(R u113 Z2744 113),Z6044,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3756,Z7096,(R Z401 u104 104)⟩,⟨Z1303,(R (R Z4905 u76 76) u86 86),Z1303,Z1303⟩,⟨Z2107,(R (R Z5408 u48 48) u86 86),Z2107,Z2107⟩,⟨(R u127 Z3045 127),Z6248,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4096 u76 76) u106 106),Z7219,(R u79 Z645 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R (R Z5039 u76 76) u106 106) u120 120),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2258,(R Z5673 u106 106),Z2258,Z2258⟩,⟨(R u118 Z3218 118),Z6535,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,Z6767,(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4444 u106 106),Z7574,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1791,(R (R Z5195 u84 84) u86 86),Z1791,Z1791⟩,⟨(R u49 Z2509 49),(R (R (R Z5847 u48 48) u106 106) u120 120),(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨Z261,Z3645,Z6971,Z261⟩,⟨(R Z1151 u24 24),(R Z4761 u106 106),Z7759,(R Z1151 u24 24)⟩,⟨Z1931,(R (R Z5309 u48 48) u84 84),Z1931,Z1931⟩,⟨(R u127 Z2850 127),Z6088,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z462,Z3848,Z7119,Z462⟩,⟨Z1326,(R (R (R Z4934 u76 76) u84 84) u120 120),Z1326,Z1326⟩,⟨Z2141,(R (R Z5490 u48 48) u106 106),Z2141,Z2141⟩,⟨Z3094,Z6315,Z3094,Z3094⟩⟩,⟨⟨Z691,Z4152,Z7243,Z691⟩,⟨Z1493,(R Z5061 u84 84),Z1493,Z1493⟩,⟨Z2295,Z5763,Z2295,Z2295⟩,⟨(R u63 Z3247 63),Z6572,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,Z6824,(R u1 Z100 1)⟩,⟨(R (R Z915 u86 86) u114 114),(R Z4576 u48 48),Z7639,(R (R Z915 u86 86) u114 114)⟩,⟨Z1822,(R Z5222 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2538 113),(R Z5865 u48 48),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3686,Z6996,(R Z296 u86 86)⟩,⟨Z1248,Z4816,Z1248,Z1248⟩,⟨(R u118 Z1969 118),(R (R Z5336 u48 48) u86 86),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2946 113),Z6136,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3877,Z7146,(R (R Z508 u76 76) u106 106)⟩,⟨Z1343,(R Z4966 u76 76),Z1343,Z1343⟩,⟨Z2159,(R Z5552 u106 106),Z2159,Z2159⟩,⟨(R u116 Z3117 116),(R Z6424 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z711,(R Z4204 u84 84),(R Z7274 u104 104),Z711⟩,⟨Z1520,(R Z5083 u86 86),Z1520,Z1520⟩,⟨Z2347,(R (R Z5783 u48 48) u120 120),Z2347,Z2347⟩,⟨(R u127 Z3291 127),Z6615,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z161,Z3539,Z6873,Z161⟩,⟨Z973,(R Z4636 u48 48),(R Z7668 u104 104),Z973⟩,⟨(R u116 Z1858 116),(R (R Z5255 u84 84) u120 120),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2636 113),Z5995,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3716,Z7043,(R u79 Z346 79)⟩,⟨Z1287,(R Z4876 u106 106),Z1287,Z1287⟩,⟨Z2031,(R Z5384 u86 86),Z2031,Z2031⟩,⟨Z2988,Z6188,Z2988,Z2988⟩⟩,⟨⟨Z579,(R Z4036 u48 48),Z7177,Z579⟩,⟨Z1394,(R Z5015 u76 76),Z1394,Z1394⟩,⟨Z2231,Z5579,Z2231,Z2231⟩,⟨Z3177,Z6476,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4288 u86 86) u106 106),Z7344,(R u15 Z732 15)⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5131 u106 106),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R Z2374 u48 48),Z5806,(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3351,Z6671,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37682 ok37682)
