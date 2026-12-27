import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s36857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 13288210502) (lf 57349)) (node (lf 125906229502117) (lf 13087703092) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 8264925065921484406828) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 1130533259848810532) (lf 17114587351) (lf 17114587351))) (node (node (lf 13356032135) (lf 3359035) (lf 1107976775717748774) (lf 13356032135)) (node (lf 15772016811) (lf 810734797835190288) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 123156980039726) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 7305541231908302716936) (lf 1892455) (lf 1892455))) (node (node (lf 1225023080250851340) (lf 3211631) (lf 9076843038133824847960) (lf 1225023080250851340)) (node (lf 16308936883) (lf 9371657643955939688476) (lf 16308936883) (lf 16308936883)) (node (lf 130856783528134) (lf 8265096218100487585864) (lf 130856783528134) (lf 130856783528134)) (node (lf 131957302001836) (lf 7231790286609372577804) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 12416376969) (lf 1080949679992627228) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925142) (lf 95668115193886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 1130538755930636302) (lf 122610110881991) (lf 122610110881991)) (node (lf 134705476960436) (lf 1098959680724140052) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 1335431) (lf 3358995) (lf 130856380121176) (lf 1335431)) (node (lf 100617059360903) (lf 963875879145463872) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 7896071249239915102252) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 1130512370469748792) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110512261111941) (lf 3162439) (lf 1044936275599687736) (lf 110512261111941)) (node (lf 95119232770189) (lf 1144006672784883728) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 8265042163909842763828) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 127552476479496) (lf 16040911047) (lf 16040911047))) (node (node (lf 10182836931262867980292) (lf 3449251) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 101716973740197) (lf 9371729701549977747484) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 9371954913417183887446) (lf 5839167571) (lf 5839167571)) (node (lf 17114718443) (lf 747674509326467084) (lf 17114718443) (lf 17114718443))) (node (node (lf 1286299) (lf 963857187447791646) (lf 1286299) (lf 1286299)) (node (lf 12953526455) (lf 8855301933377975222302) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 1130504671606538262) (lf 53332287332425) (lf 53332287332425)) (node (lf 1144050111280365782) (lf 828744800177422358) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 4630814725) (lf 3490079) (lf 17181884534) (lf 4630814725)) (node (lf 57727112224777) (lf 1144030862041055299) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231151800) (lf 123156845821996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1107993268392067099) (lf 1925351) (lf 1925351))) (node (node (lf 3020038157) (lf 3359063) (lf 1107993268392165444) (lf 3020038157)) (node (lf 11745452199) (lf 12080021520) (lf 11745452199) (lf 11745452199)) (node (lf 128106595147913) (lf 9371810780636921724982) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 8560036922513145774088) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 99516339626117) (lf 1335363) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 7822320292945868685340) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308434414017740820) (lf 1130493675550572552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419363565) (lf 82472901722126) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1302559) (lf 11275624488) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 139648580960286) (lf 1548467) (lf 1548467)) (node (lf 1558297153620230170) (lf 16845832248) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 1720444884563640382) (lf 11006509092) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 4764803079) (lf 3375405) (lf 8707908128071660404772) (lf 4764803079)) (node (lf 128105521160357) (lf 16107044931) (lf 128105521160357) (lf 128105521160357)) (node (lf 125907571875973) (lf 7822284274044454305838) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 1130534362850115672) (lf 7315693637) (lf 7315693637))) (node (node (lf 9961448974183116652550) (lf 3440993) (lf 1153040265150922822) (lf 9961448974183116652550)) (node (lf 16174817455) (lf 14227767312) (lf 16174817455) (lf 16174817455)) (node (lf 5436432453) (lf 8265042170506912530496) (lf 5436432453) (lf 5436432453)) (node (lf 1941613) (lf 7969885227341442498568) (lf 1941613) (lf 1941613))) (node (node (lf 14429642899) (lf 734173611149213724) (lf 14429642899) (lf 14429642899)) (node (lf 93696104703966975552176150) (lf 7084306415907579953182) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406084) (lf 1130494775330652172) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880275) (lf 8707908115977032499214) (lf 16577880275) (lf 16577880275))) (node (node (lf 417827) (lf 1008913530592428078) (lf 417827) (lf 417827)) (node (lf 532541) (lf 7379562412976084877352) (lf 532541) (lf 532541)) (node (lf 15101305045) (lf 15973179502) (lf 15101305045) (lf 15101305045)) (node (lf 141304291786976) (lf 12348686392) (lf 141304291786976) (lf 141304291786976))))) (node (node (node (node (lf 286727) (lf 3547567) (lf 134153707094086) (lf 286727)) (node (lf 8412490009117514285188) (lf 900819991971561526) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309023) (lf 7379508371979579588652) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 1130504672680280102) (lf 17114587295) (lf 17114587295))) (node (node (lf 40133315338247) (lf 3350935) (lf 9003056034351061729318) (lf 40133315338247)) (node (lf 24741897609229) (lf 954849988058529808) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120453701) (lf 139649654702126) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 1152999579059339272) (lf 7047274535) (lf 7047274535))) (node (node (lf 82814444134824463330082835) (lf 3375473) (lf 1153055660595642472) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 8264898035527627112476) (lf 1482805) (lf 1482805)) (node (lf 130856783495310) (lf 123158724870216) (lf 130856783495310) (lf 130856783495310)) (node (lf 69826572574767) (lf 101164465455116) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14563844233) (lf 13087506460) (lf 14563844233) (lf 14563844233)) (node (lf 1515577) (lf 8855247890182446678046) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 1130494775867523092) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975162455) (lf 101165136543766) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1597579) (lf 3162391) (lf 129757942218856) (lf 1597579)) (node (lf 8486285992611741450374) (lf 13087801408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1581121) (lf 7822320301741961707564) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1130531062167699512) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3293511) (lf 140749837041720) (lf 9597722763)) (node (lf 12684992653) (lf 954857684640038928) (lf 12684992653) (lf 12684992653)) (node (lf 57730333810761) (lf 8265105214304626065460) (lf 57730333810761) (lf 57730333810761)) (node (lf 15503777959) (lf 17180983304) (lf 15503777959) (lf 15503777959))) (node (node (lf 10537312403) (lf 3391869) (lf 10537312403) (lf 10537312403)) (node (lf 134702322573461) (lf 8855247889082935050268) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 131956428636256) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 7969876222341210996748) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1286173) (lf 13087522846) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 8855392005370522796062) (lf 12416622761) (lf 12416622761)) (node (lf 119311441764553) (lf 1130531059885998102) (lf 119311441764553) (lf 119311441764553)) (node (lf 1144050110474928310) (lf 882787995705966614) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 8560036937906308562980) (lf 13221568645)) (node (lf 11342766245) (lf 14362001475) (lf 11342766245) (lf 11342766245)) (node (lf 680003) (lf 139649520484396) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1130531063107223622) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 3178841) (lf 9002983993249698086980) (lf 95118293049477)) (node (lf 11745419407) (lf 954863182198259728) (lf 11745419407) (lf 11745419407)) (node (lf 1044953874296258756) (lf 116560447045686) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1080992019110461640) (lf 7305739390291907379208) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7822230220957683957892) (lf 86865915133968) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772796967) (lf 8265105201110486532124) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319301) (lf 1130512367248523272) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248952559) (lf 107761669537806) (lf 17248952559) (lf 17248952559))) (node (node (lf 10551960982613777399822) (lf 819749701120606252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 94569274638376) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 13288128539) (lf 2056413) (lf 2056413)) (node (lf 141304358953199) (lf 134151425392676) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2617434119) (lf 3359023) (lf 828753596270444582) (lf 2617434119)) (node (lf 15637749897) (lf 17046683715) (lf 15637749897) (lf 15637749897)) (node (lf 1026930679425286276) (lf 105564793733166) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 1130534363923857512) (lf 6778560549) (lf 6778560549))) (node (node (lf 11745222795) (lf 3539297) (lf 1071975465952673872) (lf 11745222795)) (node (lf 16174817449) (lf 1144037459110920208) (lf 16174817449) (lf 16174817449)) (node (lf 7315529741) (lf 116561118134336) (lf 7315529741) (lf 7315529741)) (node (lf 7584194661) (lf 1044909887320621064) (lf 7584194661) (lf 7584194661))) (node (node (lf 12282159239) (lf 783715955829489692) (lf 12282159239) (lf 12282159239)) (node (lf 105015777091751) (lf 92369580261406) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002017000365523092) (lf 85221547048972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 107762072190996) (lf 2007157) (lf 2007157))) (node (node (lf 1466531) (lf 13087653934) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 8855337967672552390696) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 16846323828) (lf 1826911) (lf 1826911)) (node (lf 1157564758318907584) (lf 130854232637496) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 15570108496) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 1008906378532118582) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523341855) (lf 9371756731943835041836) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 1130522264866586662) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79791760605864921497911300) (lf 3473729) (lf 882806687403638840) (lf 79791760605864921497911300)) (node (lf 11068532865973856059428) (lf 1144001175226662928) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933703852103) (lf 100067638165556) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 675614716265152520) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 3277173) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 7895981168451274506268) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 139651399532616) (lf 5436416017) (lf 5436416017)) (node (lf 110621361578709332567834670) (lf 118756651761676) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 118757323341960) (lf 774706001822973982) (lf 118757323341960) (lf 118757323341960)) (node (lf 35737953542185) (lf 7379517371482252951582) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571222) (lf 1130522263658627092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798732086116386390070) (lf 127553416003606) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 872488965) (lf 3391773) (lf 134156257230956) (lf 872488965)) (node (lf 31338833174565) (lf 1080973869248479299) (lf 31338833174565) (lf 31338833174565)) (node (lf 175926223028284) (lf 8855392013067104190508) (lf 175926223028284) (lf 175926223028284)) (node (lf 843843) (lf 1130538758749208632) (lf 843843) (lf 843843))) (node (node (lf 13624270987) (lf 3375437) (lf 1153049060304551992) (lf 13624270987)) (node (lf 1433647) (lf 819750793317302288) (lf 1433647) (lf 1433647)) (node (lf 99135754527527676485877828) (lf 8855446060660679245876) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 8560027915313891016712) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117108525670547) (lf 3506557) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973625493) (lf 8264961085922410414108) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 137997836312584) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 8560181039900245147660) (lf 1974385) (lf 1974385))) (node (node (lf 1279055281468424204) (lf 783718705078321192) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 499755) (lf 8855401012569777553438) (lf 499755) (lf 499755)) (node (lf 14564384969) (lf 1130538756467507222) (lf 14564384969) (lf 14564384969)) (node (lf 2056427) (lf 1062931982679932950) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074183301) (lf 3211559) (lf 8560118002699601379364) (lf 11074183301)) (node (lf 12416524455) (lf 1080987063388209187) (lf 12416524455) (lf 12416524455)) (node (lf 1728707) (lf 98967723868206) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1130538759688732742) (lf 1990819) (lf 1990819))) (node (node (lf 94568470126730) (lf 3391835) (lf 1044943972181082182) (lf 94568470126730)) (node (lf 131403384971407) (lf 963875879145439248) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044953874296258696) (lf 9371909859828724056118) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080992019110232232) (lf 1153022668803866632) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 47830836371463) (lf 117653516083216) (lf 47830836371463) (lf 47830836371463)) (node (lf 30239992635415) (lf 8855446047466539712540) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237781) (lf 1130533257969762312) (lf 121510599237781) (lf 121510599237781)) (node (lf 17248952553) (lf 129751902421006) (lf 17248952553) (lf 17248952553))) (node (node (lf 999886538786652302) (lf 11544059948) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466523) (lf 95668786282536) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 2056272) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106302) (lf 11140726822) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 10134560903) (lf 3424565) (lf 7305793449980110340134) (lf 10134560903)) (node (lf 3154485291) (lf 774704900767711248) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504451858498) (lf 9371846805035894243374) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241445) (lf 1130534364192292972) (lf 15638241445) (lf 15638241445))) (node (node (lf 11745353871) (lf 3342691) (lf 1099005860212703312) (lf 11745353871)) (node (lf 131954281660584) (lf 6346391615862070296604) (lf 131954281660584) (lf 131954281660584)) (node (lf 1495254455284219916) (lf 117660629778496) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 893029) (lf 140746615816200) (lf 893029) (lf 893029))) (node (node (lf 118208171532435) (lf 900805692213452828) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 8264916051025648255006) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 1130537656284774412) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724904574675183108148) (lf 127553281785876) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88255274414894044227608610) (lf 900818892459933748) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559213) (lf 8265105207707556298792) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 2097307) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 108864805060676) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 16509747280) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 12214362166) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17114341567) (lf 7896026213243641315372) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490649) (lf 1130537658029604902) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 11342520455) (lf 3195205) (lf 7969885253729721565240) (lf 11342520455)) (node (lf 11068532865973856010252) (lf 864783491727163408) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 48933166964745) (lf 8265006135112823734324) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 107761266884616) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465171) (lf 3211639) (lf 29139004465171) (lf 29139004465171)) (node (lf 64324987297813) (lf 7379481341585722294300) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192777) (lf 131955623329876) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 134149814779916) (lf 16175194343) (lf 16175194343))) (node (node (lf 118759605043336) (lf 819744752982736926) (lf 118759605043336) (lf 118759605043336)) (node (lf 106115288719541) (lf 7379562407478526738462) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 1130537656821645332) (lf 1777753) (lf 1777753)) (node (lf 135805995245751) (lf 17181098006) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 135255903092846) (lf 1409392645)) (node (lf 57728185999399) (lf 1008922871206674499) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559295) (lf 8855401020266358947884) (lf 17248559295) (lf 17248559295)) (node (lf 1925349) (lf 1130522266879852612) (lf 1925349) (lf 1925349))) (node (node (lf 1946263563) (lf 3490125) (lf 972885277557784644) (lf 1946263563)) (node (lf 11142112669538808283150) (lf 1144009971319816208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595147973) (lf 139650057355316) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 6789149491433807593480) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14295474325) (lf 3408255) (lf 14295474325) (lf 14295474325)) (node (lf 134702322458773) (lf 8265006121918684200988) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 1130484879457419272) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695761) (lf 1098955282677628940) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 990878240020267148) (lf 900812289283219496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516123) (lf 123155906297886) (lf 516123) (lf 516123)) (node (lf 15101272265) (lf 11141341222) (lf 15101272265) (lf 15101272265)) (node (lf 25502253116) (lf 9076843001849941131286) (lf 25502253116) (lf 25502253116)))) (node (node (node (lf 1105927) (lf 3326247) (lf 7969876235535350530084) (lf 1105927)) (node (lf 12416524453) (lf 15033720928) (lf 12416524453) (lf 12416524453)) (node (lf 5704818693) (lf 7896026214343152943150) (lf 5704818693) (lf 5704818693)) (node (lf 7852597349) (lf 138004682096720) (lf 7852597349) (lf 7852597349))) (node (node (lf 17043571204103) (lf 3539291) (lf 1107994367903793222) (lf 17043571204103)) (node (lf 12953444525) (lf 1080973869248479248) (lf 12953444525) (lf 12953444525)) (node (lf 614411) (lf 131953610063926) (lf 614411) (lf 614411)) (node (lf 7449960491) (lf 8560172030501967134728) (lf 7449960491) (lf 7449960491))) (node (node (lf 10256777044238822162438) (lf 1335312) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 65424633159703) (lf 9372026939125384740892) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 140754333794312) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986896947) (lf 828740402130911246) (lf 7986896947) (lf 7986896947))) (node (node (lf 1335331) (lf 810743601377476654) (lf 1335331) (lf 1335331)) (node (lf 1548349) (lf 8264961092519480180776) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 15570526312) (lf 1728667) (lf 1728667)) (node (lf 141304358904033) (lf 130853024677926) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11208351879) (lf 3473719) (lf 8560181054193896308774) (lf 11208351879)) (node (lf 11745468587) (lf 1144000075715018768) (lf 11745468587) (lf 11745468587)) (node (lf 14430052551) (lf 8855401021365870575662) (lf 14430052551) (lf 14430052551)) (node (lf 16443547845) (lf 1130538762373087342) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898505) (lf 3260777) (lf 140753863868496) (lf 44531361898505)) (node (lf 3557187603) (lf 7895918118056491204636) (lf 3557187603) (lf 3557187603)) (node (lf 13624729743) (lf 9371954901322555981888) (lf 13624729743) (lf 13624729743)) (node (lf 131957302051044) (lf 9003056017858387312648) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 7896026205551422750854) (lf 963856087936163868) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505322663) (lf 6715398556030482104350) (lf 135802505322663) (lf 135802505322663)) (node (lf 103366625961301253300994070) (lf 16845488142) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134706416615604) (lf 7305658332095684329492) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99517413531813) (lf 1008905279020490804) (lf 99517413531813) (lf 99517413531813)) (node (lf 12684992669) (lf 9371954888128416448552) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 1130511269615927332) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 129755526299716) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 118760544075846) (lf 155653)) (node (lf 125906229436549) (lf 1144013272338382900) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592287) (lf 8855220876281263800364) (lf 4362592287) (lf 4362592287)) (node (lf 14967038111) (lf 1130534359360454692) (lf 14967038111) (lf 14967038111))) (node (node (lf 7305658333200028598407) (lf 3391803) (lf 140748629082150) (lf 7305658333200028598407)) (node (lf 15771984011) (lf 819741997224149008) (lf 15771984011) (lf 15771984011)) (node (lf 14430036103) (lf 9371954891426951331886) (lf 14430036103) (lf 14430036103)) (node (lf 7449944167) (lf 630578719991365640) (lf 7449944167) (lf 7449944167))) (node (node (lf 1225023080250851336) (lf 3244399) (lf 1153055659521900632) (lf 1225023080250851336)) (node (lf 12282388627) (lf 6346436651858344083484) (lf 12282388627) (lf 12282388627)) (node (lf 122059348295822) (lf 116561655005256) (lf 122059348295822) (lf 122059348295822)) (node (lf 1957999) (lf 82472767504396) (lf 1957999) (lf 1957999))) (node (node (lf 14563860617) (lf 1080971123422527516) (lf 14563860617) (lf 14563860617)) (node (lf 9076626847213796245654) (lf 9371729702649489375262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 1130485979774369812) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 140747421122580) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597575) (lf 3178773) (lf 134154915053656) (lf 1597575)) (node (lf 127005875364007) (lf 1008913531800387648) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325167) (lf 8265006130714777223212) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668572) (lf 101165472284728) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13490266249) (lf 3211591) (lf 1062950674377605176) (lf 13490266249)) (node (lf 12684992677) (lf 783720896249823248) (lf 12684992677) (lf 12684992677)) (node (lf 57730333745221) (lf 109963242962996) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 129751499767816) (lf 16040911015) (lf 16040911015))) (node (node (lf 10182981059645553156114) (lf 3187075) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 101716973740181) (lf 7084360458003596869660) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 131955757547606) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 7969741114352389636108) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302683) (lf 1080950779504255006) (lf 1302683) (lf 1302683)) (node (lf 12416639145) (lf 105563719991326) (lf 12416639145) (lf 12416639145)) (node (lf 1549287205854937160) (lf 1130511268676403222) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1144050111280365750) (lf 7969822184643240591382) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 6789149506826970382372) (lf 9463472261)) (node (lf 57728185999369) (lf 1080981565829988387) (lf 57728185999369) (lf 57728185999369)) (node (lf 565315) (lf 9371954890327439704108) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 1130538759554515012) (lf 1990887) (lf 1990887))) (node (node (lf 1946263557) (lf 3408215) (lf 140750642348100) (lf 1946263557)) (node (lf 11745452175) (lf 1144013269854748688) (lf 11745452175) (lf 11745452175)) (node (lf 128107668906181) (lf 7896107283534492270646) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388457) (lf 8707610875103090622472) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 117108525670533) (lf 85766403489808) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 109961632350236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530437) (lf 1130494775062216712) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194349) (lf 90169483231246) (lf 16175194349) (lf 16175194349))) (node (node (lf 10551816850382935736334) (lf 11274838056) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548459) (lf 6641602578033813061672) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 13153894427) (lf 1827037) (lf 1827037)) (node (lf 1720444884563509310) (lf 118758262374436) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1543626759) (lf 3391789) (lf 9003056033251550101540) (lf 1543626759)) (node (lf 128104447385737) (lf 16107724912) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377182341) (lf 7896071250339426730030) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693605) (lf 1130537661385048152) (lf 7315693605) (lf 7315693605))) (node (node (lf 9961448981879698046982) (lf 3473761) (lf 9076843028238220197958) (lf 9961448981879698046982)) (node (lf 12953428137) (lf 1144030862041055248) (lf 12953428137) (lf 12953428137)) (node (lf 7315529803) (lf 109964048269376) (lf 7315529803) (lf 7315529803)) (node (lf 7584194667) (lf 8560181037701221892104) (lf 7584194667) (lf 7584194667))) (node (node (lf 10671546503) (lf 711654507528044572) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407757334) (lf 7379454321087469649950) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 1130504670935449612) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 1153049057485979662) (lf 16577880243) (lf 16577880243))) (node (node (lf 1351843) (lf 1080959575597277230) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 7896071247040891846696) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 16846274670) (lf 15101304989) (lf 15101304989)) (node (lf 141304291786944) (lf 118759604551736) (lf 141304291786944) (lf 141304291786944))))) (node (node (node (node (lf 548871) (lf 3178761) (lf 135253218738246) (lf 548871)) (node (lf 8412526037914533249156) (lf 900819985864613942) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341879) (lf 7896017206044386557996) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1130511269750145062) (lf 1843297) (lf 1843297))) (node (node (lf 40134926016521) (lf 3375425) (lf 1153049059096592422) (lf 40134926016521)) (node (lf 59926403964941) (lf 963857187447488528) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933166964805) (lf 7379517383576880857140) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 81372987424776) (lf 7986864231) (lf 7986864231))) (node (node (lf 10134659219) (lf 3408241) (lf 1153055660864077932) (lf 10134659219)) (node (lf 31339638579237) (lf 92369446043676) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071978770662473870) (lf 9371954905720602493000) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826438324271) (lf 107761535320076) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14564139157) (lf 1144000075715338268) (lf 14564139157) (lf 14564139157)) (node (lf 35737953558581) (lf 98966650126366) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116066455) (lf 1130504671472320532) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975162423) (lf 108861718052886) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 1335443) (lf 3277079) (lf 134155988795496) (lf 1335443)) (node (lf 8486322021408760414342) (lf 1144019866924638272) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1441187619047702584) (lf 109962706092076) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 1130533261190987832) (lf 942181) (lf 942181))) (node (node (lf 11476770955) (lf 3342663) (lf 8560262128882793775160) (lf 11476770955)) (node (lf 15906218125) (lf 1080958476085461008) (lf 15906218125) (lf 15906218125)) (node (lf 48933703852041) (lf 8855401024664405458996) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266164902) (lf 6125057697579801018376) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12147925139) (lf 3416479) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447589) (lf 98966515908636) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 9372026976508780085344) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 8560172032700990390284) (lf 16040911023) (lf 16040911023))) (node (node (lf 10478020865789331144716) (lf 1144001175226966046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953526441) (lf 116558836432926) (lf 12953526441) (lf 12953526441)) (node (lf 14564384981) (lf 1130533258909286422) (lf 14564384981) (lf 14564384981)) (node (lf 9372058511608756486326) (lf 891795194960723990) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 8707610890496253411364) (lf 10000375941)) (node (lf 101716168335525) (lf 14362894422) (lf 101716168335525) (lf 101716168335525)) (node (lf 1614019) (lf 7084360467899201519662) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1130533262130511942) (lf 1925315) (lf 1925315))) (node (node (lf 774704907278172292) (lf 3211609) (lf 9003056050843736145988) (lf 774704907278172292)) (node (lf 16040452263) (lf 12214255632) (lf 16040452263) (lf 16040452263)) (node (lf 972888033719779464) (lf 8265105215404137693238) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080992019110461608) (lf 828737103596027912) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1237015) (lf 92369915805712) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 8855401011470265925660) (lf 31339772698647) (lf 31339772698647)) (node (lf 117112149942421) (lf 137997836746760) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419347177) (lf 9530114062) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86441664369572064459407374) (lf 864785690951942188) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 7084333443002902364200) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 13288824902) (lf 1810587) (lf 1810587)) (node (lf 141304358953183) (lf 135250937036836) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 4764917767) (lf 3457327) (lf 8560118003799113007142) (lf 4764917767)) (node (lf 128105521160329) (lf 17047249022) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 9371810776238875213870) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 1130537662458789992) (lf 15906709733) (lf 15906709733))) (node (node (lf 96217938911367) (lf 3195235) (lf 1098997064119550032) (lf 96217938911367)) (node (lf 105564794618024) (lf 16107044880) (lf 105564794618024) (lf 105564794618024)) (node (lf 7315431437) (lf 9371900858127027437632) (lf 7315431437) (lf 7315431437)) (node (lf 925805) (lf 1062924286098538504) (lf 925805) (lf 925805))) (node (node (lf 14429642887) (lf 810733699330375708) (lf 14429642887) (lf 14429642887)) (node (lf 101717107859607) (lf 6641602572536254922782) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002018649834291348) (lf 137998105182220) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852679221) (lf 108861583835156) (lf 7852679221) (lf 7852679221))) (node (node (lf 1351717) (lf 1144009971319988270) (lf 1351717) (lf 1351717)) (node (lf 499757) (lf 109962437656616) (lf 499757) (lf 499757)) (node (lf 6510338135) (lf 16509747227) (lf 6510338135) (lf 6510338135)) (node (lf 141303352131776) (lf 134152767569976) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 15838576720) (lf 1106053)) (node (lf 30239724199943) (lf 1008913531129298998) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575607) (lf 7084369473998944649260) (lf 12953575607) (lf 12953575607)) (node (lf 193520556818520) (lf 1130531060959739942) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 9740205152082650513412) (lf 3506497) (lf 7969876246530466807864) (lf 9740205152082650513412)) (node (lf 11068532857727317475340) (lf 783718697226534928) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57729796874311) (lf 9371765743541136310324) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 90169080578056) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161436819) (lf 3309941) (lf 14161436819) (lf 14161436819)) (node (lf 31339638464533) (lf 94568469331996) (lf 31339638464533) (lf 31339638464533)) (node (lf 7584096337) (lf 117661971955796) (lf 7584096337) (lf 7584096337)) (node (lf 13503521126143666995246) (lf 127552744914956) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 118759605059732) (lf 783715955963707422) (lf 118759605059732) (lf 118759605059732)) (node (lf 11511056563710617616424) (lf 8264961087021922041886) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9076770979996205891734) (lf 1130531059751780372) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13798700558169410289718) (lf 129752439291926) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 135255768875116) (lf 1409359877)) (node (lf 22542605918217) (lf 13422362691) (lf 22542605918217) (lf 22542605918217)) (node (lf 175926223028280) (lf 116559775957036) (lf 175926223028280) (lf 175926223028280)) (node (lf 942147) (lf 1130512371275055172) (lf 942147) (lf 942147))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 891820483728162884) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 954858784151683088) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135164195684672269221896) (lf 123157382692916) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960349040712) (lf 8707601867903835865096) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117110136283283) (lf 3539325) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025317) (lf 100066027552796) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 138004682096667) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946281) (lf 972854491232206860) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 103914386137229) (lf 810740302842593320) (lf 103914386137229) (lf 103914386137229)) (node (lf 499739) (lf 117658348077086) (lf 499739) (lf 499739)) (node (lf 123709622493385) (lf 11006148635) (lf 123709622493385) (lf 123709622493385)) (node (lf 25502318700) (lf 1107967979624726550) (lf 25502318700) (lf 25502318700)))) (node (node (node (lf 13221666949) (lf 3227943) (lf 8707691955289546227748) (lf 13221666949)) (node (lf 11342766217) (lf 1080987063388209219) (lf 11342766217) (lf 11342766217)) (node (lf 1613893) (lf 9371756733043346669614) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 138003205521488) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 94568470126724) (lf 3440987) (lf 1062958370958999622) (lf 94568470126724)) (node (lf 131403384938639) (lf 1080969471201902608) (lf 131403384938639) (lf 131403384938639)) (node (lf 1044953874296242312) (lf 8855446061760190873654) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080992018976014504) (lf 7305793433487435923464) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 47832447049751) (lf 131948912074768) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258023) (lf 123155772080156) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771141) (lf 1130534357481406472) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153054011731837160) (lf 134149948997646) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 999903581552459926) (lf 11543273516) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 2056371) (lf 9371729708147047514152) (lf 2056371) (lf 2056371)) (node (lf 1826971) (lf 14496235547) (lf 1826971) (lf 1826971)) (node (lf 9445881521099733975230) (lf 118758396592166) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11208302727) (lf 3359031) (lf 882796791798988838) (lf 11208302727)) (node (lf 3154468875) (lf 810733698323546128) (lf 3154468875) (lf 3154468875)) (node (lf 12027664485213765386246) (lf 116559910174766) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443613413) (lf 1099008059235991579) (lf 16443613413) (lf 16443613413))) (node (node (lf 783713206178758790) (lf 3178857) (lf 140753058463824) (lf 783713206178758790)) (node (lf 131954281644200) (lf 6641539521041959993372) (lf 131954281644200) (lf 131954281644200)) (node (lf 1495254454881517580) (lf 9371909865326282195008) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 892973) (lf 8560262102494514708488) (lf 892973) (lf 892973))) (node (node (lf 100615985488007) (lf 900827138327379996) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418983) (lf 8855211861385427648542) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 1130538755796418572) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706483601589) (lf 134150351650836) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88255274378863047984037892) (lf 900818886352986164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559197) (lf 117659019165736) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 2097403) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 13153992772) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 2097232) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 13087719478) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 8264961094718503436332) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474265) (lf 1130538757541249062) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 13490004103) (lf 3260741) (lf 8560181064089500958776) (lf 13490004103)) (node (lf 11611234469) (lf 900812289282998288) (lf 11611234469) (lf 11611234469)) (node (lf 57729259986953) (lf 8855301945472603127860) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 108860778528776) (lf 15638257863) (lf 15638257863))) (node (node (lf 46732801122323) (lf 3252619) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025198314593337380) (lf 7895990175650529263644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750363153) (lf 139652204838996) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114734831) (lf 135249326424076) (lf 17114734831) (lf 17114734831))) (node (node (lf 237595) (lf 819741998096760862) (lf 237595) (lf 237595)) (node (lf 101717107974313) (lf 7822284265248361283614) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348821) (lf 1130538756333289492) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310323415) (lf 7305658333195195957270) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 17181818990) (lf 2483134469)) (node (lf 57727112241161) (lf 14228414548) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953559225) (lf 117659287601196) (lf 12953559225) (lf 12953559225)) (node (lf 1990885) (lf 1130531062973005892) (lf 1990885) (lf 1990885))) (node (node (lf 15944059559941) (lf 3375445) (lf 1044942872669454404) (lf 15944059559941)) (node (lf 11142328842320922066958) (lf 819754091852234768) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 110514274869385) (lf 7379562420672666271798) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960348811304) (lf 7305658325498614562824) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12147925125) (lf 3441023) (lf 12147925125) (lf 12147925125)) (node (lf 6936804533563976614036) (lf 8855301932278463594524) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308436063486623812) (lf 1130485978969063432) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1657386792662171728) (lf 1107962482066587660) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 990895282651873428) (lf 954855490918711336) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 417835) (lf 9371954882630858309662) (lf 417835) (lf 417835)) (node (lf 1008925627905638600) (lf 16845684774) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 208914994790460) (lf 91270471270436) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 1006706695) (lf 3408169) (lf 7969885242734605287460) (lf 1006706695)) (node (lf 11342749833) (lf 15033172035) (lf 11342749833) (lf 11342749833)) (node (lf 97926681115941660810297348) (lf 8264961095818015064110) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 17181925456) (lf 7047258181) (lf 7047258181))) (node (node (lf 25839664226311) (lf 3318163) (lf 140750776565830) (lf 25839664226311)) (node (lf 16174669997) (lf 13422362640) (lf 16174669997) (lf 16174669997)) (node (lf 1925323) (lf 9372026953419035902006) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 8707745983091911983112) (lf 16040960235) (lf 16040960235))) (node (node (lf 10256777044239291965446) (lf 548880) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 93694038668630720082395158) (lf 139648446742556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 1130484879725854732) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577896691) (lf 1153022669206519822) (lf 16577896691) (lf 16577896691))) (node (node (lf 303139) (lf 864786796906020910) (lf 303139) (lf 303139)) (node (lf 4362575925) (lf 8855256902879259574312) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 16846225512) (lf 2056395) (lf 2056395)) (node (lf 141304358904001) (lf 135251071254566) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13355835527) (lf 3178809) (lf 1044926379995037734) (lf 13355835527)) (node (lf 11611234443) (lf 756691601501437968) (lf 11611234443) (lf 11611234443)) (node (lf 15503794375) (lf 117659421818926) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 1130538762775740532) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361882121) (lf 3309929) (lf 140753998102608) (lf 44531361882121)) (node (lf 92487031301390908245950482) (lf 8264852999531353325596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16040681615) (lf 131954281152576) (lf 16040681615) (lf 16040681615)) (node (lf 1080994218402152620) (lf 1153049057083326472) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10134659209) (lf 1008895937198424092) (lf 10134659209) (lf 10134659209)) (node (lf 135801968320663) (lf 7084333437505344225310) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 1130494775464869902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416484532) (lf 828743700665794580) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 99517145063557) (lf 12080021539) (lf 99517145063557) (lf 99517145063557)) (node (lf 864795044384964764) (lf 131952670539816) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114603743) (lf 891802896575283236) (lf 17114603743) (lf 17114603743)) (node (lf 3318163) (lf 134153572876356) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 127556637229126) (lf 548869)) (node (lf 6641602578041397330052) (lf 1144013269854871604) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 95669054717996) (lf 8523358271) (lf 8523358271)) (node (lf 2089183) (lf 1130537657895387172) (lf 2089183) (lf 2089183))) (node (node (lf 1122313) (lf 3473723) (lf 8560262118987189125158) (lf 1122313)) (node (lf 8633859947400709554314) (lf 864777994168942608) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 131953073193006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 7969624018563054534664) (lf 7986815079) (lf 7986815079))) (node (node (lf 1225023080250834952) (lf 3285391) (lf 8781713156148537688168) (lf 1225023080250834952)) (node (lf 16308953267) (lf 7379454319987958022172) (lf 16308953267) (lf 16308953267)) (node (lf 130855441318030) (lf 8855401035659521736776) (lf 130855441318030) (lf 130855441318030)) (node (lf 69826572574827) (lf 90169349013516) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14564139159) (lf 10940022812) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651826838) (lf 7084360459103108497438) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 9932333076) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975260759) (lf 8560262109091584475156) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1204363) (lf 3195157) (lf 135254426697816) (lf 1204363)) (node (lf 6715398561535624495238) (lf 12886237248) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 17114325151) (lf 105564659515436) (lf 17114325151) (lf 17114325151)) (node (lf 140752589668568) (lf 138001057972280) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 900812293645844612) (lf 3227975) (lf 1098979471933440056) (lf 900812293645844612)) (node (lf 11611185293) (lf 819749693805658128) (lf 11611185293) (lf 11611185293)) (node (lf 48933166948361) (lf 9371846808334429126708) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 134149546344456) (lf 16577781959) (lf 16577781959))) (node (node (lf 10182981059645083369476) (lf 3219847) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702591025331) (lf 7379508363183486566428) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309199059) (lf 9372026971011221946454) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 828739302619283468) (lf 16040943791) (lf 16040943791))) (node (node (lf 1269907) (lf 10940039198) (lf 1269907) (lf 1269907)) (node (lf 106115288703145) (lf 9371810767442782191646) (lf 106115288703145) (lf 106115288703145)) (node (lf 1549291054346977352) (lf 1130512368188047382) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1144050111280234678) (lf 9076626829067826954262) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 7305658340891777351716) (lf 10000343173)) (node (lf 10920724715757726105608) (lf 1080981565829988419) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 581699) (lf 131952938975276) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 138001997496390) (lf 1892547) (lf 1892547))) (node (node (lf 3020136461) (lf 3424599) (lf 8560262135479863541828) (lf 3020136461)) (node (lf 16040452267) (lf 864791188308672528) (lf 16040452267) (lf 16040452267)) (node (lf 119310502109321) (lf 109963377180726) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 9002758780282980319240) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 117110136348821) (lf 107212852920336) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 116558702215196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771155) (lf 1130504670667014152) (lf 134704738771155) (lf 134704738771155)) (node (lf 141303419363561) (lf 91268994875406) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10551960965571011592206) (lf 1144006675268616232) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548443) (lf 8264916056523206393896) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 13154607172) (lf 1810643) (lf 1810643)) (node (lf 1720444884026638398) (lf 127554355527716) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 2617368583) (lf 3457325) (lf 9003074047650059616292) (lf 2617368583)) (node (lf 12416524425) (lf 1144046255204073539) (lf 12416524425) (lf 12416524425)) (node (lf 1026937276696404162) (lf 8265006131814288850990) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564549) (lf 1130538760896692312) (lf 7852564549) (lf 7852564549))) (node (node (lf 96217938911371) (lf 3490145) (lf 1044953867785797712) (lf 96217938911371)) (node (lf 16174653609) (lf 14362001424) (lf 16174653609) (lf 16174653609)) (node (lf 7315529797) (lf 9371846814931498893376) (lf 7315529797) (lf 7315529797)) (node (lf 893035) (lf 9002902895471056437256) (lf 893035) (lf 893035))) (node (node (lf 12282224791) (lf 756694358065217564) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730988573316399126) (lf 7895963155152276619294) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406036) (lf 882790748511567884) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16309182643) (lf 9003074035555431710734) (lf 16309182643) (lf 16309182643))) (node (node (lf 1368227) (lf 11678277678) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 8265006128515753967656) (lf 4094074909) (lf 4094074909)) (node (lf 14832803997) (lf 16375513115) (lf 14832803997) (lf 14832803997)) (node (lf 141304291655872) (lf 127555697705016) (lf 141304291655872) (lf 141304291655872))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 17181491270) (lf 286739)) (node (lf 8412526040113556504708) (lf 1008906378532012067) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 8855247897879028072492) (lf 4228243487) (lf 4228243487)) (node (lf 53332690018385) (lf 1130512369261789222) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9740061023700435124228) (lf 3408193) (lf 9003074048749571244070) (lf 9740061023700435124228)) (node (lf 59926403915789) (lf 1080950779503951888) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 7896026217641687826484) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 6124994647185017716744) (lf 7449927751) (lf 7449927751))) (node (node (lf 12013707411) (lf 3457393) (lf 1153056760509939822) (lf 12013707411)) (node (lf 64325255864371) (lf 9371702679952213475356) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510223433) (lf 131954818023496) (lf 6510223433) (lf 6510223433)) (node (lf 69826438291503) (lf 108861046964236) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14564139145) (lf 756694358199435294) (lf 14564139145) (lf 14564139145)) (node (lf 31339772813353) (lf 9371756724247253647390) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571270) (lf 1130512368053829652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69826975031351) (lf 10066984982) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 135255500439656) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 954873077803057219) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1441187619047702584) (lf 9371846803936382615596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827459) (lf 1130534360702631992) (lf 827459) (lf 827459))) (node (node (lf 13624254603) (lf 3375433) (lf 9076770962947600744504) (lf 13624254603)) (node (lf 130303739076749) (lf 11543085072) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 117659824472116) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 6789140484234552836104) (lf 1908841) (lf 1908841))) (node (node (lf 14295408787) (lf 3441021) (lf 14295408787) (lf 14295408787)) (node (lf 103916265447573) (lf 9371756723147742019612) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309182611) (lf 139653010145376) (lf 16309182611) (lf 16309182611)) (node (lf 17114718383) (lf 891789697402585100) (lf 17114718383) (lf 17114718383))) (node (node (lf 1279038238836817932) (lf 1144021518340046878) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864792845495992488) (lf 9371900839435329765406) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 123709622509769) (lf 1130534358420930582) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089211) (lf 8560181045397803286550) (lf 2089211) (lf 2089211)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 9002758795676143108132) (lf 11074117765)) (node (lf 92919941079177) (lf 1144031961552699459) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630403) (lf 7379508373079091216430) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1130534361642156102) (lf 1925283) (lf 1925283))) (node (node (lf 85771370446980) (lf 3293529) (lf 9003074065242245660740) (lf 85771370446980)) (node (lf 16040452239) (lf 1144014369366392848) (lf 16040452239) (lf 16040452239)) (node (lf 1044945627757707400) (lf 8855401025763917086774) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855486620552901755048) (lf 8560117987306438590472) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 30238650327059) (lf 109955995164688) (lf 30238650327059) (lf 30238650327059)) (node (lf 65424767508519) (lf 117658213859356) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510599237829) (lf 1130522262853320712) (lf 121510599237829) (lf 121510599237829)) (node (lf 16175177961) (lf 118756785979406) (lf 16175177961) (lf 16175177961))) (node (node (lf 122606218043535) (lf 1080958476085649452) (lf 122606218043535) (lf 122606218043535)) (node (lf 2056383) (lf 7379481348182792060968) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 16845946950) (lf 1827027) (lf 1827027)) (node (lf 141304358953151) (lf 17181212708) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4765048839) (lf 3277107) (lf 8707691956389057855526) (lf 4765048839)) (node (lf 8560118005452542083208) (lf 711654505045000208) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1026937276495052932) (lf 7822320302841473335342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 1130538761970434152) (lf 16443580645) (lf 16443580645))) (node (node (lf 10671480967) (lf 3228003) (lf 1108004263508508752) (lf 10671480967)) (node (lf 131953073684648) (lf 17046683664) (lf 131953073684648) (lf 131953073684648)) (node (lf 1495254455284219972) (lf 8265105220901695832128) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 7584194605) (lf 1098953083654373384) (lf 7584194605) (lf 7584194605))) (node (node (lf 14429905047) (lf 819744752848519196) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 7084324430306089467934) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 1130531059214909452) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 9932767252) (lf 7852564533) (lf 7852564533))) (node (node (lf 29140078370853) (lf 819754099167117364) (lf 29140078370853) (lf 29140078370853)) (node (lf 499741) (lf 9371846801737359360040) (lf 499741) (lf 499741)) (node (lf 8523620447) (lf 16510050422) (lf 8523620447) (lf 8523620447)) (node (lf 3162371) (lf 135252279214136) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 15972810832) (lf 1138821)) (node (lf 56628540203047) (lf 1080963973643788342) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575599) (lf 7379517379178834346028) (lf 12953575599) (lf 12953575599)) (node (lf 193520556818512) (lf 1130533259983028262) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9740205152083120300038) (lf 3522881) (lf 8560172056890246201400) (lf 9740205152083120300038)) (node (lf 11068532865973856059404) (lf 810740295393411088) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120453641) (lf 7379562419573154644020) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 91268592222216) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 3342709) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 9371720694350722990108) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223377) (lf 9371909876321398472788) (lf 6510223377) (lf 6510223377)) (node (lf 13503584176538450182190) (lf 129751768203276) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 972878684649324680) (lf 810737553727979550) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1405154423445291048) (lf 100066161770526) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 9076798002144061472918) (lf 1130533258775068692) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421719) (lf 134150485868566) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 17181802604) (lf 2483101701)) (node (lf 57727112241189) (lf 13423370312) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223011896) (lf 9371900847131911159852) (lf 175926223011896) (lf 175926223011896)) (node (lf 106994141370981130044981282) (lf 107762542051396) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3440973) (lf 7969885260326791331908) (lf 1155085)) (node (lf 61026049810447) (lf 1080959575597105168) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135754527527676485861384) (lf 131953475846196) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960349040680) (lf 9002749773083725561864) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10537312389) (lf 3359103) (lf 10537312389) (lf 10537312389)) (node (lf 103915996881045) (lf 9371765730346996776988) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972254741) (lf 1130480481410842632) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856946257) (lf 1044912086343876620) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 121506572181645) (lf 819747502097350696) (lf 121506572181645) (lf 121506572181645)) (node (lf 516147) (lf 9371909846634584522782) (lf 516147) (lf 516147)) (node (lf 15101272277) (lf 11007123492) (lf 15101272277) (lf 15101272277)) (node (lf 208914994790460) (lf 140747555340310) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 13221798021) (lf 3260711) (lf 1153022670682914852) (lf 13221798021)) (node (lf 15637749927) (lf 1080987068958376032) (lf 15637749927) (lf 15637749927)) (node (lf 5704851525) (lf 7084369475098456277038) (lf 5704851525) (lf 5704851525)) (node (lf 1876069) (lf 138004279394384) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3473755) (lf 1071965570347958342) (lf 1171471)) (node (lf 8781505959233624260750) (lf 12885426192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663051) (lf 123157516910646) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 882780299124572168) (lf 7449976939) (lf 7449976939))) (node (node (lf 10256632915856606773254) (lf 131954482479120) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 65424633258007) (lf 9371954881531346681884) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307415701) (lf 1130537656016338952) (lf 119311307415701) (lf 119311307415701)) (node (lf 1990771) (lf 135249460641806) (lf 1990771) (lf 1990771))) (node (node (lf 999903581552459918) (lf 13087637548) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056347) (lf 7379508369780556333096) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 14496784472) (lf 1728715) (lf 1728715)) (node (lf 9445881521099197104318) (lf 127554489745446) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13355786375) (lf 3408183) (lf 891803991053746214) (lf 13355786375)) (node (lf 7181033515) (lf 1080949679992307728) (lf 7181033515) (lf 7181033515)) (node (lf 12027736542807803314182) (lf 9371900848231422787630) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15906676933) (lf 1130537662727225452) (lf 15906676933) (lf 15906676933))) (node (node (lf 9346855575561) (lf 3211625) (lf 1099008059235991632) (lf 9346855575561)) (node (lf 1466419) (lf 7084261378811794538524) (lf 1466419) (lf 1466419)) (node (lf 1495254455284170764) (lf 8855446067257749012544) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 132507057873069) (lf 8707836055084459556872) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118208171532423) (lf 954848888547205148) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968418967) (lf 94568603549726) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426780905495) (lf 140754333827084) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 135249863294996) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88255274414891845003001860) (lf 963869282075697204) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 8855446054063609479208) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 1130494776941264932) (lf 8523603999) (lf 8523603999)) (node (lf 3227907) (lf 118760409858116) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 127557845188696) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1144014369366499382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819292319) (lf 100067101294636) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942040) (lf 140754334040102) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 11342520453) (lf 3293509) (lf 9076689898154307928120) (lf 11342520453)) (node (lf 11611234445) (lf 1080956277062172688) (lf 11611234445) (lf 11611234445)) (node (lf 48933703852101) (lf 105565196386356) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 9127460872) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004465157) (lf 3277175) (lf 29139004465157) (lf 29139004465157)) (node (lf 93091568025198314593337364) (lf 8264925057125391384604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62127843385361) (lf 8855446079352376918102) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203907735727) (lf 17181016076) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 253979) (lf 864780749256523806) (lf 253979) (lf 253979)) (node (lf 12416639157) (lf 7896071241543333707806) (lf 12416639157) (lf 12416639157)) (node (lf 48934106603593) (lf 16845553686) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310323383) (lf 747680006884605974) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 135256305746036) (lf 2483200005)) (node (lf 31338833158153) (lf 14227767363) (lf 31338833158153) (lf 31338833158153)) (node (lf 17248559293) (lf 9371909854331165917228) (lf 17248559293) (lf 17248559293)) (node (lf 1876163) (lf 1130533261996294212) (lf 1876163) (lf 1876163))) (node (node (lf 24740957921293) (lf 3391829) (lf 1062957271447371844) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 900818886352863248) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107668906183) (lf 7896071254737473241142) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282160193960214593576) (lf 747672310303211528) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 14295408773) (lf 3506559) (lf 14295408773) (lf 14295408773)) (node (lf 9002857885867424759972) (lf 105563585773596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544182333624451366932) (lf 10402988040) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1657386792527921232) (lf 140746884251660) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 990895282651873420) (lf 963862685005930536) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11584834534455200006170) (lf 131951999451166) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778315) (lf 12348489755) (lf 778315) (lf 778315)) (node (lf 2089087) (lf 101166076067876) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1543577607) (lf 3457321) (lf 8560262117887677497380) (lf 1543577607)) (node (lf 15637749925) (lf 15033983072) (lf 15637749925) (lf 15637749925)) (node (lf 125908377215173) (lf 100067235512366) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 1130531064315183192) (lf 7047258149) (lf 7047258149))) (node (node (lf 25840603766799) (lf 3375457) (lf 8560262136579375169606) (lf 25840603766799)) (node (lf 12953444521) (lf 1144024264971190288) (lf 12953444521) (lf 12953444521)) (node (lf 1663115) (lf 139650191573046) (lf 1663115) (lf 1663115)) (node (lf 16040943787) (lf 9002893888271801679880) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671546515) (lf 1597456) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407855654) (lf 6346436652957855711262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206549) (lf 10403020812) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662547) (lf 1098956382189256718) (lf 16443662547) (lf 16443662547))) (node (node (lf 319523) (lf 954858784151683107) (lf 319523) (lf 319523)) (node (lf 4362575917) (lf 100066832859176) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 15838961772) (lf 1663131) (lf 1663131)) (node (lf 141304358772929) (lf 17181229094) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208417415) (lf 3211577) (lf 1062940778772955174) (lf 11208417415)) (node (lf 15772000427) (lf 774706000279355408) (lf 15772000427) (lf 15772000427)) (node (lf 13490512007) (lf 9371909855430677545006) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 140754334695542) (lf 15369543845) (lf 15369543845))) (node (node (lf 1224988445433233416) (lf 3342697) (lf 8707908156658962727000) (lf 1224988445433233416)) (node (lf 12282405043) (lf 8855148809891132719132) (lf 12282405043) (lf 12282405043)) (node (lf 14966907023) (lf 9372026958916594040896) (lf 14966907023) (lf 14966907023)) (node (lf 131957302050988) (lf 78074720927756) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 12416376981) (lf 1008913529384468508) (lf 12416376981) (lf 12416376981)) (node (lf 7010591510958326464662) (lf 7895990176750040891422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 1130512367651176462) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1103514964915290292) (lf 7969885233938512265236) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 125906229469349) (lf 12080930868) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 139649252048936) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1130512369127571492) (lf 15101321375) (lf 15101321375)) (node (lf 3326211) (lf 135253084520516) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 129755660517446) (lf 155655)) (node (lf 8412526040113757855906) (lf 864791194952532022) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228309039) (lf 7084360466799689891884) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 1130538757407031332) (lf 1826975) (lf 1826975))) (node (node (lf 22541129293831) (lf 3522875) (lf 8707908129171172032550) (lf 22541129293831)) (node (lf 1417261) (lf 900806791724777488) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 9372026949020989390894) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 78074452492296) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 3342703) (lf 9003074085033454960744) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 7895963154052764991516) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130856783528078) (lf 117661166649416) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856929839) (lf 91268860657676) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12416360585) (lf 10469531676) (lf 12416360585) (lf 12416360585)) (node (lf 9076653868811560468630) (lf 8264952079822667284510) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 16845537300) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975260727) (lf 8707908119275567382548) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1335435) (lf 3277077) (lf 17181638744) (lf 1335435)) (node (lf 8486322024707362447522) (lf 12885450816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 9371810785588483047582) (lf 9371810775139363586092) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140752589652184) (lf 1130522266074546232) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1006739467) (lf 3260743) (lf 1107986671322398776) (lf 1006739467)) (node (lf 15906218149) (lf 864785690750451728) (lf 15906218149) (lf 15906218149)) (node (lf 57729259970569) (lf 116560312827956) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 135249057988616) (lf 16577781927) (lf 16577781927))) (node (node (lf 10182981059645553156100) (lf 3375485) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 99517816152213) (lf 8264952078723155656732) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 139652339056726) (lf 14295916691) (lf 14295916691)) (node (lf 17114718439) (lf 882782498147827724) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269899) (lf 10603749406) (lf 1269899) (lf 1269899)) (node (lf 12953526453) (lf 109961766567966) (lf 12953526453) (lf 12953526453)) (node (lf 123709622509781) (lf 1130522263792844822) (lf 123709622509781) (lf 123709622509781)) (node (lf 1112522164304265398) (lf 1153022669743390742) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 7969741127546529169444) (lf 11074084997)) (node (lf 10920940896786378440740) (lf 14362632278) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 614467) (lf 9372026947921477763116) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1130522267014070342) (lf 1892515) (lf 1892515))) (node (node (lf 95118293049483) (lf 3490135) (lf 8707836088069808390212) (lf 95118293049483)) (node (lf 12819226791) (lf 900819985864507408) (lf 12819226791) (lf 12819226791)) (node (lf 128106595131529) (lf 9371846809433940754486) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 1153012773199069192) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117110136283269) (lf 89620801110032) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 9371900838335818137628) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 1130511267736879112) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194345) (lf 101164599672846) (lf 16175194345) (lf 16175194345))) (node (node (lf 10551960982613777399830) (lf 783720904101576748) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056381) (lf 8855211866882985787432) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 16845930564) (lf 1810635) (lf 1810635)) (node (lf 14093884494345342271550) (lf 129753378816036) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4764852231) (lf 3506477) (lf 9076897052742051069988) (lf 4764852231)) (node (lf 15637881001) (lf 17046986878) (lf 15637881001) (lf 15637881001)) (node (lf 954873085387358340) (lf 8855301942174068244526) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564517) (lf 1130533264412213352) (lf 7852564517) (lf 7852564517))) (node (node (lf 10671480971) (lf 3514795) (lf 1062968266563715152) (lf 10671480971)) (node (lf 16174817453) (lf 15033171984) (lf 16174817453) (lf 16174817453)) (node (lf 5436383245) (lf 7896161332227578953792) (lf 5436383245) (lf 5436383245)) (node (lf 7315742765) (lf 972852292208951304) (lf 7315742765) (lf 7315742765))) (node (node (lf 14429708439) (lf 774704902311346204) (lf 14429708439) (lf 14429708439)) (node (lf 101717107957927) (lf 8264898036627138740254) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 1130512367516958732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 90169885884436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1400995) (lf 11677491246) (lf 1400995) (lf 1400995)) (node (lf 499765) (lf 105564391079976) (lf 499765) (lf 499765)) (node (lf 123160135106716) (lf 16375832692) (lf 123160135106716) (lf 123160135106716)) (node (lf 1157564758318907584) (lf 129754720993336) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 548883) (lf 3293449) (lf 14496235600) (lf 548883)) (node (lf 1368103) (lf 1008906383028650038) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 98967589650476) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457315920) (lf 137999850012710) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9740205138888510980100) (lf 3440961) (lf 7305793459875714990136) (lf 9740205138888510980100)) (node (lf 11068316684945203691532) (lf 10603446288) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 40136939708425) (lf 8264961099116549947444) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 7305586267904576503816) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 6641602571436743295004) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965257) (lf 9372026963314640552008) (lf 7583965257) (lf 7583965257)) (node (lf 13503584177088541573222) (lf 9395896332) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 101165137297544) (lf 774708756708950046) (lf 101165137297544) (lf 101165137297544)) (node (lf 35737953558569) (lf 7084369466302363254814) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191327264458147414166) (lf 137998642053140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13798732086116386390102) (lf 118757322850326) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1089541) (lf 3375389) (lf 17181769832) (lf 1089541)) (node (lf 1384489) (lf 963880277192015939) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702584) (lf 7896161321232462676012) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942183) (lf 1130537659237564472) (lf 942183) (lf 942183))) (node (node (lf 11476787339) (lf 3408201) (lf 8707908139066776682552) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 1144008871808172048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745161) (lf 9371909858729212428340) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731139051561) (lf 7969732104954111623176) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 99516339626131) (lf 3473789) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859493557) (lf 7379517370382741323804) (lf 134702859493557) (lf 134702859493557)) (node (lf 8929188018558074372242) (lf 139654083887216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372026984762366017710) (lf 7969885229540465754124) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1279055281468424212) (lf 774711505823563816) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 516157) (lf 8265105202209998159902) (lf 516157) (lf 516157)) (node (lf 15101272279) (lf 1130537656955863062) (lf 15101272279) (lf 15101272279)) (node (lf 2056435) (lf 972859988790345750) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221601413) (lf 3162407) (lf 1153012775078117412) (lf 13221601413)) (node (lf 128104447402149) (lf 1144031966183538774) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663171) (lf 8264952088618760306734) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1130537660177088582) (lf 1990851) (lf 1990851))) (node (node (lf 94567463469188) (lf 3359067) (lf 972886377069412422) (lf 94567463469188)) (node (lf 96218744414351) (lf 954868679756480528) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262138234951729288) (lf 117659958689846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1049465172316979368) (lf 8707691939896383438856) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 47830836371475) (lf 116553870237712) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424767508503) (lf 9371909845535072895004) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007239381) (lf 1130531058946473992) (lf 134705007239381) (lf 134705007239381)) (node (lf 17248952557) (lf 127552879132686) (lf 17248952557) (lf 17248952557))) (node (node (lf 855771350710796430) (lf 11543085091) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466539) (lf 8264925063722461151272) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 1269840) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106334) (lf 101166210285606) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9597689991) (lf 3391797) (lf 1153022670817132582) (lf 9597689991)) (node (lf 1400875) (lf 756690501989793808) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 109962840309806) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 140754334580840) (lf 15638241477) (lf 15638241477))) (node (node (lf 11745222791) (lf 3309923) (lf 1062977062656868432) (lf 11745222791)) (node (lf 131954281660588) (lf 6198817663272125448220) (lf 131954281660588) (lf 131954281660588)) (node (lf 1495239061718728716) (lf 8855401031261475225664) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 7584194605) (lf 1107960283043332104) (lf 7584194605) (lf 7584194605))) (node (node (lf 100615985488019) (lf 864776894858919964) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 7895981169550786134046) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 1130533258238197772) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852433461) (lf 118757188632596) (lf 7852433461) (lf 7852433461))) (node (node (lf 55528894308389) (lf 864790095440904244) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953559221) (lf 116559507521576) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 16846340214) (lf 6510338079) (lf 6510338079)) (node (lf 3187075) (lf 17181376568) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 16375513168) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 12215148598) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575583) (lf 7822239236948668891180) (lf 12953575583) (lf 12953575583)) (node (lf 193520556769360) (lf 1130534359494672422) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 9740205152083120300036) (lf 3547567) (lf 891813886658396216) (lf 9740205152083120300036)) (node (lf 90673421238057828838834188) (lf 819747494782369808) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745223) (lf 7896071253637961613364) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 101164197019656) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 3162487) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 7084333436405832597532) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583965201) (lf 123159530176596) (lf 7583965201) (lf 7583965201)) (node (lf 16175194347) (lf 130851279847436) (lf 16175194347) (lf 16175194347))) (node (node (lf 118759605059720) (lf 810734798842003486) (lf 118759605059720) (lf 118759605059720)) (node (lf 1405158271937314856) (lf 9371765731446508404766) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 9076798001593970114710) (lf 1130534358286712852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421687) (lf 135249997512726) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 134156391448686) (lf 4630585349)) (node (lf 31338833174537) (lf 1144024264971190339) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953575609) (lf 8265105209906579554348) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 138001863278660) (lf 1892581) (lf 1892581))) (node (node (lf 15944059559947) (lf 3457357) (lf 9002902928456405270596) (lf 15944059559947)) (node (lf 61026049777679) (lf 11677319184) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125765) (lf 9372026952319524274228) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807456308923179341512744) (lf 1153011673687425032) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12147990677) (lf 3383707) (lf 12147990677) (lf 12147990677)) (node (lf 134702859460757) (lf 7896071240443822080028) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327403610133) (lf 1130481580922486792) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129856913489) (lf 1062926485121794060) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 846763051944411276) (lf 864783498371137576) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516139) (lf 8855446048566051340318) (lf 516139) (lf 516139)) (node (lf 14564368585) (lf 16845668388) (lf 14564368585) (lf 14564368585)) (node (lf 25502318652) (lf 8560262110191096102934) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 7231862348606289805445) (lf 3309863) (lf 7305793448880598712356) (lf 7231862348606289805445)) (node (lf 128105521160359) (lf 15033172003) (lf 128105521160359) (lf 128105521160359)) (node (lf 6778691653) (lf 7379517380278345973806) (lf 6778691653) (lf 6778691653)) (node (lf 7315726437) (lf 138004547862608) (lf 7315726437) (lf 7315726437))) (node (node (lf 17043571204107) (lf 3490139) (lf 1098987168514834502) (lf 17043571204107)) (node (lf 11745468585) (lf 1144019866924613648) (lf 11745468585) (lf 11745468585)) (node (lf 876619) (lf 9371954895824997842998) (lf 876619) (lf 876619)) (node (lf 7315742763) (lf 7969876220142187741192) (lf 7315742763) (lf 7315742763))) (node (node (lf 10256777044239291965458) (lf 286736) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 65425170161703) (lf 131951865233436) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704738771093) (lf 1130538755527983112) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913395) (lf 17181032462) (lf 7986913395) (lf 7986913395))) (node (node (lf 8191210140077751713934) (lf 1144008871808360492) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9224227824150015983770) (lf 98967321215016) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 16846094424) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 129753513033766) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 7969885243834116915238) (lf 10134610055)) (node (lf 90068884478223274941366282) (lf 10469212176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821732469624815622) (lf 8265105211006091182126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 1130537662861443182) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361898509) (lf 3228009) (lf 140753326932048) (lf 44531361898509)) (node (lf 3691421747) (lf 7379409283991684235292) (lf 3691421747) (lf 3691421747)) (node (lf 16040681671) (lf 123158187999296) (lf 16040681671) (lf 16040681671)) (node (lf 132507057823917) (lf 8707908112678497615880) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782210711) (lf 963856087935901724) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 9371720695450234617886) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 10403037198) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 134706416615636) (lf 17181081620) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88255274414894044026257412) (lf 1008905279020367907) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 123156577386536) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 1130504672546062372) (lf 15101321431) (lf 15101321431)) (node (lf 3260675) (lf 127556503011396) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 129756868477016) (lf 1204359)) (node (lf 100617059377319) (lf 900825483422752832) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325175) (lf 7822284272944942678060) (lf 17114325175) (lf 17114325175)) (node (lf 123709958095064) (lf 1130511270958104632) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 13490004101) (lf 3342661) (lf 972878680488017976) (lf 13490004101)) (node (lf 15906218155) (lf 11274616848) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874309) (lf 9371810779537410097204) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 118756383326216) (lf 16577847527) (lf 16577847527))) (node (node (lf 46732801187861) (lf 3342711) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025196665124454420) (lf 95667980976156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62128917192721) (lf 123159664394326) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 7231871351402665394188) (lf 16175194287) (lf 16175194287))) (node (node (lf 221203) (lf 900806791725080606) (lf 221203) (lf 221203)) (node (lf 106115288719529) (lf 8265006123018195828766) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287348809) (lf 1130494776001740822) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310192311) (lf 7305739397988488773654) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4630683653) (lf 3473695) (lf 17181868148) (lf 4630683653)) (node (lf 57728185999397) (lf 14228676692) (lf 57728185999397) (lf 57728185999397)) (node (lf 17248559289) (lf 8855446056262632734764) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 1130534361507938372) (lf 1876131) (lf 1876131))) (node (node (lf 1946296333) (lf 3424597) (lf 1098986069003206724) (lf 1946296333)) (node (lf 11142328850567594819598) (lf 1080962874132037648) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119310502125705) (lf 105565330604086) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789404873) (lf 7969741112153366380552) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14295670933) (lf 3539327) (lf 14295670933) (lf 14295670933)) (node (lf 9002857885867424759956) (lf 9371810766343270563868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308436063486623764) (lf 16845438984) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507192107241) (lf 8560262104693537964044) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8117414155484147122316) (lf 1008913530189774888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564861) (lf 9372026940224896368670) (lf 1564861) (lf 1564861)) (node (lf 778267) (lf 12349300792) (lf 778267) (lf 778267)) (node (lf 69826975227967) (lf 108862657576996) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 8781623046772594769956) (lf 2617319431)) (node (lf 101716168319113) (lf 16107462768) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111478853765) (lf 9371765740242601426990) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 1130533263338471512) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603750411) (lf 3408225) (lf 8707836089169320017990) (lf 25840603750411)) (node (lf 16174669993) (lf 1080980466318344208) (lf 16174669993) (lf 16174669993)) (node (lf 15772246155) (lf 7822320312737077985344) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 891787498379329544) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159251) (lf 139646432993296) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 6420223629252828135454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 16845471756) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 140747018469390) (lf 16443662515) (lf 16443662515))) (node (node (lf 352291) (lf 1008901984982138926) (lf 352291) (lf 352291)) (node (lf 4362575901) (lf 9371765736944066543656) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 16846258284) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303419248833) (lf 108863999754296) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 1098969576328790054) (lf 13355901063)) (node (lf 11745452171) (lf 783713199668314128) (lf 11745452171) (lf 11745452171)) (node (lf 118210990497927) (lf 8855446057362144362542) (lf 118210990497927) (lf 118210990497927)) (node (lf 9003074085041038983332) (lf 76974940848136) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10035389073414974177288) (lf 3162479) (lf 9003056061838852423768) (lf 10035389073414974177288)) (node (lf 12148170899) (lf 86871887822876) (lf 12148170899) (lf 12148170899)) (node (lf 16040648847) (lf 139650862661696) (lf 16040648847) (lf 16040648847)) (node (lf 130307833233580) (lf 81373255860236) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 14563860629) (lf 1080949679992365084) (lf 14563860629) (lf 14563860629)) (node (lf 9076653869361651925158) (lf 8264925058224903012382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 137998239399950) (lf 119311441748167) (lf 119311441748167)) (node (lf 1103514964915290292) (lf 1062930883168305172) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99517413499013) (lf 12080144436) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 7822203208151649861676) (lf 4362592311) (lf 4362592311)) (node (lf 1827031) (lf 1130522264732368932) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 17181474884) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p36857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f9293ac24104863ef2939cea11d2e08fc74947918d0a19643ab86b311e6248c48b8790a4e340fc7e683191eed49be0f1804d040949b620185ef23bd1e062f0877b8b66187a380c7810c761dea37ec7010c721bf2935c0c123ca1bcc14a9269925e21964878864a4cf142428080b101e5499634386b8a4c719f4106454b8a96177a930c0a90195497e3ad8778a4bb1d6c33c8778a4b7039c016422d883a10841165259889619f4106814508d9495e20d837ca4ab18dc929c6390e5d494644488fc8db719d436d524f8d1201b435c87ef8fde23ca0f9c1db00760a340f9524d815203ca925c5ff0bbd492605480cea48f1eb43f247a9a2ee0f5c3b183068f4b1e9432187a88223068c08885dea48b0794921c6a7045948fe2e1923ea48317e430f923f8b8e1402313c44b0bc211b20e9c60703a5189631385c30c49221e1de8897110d24ee1af893b10ef248443b523d8d3e1f243d1523b889619e423685e50abe10d20eac42103a948e63d187a106f6163a0dec1a1037948de2fe861ea46b02a406652338a4a1d9a918c1e704f600b2917c7c90e5d48460309210a45b0d3410e522b90161fbe3f788a108e948a60108652a44f1a5423ac44508e94896222806d08ed488e4248911920a2442910c2fd07ad487e0c58342a43b087490dd149101548662fc8502a42f01bc8f74847908e4856492880ca42745244795211888a11d4048920f9142248c405520d895a124c6a4520b8a76482649688bf924222fa903c72d01e6140a902c44b098a480e024846aa403194c3d787610bbd47fe30587eaa3fb1a5c3654929880210b2400c9291002237c3094f01807601047804471888a11c28fdc923114147e60ed81f2a3ef0f9c3da475d8f5e1d728fac29f07ad47ce2fc861e8ebb1d742ef51f18626197401e81f490f7196c25186b8909f0e54427892310f547be13c80af01e547b60b3860303ad034e30484250fa90346068801501a547ae28a8100a29f10748a751dfa3be184a8f4c7ad0c021e7c3e951e7880247028f2c3eb0de61ee28f1c3e10bd6478630a91df8862477647288e71125476e0d181d2a3af17ec8eb51d98dd644e28ebc7ad0fba475620c87d4835f066c3098537035d474e26d87b10c0a1c843ea83cb0dbd097e0f180470cf60ccc12f820a8fe7014c23347f180221fcc3f851d18c2a473e3e291cda25a23728d0c4230fad21363378464811307941b582570455002603080fb00124002043c65d03e5002607d805d1f1a03ec030805b00123d2c8d09014801303ec043808900be016c02c800900023d2c7e882c903ca1aa48e4919b045240441b582490d063f847e0865d109a1ae47f988f50fe6211c0fa830906260c547b690170abe19e43c045598b0612122a4c5490ab2177a8e5c69d045547260f2869d04aa08a2167c0af059e03ca8e3c6a50eb60dbc3d351c5860a0f5a8e1c2fd06fd47061f0843090fb46dc43e518f8342463a8dfd11901822c4a3ebc7ad0fad21fe482887ea37b19d42324913a37a1ae2412c925104923fe49188fe8ff71fec48951bda36e23d28ddc67d00aa11a28dcc8db1139232e46591b7924a211a8dac75b0f4d46ce08683d6909b1a0c32d800900021ae406088fd03e61ffe3ff884c8167069c05951b1858e0b041eb518f8bbe0f1c0df4839a31e20e2404c8430c2a202447451af804a05e28d2d1a5107146b63d6822d0d461a9c3eb51ab8d4e08aa8d4c1e50459449e2f19126a34f0fe40dd51a5926e2372098c143026200b28d1c12d027a00b20ddc5e50375468627f9000a33f464430a41d58c0e068c07881d4a33b1eb4302872d0fa9466e0f286a9045946360d0918c904f241441351998eb61dda8cbc92511314656354822a918324dc46051939062237a431c92b10c5464689a88dea31f24dc49348c78d8e134a462c8e7118d200e40188c4a31b0fcc0de518b913a236c42547d18f5a1f428c4c899124a23d236dc6db0df52436486873aa30f21c4490892ca30b1a6436451838cda1de432186c88da718dc3d146d18da218dc3695181906a24c249ac69f0f45243649a893712112016402890ca2ff0fa48b3517da25a249a8bdc38722f30f3c16a517783ce07a41eb517581aa0b528b9c1910646065a8aac3ff22a945c6402881b020145be4468831925620c240ed15f0859201e403881ca2db03ac0ea41118222074a437c92b10dd45ae22784510bbd15ee290857aa26f44dc39e51698dda0a528b3c6ed0f71459617e916384f20fd41eb5161833606ba8afd135111945761fb915b826e10d28acc1f905e1455e20083ff18ad455617b835ea2a70e8c0cb5151827e06628a7c1a302ca074a8a6c67908d5452e42291499246213a8a3c93f228b10b444ac809112921ae487886aa2870af44848869926e21a28a0c10b005944fe0d181d4a27b148c2b2513b83f609b289cc73b0f7244de4859135925624a2899c19d080610c40e49131911644be49b8838908324f44738840a25b24dc49a512b886244a649a89371115449e1fc81bca24b1004891c3df2243066c21880bd112606c441ac8071069447e0cd80bd03624476080911b906224ac40c5119818a02fc55641bb834204e40dd51178c9219040d181d302ce05943d34435834206ea219c435075e10ca88ac19b07be06ba889c19d0bde100c0e3511181460662887c4db0a01) (ReplayFast.packedGroup 6 0x1fb400847f98ff200423fec7fd00214ab633992aca6c3192437d530d83424c32978c06725e14d7e2f19236a503169c94052cf80da4b3a1c2c44d07094bbe24c92ee845b0794116526383c6498a919c7af246507ce33181f2a4f31eb493c522780da489a780c03d1e0147b60d191eca3e308fc8f847f388961fca8eac7ad23a946f622591bc909b112c42642cf80f20b3a893c1a1224d04560d281148ecf1ebc3b3428583ce0a123e7c7ad0f9d1f4e3d687d28fab1eb43ea422983ca08a2113c1e5044d06de0d081b6837306840dc41bf834206fa106c1e30419082e0f1820a840f078c103420983c60822112c1e50449119e225846688db112c23646df8f621b7a242c44d09090c1e0f483068a5f1144297420583c608120e8c1a303a1075e0d181d6839f068c0e7535d87da1eda234c44b08d111962258464a35701f48d552878c0a4a1a48cc6a51231022603e8088a5e701e497951e9883e47a2069c7ad01a5466e040919aa377112c8dd53378d124cda9adc3cf07960dfa99dc15d00594cde251933aa38f162c8e3421d8d12077499b821ca6b301cc0f28253059208a29abc4dd0bbd4d562e38506a6a70124226867908d14d4608b8192a69f1ccc35952a1807e4a829a6c685266e4a729a5c4bf089a160c1c253498b864d1e2e38502a68b19d498251658836459242cc88910b14c1e11c9306a61f1714987436786ce0f5a9a1c0f305d6493417880af26831d3c15753298d3e4ca299fd2130d6d4cf634387eea67700fc43d918925414a2611c9288a67308e404b9337a4261ae28d5c1e506f646aa957d2af0d6d4cd62ea8596a66707941b686a7044d08ae0f2822b04520d9c8d852db83ca4b6a45ec92b11794a86221865b254146561289194a51b017c35c928d26494c868b7842aa56f1114990455ba56e1e822a5c55b0a954cc60ee82b70435116e221845aa65f196435c532d83ba0872983c1dd0d124c1a995c2cb248548ae343922aa6531f243d0532781ea0242921c07d03ca0dec921519583ca4652992c03301254c8e074802ca64315c423b519586d6465298fc65924c94b6e35392daa4a3204492886b6a51b494440852878e5a46828e8c8990125249603f928c8a8f151c2ef491f89fa177a48cc44d00fe162c24248eb8e2618d4480892511d5241e03492868d9b09a4366471583ba1a3c15b86d5043a241c38a482d8bda4742006c68b0daa1e4c48c891f124a2224475882d0c6a00340ac46cd8e8e1b32284c3172635141628285cf0a114c7633285390ee14c6e11b891b869a213c04b49039236240a483c8591112241a965c66f25954c6604b8757122b21643b8888912294c5e3ec93158bf6188a965c5552595220649b88810779480e34d9202a6270fd41a153118bf21872452c8a525e123260478811111222ac239c44508e522861a592ce8b47228449188c90b454b1e03692c7259d472e0f291948ad707948e545678ace17142b5530380da4c0a987c5c30b194b1e963885888d7112c23548a581c2204c452530d8bca06e2985c6990d954c262ea85cf0b194b8626392e09053248c41451afa35e03ca983c34b04394c16225804f08d14c0e34892bb012d4c0603092c9a592024a04bc1dd012d4bfe3b187a2a5fb1d8c1eb52fb8cde132a97cc66f0d954bde2b687a483a7074c92652f5820e0562946c69b089a12f494652f38592472296ec44506b24a6c96792bba57622a2901c66f25b920ae4158905240515662268699097a1562978c68d08e94bbe0308690a5db18143eb52eb84aa4ba63a686ca86f30dcc1bc83d6a5cf12e436652e5924a23ac31a489d83ca08aa3fdc7fb1139245e4918916a5c71a6c25c92e18cde1b3a96fc6d50e1d48b6964808e8d27077402f80978d2648b204ac0950002025a96ec4b90d914b6e1b6822aa5b3110c01b845aa597112c96552d7906220ea90ac28107ad226690a8898a5ab00dc954455d8aba1dda969c1dd0d260d6410e52cb80a64b2a968c69d04aa1d4436552cf83ba1a5410e40898d3a0222966c8df0c214b2e261846aa43b07741a5921d01294b2640892c7911222ac9134691888a1a442b78476a58b0b2c8e452c3884a18248ed52c191f61ae247ec8fd10b14a261a58317109e4a2295fc013004619e42a9846aa57b1a241a5928924264aca154c2a9053a0f5a95dc8db10ad4ae634f87c9247a4ade324872ea56b0aac06752b38cae1ae2958c6b9255f47ec47952ad8df64aae3248776a553110c332853308b5480e22288a708e5165622684bb2405164e2c985cd0b294a9e2d592a58a461642951c75b0cf2194a950c53508b5481633c855324094536225914ca53f01740ac800301254a761ac928891fb222447e86b4a5371a442ba8476a5334994030929791f6024c407c8db101d0e16352807509090e0e1c183c907094a560219248a52719b436751f183b647c2948c77706021c02944c1dd25114a3e0ee834d0472087490986ba90a7214c409c91b10254a362c28484a517194432182c900f208a2944c68900d20872943c1dd020e0d2c10e815910aa0d16482882a86830d141e08340a50b06742f684110f8621040e352838bfe11e42c652818bc217dc30f51958102465293fc1670c06164293ec1390bca159293dc5f90c4549e6302871b0f9d4676211919ca4ef0f841f58c06a4e749cc93a8fc5047a)) (q (ReplayFast.packedGroup 6 0x3740e491eb1d1f206c41f4e8d9f363a3c036806b1d193a3e7cd8ebb00d23a3a7cdc05d00be01847cd546180be126434a8093241e11daa2fc67128bb011c104537989824de2973c66f25cd516ea0f831510f9462e020941f23164aa20dac04b029206840da85dea8b301dc8a05457821a0c1a169c07905a5515632e8035101a202c8db9149010e07d49e983e304e20ef2004c093001202521dec68900be4f4c99682f7080e0af443583bca8a700dc8e8d1d125514e6629c9398a53301e494c53b38ce24ecaa28c6890d71513e344887aa89b0d2c1c9544b9102218414a47f1809a08220aac80b1052452440681dd280e0d2c0838631042e1fc40aa544988720f5aa17c67d285d511e42381f4a84b0144a12544590fe0e529f7c67d00aa4fbaa21c0510cf60ce41055441918615daa1fc04f08cd4e5e25b9396a87b00cc88f543b8cfa01542365439850a0f5a36ec6dd050950de01b8092a86b1cc435d53278062016c99354338b0a12dc91c543184b20ccc105542f80aa11aaa16c0310d0603ec928c73724a202422c0c5810afe177a9ecd3d903e94b0640792c0a8570adc9e9492b9256032aa14c5550fe511d63418474a84f01549f8537d80a64df2441c8b711054fc612793f0a81f19bca07491f89f2247aa12c2610ce2508e198820aa83f0c54a0f54218cda1b22a0fc66703e95076346803101f64842a0dc2fd070121f643e8394a7b34f640925419a746202aa0bc66f09861b3aa0ac69b097b12f4367541380fa4fc2115d411045618dc105820906420a6c8d883d706d20892a08c2a306560812a07c4b908d150363548228a8170a6c1eb52f180b64bc4907808ea81300fc18981f4a80f01a41a5932ca80b22fc44253f7808212349fb81f4a8070bf420d8380a803170c2c853ff8c6e08229fec67109821a6c36753fb82c204529fcc67104114fde8db88f524c9492e291924aa7eb173430f53f3808219a49f983130fff227c3ff81f4a7e714d422d53858d2e4e129f8c69d0ce24fbe44e82290416459410453ed8cfa082a9f5c67d04114fa69c08504a6db4db40ac53e7854a08229f2d2b70ae2168a9f1c68912254f860238204a7bf1a249eed1f10cba244a9edc60723b54f664138848a7af012426380a4a7ab197435c53d38d1208ec10d53d180be08ec99253cf95ca2b9c2cd8ae085a70b4c35191a8a5330b4c94c53cd805a05bc07945518a5a1d8c08a45478aa2151a0aac10702a94ade03592b6a797184c41088dea7930bf419d53c78d4e08a29e2c2810ca54f0e08a802ca5a319b496853c18abe11b29dfc6410df102ae36e80ab05094ef60af802ca777138443653b9882e49629dbc5e123e54ed634b866b0e7e1b2a9d9c74723f94ec633586caa75f144c57553ad883e0f5a9d5c2ab0e860bb29d4c43f0e920bc29d3c6570e721aca983c069260d4d3632d934ca74b17842b152afa74a1aea23ac4750e6e4aba9d2c8f3274747ec91352b18d0e11d432d92b0a743182489f539f8cae1ce435b539d8cb608729cdc13302294e66332845aa72f155423547f5877e0e1a070c7f501c14e562e78622a72701cc12980a4a7230fcc21a538f882e073a9c6c41d039d4e2e2839389815a03329c3c2ff02294e163a286c890270c0c08a47f590261fd29c1c5cf0c3d4e06129807325354dfe42185c08d7b11a423386790ac91aee35e86290d754df62af914ca6d3012403a9368a6f71d44368537980ea48729bbc6970a094dd602493738cde11a29b8c60903ad1b3636685049bf737ec6fe85dea6df05549b6c345002145ee20d917aa6d7181c0e85369890a18dc234536789ba141a9b2c65b0d6d4d8e3508484a6a74aec96752bda57a489a9a3c67508d14ce63b38652a63f17342ea8502a637137401652eb8bfa44fa96ec5e30371214e070885304354af6455885904354a8e3a286d0a54347cc2fc9354a5370b2c94cc6a304514a3e3038425227d49ae4138010a4b3181c89f52398d52121290ec69b09091fc606f87f0a35b47cc2fc9346a2db1a9c91c516989764d4a115c25104551c560328714a2ab1a24947511f89364a6249bc237243924ae0f1925892470fa488f49218d124ce22adc69f0ab5247602f931a921f08e495e490587d649aa478c1e5235923be1f5916891db125c98f46cd8d2e1b32284c05f0a11239e33592ea91cb112c95148db80da4b7246cc4452535228603688a0810f076c04341c3833a070a0e4c19d039107c60ed81f083ef076c0fb41f583b607d20d8c19b036106ae0cd81aa835b066c0d648d7871645520e5c19d0395071e0ce81c6838b06740e2421783ba085a23bc44508ed086e0ee821a8433077410c48d5884245b244bc4a32541210e44b8842906f225c41b481f912e207a42fc8e710bd22e647388e49113239c45c47fd91121ff2408c88910211fe646d87f8919b236c46648a991b622a240ac8db102922de48788b690bb243c42e481b921e206a438c92110e1208649588208fef24ac3fb48b3925622ca436c93710d9042649b810890e724dc43942fb920a0bea469c90512391fb649187ec8c6b23c431a48d191de18d2467c8ed0c69170646c85c0910b234c2e0488391aa1702436c8cf0b81217e46b85c0904323442e043bd910a0ef23fbc88307790bee43682fa84ef217c13b410990420422008c7f700211fd63fa80108fdb) (q (ReplayFast.packedGroup 6 0x20c489a9161294a4d72afbc3ed22c157d610f9256a90b17c4a4255f38bf6107c3e955f18bea44bc89681c7069e1f0aaf7c42101e2075aa5dc3f9297557b63f5919cabd717240df55e98bd6184a9c6c1772719579e1c78432abcb07247478102abc7141c2e3861cabc30fdc0dd4125814e00e409255df8bfa1f7c31155dd8c26576e8e687c28af7166c2bd55d98c1210943e955d782ca10741be55d58e36034aae9c517020157460808817103244bc459948b03915736ae68506ab9f02fc0d855cda49a01ec28055cb8832338a72dd2471cb54dc6212937086930d2415c55c9808e096ca7d4363806e196c88f436186c60ed41b055c7806a197488f53d380be4f4a9e0c05327814d3e32b934eaaeb01acaba55c589824dd29cec23927394aee95b92bb280d570e18c81f4ab8301b423a55bf84b20cfa99fd33f043556f61a5821cab7701dc0bc55b984ce4c2aadbcdc51baa122c6e552bd80da4af23ffd39906321ffaadac0410cd247e2914c02324514af634a92bca81319a4a044159908a20a40ac519fa33e1ee2156c04d055956ce21f87e29b6b36d41198db8ab5f0154a7d531d80f256ba3fdc7fb263936fe6df82431bb156c60b68192ab5f069c0d182c901e50ab633b82ad0411239e34e88e6a5c31a6497055adab5a36d2ac8c1a5034e5642ad6cdb9046a3762a7dc2a729f550c633d9430a7b3199c18c93d8938f0d2ca2d496992d202f44e355ab908e47c23bec5530ef956a62ee85d3034e068c07982cd0a01569e119809086d70dac11255a5a862082c198856490a70adc3478852ab4717d40e455a1834e068c03780f2ab3b373cace8ddd09d23572acfc65704761adaacec74f1be1566e1ef926cab330fb43dc5597a26210baa06c08128195656256865d048250b2a0ec8651121446688c8a76a4d71254a0e4125a4d60492ac9c57128c1564631e863f0059563e2268500ab1b1a74365558b86121c02a9dc0512a75562634286b8ab0f0184ac2c23d0125560e11b8092ab03190437f557f8e661ad2abec5ef2aad55ee2b6834700ba4bd2abcc583070138d6226850a9ad3100c2174d659ad213a42728d649ad335a42758e34aaef1a1c90855758ade168c34853ef8d5202049f75573818a06c2ab8c5a115b555be228844d0b1d55b6217888f90ee223a0bac17102ea00b2ab5c5230b52158aa9dc3392a7555a620e860302ee476aab3c6430c6e1df2ab2c41d02ca073a0e8c60302ce0742ab1c60302ce476aab0d54d2326184aaafd54d2abb464c30a555b8c2e040440fc81f11d155660458104aaaf072414cd1a50c250a4e14c83b1052555562d5952eaaa744b489784112a06072438180d50a154cd62ff93350a15554629185ff08f216a4941858f2a9f1e0c0a59284aa9b0fa405e81b0aa9717b42f78ba4aa9342ec774848f21a1551e2c08502aa8b4a4419d55438c0a1f4aaa0c137068154fe1ee94e8aa7b3acc830823b209554ee33d820caa7317fc241850aa61b04e498654fd87ee53f2a9bc07b090954d6a4a91e4aa671f64a93c71d2a4d5326a6487b8aa0b1e7ca82553199460e2c662552f8272158aa96c16b032d54ae44a85c0aa53107c3d3552788461f52a92c5e322b9548e89487c2aa43045c96e551f81aa4a82a8ec4190fba5432a8dc7df0c49546643482b8aa2f1a9c1135515816a06daa89c271120954462958114aa1f011405247c78bea10443c687c6aa1b0fbc1d38440aa1701e4112550984e21bbc0628294aa0f246491c837ea9c7538c496550582da0e02a81c4110bea1f12a80c5fb0c4153fe26e80b2a9fb04dc0db54fb8cee0822a52c117294951f61f4947d0ede20dc49994e6a9f3178c8f954f784e2512aa79c5e329e5515e3b19456a9eb0fbc22047c782a61f1c42081caa9e71f7498a48619102218414854f18cee081aa77c3ef1f3553b62f1927aa8f31784a3c54eb90d20af2a74c2710529539e37987baa9cb1dbc18e54e3917e14fa110c22124ad53863fc88d0a9bf1bdc37a8652a9bb10143e1549387ce1dbc3db490b921a1cec2de94931215536e38491d8a9b307ac37082aea9af0e4421654d583f20ceaa69c7090f89534617e833ea99f189430f85fb0fc553368af87b6a99719d423554c990be24c2a63c81d0f6d531621694c3a2be1ee2a60d47509d952ee2f194baa97f1f6431254bd8dd613b2a5dd127086a012c063812900590c761f3831d0f6d52e643b883ca96f19e423454b5844e466c3938504a9671a8c11354b18a4e0452a57c677041552b609b833ea95707e419e54a98a46163aa53c4810ca552963b4833ea94708441ae54a18b5e47caa4fc13f067d52762da91f2a9371c244865499890605ac2c954978a2e476243cc86b10f152462f19490a92b24c445c860e921b24343e25493916613c2a48c7df24f5523e2fe914ea91b10443e188410391461e3c68d22863b461c18e41ab816a06aaa45c5bd09e152260a284348a8b15142ef54878bc64e42a42c78d0f85520e2e68560a9030bdc44054798bee51e2441c88309d951fea3b84eea8fb0f8c062947b823e06aaa3cc5a70c4151de45b8832a8eb222449854738cf6081aa38c92f116e13c2a37c053268d51b60288204a8d710440e587c328d3052c3c18380a8cf19c410354658bc64632a31c207040a18dc0098228a3d7178c0de4f9b88260e842204ebb8182) (ReplayFast.packedGroup 6 0x52ac1eb833b03f2080415081bf0bca1ddc321879706fe0e04b5cc07d04515ade304914eaa3310048f382712a32222ab5ac1a70bba1404283847d01e55ace64096b1988244945a956af8eee0cfaa75c27129d65532b56c12f028200b2b55d6a72d015aa6b318500ad4f0b6cb2b56a58b8606fa890cc4107c233545a983ff22415a8e8b78430ad430594af7569fa26210c2b4ed35d16a55a6e1a093eb0acd5a3689881c8ad035a04b4656998802100c5bf569788625a5644691352c3d5a4e1a09691822e45845a9568f82ea476ab46cd2907c2587c499889523ce3202b45c0dd176d5a2609b8b52a487490c478968780f24dc29d0c8f100f24e82b42c26f07ad5a0e8ac8340ad0357b4696567f9a523104b0d8b52acfb0f3c1e1833c81cb0394016567b825600b271ac44f1c6959e618087668ff71fec01f5677867a0cfcb3ac051041159ceb128c3e9427108cb1c827901e257bc16b91ab05a926fe1f08a55142626fcb0f915f2bcd59c626d86deacdf587c5db566d85fe00b2b35ca13071e26fa0f8c1f119ed53aea75882eaccf0ae41a881c2ac670f84b3348078f3a58ca191c807112507c66968cb303e20c8cb2b56698baa1402b33d1d30856596e44688632cb5599635287a6acc71eb48d085df0d4a1d842c487a6a78b108c3d6879d0f2e4f12b30d0111f8208d47e84f4f9e8a3d0c11a8f4eacbf013c2695653886a594c0de53c5a2ee4f141eb565d88060ffc5c9565b990231041389616acb301349fc51d38802474ab2bd6251881595603c889caca7012c0675651837a10d40259248ac6345bc219533982fa0d0a191c32319ed1d0e1088f4486470fd41c483e106461b8437b8743054e1d3c3a680d30c0a49e43ea83c907fa107c21596310a0a11e423d91b50686062c99c5631911a44d41f080d52c9a4ce41a187690f754ce60c3813f027611b426951d387fe316a8e3c30107ad0c8e38d91c706460f841c486050ea21f541fe842b111644bc20f82db24f21afc36091af0a0a11e4b249642a35f18143ea841f07fa0f2c8e9958f07ea03548d782af2b9a02a492685c70026456c06651af83c6194c3ca964286470e2438d875308662234418888b225e471c302958f05ca0b6c1fa832307920f2c1fe87cd083e46bc28385050baa171c26d847908f64ce415780b52732456c5a48afb2c622c72b27c0dd03914ce60f1833304024ce28d7c3890866224442e888d10620fd406a964d235e4d0c037847d09a146be1c481eb06620a94a7e91aeac9b222c89785b12c872ee466a8d1f2b3b054c0e151af87c246bc042940b048a32041088cd4a35f0644268807708f246ba191c3890e361d4c21988911036223441891c70c0a0b9416d83e10f5a567428385c70bba0c8ca0596492c85592e22e87750cfd592664080dd1771567630287d705ca0fd43d6959d2686004c037847d099a13442d885b7073a11b4b23c63b0c6e1e9aacec2a52b3a0c828e3c6052b1e0fd43d681a3084a57548bb83210fae1d441fa91db227e01dc073817d030a05740c084d309a200b48e3804f2c8b58641a156439e9e3d2c7a88d7706423d0c12084e901f9563e227958ea817573c584432187ea0c84a055641809e11b2191c3f5037a10d419182a8ac7f1d8432941f183e233da9f1c073044907c60f886e107c20e24a6184328dd3467417841f18fd64f8c177963f045e0ac4132825104ce09646948fdd206a3aa47e6902f27a61bb4374914b03e158fe9f182f2ac7b02bc14253e3890e0a1c8ce82f1045e07e412882671a523f7481a8fcd205e1ba49f181f0ac770c841eb56398c1210943eb5637828a06fab1ac7290ca558ce3cb8652ac2f1bccb0b563181ba58aab17c3ff103958b61b791daaa5f16dca97562b8be60722b14c4030391589e12c82aeac4b0f848f2890512660edc44a8430ac4710741eb53e7809a4f9ab10c1530be6071a89bc6eb0a2e44dcb0fc6eb0f7158769f58209008e134ab0dd17f23025532b0cc3cf055d585e0608294ac2b21a444547178e2e1c64329561387ee10d2a4dc5ff0a0d055603481549d77103475d542d881e526a125c4ad285908ae125822a925701544955605ac065812b08c5f92bc54aee34a92baab83124cae047ff8cce1ffa429c06510a5567e3a795b2ab0f1a24acf54c587c25312ac1c05f2b05513624c9586a82708dca2648a580ce229223ac49308e94fde33493f6849f093ca09539d89464e72958c48d256124de02f8936ac1f19e423254d3881e534a2bdc5eb0af54d3e341934eab871964ac455558cce570aa82c41f2a0952b62919554a91b17d4a4654ab87ee52b2004c0310011513e11c944ea8570fd4a5553d1895e4f4295ac05f2855067e02792b48213067c08442fb83c20bea13bc1df04ed58361f49572abf317d4afc5485881652129ccc3ed03614b9e34d92e6a5ab129496a403f807e4e62a73c3eb29cd52262f29488a72f014c9cb541184b25042a19c07f2865236603588d8ac17105c97548d583462352b04c3f3037557be30395eea78319e49e053eb80aa4faaa2fc26328bd4dd62639374a473020491c526380aa498ab03c5290ca5581630480d32bb2453c34f87a6ac031044897912d2c01580e20b9562ac0317d4afc81c70f06052c2c855ff8a261852afec5fd0b6a18820a1c143037d57ee44a91e6abf310443e154a587da)))) (q (q (ReplayFast.packedGroup 6 0x2d405b86e1055e09dc0f588152ce659ac07880e2ace7070415880e501c60e3c9a740e39eb603d407180650489596e21084050862222c8968bd9290a2fc407891ec91ab0fd421094fd22b6031c06485c30b922354b55802cabdf059caf74b1d86a20f8418481f10f822c746858d2b226e0b5c3588bf8a85737cc8b24b1d86a21f04af64afba3024e62509c72d14251f0616d835186a20bbc1a883e1163a1014218888d226a1f04b0f8c7e93c344d4418916126ba045c3b496828f830f8458e84050862223489a87c129fa0a94b5f95408f832c7420289e106a20f84218888b225e593c4469135225a1f9c57d8c012856596cb248bb717261c247f79615069a1f02a15d42b05e1596e1f084050862223489a8c012d0e20c40f483c905fe25f4b66916092fb1014218888b225a2cc44be94851692496c8f64c018ed25a7258ec9e11a590d464f08351163a596c60083e1080a10c4446913505fa5b04b58565bac4a310a58ec35105fa278458e94ab0ed20f84b2d8405299b53342185667a26a1edab2dc3e1190653348f34b1d93c20f84b2d8c83163a10148acd1590861596e1a889e115f52d563d8827d07ad2bee20083f505fa0f84218888b111a44bc8969135294a2d54b2d969315f5596e17e841d2bae05941c087830d4e1f0c2f481d70f6e03b43b4942b04512d460ce912f10d2599c440488988aa222427a435196a20d44600d62518010d468e98b5107c210c4446913513c2596cb39835101ba5af21a8d1d307c210c4445912f06a2568cb5ed62516e10d461f08431111644bc66b8c4306a22eeab39c3f729fa456c2e187b70ed252acaa083c92d79593e2fa964eacb72d44b5943238646040aa8cd5f122892beead18afaa677058c99d5159911a20c4ae74b5185ca2d427f4c06f01492d464f087e52d8e3fba4f0cfe913c2596c17e950507c25adcb4c8431111a44d4b60888d10625b648ac8b5086a306740e1827106a25462b2dd1d313c23fa41f08431111a44d4b0f9672a2b33004b0d8b1c96a330fcaa68b5093c345644f082fd2a0a5a641fa83e10862222c446912f226a5294b6096df1639278620f82fd07ea1eb40d195d702ca596c8bb83d7041e1a8c9b8870304f6593406a80ed03f20cecb0a812b02762784016568bad1631fab66c1172d055a4e57d80dd163945668e98fe907c210c444691352d261edc3b491592a815a4e7f491d307c210c44468831226a1edc3b483e10fd63fbcb6381f92d255b0eb5191609fd31c6c7f4561588020afcb0a91e6ad770fd41eb833b03fe48c27f4cfe92d760bf4a8296b72d9a5a641f08431111a44d4b6156cdad320f84218888d2db220c4b6656d99116223489788312db15aee7f482fd2a0a596cb5d82fd19025a641fa83e10862222c446912f294a5b7ab2dc3f5083e0bf43d681a32c7205948bb879d0f2e4dc4b2681f928560cec095813b027e496c31e87769fd33fa4b2d5171a2e220fab2dd65b23a64702b2dc3e12cb55b66b6a96df2c56553461b435186a22202b6acb712a9a2beab66cc012a9a2c72b21c15d2961496e076925a9fd30c243de81f12db2592464083e106121ef40f896d92daa3fa48e984309fd3474c1f0888d226a3fa43db87692c853fa61728fe8ac87222c89794ab07921f5c30096429fd35b1c8e9870f1fd20accb6656c590e621a4108838f2d895b8630287d4adbf2becb158b48adbb06640c9807101495b56b6a8c80a2d345a42b156db8b56148c93e56d5a3a60f84218888d226a1e0cb6a87b70ed20b94b638cd5111621cca5582f529462fdab6ad1d32da95b6630484252c72474c1fa96d52daf476c8ad8919247d5b561f084312da72d4cb68c88d10625b3e1f095cead9b0f8421883f516a65b2e446888b0336529417a8880ad9310340e456bda27e0134924532381de4c8ab55c1a505fe458ab52c3ed06be4582075c2b907760d92072c0eb01c95a1e0ff813b068115461fb82ff025e045419f85510a4e1dda9e2c2fd03420fdc09b94ab067619ec9e2820923420134b52568183d60ceab15c0dd081a58aab26d5d702ca5a1c114563383e233da921d50b29691c3e7a3950b1f9d1b061088fce86bf46049ae41f183e232cc69696812d565af41af86050e361b04b1996c70d8e1c3a8d7c86510651c3eb2491d307c210c4445912f23a6490a360d6811a5a32cc0f896ab2d7a0b94b6383e12d5632cc0f896811a5a5af48e9842b111644bc1af871b0c0a1c3c93c87d50792593436086bf0e9a46bcb248f46ac9b0fd43a982a70dee0cf419d875b027e1dda387c71b090e1c3a921d64d248611e4b215243a4ce026c268470f8e621c3c7f4435f8c12109438d963924860d7cb1996c72d661b1c05194fd04da44fc0fd924886bf1094304871b2c72490c3c181a323a60f843d682e52d8e10c444596c929fa0d7c17a82a8ad93474c1f082e508622234418888b10e621a4b63871b2c721e0ca0588f7269e0844a5183610776052c15c80d526e15b1e5fb838f19a95b16a5183bb05714d3eae78b3091ef573c58e470f8e9e1d447f38fe50daa1a0c387890311ee4d3a6ded24d002649221afc87323b63fa46de8fcf029622041af82b318b55af61f096b72d325af4218888d226a5accb61c2fd2d8352acb5fc7690f6d5af617e83e107ea5aec218888d294a2d4ab5dc3f5083e0bf43d681a1026e) (q (ReplayFast.packedGroup 6 0x33dc21f82e71fba406c28b8c7f0abb084466942cfadb25b842ae8b31059e0bf40f282e707ea11043f08b6707021a9c3e48229004601cc5c9833d25a249ca5c9c7ad05fa0fd4100829b054e201caac83d696cf01f41bd929b25d9283e6df8d3c921b1a9c03c8228859f0bf41738bcf17ea24345078b672de62fe43d682e717ea0fd498e83d7053e0b3c3758f5096ff4a649b8490d85ce2fd44868bf90c12476c89f837b253258e2486c40f12192cc6b7083f5166211023e5c7cb266a2dfa3e5c7cb17265a2c06e8bbb266a1c245d7878d22192cc6b6c96e105ce1574a59951725da1f823e5ce891ec6090c7ad455dadc20fd45988fd908820bf41bf82e70fc21f2c3e487ad0f2e320417e837d07ea05a40af96892d760f5c31e916b053659f42ae833aad13069c6dc8de101e60adc6bb4fd9adc20fd47ec84408fa31b2c8fe86990fa15a0e34c87a29fb35b8c59896e105ce5b643f08fd919a94cce03780a5002a03ca7eccc811772084406e8fcf1e8a34a430293330296054c1a78d1f1fb61f247ec96832d12045c10883ed22c220dc49987b90e6a3f42b41cfcf0326063c2d896831fd14cce20481c3107e20f44358877057e03ac3819332adf716ac0c94c5b9726316ab7cc52f0bbd5bde9cc911b01f92dfe62d8c7719062dfcb7ac5f3082252140a987c09727334c5c98cd72de7103442056f1ade208f411b8fbaade33a541188e92addf5bbc11c82371d415bbe7ea82431d295bb65e78bf517b22d9c5fc840710812cc659882fd2bad2cc6b7082e72db25b8c66a8b3119015bae31d86ca966354341088fcf0fc25bac74a8243047a3f547dd820123fa2cc436556eb94ba0fd40d18dbb22ee50acb41c1ff013e3eec368823f1fa9243638486eb0a2e24348ec873b0bd20ec4484913f10d25a0ab74c32707ad5b9e92d82ff07ad5b8eb6c8bf6a6370bf40b296e32bad075e303925b03ae141c0b1931aa09f41bc763823d209d50ae30391db285644fab72c23f1f755b8e1c086a7045201e40e7531da63a35da7a0c07900fa3d02b70d6c719ed5b7eb48925aadb35b1c1718cf693c30fb44f056d788321102b5dc3f507ae5aec09d9230ada752cca8b87d0ad9b01cc44e56cb890e1ae2420c7092c9e2104a8156c78852038ab60c5f129a5458e2109162ac6f1794b1b56bf8bfe107c3cf9668ad7b13a43dc56b180fa4cd298fd31f0b1d5aaea8b919b044a01f42c956a785720eec1ad569d8fd63fbab49c609084a4e82b48c2ff02160ceab41c0d5057959ce1f087b6acdf1e7c3eb566b883a18248ed836f2cd31c6c3eb4889a48e37ca433c8670a222222b2dc3c905fe595e92d913eac332d4c4dfc3df137d57460b38192aab3177436f553fa7d60d02a5ac3f52c320ceaa34c39d2b6150ae0ae925a85030a04b38541d8a225562a05d6690b1d4d3e28b95d0a6671e0c3eb518fa83a54fa890c479099534ae0fd833a980307ec1a04b318d3258e24dfd3212b9d25f638d96e091ef04ec19d40e387c2038c1c488f7080a10bc446913512fa587c694497dad4e25f447b80e307120e741d48cd507c21014217888b17ee224440d912d290a2cc46848d1f137e03540e8964896630f84202842f111644b4a42912f07ee320468f964f0bfe16c423c8bb902ce456c2e2858e92fb038c47b83e107121014b69842e91ef038c1d4838907c223dc3f58433111a44d4178919d2c3e34aa47bc30903e223dc4be9656963b181438d95cc92fb0b6c69683f70c0a1c6c4be94fd22b6171cae64a0f979e03745b349bf81161444081497d8c0a0fdc21296d72c7123de071839d22420b6c18481f11a5a038c1f08389073a474c1d4842b111a20c44df897d11ee4d3ca05821117720374a5a8f4492fb2c741e483f5137e0f841c4839d23a60ea4215888d141e44d4445912f01aa542c3db8769068607fc5dc81c302962cc40c6897d18020d6466a4c019d2a0a947e880fb1e0d2cc650880a503212c764df871b0c0a0f841c4839d23a60ea4215888d1062222c3eb8783266623dc9a7940b04225b147e8969301ee4e624beccd507c2474c215888b12fa5b445844a1180de01dc0c84a0f90620f84b4849bf8c0a0e241ce83a9084a44fc8e980d5137e3352506c18523b526fe38d96390f060f84215888b17ee25f6b628c8092f705ac23f859291ab24bca7341278a22048e22a84f481c7038cb2b4003824e000c0914815abf21f0642081c68e0b57e4a3481c68daf04fc17f964286a307a4b3640e386a22c743de87c10fce37c4071813707ea0b5c36b82fd22ca0cec2eb85c90ba2176c152918e8daf10141f08431111a44d4445912d225e09e44df86d72cde568ca8180d50e061c148e582d507925b02382c88d226a0f84b378405111644bc2fa81c7029644b4afc87832a061c0cad180d52c3e334ca4293351a391b5eb2d88d51fde0e3c50740e3963a1ef43e087e71be20d44a15835105ae2c7420283e108622234418888b225a44bc3de87c10fce0fd414383510562038c7f786d7071e334c5988b93141a2844b65939922c217d4ad19503007202dc0e380d90e0a09dc08387f88daf2f64af88b6681c70f842028431111a44d4600968707ea1084071833f294a04ac4bd897c81c70f84b2d842103821014218888d226a3004b43889110ba20c413c83f5050e0ac40f482ff12fa5b2c9cc87b90dae) (ReplayFast.packedGroup 6 0x242e375890aaef70c0c1c0577785c61ff2bbac38b196545ee20285f5226610c406a888b225e44b40e395f92a06052c3c1870322f55d8e06982cd251d59be3ad87a2aae7107cb3754e98d36194a67cc401081e33e28d7d4e9235e55caab3c75b2ace1e8abadc0e319655d2ea6191e6add7100cba856b3ae6233dab3fc2e919ed1ff63fe8bf72cfe33dc16f96b292770fb4b7546dd860657d2293c5270a4a0c1a168c2d10db91ff65fb8c4105ba0ba464082712eb5102e205878d1276521208ec119023a1ff298ec88726395cfe338820a857f0b049ad42bb857e0edc15d5737838e15cc3e1570782da17fc95356eb906244d48b0831726b955b6ab688d6adc319bc2b354d987ca047c8b047b587ce1ed4a6c831aadab5bb48c0961eac431024b1053ed80aa4fb2b54c66d0ef158d6b838fe4ac670134025833aabe33354adfcd2d2b471e3468f541d8e5a5d8a9e2c72d0c0a5aa29a7d7371115310eadf83428e471c8cb1a429587ba0a52611c01d0026033a47bc1fb11ed2f9620595f1105d2dc62fa8411038d2ce620895f090c7010c9c947258822568a071d74b03aa038a37dc3f72ef50b3e39580470675038e9a7977501c60b3c1cd96e0859f038cbba974b2bda34b49a7974b08365dd407182cf05e6087c5f283e10fce37cc6f882fd2dd62ce4a708b71176e0fdc44686ed0e4a218c81a86fb2e7d2f965cf96eb19f1038e9a7839d01c52ce659c8b71173e5b541f5976e96732f9438283eb105e222caa694e116712f966118c4307c2100c21887051115038ebba974b269e038c5cf82df01c60c24bbb87bd2c663384ba5871d14460b3c6118be5278a2ce405e954d1066206ca0e577781c65d2c20d82fd059e33e4bbb8b3907ee5dec10f96eaaeef038c67c82cf18465d2c20d82fd2a9a1c144175775ae964d3c20d82fd059e0fbcbba87ad2eee06841eb826f120a3102bbdc1370fe253f2bbac3ef269e0e64ba5841b2ee95b8616782f2a69f4d3cb70576fa2de53829a7c3a7269e5b82a3ac4f528ea47929a7d76f19aa2ee41f7974b05ba0b841679777026e4574a7e85c30b8e1fc41e7934f18815de606a970ca69f10242118d29269e0354396970caeef5d2c17082cf2cfd5dd6bb88440ae1b5c3416a57738dfa40d2bb8c2e10fc15dbeb70976f2e960b843f0950caedf5d2c20a96e0aedb01d40524ec784723b1a215c3ff08555dae338866d06815da623c931f8bfe4c7a320c6490c821e9abadcb531a525d6caa691af11dd1bee33986faaecf1a9c3d35765a28e1f12a7fc27f29fd52e630087d6a42b0fdcb1b81450fe10d6ea5c835a8e570cecba482088e4b1ec490a41738e4a1cac329416f82e605bc0165763acc6142a1aac40b0bea57e41aa81c6a38f1ebc8e35761809601341a04e9587360baa749cea11d2a08d4749575d9e0e3c4c73f823b2eb95d7e2e384dd2ca55d767838f131cfe3c147878f15006a19740fa84ad236e23d4ac346dd815e1b72badc0c118815d661d482eaa31f463cba8575781aa5bdabaac75b0da61dda695c3f7028234aab2bc60722d6595aba9c47924cd5d461ee8430ae9f083c1be534f8dde03049a7574d867e5d243ae8776a94f141c28284db294d1fc6ba487f106751c162fa84110e095cf68f292692e795d2e1678c412a263202382d12f225a1c12ba4c33b0cf60cfaba3c7830b2d596e303965aae8b0fdc0a08341009a06daba1c4dd019d5d061f5829524d21eeab11c2fd2c455c26b8494e0ae7f0cf41eb81eb04de0a42b9ec0c10de60a4ab9dc2712e4d5ce674780fcae6f44b4afc5735a35e0a52600c13b180153862028430842b085410994e0ae6704cc92d573188325c5a147c271051d5cbe8ed80e702e95cb6926801324c15cae8af935cae53105c89f572787d6539c9349616ae4b503428257238d4a1e8ab90c607229d0d7e1af954cae3f46bc1474349907620fc3fb886b06915c7605e96f6ae3710342078bbaa87358f41eb4ec18bb602c426d94389d7319cc33687529d573ae4755823f1d815c66b778fe50e1e08ec74b57178fb625f2b8ad6ef1d2e3f3c11d8fe4ae2718248b54dbf8d2e36fa485c517081e1c24485571184663c1a88dd11b02095c3e926801324695c368e5850aa6d7058c9b5570b88f2163ab84d1312c9d5c1e11a8fce844305a41105705882e1102b81c0f51e115c06351872eadff1a8c5aa872eadd717d420882fd06fe502c40ac78302962052b63c0dd19011f2e34c96eb0f4506b605f81ac859f5b1c16787cb082a33da2e7c5cf2dfb031c05956ed87da573a3e5d6c7059e1f2c20c8cf6adc7496c9b556d988f614123e5d6c719ee0b3c21b87caad13537cb3886528f970b3c20b841305ce0b8c21c96ed2d12466c11394b32a2e542c11293e30d3a01f43e55689859e104c20b82e718b60b8cb7684392d115aee1088fdc8e8703743a156899fba084464055eb8e5a0b523e0c4110bea1f04a8142cfadc20b641675559891a3b7aa05c2fd06f913c628b84f0a63b24cc3dd52eda3b601dc89f52d187ea050406481b6a21b249c7ecd12d29093d8e2e185c70a153d6e3bb833c9d1347f43658dbf8d321f5a5e7c479166317fc28042cf859e2cc4b638cf704a20e6421f82252a1601f40e796491ead2cc6b6382cf16620e6467b4b938bfe502a5b3c3f506420a9419895ea96635b645fb82cf2d8e))) (q (ReplayFast.packedGroup 6 0x48a43294b678ca6006c1064a23ad2a56ea2aecc7f0aba2fd21d2d17724b505d60ba886f01a61c0c2128609016e06843d694f5251e476c1fc83a522ee288c92d8a55819204d40db4a2394aa456451143a587f20684087810b055206da1bac37528f50af61ff82bc82eb21bcaec80d30d3e109430480b703421eb41f991772e0a4a3c8ed8b7f074a4dbc5b392d101ce29741b781752cb646d499c4b7fabb20fccb8284250c12476c1b7928f01a606843d6947b07ae0b44154817d036d0d8610882bb10f20d823e8c18123b502de05b822f10de1ba49b587d105360a9416c83f110de106405b96272a8621bc117841901c61eb467c8db516fe0f5c3b18307002e082c31b886f0c0a038c3b183070f4e043c2958f4f0b625c2a7a7c01f002e08bc05296152c9d36d620c87ad2d2a4f6c1eb8d5d2b42373c07d8d3c99f310643d681a325fa58125bfd6491aed1f4643784192a8655b405b822f01c6589c437936b05b21064b698b7f0f5a47d47a786d10fa21a6431d87a7276a4bec67c8db51a794bee97d964ea76b11e42d88181263d4bee97d80f52cfd4bee7a182331e8933e667c82a8a3eb55b405b822f2c4e21bc9b582d908325b4c5bf83f10f5a18148ea869f09fe47d436887d1276a18ec3d385b12e1e4bec90b82aea3eb02dcad680e32d2a4f6c8fa968ead2b009400f80f2ad1f02dcb30970f055e485c74980fb2cff5c44782563fa2d658fc2ef564fac923a1a7a7d6491e9d589e1d0956c96ff21bc20c822f2bb2034c3048b7f251e476c27f8a0d03024bec74984d12c2b022c684556d816e08bc437956d0dd157d61188fc0a45348a401480f2a65713fc2644b7fa6562dfaaf2cf472e063a5aab6c86f26d60fc4b6b54f5aec60bba97dc6d125f61f42a3dc10f27b71d8c183536b816e08bc9b5886ea6df5d8c176536ba33a0bb27d3c3e528f533d611293e300fa063a632c1ed17ed1b760af86dc973f0f841c59493170f457c4944a53874a53d2528c6032d1d21be69680e3196621bc5c3936b173e0ac45288cf7080a0f6cb4b4a5199ea29445298bb7080a0f6c218888b111a44b489a95f92a061a2c3dc87b70de21b943b588ea973f0f9c7d38b9f080a5a5a5cfcb9f2de631927d3cfa719e94db61c88cf6828717941fc80c902854dae0ea82f0970f038c5c396090e0240fc62dc76f1a2d2e1e5c382d91a522e1c1f88c5b26d60e8420b978319a9316e05b84411f363fbc20b838d18b54dae64096f317714c7620b93daa58f0374af2517b881e593a360c38d0d812e1ebad8c4110de038c5fb81ed01822e1a144c3e305120c54185931c970f3c749378fcc90df34b44378b8722f60b5c117886f170e45ec0718d2908525d94202936b016e0fe49638c80a2f74db407184292eca087c1f0917b03aa2ee29b6c42905dd4dae5dc884119012e1e5c380e31a5232cc1ed9695086548062ff9600a3a70aac177515987c2525a7d3c40501c632c463f8bb707b65c2264cc3e10f71323e0279248989f496c9b5802c987f1a949004b87acfe21ba593c4550a75295e13883e30fed27de1388c4090df21bc67b48158836087c20885f52bea20541bf439f88260e7c220488f83aa0bba437c2e30dfa40d43fec6eb0de630fa05bcbf7016e0b5c3fe435d85ee0ffc215888f06b9056e1c59596823316dc88840b797ee2d4c0ad80b707b20464b4c91588f6b24ec41d415b82b61ff4bbb82e50fd50eee49d881882b7038c0ad8cb28623060c8ed415b816e0f641df815b023218248ed814b0fa61e0c8a791d319aa0af61c5956c857301b495842738cee1be210ac027004203ca0f8c3bb05ea5d3c15c4119aeee33da05bcb53016e5ddc08c87fd05ca056c3de80e307da08545c38c4f1932323c65880dd081a5d2c0f886e1194210c428e888b111a22448978b511062206c0e1826f164e4584081814b016a045c0429627031d02de1a381190ffa0b94bbb815b0f7a038c1f6821513ee27e45c38c4f193232c406e840d03e2328421891330a3a222c44688910be644bc418881b03862c9c8b08103020e017405b80bb26d908561f6819b2eee04643fe82e5042a5a64218888b111a20c489a893b273245843dc935d016a1b84188888104de0abc12c969c842b5ddc3fe82e52daa33d208ccb532eb61ff4bbb827305ca1fac1f2819b02b65ddc3fe80e32bb21e0cbb28c81057a4e648b080b5016e02ec08c8cd505ee101c67b843111162234439888110de44d41ae81df04de09d43da876d0ed6296c10a42bd87ca20c4446892919ed09ce0718cb30ffa0b94bbb87eb068e056c0e0977701a605941d1937101aa1c0c1f28c8114b6295c67b840123ce5854445888d10d220c449d82bd273245847d3827301760464034936ea903101ca40475f8ebe1de2bbac79f254d5b561f696d482b7056c5fb576599ee5dd466a4305860a0dfa18dc2f706354d562e193548ecf1014bb2452d8a5a1d9a593d399164d5e0ebc195630f49568ead18cd4af07558cad1904099f30c1c01280170199056e3fe82d719f1055e1ef9158800f056c0038156ac3311e42684cf9aeee32045a980e3196633dc1ef8cf90862223449d9618af030f9cb0f577fa9b24604a4956ff87da24e449f914592764512963c41d068e068c384903b0c0e476c89f84ff201a406c28e92c71fba0dc4b7f5777aeee2fdabbec0430199) (q (ReplayFast.packedGroup 6 0x1ffc11a82411d552c663e8824304723aaa3ffcead0476410a3e8c7d10ffe08c411e8eaa8fff41ac1198ecc8fa3414482482371d6105f609d812b24b503f6ac780f105d65b9c0d183f522ee443c3c180d507121f4450691db2856558c0be964705d60fd48bb8309005e015c05a82a906024a44329868101fa3abc3ff8b190cba07d442291b711fe23d435b850d21d24b7c8734b199f82417c82c904720b6196cae047ffa1ca41747798f85218a1ffc87f40fdaa86456c219888b111a2244418881b01fa2c62757d0851d5e08d41208ebe9d5f3abc11d9046a10b4174779823321095b9e0d183f522ee0a6c0ff96e681431c6c302910f01e258e4212958f2f165e34bc793a1014211b431f972f2c8d028605083a922755e3ea1d84250c0a1e5cb16879d2f1e5e461a086792ebd5e3e07680e701e2014c236863f279a476abc6c0a309995e2e38d86050a021754887963905d60fd4bc5943b11ca5e343ad86790eed5e36a1d964508da5c44b23564587ea013c029964491cb068c3d6842522ee0bf4b16879d11ca0cf2bc5c1a30f5a10941fa91770e361814ac784cd013e50aab26c71b2c72109430282fd2c5a1e74b2641118e3658e421281450c0a1eb40885789a03a403c8108fd3203e3a7c32b805f04955d6e2f586132cce237a088c4f90346182c2f3891f2eb61d84088852eaf0f3fd478884e7201d5e1638d86052d7e107c242879d0fad03f608084ab01f92c661f0915703622c6458296c5165d485690a8cf08f230d643c84643890a190c297578381f6456abbbc12b02764c8abb1c2ff2e9d5d7e329877703c60d02badc589123d5d3e0958114ae9713e461f571182ce16c42c7570b890a499ab84c07700f2502ab81c1970326027cb3d49db81ba276a4a3c515128d5b4e60996af8c72555cb4c569da3760ccc2b34c8f8baa323c2b1568ba01e3fd47e98fe3203a409424f9154828b1c6c30281450a0e171c8ae56658fae471cb325339ad164ce4309569988662234b36d1352ce52dee8bb966d07ad2de65b68b7916f55a3e0cc818f0b0a16eab45c8e9112a0e24219545796ea515cb1283ff150559fe45c8614acd7456c23c91afaae22b828adc60b279d31feb1b8c7e9eb7190c31b8776963b078c0f48f5a828b46bc0a282db07ee53f48ad85c71639593e28a8a8ea99b1da45ccc3e129992d7e30b88e311d2206c44a963716be2e62b1bd6372af92e665428b611732022c0814b5f8c7210cc8f38b5eac932ecc2cd8baaa757100c20093aaac6f18e4206840918a9589e28a955a9eb7194431f8f5aa35f46bc21181451b7a53f2b0ac51514f955b6abe861718fe23a444a975116e9070ea2b81c3238344bc44591c0a8af2dd4a7a915f2ea131fe63f945716f546be8d783f703421c6c30287d72c2a471c161956cac2b0fdc38d86052ebe4dbc28086a500f624642428583026e53f494a8190ab7717bc20195ad8c2a46940e4556d87ee0684324963d238d555e9b594acaa8733a42d08ce29a5710cc445888d225e44d469594f5a3ca2dd2a56ca7b2c4a2d729b5c38f1729304ea56957d08122b149b58c12a95b2db49b58a84a947145453d4b79aa262a125afcb5f071e2de2a44c4032b2e0722a3dc40d2af9515e203957d150a544c5b653b58d1e241a9d5c3ff16f14dbe5e796650a014dae28a80c12ab51ffe25087fea67317bc97ec5eb1765494e5d185ef197e10240e4912f11ba185490a851515a148562cd8ce8a35f0fdca44871b0c0a107c8d787d6a3eb171408a51af85fa0fdc09b839d0aa134ae2f796288c7317bc20195568aa30cfc3ad82a0828b34ac0a28605084a1c6cb1c83f70f5a06848bb91ae828b34ac2a883f70f5a068421291770e3658e430282fd0f2e1e7431c83d716aa03b40a2966b054204bcac7923085435d24b57414587ee06840a296370bca0a848b583431e9f1dd43294e959172185a695d2d10aa132c628a83228aa307541fb87ad034210948bb871b2c721f6c3028cb105fa0f5c69586392c5a154231cc71b0c0a38d47a7455181ce58f4325863924b605bc2a84d2b85fa1c6cb1c87971d2a34aa8ead135211946be66991da86470c8c219508da3ca2ab27a7d37126ce05ba695c3f7028234acba4833f242a1dda6dac7db184a2b54a898c6899630fdc212928f01ce594c30291db0e3658e40ea81a102ce445c14291c719621e9a669c1672856193c32287a699631a9491f4c7f98aa2b14a898c1297eb007c0098148976f58348b797508ddf031437791ae90f347f434b925290df534c8be961e8dd302dc573455da2fa1ee21b9c2f714ad02de4378f4f0dd2038c05b429fa4de51b40db417586e646c205bc86f08323d3c8ce92fd2da61eb405b83f30c0a1f4c8ea87830e0605d41768db507120a7cb0491f50aba32cc5fb8c8119aa345c10886eb0ede42322aecc7f2d162fd45db855d19a632c420682bb05ee21e4a51429f83424eac14f81b728ae0f5a97ec3a11b694bee09c81be94a71064529513387c244ca8fad2fb25f93d3e7a7919d10dd456633d87789e9f47d41d58f4f22b14bf63ad87790c6e46d27a7cd2919ee3d3c1f09136a5f71c0492e92298bca52b28fac0e3016e21bc67c91f50e064566694915919ed47d64378605016e33e43ea841f2eca3fba7a7cd2919ee320439983e12e9536d643780b719f30fccb6b4b7f842a) (ReplayFast.packedGroup 6 0x141c2ee83f50f3a1f6c94784dd0baa1414ac796d908f211f425f96892cca00b418083fd0f9a04ac08a9679029606143b480fd0b122e645424589abca5bbc2c44643a34a071a2c4d4a31746478c5b2452d9e963bf407d8e8684bf1f6c17581ff054a1c6c05085050e9e097c196976d2a8607fc0f186050a0e1374282958f0a5a3ab40cc807f228114b630285070bba08040f1928f0baa563c3d6838906660c8419884330f9a06444459679029644bca53894a865b407c80784e91e21097e38d86050142141c2ee87db05d60fd414d879d03fe0804282940d2876078c3a884dd2b1e1cc4b6c847908fa134cb449665005a0c041fe87cd0a5a1da412f832d17324852196cf4d1fa60194b454299ad7e48e20e1c5bb0906529c2c2802d06025d3a07ec5ef0532071a050c1450fb61c6c302874f0ea2028407e82e505be070c196926700de01e42c4432d8e360b9416f81c32d2a01ec07981a70c860cb22c4c3a904d90cb603d80f3015e59c40d3801509f2070cb4a972d0c1618143d685e708ce247c19684810b12160429487d72f0e2dfc1fe9543299a19fa321c4f90c162f3c2f3832c878b201c3eb432d89f218143d6891f0a5e0c043ae87610fae0efc1d4833c8387182c302825904b607f40e18501221e499c2ea8077287613340cb85bb0b2e1e6c3ca8b7e838707f4b4a87ad0c1601ec07981a7015e59c40e185e7123e190c240852916fd070e03d80f3015e59c40fe84f9179e01ec07981a7042a0354302958f0c16179ca1d974b09a61f5c2cc83fd083e55b4abe8c7f2c2a0f7497e91de81fb1f6c0a280a10c161d443a780d5078a1c3c5f180fd05b60b0c16480d1065a3fa4024813b038616642dd818d2d7e0d0460987692d5d070ebc395430ff60e240c9834102961da40e183b708062dd4a2b97272d7e456a196c71b0c0a0344211860b01aa563c3d6873106125d7419685990b765afc6098639295a3a4cb3080fb2c2a0314536432d81aa0cb40a58dd52a861fec0e183891632100ca564dd59d5e5e2207ec70f0e36181428084dd0baa182c06a8731061203cc175970f00ee01bc03c83f5055e5d741e780fd0b3216ec6ea96bf24e62d7cb1b94a29bab16641c4839d031658dc1a18ebf19631da4b4c40fd8b1e03f4bc48beb0b3e2fca5f1c7db028a1d3c3a880a1078a1c3c38d86050a021774305958f0f5a078c5f18423250e0b0c1959777196235960238fe8996306640c785870b750cae195963a97c7181428084dd0bba175406a87ad0c1603cc175807700de01e41fa829b0f3a3ab42cc85bb16be58dc2cb94a30f9a0c84b8c479d8f5a0bf49d6470f8e36181428084dd221e0354ac7870f1962108c94382db05921e7404f8be3099206340c185b10312502c1a0964723312f8e2ea846d0c7e19e4bbb932306820bfc0c081148f3b133426885990b6234ac3ce8c130c72555c5f1479d8f3a1e5ca05817f2f2134ae1c4839d17c6304a658c0f305d65c3c009806f07ea0abc26684d1079e11b433c921f2cf91c3e28084dd0baa563c0f1943b09921334037809f0306499cbbb938700590f163ed81450142182c3a780d50c0a1c6cac787ad09f201ec1e297850e1e1e44211928705b60b0c3528919090a160c1968fe90276064c1c485e7278a37543fdcd2b2a850cb60cb917303220cb4bbb813b07ae18fc9308ddd08ca3592387c07b2f0a13e4302871b2b1e1eb40f1870f250e0a0435284850f2a194c101959119611c3e0f1807b2b1e5a5407982eb034e02bc10085e72ce2247c32184812c0d0f1603d84f90fb60514050860b0ea21d3c302871b2b1e1cc45e7870f0f224a1c16d82c905021fec9b7865106021d6cbbb8343078a32c62f3966297c718e4577c433112622e4af48bb29297444cb2447fba50e03a4211847b00f60bf41ce879706fa057c3fd809f02f600b431f975e8ff7035493987fb0b3205fc19d834107b21da4bad8b650c722f8a3fdd2730612134c0cc80532eee49844d7894b12ca02f4bae4791a6860fd4175470f88f61c6c27c8bcf090e01ec3ed81450142182c3a8874f01aa1814ac787bd0e62078c75583f505b647bc10096b5281a59c43298755238e107c3e68a2315de021425f84bb0bce1d743fd8cb122b6494c3878eb10f222da2758d36b0f231454add470f9f123fb43878fe50f223faa658cf8f1fa601a4b4547fb86120e2419887fb22b632c492947fb9ede408c3fd8ff495df503475685992c6e3afc99c971914f63ac45774ebf950a2bd4758c0bf2c4d3ab60c88331032d3aae27c8bcf00f6182c06a86052b1e0bac211928701d20b2414081112c8e0824b0e80470b32179c60993c50c7237646dc8d3d047652b2088c1e305fa0e74403837d04064ef207ece932cc25e0c75740a18ea21d3c302871b2b1e05143ed84252c7203c408885010baa028407e82e51d563ab49d083a904da0274758817b23b53ac607383410eb61ddc31f925b26764e1a756c71b0c0a58e4212958f0c165afc17e962d0f3a16ec0b295d703ca4d640be81949d571754078842503461814ac781e303f6496c17f8ec1066a057408a40fd81421c6c30280f1084a563c3d682eb2dce03f423384650cf2591207ec7ad0c0a1c6cac7842501e20bacb7381a307ea45dc05096390f7a1cc4b26924301fa05f41a085512522558cb2347ffac4e2a6a3e8c7d11632))))) (q (q (q (ReplayFast.packedGroup 6 0x252a101c0d50fb605140eb80a10e3618143d6958f06420ac4211928701de03a43ff813f0e9e1d4416d82c305920a0410185012b5217542e38c8f0672158c2b280490ed21dd47f48b7b090e0f641978193065a052c4a3860d121a201c4728515153d239658188e50a592c0eb1a8fbc928f40047e896612579080e09f86050e36563c3528203128e3fa41c2801900921e547a78566928f1a9427c813f2b1e035424384bb2c96159c3b4877326de194c17e801924c25e1c1ce833b03260f640a5890d2cc23db47e08ff327e63f82486c60d128e23960e296671075080e1bd961d0c76080a3ffc321250e0514050871b0c0a1cc418487510e9e0b6c16488e50a0217542e380d10ffe0ce69f5856306721582472c7310612239448c854e8407078c9f586530eea080c2b381330059239626993eb01a21ffebae8311153e59842748fd7205208d47e343118622598407d8e928a9f04fc0c8432183ae005410a86050e36563c3ed80a1064201bc7f4926701e611ec09f84bb015e159c3ba87732d120baa190c1d7028a5c3c3ed80a10e36181419087d7077e0f2c20f82eb268204fc8a88ead14225a74ba98a228643075c0a2970f0ea21f6c050871b0f9a24343a782eb04960c843c8813f14210c863d6832122a1005600a801301e515162a78544874b556c188c0bf01822c0a14cc7ff160a02fc54d41d7884a181489f86050e36563c21280a10f5a075c14c8fe9009223942808311074923960eb8c5485331c6c3ed80a103ae2edc07680f112960354b1c84250c0a1eb462a8501221e17542e3829923760bac1fa88e518fe15542a98a0d068131feab1813f033215941c487691a7a2fac28690012022125c8074299a3b614042e385d501e20354ac783a50b32161c09f914f030a15a43b4877305d61e9c323942b03fe1f4414c80b518fd0e962e385d50346158c2b0814702660cdc1d24d3d9d5e34f42cf8ae519e2146c04583229a7b338c695d157173131fe3ff850d0c2e556c46f966d1531315638d8be38c0a1b5eb1c84250dad2ede302958f2c7210946df86cf0c7e1dd433786d70a0217542e38569028e5cca36bc91923b5075e38d86052b1e58e421280a1176e1b5cab1914f013e075c5e6c6510c8e1e9a5dbc0a10ea22edc5e5c5b709a12ede3a880a10c0a1c6cac79639084a13e42db914f09a64dbc22f86512855226644c958296cb107cbc2839d00fe502a5b0cff5203e13ac7884b19a19e439424d8ee695ef1004b624aef8a1a2bda4a5c60524864f1c20f87d6849737746f08dcf1bb236e469e8d5d0cae017c11d824a8f2f19d4b20470f87ea5512296cba326d62da2182c41f0f2e0c1214cc13b00ad044614c91ca8143028438d81450c0a1414947811105ca034416f852d0386099403a825b0a0e13742ea958f1b6a1c3c1ec80a32f0a515c3fdc5ef08061d7628a91e08e1f2c7404e802d05fe04acb4881148a5b59ac6da829d87c249b453f8a6d14fa097e2008bb6838714b4387825f1e1d04463ed814501421c6c30285050ea24a3c3a7850709ba177408887fb07ea0b6ca0681c30b321624066829d00961e743b087d707920ff4b1983430ed21d7423c894b1732572c54c8ad18a1a59824a5c3fd1732572c4a5851b2c6e0374b308bca8ebb0e2499c8aef0eba2b44562815301f92bbe4a5963701ba03f4631815318a9252e5b088538a2a59823b0c79d0f9a160cb32458987ea4a3c3ed873106124d041e587d70d4a160c9a589050b1259f49398a7b0ed22a642018b9883871c6c05085050fb605143a7875102221fec16d940d07ea181428384dd03860334bbe804b009e134c3b09543032224643eb83c907fa214a3b0cf4d201e40847e98eaf056e14345e641c38e36028428287db028a1d3c3a881110ff60b6ca0683f50c0a4a3c28384dd0baa563c39883092682070c1e783cb03ce59ac3eb858900ea1d842a880452cf51d8603a86a50e3618141c4876108f2550c0c38433068622343b4966c8ec3563c3b0970a8ff7182c38d86050a0a141c26d85dd2b1e0bac0688423250e1a943fd8583269616ec23e84b71296079416091cb23564b6c3ce8807031e0cdc33f494b85aa0f3c1e189052cfa15443ad817f24ae1e9a482c3c3079e062c1ce91b506851fee943871b0c0a141c26e85052b1e1fec0f291cb2356020496d97032f091fee38d850508464a3c302850709ba1754ac7873106120b541e783c303ce070cb35858900ea1fecaa180a52f0a515c09d840310a753341a147fb80ea1d84167817b2e051d8604f818703024f0a2c4d75d0a5a03dc12fc0f51d39070e7a6900f20423c447e1901d1fa603dc053823510a504463ed81450142182c38d86050a0a1d4428384dd09b61774ac781c308464a1c16d86a501a2097c2cc8583269616ec23e81110582472c8d592db0f3a0cd40c7411188464a3c16a811104de0f3c1e196470f4e1d6cb3b83891a5616243ae85ef0c26475446f475d95de2a122c4c5890bde184c474889508661c3c8088fd11d3a08ec5f3470f81ee03e473f458995de24145b6425f8c0a1c6ca1d850709ba136c2ea85052b1e097c48c8ead06f701d402380a484bf078c23c847d09a6587404f9647005a0bf4088837b2e9d070e0f1860b0e361f6c05086050a0a1d4428384dd0baa563c175940d054a0a6c10081ff04be070c2cc871b0c0a) (ReplayFast.packedGroup 6 0x1cae2758f0e874b10144164311aec248d2050c311014108a603c8228815f17442ed8500814300ac30580a105c21f92050c74f0ea2028439587610056182c3f2843905d20fbcaf091510b325cb406a8af5074a0bf4b8480f3034e02bc1eb4af59ba2377c2748d5e8e570284af080f10ec203541ac83ef082e1d4417482e722a216642db8af5074b542cb8c83a5153d0bfe00b82ff02661caa57ac60723b603b407881a305fa55a476095070a010e9628a83a486430c041904aef8346588a050c31101412b46228864f0c8a1e8c2c64a8b8a2a16224a3c3df03612416ab08af4865b0f84a7043298a1a2b72154d76124910a6629582a88143182c01587e505d20282114d50b278e506a050c0a10056182c3f283ef074e2c744a3874f0ea20b8421c822915160a642cc8197033201dc19680f3034e02bc06889052e2a0f5c543832706523f848088ff31d3a405c7e084af23150a663058a8b074e251c06a8298953305b4a05432d8c0e563c0be4299ae2a2a1c14c832d20212a2e1d3915d026e5a3c91f4111aed60442114d28b04512a1e28685151535252e8f28a7c928f46ec23287f30cf20d02114c0790452542c31b82fd0eee59da486c67325561bfa472c66d0ce20cf23b0c02b0c1610fc3f246d78282119a27ec78d19e1133659f80bf15ad0d462028b9881430284174835886670154b2240a181420c4617383588143182c0158333014213f43a884cd0fca0fbc268859927d6112c06a843f08da2c7431b8679067a0bf4b2d96550fa20c441a88aa086230c44b1343518bda0d4227ec0a1066648fc1fb924903791186693859b1a3502861998751099a1184029805506b20fbc21f80a086a3184c46e88df225e20c4392876086671b5c3a8874f08f201ec27e84f9089a182c1ac843f05c20b9c1f78439163a0d4493088e50bce50ac07996952d6a02bc19983d7120b371c6af84eb1bbd239623c847b00f613f427c93eb11ca03ccb5a80af2ce2471c5bf86790bce153c19e48e589fa1134b6f91da86a30fbc23c84fd09f2182c00a81a323b60d440bf85e70a9e5d321a8c35109a51ffe01587e48f2317b4aee46d78ea20354015860b0fca10fc17082e7281a04dca7e8199016a49242cc804d0fa2589c54f414187ee050402781b682230824088454f85fe0cca1acc02b0c161f921a8c01700a601542f3833b06670f4c18096f8828b0fdc1a8833f067a078cb5641118e564a441a040a1aa8a0d02015c6050e360d6471a802b01420514283850500ea1e4404e813f0baa171c26e81110b56060c19984848a8b0f846b4429d829603f20a2c1450c0a1c6c1ac802b01421f6c283850509ba4a3c1d4813f031e45440a585850b3216dc4929239123244ec8d087d7019a0b941fe81c301fa0a745bc435980560b7c3a780a10e3618143d6879106b201bcad0825b04ca04fc04e83410eea1dcc2a780f324ce02bc05897852ce215145bf81930902288a2a7c605084a153c8ed43598056051417280d10c0a1c6c16f80a10dae0ea409f818f22a201dc1ac854f24cd1f360f181e504d91b5e3c886050e3600ac16f80a100f65e1436b83a9027e063c8a885ab14451e4601580a102330ea409f811886b30ea41ac855318011d86556960d14d917762f78809038916262868ada8a9f181421296392ac6453c5e68cd286b3051c0fd805686731bcc5b743338c8e00b417f939a85530bfc9fd424b8c6e5602101c3e12911075e1f080ef880610c2015c0ef01421c6c30285070a0a17542e3802b027e04449a584bf0fae0dec1e483bf031a0cea088d1690ac900ae38d80ef0a0a0284015824b0222075c211928705b60b543528583079e0f0c2428013027e2d943959647041224120ebc7db028a02840eb80ef00561d44125871b0a0a04442cc86050a0e137409f85ab16ca0aa40c7971500fe05e41018017019a070a154c6050e36051405087db03ae03bc28285070baa171c26e802b0ea2092c088874f05d60ccc5b285dd05521d82199c13f0ad246ec2c4964501990aa60c287db05d61d3c3d687bd0ed20ccc192858905521f3419c901520263f4480c96611f1a0d6438a43398a1a34acae5424b805616dc050420394f62a64acd8a6e80571c6c30280ef0a0e136c2e385d51c6a075c05087510056080c282807f0a9d080e38d86050a0e171c2ea85051c6a5e1409f81910aca158c3ba877308d2005c00c94a702f100ae28296d909a611e423e845d027e45440c88565073a05e43b9802b0ca503be3ed81d70142035410185990496108c16d82c901de04fc2db818d1aca0d040c1876928165b4a077c24b05920b0c16d874f01de4a1c21187510406166406a87db028a075c05083392b5216dc3c8971505321434800901109363a723c8c0d10b321eb43988309073a0cac609975d0c720c4453d8ad1150d0ce635285830b6e1212125c7510e9e080c2cc80d50fb605140eb80a10e36181414083390496499c2db87610f222d7cb1b971929451e4620f97088ec316641c4839d16be58dc75f85ab0ffe14348ab424b85d60fd430283390502166406a87ad09f201ecae6879123de092c10096710ec2151c2a2879d0fae0f241fe9233067e2dfc1c4847b09021ffe5af963715de3afc1ef843323be22342f588312dda2a2a19cc06f002a499c25f8fe8865b3a742538ff286431dcc919428180f2)) (q (ReplayFast.packedGroup 6 0x203c342891d0612234c490809300124acc32a802f041a0a9c1528d6e91a72474184805f012e215c4078daf090e12b4257849b0c561e4c42a8e3f285e4e5c2a98d97251239da42ac6a1289a38da3c9c7830ba2175c2cb8e33285e14c42aa8553122918ae7238e391cc21a84a26447784ba096c1178d4f1a8634ec34484770c56228c6a986a11a92236c2ba9523092e3532315c22f253a4524479885511a601a41a6868904b6455435a84870c56196c32c87931a8e35542b9942f0aa63532451c7b10e621ccc1398d5088ef08bc12d944d1a8e4d3424f8d4a869709741e983cd06fa096c11787af0f5a0d2c23b97231aad11de22687b10bb61ebc1ea85d10b921eb40f184771c26367c70d805d0d4a30fca2687ab0cf6382c2c18e191b5e3844451880c88ef017c23b86810d4a39b46d8930710ae452440788f31b5e390c6c98487095e50bc73285550aa632326d7c4a7286d11de02f844d0f621ebc3d681e3289a194c32a867b08ee36bc74687ab0b0639aa746d5bd1b6139ae3d785d10f5a175c3d185909b5f11dc3d787ad1cda38ec73587ab006e024c2c1880d1cba228e8cb92d488ef1ebc3d684771cda38ec3d584a50b06397223bc7af0f5a12bc2538e431c72160c3d5434b84ba0f4c1e6837d04b608bc3d787ad08ee51341a594fb29c24f34a6487ab27f615b4451849b094e38ca451c25b2a4635221a5ce8d0f5e1eb41a587a31aad0d2e6d7834b114536be3d787ad0f4636c21a5c34b1b5e22849838e489b5f1ebc3d6885510ae0d14407929f012615b401b87ab1c85228e3d787ad28d511de12d8e8d04ba0f4c1e6837d045e1eb434088a31c26350c7068e1b09361a7c70b8daf101647ec97b84769b5f126c00480931ac200cc1528d892a76386432c8da988ea383a451c68104b63a3412e822f11461a7c7368d571b62394424d930710ae452440788f31b270024049932f1ae600cc73d82a52a76366a451c25b1d1a09741e983cd06fa08bc3d686ab1b260d2c69d8da90f4a369424d86370d021ebc2e885d70ada163c23b88a31152465c47d932f1b5e1ddc2a985311b46196c96c4d938d02097412d822f0ba2175c996885510ae0d1440788a928f615b42c78d931c9236946a489071b1a4a7c24384a72a0e38ca6c9c25b045e11dc2439523093636a49e68907285e15546c95523890e096c1178d4f1a7612344838d471a72541e2aa942ea9ff195cabf54fb9aae39442478e42a9c3350c706848f1c1553367048da11c42236c71854c9a95a3534723848f1c7152b6a568d47093238caa56c48b094a3522a51c7af0f5a5a0a6c1c5570eed32366cd92891cf524569fd89151b3e38346c48e19069e15d418b8c8c922b0d34a518daf1b06369432c83170eae245496754a3a60e215446994a30aea393c9448d8ca9470d344838c8d0f261dac6cc549f9bae12a46e853978cfa4e5aa44c4931ca551ee3d687a4a8d71e8c70d54578d4a162c3d554558c3e491aa26c7b10f5e078c225867d0ca54fee34386891c194f367248e3b091e353a9e2c6792279467e28986eb233d1dc61f981b68ccb14cc3328770a7870974a7d42078ce209741538206a67f1a2499f53bd9d26090411d8fbaa75b1c24416536f8a3e03749b753a1880617bc8f0539b87d61bb48cf536f8bde56b21e2c41b078906be4468893106244d445c81af26b94dae2fe841723b54d6601b866108b54aee11892baa09f211ca0f462f8c5e1dc2427c84f259d3ade827823704623ada99cc9b5136e0e2c4d952df84ba4b7a990c0352b4d4bf615293eaa5bf0a94b2c52258d2a489296dc3472d99488e91181f49f9f3f048528fbd86323dea74bcfbd1f9e08cc74b52bd880a17c4a91832c979b2f34a6e52ab877e0f0448c923906f94a2e2f08560a4c317bc30a91cd2bf130c63798c30a4a7439c87a853321792b6628a850d15b12fd65fa950ea097412c7598ecf04623b0a825d253047a08dc8255253a0a608cc8364bb78bda2eda921cfc121f20c548544a51882e294289ec5e10b4e44f2919c2fd073a527a90fc3db14e5475639386050a01473ea49876f29c546d61f29160a2e710440e54205840a081c0098637113945a62f2952ea2830904ae3513b806a5132887c4092b391b761d186dc98030ea460050e987e65c12842c12d2c8541ae2f095fca0bf00f4aaa40e981d253fa82ec0351f810ef611d83bca0b708eca2a50598bea51aa828c3e1299141262ff9546a08f17d4aa9504380ee4f32810c07f2a0d3d361ef8f4c9fcb17b45e04fd38bda473c3094f898b0a375262fc40508020ffc62f4f859dae127c7794f4f87d206c25c7cb8f290a2e927a6d32103610a6609582989d8317b42f785eb176902861ac80a10e924d54282875105ce10fc17082e922ba0344a06971503862a7a75fc553067d3ac606e947a9d5f17b42f78a909d5b46048f24eab8bde1044aee4aa7a3ca2a9a743c0dd2d9138d62e885db0a0d37862ff858e9bb34f04b3e4dd580fe12126dac01d0026032a321c6430c2934f635486529a57308c0de4cd3a3561632141c2830dbd0cce199846684fb194c13e9688991f17b48f04c7f87be478262ac6370909304e1f49160979b59fc49e4bb7abb618525bdc3c9227d2de626e850296cb0f241df833c96bf30ac8928b42960b129c5f54af5a3ba10ca3b0c025002e033a050c7490141) (q (ReplayFast.packedGroup 6 0xe563d787ad1c1a0e5470d403f894e196c34286b911ea23cc8cb91490d26386496a803f1c2205fc6c4467b894e196c01b822f0f621ebc33d86810d0a1ae447a88f311f6465c8a4880f25b21a4c298877f03f607e437f8e1509d6024c6b0805b249235ea340c67b094e196c3d885db0f5e0f542e885c903c6215c2268653187e1a0435c88fb101e1fba42bc4a70cb61ebc706945111ea465c96c85310eed1fbe70d879380be36ba315c7b10bb60f542e885c91c8638cc229c44d187d092e6e084530c561e4c46c8857093608bc3f7824b006223e432b86591cea236cac148f98062447a46cc8570abe2362125c8f9289a195c32c8d711cea0a9412548f9845e3704229862b0f26215c3f7849b249d1fbe030944d1c221fbc0188d61054a54ec70c865911da23cc8fd92ef1c361a7c6d48e168fdf1fbc88f82a70cb254ec70c48578936018411788571b1200cc99287ef11b7203c13988fb2869215e24d806108de5134356825b045e1344964849b0066215c6c88d8f268a4c0c6ca8d9b0cae1a7cae08d9691b319f43d787768fdf385432b911e8f27114c315849b00c219f411787af0f261fbc4698e188fdf513434087ef265d1e4e31584530cfa1ebc469822f078e0f4c3c98c4324c60a9442b849b2601215e01880331ab51e4e33e80550aaa11b2315c4530cfa096c6e0820d0f5e350c31588d300da513412d822f078e0f4c6aa86590f2650bc29885551a72310c18b926305ca0b8c42b93191aad215e3d687830d3e161c6a988a3193632dc95e8caa8f2701b424389211a96355cae0869f1aa518ae12d944d045e353424b93031aae1a7c6a988a3255d114ea2686810cfa112c12d8dc1045e1ec42ed83d50ba20f342e487ad07a6078c2298d431a92077461f86a106fe355c6a9834d11463564315827319b628546a886570daa53fc47a92e50f0a1204666462ba89a1a0412d822f05ca1d3c9318d51061253fca2288f888a7513431584531c960a9c12544538c563704229867d08961ec42ed83d50ba217240f18c3f0f26215c153827324c61d3c1848e1d123a39f242bce152066397c02f84af22a91e4e2e8867d03c6112c2e487b10bb60f5461f83c707a64e5c25b942f0aa6310c93182a71c2a1e4c819462b845e3704229867d08961ec42ed83d5078e17441e685c907a6078c42b8c3f06fe18ac9cb84b7285e154c621926305ca0b8c65a8cfb07163362315d44d0d42174433e81e3089617243d885db07aa30fc32b868111b218ac6dd48d98cae51343408e1b1cf2399402f84af25664cfc47d82b7101e36049e880091b36236c6b948578cae08bc6e08453289a1a041068e0d00be18ac728869f1c9a215c47988fb2292203c99692b5068e35f446c8e47095e4f440048d8d1ace236e15280a9125523663d685870f49215ea2686810cae18ac728869f29fe3932315c8fd0d25114ea2684530e6209cc42b8e0d1c96017c32b87331c9a1a7c7288921090e12bca17862b0aaa154c6c685091c9d215ea26867d08961ec42ed83d50ba217240f18c3f0d42215c73c87332065215ea2686a108a621547388e170cae017c4908487095e50bc31593970aa6365c2848e7690ab1ccc39b8e568f2736542848e7488ef00c407d8090872b162c1a5c6a50f41083612d822f079a0f4c1be825d041a35147048e291b42017c34483951c6211dc3c98e1f10aa1ebc3d693650e6209cc49a834b1c55215647d880f1b5d1e4ea26869f1c5a17440f1844b0b921ec42ed83d50cfa30fc710825b1a8a0974714822f0f5e2154717879303f2456242ac6592b8238923c9d2630ba2078c22585c90f62176c1ea867d187e38841e383d32a76362c01995931c4e154c2a84477894e126c70f8e210d4a51321cac25b041a3514704805f1b420974714822f078e0f4c94e88572292203c479839508ee121c25784a70936389c70f8e21272e498c75f942e88ef570c717953b264a362a1cac25d041a38a4704822f1b424a748a488f30d12096c6a282a7072a38ac256939e872b09741068e291c1208bc6d0929d229223cc344825b1a8a0a9c1528e2b1ac613ac1ca849b1c422154a7f8e2c872b195c7048da1253a452447987830d12533435b885506971ccc716420d84ba08bc1a58477041a384c02f869310ae203c1ca8e3b006e024c2508e54872b08bc12e8e130d26215c40783950f25234e2a98776872b0974709805f045e0a946b68031011a03ec72a420d86960f4c1e6837d041a0e5413988d31b3e38541a7873319b1234e1ca868508ee08bc349914911e653fc1398dde872b11dc117873105ca0e5435d84ad094e383c71b879391b2498a1cac8f311f223ec8a4887f101e1a4c6cf805d069e0e546d7830924c6382a106c34b08ee0f4c1e6837d045e083417287931c2e1d2470e479391a61a1402f869322aa452424384af094e126c479862b0d6a19543c988d9861224723c9c7b10f5e078c3c9926316ce1a8471f420d91a609cc46c86571b56083470a48d98d0a1ad4479914911b212b434989151c2d236646c805f124123666cf834f19b1234e342873104e6234c70a8d9f1c2e195c39c805d122a1ae447988fb23f6203c46c8daf11b52456253849b11b7215470648d38e6209cc342805f012e4524479820d1b5a36ac9598739094e126c42a8da484e71ec4139420d80be025c8a488f310ae) (ReplayFast.packedGroup 6 0x25cc226848b093a40024b9c44d089625147f984911fe125164a2844b130628fc134897296cf170c21a4a4f8d0653fa51fc44d2005260e2269003090e191431e86cf089625ce4b990b9091a43924b9c493091243124a2cd6d089a112c4a28ed71dc212247734945889a112c4a28495094242d24a2c44d089642e424790ce8c8717bc20486428e5f298c22887e10f7a192c31e86f908a21bac52e8d8b2025114600d864b0c7a293c22885e30df2260c37590130a2e2512228c01b147e293c22886198b7247ca228c61912e6178c6b8864b0c8a113422784510bf2177c39780ae949f006c52785e31311293e93d8d91003628fc5278d8f089a112c264874516cd364630c8a3496cf17e4ac74a4f889a113c2e88df30e92140251fc1a113111866226844b0c31006e226844b0036293c30ccd9116ce1864adb8dcb091228fa5b3c44d1b9a12342448daf1bb518666d28d91089e11445b386190c36177a5b3c44d1b5636bc5b34da59b2211348068da5091628fc8134d919b2211342258dc71ffe3fc46e284911b1e3fd2332c3150cc936be80d84870c8a18f43a886c89b57127424490029b4b11342258fff091240326b6cd6d089a112c6d24da9894e55626d2cda51da6124476a4da5893a122c76f4d6d894a35b26becd7d2bed36862f98403038d367e756960c9b370e7454c4d939b2e5bb26b9c1df03c21fda4d6c40d26dd16cea609598803726b452e801b0b6628fe6e78dd11b1e406a2d9c5b31b26006c8078d6f147d16ce51a8a4f0b6635ca527ca5d135b364c4d688df106244d49cc84eb2b3126b600d86170c2a16642f485ef0bd617b44d68d9b089a113c6bd49ad935a293a6cdca632daa25726cbc0bf28fd364e00d8d9188963fca6c7c61b0c3245aa6c5cd8b14d53606202842e8037257400d81a90052033422580bf1b023c2a568c4e91ff126b6ab7844d15a205dc4d64d8d8a2a25726c5c44d089e144c3028d7b14c536261f68831226a5af49cc4d8189ce139457d4d7da30256626bdc71b0a0135ce22584510bc235cc2b18d758ed2045cb524d73889611449454d718f5a17ec8b54afb95f656626b7c5330a6a5a926b6c44d089612ac24c90b286d3010cb2f436786d20d9a332c6670082488c3324d6781ea0232048c05b01f212b40484d6180ba35826b1c65d0d6d358601a9584914b029c07a88a49a7b0fac8b34b6796ce40748078493200534e65d9859d175530fe61f8b68999b33347c58573201533362b8856f1f2d330e6618f690a663dca661c5370a6a3fea61fc6b117792d9e5b39011092e40025b3c4a90922401242bc5e10c3d1dee5fb8d290d62342235fc04108b500fe01f8dd08cef17442eb858d1a86355c6a48d4d069a15bc66143d587da2074acc403f807e19dcad783d51bbd1aae30587e087ab19dca2688570cee50ec8dd85d10b921dec1ea87ad0fc235b4694847b8a2a2baa1eac67723760f5423d84c51a7d11ee01f867727d60b9c35f86e10bb617442e486ab1a7211ea355c6770d7e5134355869f015d1aae33b86bf289a19f422587af03c61c5c35546bf8cee00fc97e91bb07aa12ec2748d3487ab1b8433b944d007e4fac2e885c9010a35841ea91bb05ce1afc26886a108f751543a943d59ac2021401f867727da0c24a2691bb2876359c1ea873508f613443508d6288f71a5c34c869d1cf238b448e8e1687ab358433b943b1ace00fc8dd847b289a19f422581e307aa215e42b8ccc87ab02143d885db07aa17442e484d10f2630fc5b38e6c88f734f43568d61010a19dca26847b09a1359e33b867d00aa00fc2e485d72b49358633b803f0f5a34f46b092fd287616cc3f08d669adb1ce47374d6789d235d26b0c6771ac219f422587af03c61c5a6b1c7390e6a39a26b0c6771a7a12dc0574d3da37619de69e86771bbd35661648e349a7b371c2728dd099574aa48c4887a8e5f1cbc16685028cef1ec433b8caa9a734a642814ccd8d2e02ba655c2a70dfd326e34c834a991b36ec11c8dc08d4f0184992436d8d4e0db43d14c438f0e4b925edc06d12412d9e7098783079a0f4c714837f046e0d345ed4a158f621eb4165970092570144a114693846e1a4a48ac7ad0fc123e69068d4b0936391246dc5d10bb6142a46cce4729123972451c11d0c69215e0f1867104191fbe8e5957924711eae02e8dae8f271ec43d7844d1a7900fe124803e8d031ebc3d686a70f410e563d787ad072919ee3d787ad2e4518ae6a584a91a990e5635285830f4100fe12c803e86971ebc3d687a10f4615b41a3824a807f00fc12e8dda857354c4671424ba6a6489210ec5870f4108363d887af089a53a201fcdc1041a096c125803f1a86351c10e80651a6e096c6a5825b09ce34d4139c04d054a492210ec25b043a3524344822f0f5e1eb413988f32292025c9968d57068e515a139c25b043a352403f865b0d1208bca278d4d0b0a09cc6ab89210d6a121c45193631aa509ce3d787ad0695087611782b8807f092c117803f00c24ac424d8687043a09cc35d421d8936018499e403f84963704106822f03c600fc705805f043a1a4c8a488f3072a12b471b43958d124554139d2b30e6209cc71e421d9c661ebc3d68e430c56162c35289190caa1eac2438347043900fe117820d1b8219ec01f84a70cb61a0440788fb28a20e52340c22f041a370433d803f0f26)))) (q (q (ReplayFast.packedGroup 6 0x31c468782750e0e34cc44046d98dce1ee21dec689007e1ae447988fb2292203c9e9870b04ea39647018d33006a07d4043809107c60ef210cc7ad0f0e3442109c03f047609046fa417780020e541878df3015e356401f87ad02ee380c70b843f0d12017c99691490fc623cc3988d6282ef00041ca830f1be600fc3d686830426017c996817722923f04479843f0e6e561c3f1874f1c01084e0578dba82ef1a0c996914911e61eb46b1800b8e6256ca000c01b11a60e541878df3015e35641c4803f1a96350c6a98d411a6210fc0ee86890e6e197411a8d632b8223d44798d49236e452447f88f91a6e01ec52580b5015229ac005800100d207d40438d3b07c60a1c48c8d570426086415986d90562493417781770e9e12146a8864709ca410c0278d468db31eb46638cbb0f7e1c2c21692e511161d64440421387c6002c0ee821306ae0bdc36c8c430e211b6636c86d5289529ae01f8d41046a1a246b188f322924cb41a3867b1aae4a7469d843f0ba2172492381850c3d292e01f8d411a6a00ec0f980871aa20a1c500c74f0df9234e1ca830f1be602bc6ac85db0ba2234c28348f9856e019499f48d3807e0f1c2e883cd00de060421f82651b3a476c6dd8dd11bc636dc03493430e6e197411a82b1267d0e565008dda861f28046ed80af061e383c52584ad031a350a187cdf3087e356401f85d1079a1eb4344830f1f82396432e82351cb61f8c46987310e9e1ad472b88f511e646dc8a481f31ad6063447c8d4b256a4f4c6bf82b100f62834926430f9be6280421f924711a60c3c1ca818d14d50c3e6f9843f248e234c256830f031a355a469c5d10b92187a187cdf30f5a10fc24f84ad071200fc187876911a6351c6fc8265046a2f9c5fe84051c69234e3d7867911a50c3e6f987ad087e1f8c3a78d590712353c0c68d550eae1a240ee803f0f5a354c6a08d311aa208d436a94ff11ea23cc8db92e5229200140058a69144e021c0fa821b0f7e0f84216830f14af295c4464d59887e1d242284d4f807e197432c8e048c5718ac25684af1ca502be6f980af0e922852057c25114ba02ba535c8f91caa353c24a8e4894bb3564a0646bd8b92175c35e4a4b9c1e12a47084a35807e36da514c5310e01286e35f81f50a62562a500cdf304ce4dea4f4c61f0fc108763d783cd0f5a0f4c1bf837d0d3208724eac03f0f5e0f1c1e9866d1f1e5aa24d4c34d1921260e47a94508e5f18dc3d0464f8806192e1ef96a30361158629185a70ac119168f3913122f5167e28f91e08a131064a5c4501879e0f0c19d44518f5a1f8a227c1ed0525113685190f51dd63dfc284907c889704dca6a401b8896114400d8a5c889716642268d7b08961402226c44f089a14062cc8982889b167c3c18d810a0227a4535840508a22974397844d0c7203f406a814b2669167e6c0859f14d518f61ce94028a03456428089a88b3f459ca4645019496113c2288a5d13d228d42cf91670c71113e4f48a6b080a4564397864b0c8a18f4226844f0c9e2f3c2828501015e03542e98b7f1b021c94a46912f1436222c51489d5086245941ed8a00a2d715d48014db187b6535a514c9e9080a5d42420c41d02ca0e74a0d4023917e22d200dc01b1452298c3058a6b1082008a6c0d1591351298e20285ed1cf927a600d8a28931344bc89691131b6253724aec3df1b0121063978d7b1082034a4aac41f0fa921063f5801b92ba25544c4916b0036298c4d48a6b0822210416c89e89313008c4aac72f089a255491f898892ab2554535916b14c647348f6870913d147b68e6845114ba20b420789e8a39b0b6400d50f7882643da8d2c3992385462620793aca2df3f6c81c82b71ea945ae173801aa2cf0354397844d0a09457e2f68d90a2b31cbc226844f0c0e14028aac17524ad43de1cc941aa16b0e9caa0402990021ee200dc02900353f8e7788233210500a601483f30e5e113491f965292ab11342288a5d0e5e192c322863d089e193c28085050c0e25541708b7e9437286c535878d14951cbe397845114b9363679082351e691cbe6c6872f0e92406a7c7cd8306753dbe28a901a9ed3170c2cb455d8aba540a71fc4e71ae3139478a472f9ae2008c39786091c7d3b5e3f5901a9da71004218472b9fe61cac8094d7188a229744aa864b0c7a1be43f08d7121ed3afeaae960c8ddf0fa43774eada2e2072274bc6eb20252556289851512a93a3620183df086139f61f091de9cef0f7c9d04e7587c24e82738c3e124d9008e302844d0046113c01492070a012b662898ad89cdf126c76a4e5d805625f271fd5d9229e38fa4c4c1a31cb9006e00d89889cdb46943084e6b873211026bdc44d089e18146bd4e69881a4b1a730c7792bc21dda72ec7ad2e2539363f090349c87330c7b74e1587de385271fc6450c9e1e9c3d18e3b884a558a27ad61f0dd624bc45b84f49c6f123c7504e3587c2531a719c3e7103a524a714d15f2925388630197109c3b45bc8b04e1585fa0e6419f4e1385fa0e64209837c9b9707e41a04dc5a0463f8c18a8fc29b63052c6d7c7830b2536aeb788e969b4b237c89a94929b23145430a4d8f8bda53724a2c7c3239a183a225c63d089a112c26589450c8a09a43654d8b81823c526b8c6eb14c525164a2844d0896132451a4d6d999a3e3a51fc5f70b1d260e4a28a3492e7105c8f64945928a) (q (ReplayFast.packedGroup 6 0x6c072462f8036201a315c01b2975176e00d94de8a17006c8d14131803604c2275c01b2461114600d8652805b006c01643d380ba02321a9c68900be08f401a80930cba4b021a6c05f20b607721a5c7e1016d087632c862f265d084e07c921082ef01449f8413384924fba000c177069a084c0998001007e0f1c1e683d31b7636dc6e084eb1ba212b424f8d3f1b8e48149a5833d043a0dfc4d48dee82ef0d3410981330d5a000401f845106a609b4646803f1ba236ec6db8dc11af2197403289211bde4d2c6e695c102ee0d2a228c00102660d3464686ad007e11441368bea805317b40144451810a03540008133069a3234109803f078e1eb41e98189067611446dd8db71b82361c34491f1062646dc6528c9511ea4cbc1a84451807e0f4c1e3833b0b9236dc6e084351b0e0c4c5ea8b25157a0b8cb8e8c0886a70004099834d06a50d8e0358474869b11440008213079a0f4c1a6807304a6060c1b1434d9be600040998213069a00fc6e68db7228234fa228cdf30002114410944eb9b9a124c6e84451869a0b2c16488da877b0124233434d87a648e42c183cd0d523e241c0919b0fde1eb416e82df0fc509d6165919a8427084c000803f0f5e0f1c1e9827500020d321b1d3c7070208921a6c3bd007e0f4c1e3833d194608746db430f806a01740494213877a0d340f28133000200fc1b18dff1c4e38e42758793061e203447a84511232369c6b082131a99114601f8dff1c4e08fc32e95891cc90c3e01f8dff0082389c11f865d236e07d4228830e89d700fc6ff8e27047e19743d78e4727ee4994184830f11ea465c35f85310efe11463398e5f09ca394a1b1c3bd069a04cc0008451146a371c6e0865d0f5e17443d685d7047e462c27585db06c6393c28580410cba1ebc8cb91b70d7e07d429883090efe19cc72584e51c89176e32e8d491aaa4fdc932830911ea465c51486be89d713ac6e6450b91ea56248b68e5089d708fc9f9918b0cba1a1c9fb9265061223d4479919723f61afc95b85310a16218c275450b82f63672275c7af1b32356c3bf84eb0ce63652228ca35069a07943c983bd026600046f9821308a2142c3988a151b8e08fc32a85db2b6a212c8db880f11ea21ecac486831aa639e43d589191b59176e39882870dfa21546f1450b83ca1e4c1098451047e1ab435d88f511f6465c8db880f1a1a084c0f287930caa020491c86a9007e1d3c3a4867f14ba0b7c8d4850b1a8e35840b68da28a17010450d44519c3e351412084510e9e38ac2728e2488a301042288a151c5a1a0c65593651c5e23d433991b71c561bccada44518e62285471686830e6632ac71586731c5d0ef6099834d08a20ef435688d888a3125c2548e45077b084c315434d82660d3431581330d5a000401f834d04da0d4e6468bea869b37cc1a9874f000204cca4f83bd08a21af41a6445180920d321dec17b07790d3601f8dd71b6e36ec6c38dc7069a4cda1decd9d1b7637044878dde872f0e2c21543958d12241a1b5c70124ba158a1a9c3531be50d5e16b80a486a717442e487ad13d10d3611f82351c1104ce6f98ddb0ea204cc13486d0861f389c18a8e62843b0c3c6e041478de61bac60641339bb637cc3a8800102661b440a38d4d1a8a1d4401f87af078e0f341e98255043a3554b54942106761a6434d937d06fe52b433b421d8036350c01f8d411a8a1ec43d783c7079a0f4c3b48315067a08746ab8699072a328c4fe86530cde532210ec783069a0dfc6484147807e35046a283c707a64dec4ea8255067a35546a1821d062a528c4d48d568267376c6f9875100024dec117813308a227542148de9146a370401a8315283e212443f83968267376c6f9800126f60954117803f028e37fc1ab813306a638121abc03f09563f021a9c03f1bea017c6fb85db0ba217242eb94531bf219bc1a98dfb2606326c7034353807e37d46fb83cd07a60e54106837f1c0e0d3450441479bb637cc000937b04aa08bc01a83530266051c1ca83bd06d638c41ab8e1a86d700d40a38395077a0f4c1e6837f007e0f1c19e836b1c4e384418a834d19150dae01f83d3078e0cf46e0836b062a24721dece2f1c3239ecac1921b0d250e561e683d312320df4a51436b9c320c548c589f11c1619bc10641479bae370401a81471c9e38341abd41f108e560a0a3c03500c244ec406880b236e47eca0f86911c32326c73d41338036376c12a8df30ea2000401f85db0f5e0f1c2e883cd0f5a0f4c2eb866d2d5250843bb87e3270a0cec32386990d3614c40998147234a0b742c6850b24b6288c6e68dd71bde55d46ce435386a6375c24c8dcc86a7376c6f987512406375c2528dc6861f0c546f44275a6fa19e410cc33b0ef1084e129938114b9077602f932082ef1a7c6f140af895e2faa005c2c906d500066f9803f0f5a0e54000865d0cae567c7004001800237cc057830f072a084c0bb8dbb00be0d1c01f81dd001623cc47d91fb101e09d410c8e0684eb017c01f87ad0cf61e942b692251bfa086601a809280171a243d6800b0d6d07761ca80af061e00041098dbb13060d4c10c8395015e36ec34481dd236e09d49724353861e28ca10cc0af061e0e540008213043205da13acdf3015e356418783950002084c0bb8dbb06a60d5c1c487ad077a2fb421f8ce507c210b4445888d226a1b6461682d705ca) (ReplayFast.packedGroup 6 0x2472699c30302be495a0f3c1e703d21eb420c83d69a6302fc57d4ce588460f5a655c5e32941326e1f09696991f16e4312415b8806056cb1040f787be100c2f78e77086203dcb464c8d8a2a3c3a645c1e503c63c147838efd1e263c5c15b823513612a662f6942c93b70f7cb6149c993b610ca4b6c96d017a27224f7c405191d27b61f295ce828b05144f7838f13d9299e2d691f293b7285c1c589fc93b316bcae84985886e3d1a4a0c51f275924661ed87fa91f303748b848db81ba080a451c1d9144922660f281e703d236e47ee8dbb28911ed621f8fdc84335bfc6c741d983b24a0451d863f0ca21ddc4c281d904321ed41ef8389073a2264217888d1062458408b88db1e9a16bc0f1899d07aa14dc4e8828d1f8522661fe956312311ed69408898843307644c282190f6a0ff420195631349226651d977f13f91ed631f86510ef20f7c2188b99111a19a44188898843307940ec89d9077e2a64ab18919130a078c1ef843111462e620ecc1d9130a08643ec86470ca249e4a94897c8433086452f87b508060ffc4d2948f142d1ed637583d484330e245238a5f11f227443da89fd12760e2c41d8a17291e08644d2814b1b411ed61fa87b491f3586c4ac48db83d2078c98948a38ed2223446d83408f6b07a40f1833d1aea0cea0ecc9850c8e19443d08c8b14ce101452385f10f6a17c44a0840507be0764a4789a51ad22f541ea899d11f23d34445814b02a2197c897912d13b60724afc950313fa029c3c487850daa228a3dac1e503d20e241c1837f02960efc20e89d9134a27f43da81c693b307a40f189d89917299c5238a17163b1e3495e4a078fb25752501c5fb2a652406480871293b707940f481e3073a502c1df89d9867604fc58e49b390ae1784a41499dae5610ba4cac14b0af1246620183ff13312266afb81172279213e2f687c48e6b1f1439a86148cd327f43b78a3a836707940f187cd03650a56497893310ca225414a83b70859157e1fc80ce8aaf4ef47498fd504663f1222dc14b0815085605e8f1483671f444d94145871a0e44503402183ca07a40f18ce500421da40d9814506fa08540bd8340842b08544fe4145842a06cc04280210ed2339464d81e3083e107420d8b65140626540a289d92e7245ea10ac02119ca326c00c81e3004e033c10a42198c8e079432881e906fa0e0c20f87a0842b3c1418a8f08836733940f281e903660df492b8413083e10744f28a2514ce19144d241b383c6322c0f28ce5004208bc64d834719563c147838f091cfe199c18a803503ea21144259149101e4b3c3498f0d1e3624642439582804333946458c9b068e00840d9841d083608541df821908b619a42af863f0032194401385570ef2070caf080ca8aaf079400c80270376155a334c63f0ca21dda2abc17b01963c0c7838f091e223c2c034939d04d23c4a22dc63f0ca2360a10cc63f0ca207a40f18218836700846728c8b045e326c31f81e5003219440f481e3004e0d1c1bf837d0366032c7828f071e121ddc298884f0aae154c77f8f0b1e0219a4a048845109645248dc92cf08b63c342438918909f326c00c8027004206cc06586510c7e0d1c6458ce503d207941bf837d0eee3c2478381e31e0a08bc78888991dfe0c4c0b6911103320e144278f0c913314c42af8f0b02f601043348e7f094a226496c487d862621f48f841b38c7e19447304021804e00646728c9b1e32032c6f48c8d1a62008420f841b042a3d4c0d989db133906ce53389a50c8a27920a2c99501ba2762010c027003200840a28de903c63f247f58de703ce07a40d94d31804e006401081451bd2078c7e48feb1bce079c0f4841d03670f5c0d98f73062627f2687c4ad202d33961d18c8a93e327c42194c8d83423232645c9c11916326c00c8027019e331e0f281e31e0a3c1c1188f089917326c0f2802103c632ac6af8f051e0e35744e082350466322c1798f131cfe4f5c3a68f0b1ae23c3a655c019004e033a652c0f51d51326e06089d0992b0efc1be4c8d88260fcc8bb4c8b882610ee21d917698e326bc05e8964989f261405e89d098871e6c3e7471d8e3a1f5a616c6f30dd62aaa606c3ed0bde467a604c103103e18525f6c01d002603325ead597038d2af617e839d067d29ae201969f1d0d297621092ea94a3100c1ef912a9497100c514c6f3130521ee210887a94474c7c28287c182961c0c3e04a1b8cda466250ac81f020527561f985e323d6275421a4a098a5605c42c844518f361e5422849f1a3ba184a4f4d12912b927569b587ef2c1526a62f78e8693070f84a618430924317b44009492923b11e46f0490f8bf61f7420c87d291f30f7c70e895c91b7045c41895f691b3115427648d3a25e444a3e7c6010f9d21ee2fe92eb0036476a42ac4050f21211e2f195008e431c9c3908450900f027c04d802c8fdf02a4025801a8f7f129404a47b1a27e0efc0de47abac6255323d3c05b0062359a3ced0191eaa03e47534125abee04949cc43678d460b2c1b382268f271e9c3ce87a08037006ca2c43c580360f123c3c01b14a1051600d814484fb006c13e417d803605f2391c01b2eed1c5e00d96ac82df006c0b747118036313a383c01b26751b6600d96e282e7006c0b946bf80361c8a35ec01b294d1a4600d87168cff006ca15467b8036596a33bc01b2645194e00d925a81cb))) (q (ReplayFast.packedGroup 6 0x3c6c6c08d7f20793606489804f1e361ae47e5808d205a08d46b88d7b1d4e017c23b808784ea154c046902d0cba3dd401e880d101e46dc47d808703e61adc14390330e624ab26bfd05f1096203c23bc4772031244e35c8fcb011a40b411a8d711af63a9c32e8f751afe40f4489905e9aff023481682351eea00f413a86790aa611ac25b90192016067c1098f549af7063413a4d7184ea225c6b5c08d02aa40b235cc275011a40b435c818d1aaf055475346b984ea023481686b904763a9c26291ba8d73015433e825927ce3c6ca18903d04ea02348168f750d72225e0c68ea68d73196402f8039252e1ae213ac08d205a3dd46f69025112e3a9c2578d57201609d47f6887d1ad63f2c02a9431026640f47ed865904764a326b5c08d205a355c80582751fda21f481288971d4e12bc7ba865d048235ac9468fda9ad7023481688971d4e090432e8d57201609d47f6887d1eea40942578033232a02041288f972536503402e9039059240643ce925090fb1a243418fdb2072020436dc251253509d66ab900b011a40b481288971d4e12bc7ba82430db63f2c1a993dd10fa3f6c341834704ea40e236dc08d205a409444b8ea70486355c80584af1eea37b40998fdb0d124f4440788fb25661aec8198731054e406439b86db2071355e7ba9025112e3a9c046902d095e01846ab8fed0486359e91586a69aaf023481686871eea409444b8ea7095e00cc6f691411f960154a18903d0cb214dc88f93e504763e5c7ed807d0455225e81288971f96359c805808d205a1a1c6ab865d1eea35ac7f68d71115223ec35c86b3046a3f6c9c08d75a0721cdc80c4d71811a40b434392b703023e5a6b5c23f27b9359e81288971f96355c046902d1eea3564117825304ca3f6c9ef8fec9ab3012425d976c9aaf02348168a9b8952406244bd5c9206619f412d93e7112d1b362a9942e869b121c35d4155895a4062046c34d0cde2a6c261808d1d4e5714366408d9eea0d3454d90191eaa02340aa9377282d18a6978903882ab19bca0a408d81f200cc02d822f04ce097412a8fed1f963f6c189808d101a05548db8f9703ea2494314900b042712541094a9b869a2a6c75395c50cde131c3664a9ba04a0d347ba808500662a6c6a08267033135067aa808520321e742558d4120164b9c3a890409a83016c047880b23f6489c9788fdb258a40e254dcf75204a00cc1a68f5500b6021454d8f9700fe01f48058fdb09321e749164a9b810a052c0c848c99eaa016c0428081201633343ce849911910d367ba834d00de01ec03c8ea720163f6c0198a9b1f9635048128d570932359c90792249a830974261937b20810d366ac8fcb069a409426191ba869b37b46ac8fcb1ab6402c6a08fdb1eea0d347538033093250646b3d2df1e36017c04780fb2031356e02a940e9ab335649798fda9ab31d3480c4a9b869a3a9c11980350cde004c03b807b1f2e402cac9902509864b2c95f846b1eea40f429888f3820e4f623a6c19f205a0d34753823311e6099c7f6874d090e1254255900b204a487427f92cb0b0a15b481c8f75276a3e5a3a6c19f205a0d3475388f304ce3fb4119803500be024c406880b236e507c81e874d1eea4df425c8a9a8e9b067c81688f304ce3fb41a68ea7006a017c1198093101620348db831303ea198c819874d24062a6e9d1900a91e7067c816834d1d4e08cc01a88f300be2a6c40580929537067c816834d1d4e2a6c25c900b11e64e8a54dc19f205a0d34753823311e619bc54d80fb260a3c6a479c66f092a12ac805941520490d36037826927ad067e1a68f1b009e02a40cf90330e72356c753806f11e6121c25480a5204a09949028183031235ac7f648f380de013c11a86890cba1adc47a88f3236e45249d1900b097602941328fed23e2501c6ac4d5b869a3c6c054819f20661ce40278235006a12b4ac388f5236e021c1439248869b03546f58d5b1d4e017c25680fb2b2a0d326adc2350cba01bc6ad900b00da11d42499039059a35c42629025046a402c036865d08ea40e424980a31ace3fb49d490409ae3012405282651fda359c8129205030606246b5d03d1f2e4a247ba4d67846a1a2495d93dd1ab1356e02484bb09d24d1c8194d599eea23fe0bd8f96855b3fb411f8fcb2b9240cc15684c51ffa139480c42ad847e3f2cae4903304a60ab497e8897a03213a478d42ada04a1ab47fe84c9090e40641568fdb046a3f2cae484e520650ab632d822f2702503481c82b10e6e1a0c27386b31e3623d4479919711fe225c3898f750daa061c8198fed055a08fc7e54d5780ee01ec6664d558de651d26a9c3a10f49354602e92972b11353e01b84a523a135361ef91de9a8b18046a24d4b848650f21aec3db06b91af603486bc826700fc0994177807e05da6a4c1a322c5351e24f8da8828b051499c4d4582da5dd26a1c5ef1d75350601f9426849f00fc1274a098c06282238ec4230e392d4620991a48ac317842b0428d8bea45ca144c28d05110d262038348876b101c5a841f1876a07c269dc1a32cad03ae20380ea86bb0e2c1ae46bd847256f2348c5ff0d79153e200918e866746f4199427d8d2209f21e8c3d10a9d0af61ed82bc91ef0facb0b422b807e08aa36bd5e10dad0cae01f832a8cf70ea447b41e983d219ea69bc60108a21f4a5f4c51b0a3e2fa269ac5230b52) (q (ReplayFast.packedGroup 6 0x476a005cd61047a413a004c00b205a00249ba8ea680170024753800b02f60024753801b006600ec9f48fda807700247538f9700aa22ac42c800b260e061c7f6403380763f2c00d900b00123a9c01990190cba002c0cf8fdb02f64e040c38f9720720ab41b1405580123a9c01984c5204a121c00d900b0d0e002c95b88fe8077002c01d8033090e006c805868700123a9c262902500aa3e5c95b88a911f6406447693a7045e56bc819405580123a9c0bd800a8037002475395c5097600cc816400980aa40b402e8fcb0012356c805400980160154816805d1f9650947f68ded00a6021c7cb824f1fb608dc08592cb204a078c6f7849901123d5403b87ef00363c6c058803100125184405856d22924b3c1a38179039a152ca1d408980ba3f2c02a902d1bda002c02980871f2e093c7ed8695284a3fb411b92df1e3640640188212810f002c02a902d259601747e59425010a052c0cb405d806a002c02a902d25964094029940f2016406402e8fdb0466564c34a8f9704263d5403b874c80bb002c02a902d25964094029940f20164f0481e805d1fda00d412b808925e623246a0405d8cce00d489d8315047a511a02ac05d1fb6015401986ad010a002c80c84d1010e1554a1d8fca810f01747ed805520161a1c120803504263d5403c808680bb017440788fb047600cc243800b278240f432c945080bb00cc243808500ba3f2c0ee9019033e1e7202ec08d00ba002a046c23b0066121c0058fed06a63f2c0f18091011a3c6c152953b207a196435e8f970fde121c042879d012902463448033090e002c40788fb265e00ea046c05f090e11da02ac08100a9021e00580531bda021c12182411fda08ac7e5408780aa402c34381e50066121c0058ded010e40e435182cb253609247e580352032084c7aa808d01f63c6c3f781d3045a4932046c0352aed021e02a900b010a00cc35684d100c2002c2aa901908ea49ac32b8f1b0f2e40ca02ac1e50066121c0058ded2032015481c86830e6e04cc7e58241006a358c47d880f01223d54164940d04a23fb46b080091f2e1fbc78d405580aa08bc94d405580aa1b6c7f64055801637b409982cb1f96466c01a834728b600ee9e0903c8067002c029937d207a015404380331d4e46ec7e58035283e46dc47a803b299640cc0aa86bb0e72406201dd1bb1f96021c005937d207a01540198ea7006a507c8db88f51092244418a85310aaa0874257902480670234005805300763f2c33e942f049a00ca01dc159204a0234043805500164df481e831503b614c401d8849236e244447a8a9b043900ee005937d207a507c01d820883b7002c046805500a6532c81981db03e608264318f1a83b7002c02994cb2066023402a91b711ea293c9c0903882b30624005408d801650a48128a9b010e1ab4005937d1fb61a2481e80550cb24cbc35e88fb1f2e203c046817b1d4d02361c4800b17d602141368009285e3c6c09f82a524c5021e0058fed010e3f2c02ec25900b9021e7f68087011a09447ed408d9fda0234043805500164df481e865904ca3a9c01a805f252e5142046c08704ca355a043c0871d4e055402a8bea810f061c0054055801608bc02a8fed00ba3f2c12081871d4d017633e892a80ab08bc0058053047e3f2c33e942f006704fc105400b811a40b413a800b1fda021c019822f048608fc11c8ea71f963f6c02492050cfa50bc104820b00e60a8c1ab923327c500ce019900b010e01547cb806b00ba002c7f6808d205a3dd40ac903d1a964a247538fdb270240e423a901882b3021c019900b00163fb413a808d205a3dd490285531d4e50bc24d86a72b563f2a043c0332016002c7f68275011a40b47ba8487098a3a9c12180611acd015602a805d84ea0234816865d0cb23f2c366903c80ab00cc805800b1fda09d4046902d1eea352c0c18ea6806700cc0058fed04ea02348168f751bda37bc25b80551f9604cca178fdb0aa615342a18239207a19649448f971f121a8448f903922de3d54032901904361cdc47e405584ea12dc019800b1fda02348168f75007a19748f8823f236e23d402a8ea7240a40f435a805d1f2e4a247ed945b0d52094c96d405d9f121a846ba405580163fb4046902d00aa3f6c6b5835280ab002c7f68f75011a40b48f8884b101e09d4a198f9702aa3582019c00b1fda09d4046902d1eea37b434386890d06402c7ed9039096e04cca19923927020b2c7e58f970ada3a9c8cd91f100ba041c1a3815880170234816800b0d0e21f4805400b84ea02348168f751bda37bc35c8fdb04a20634753800b00663f2c02a867d282204cc11593e70412402c03c8f1b0536126c7aa836701ea18a2005c2750d723f6c128818d1d4e0234816865d0482021c94d90391ae2002c25b900b2032018423a400b8d723f6c1288275031a3a9c043929b20720234816824100163c6c9a290330daa1ccc32e8f75007a076c4dc8d6311ea46dc972905f03ea1d5481e83090cf21df2043c08d205a09047ba803d00f202047aa900b04264062005c6b91fb6094413a8897207a48147538d6b010e0c3c9938f971eaa3d0400548978d723f6c13a808d205a3dd482f88451052244c44b848704a2126c8059195239648e4abd8f9692273dd482f91b711ea02349ea902c8d7302348168f750d723f2c11a8d711af63a9c02f8913009e) (ReplayFast.packedGroup 6 0x1e342be45c1833a112422385c11086071a317c47926122f3a315c5f514d118a65b881c7080628aa2e6c5e30c3d13d62b992bc851b16e414684f50c4a1f7c51344f5851a16e48f986250b8a171c2f186290bea17cc2e684f50fba18ac51044f587da110c532895f0a2e13d2314c19d08861124223886d105e22c449386291286260428b94bc8c530fb4b76961f12a50a362dc828d0c4913d605f84f48bb721b44938628851b0a3431785db0b7247cc2e385c50bf210a43f18a4908f22f3c94191ad0b1e1d1438c932b09a20124313863b02da1e8a317c5db0b7247cc2e385c508061f643158c9b148918ae5e787c9250518861f086288bb716e48f985e30bf21e041f0819d0892111c2f9886d105e249cb3985db0c421f64314d61f14c11886520898b0a6e57da2edc447033a11242f98821107624e420197368a6b1e7c2c9428d8a6a292423c85f90b7206742248445088e438453391ad0b8a48fc06a92830b1e1f240a58a690bea4dfc14645d18dd656622e6c96f0fba262a2d9c6eb0b6515e62e088950659157e23c8a228a6b17cc0ce8449088a111c2e68a190a6a216c46185790aee052c3c185c1110a20dc45f85b90ba2157c4c345d188861124a9289ff0ba228f43b7853a8ba3469c09c81bb13a6064c0c883c1077e0e241d18085070e270c10781ed048917362f9819d089211140a985698af2118c461455f888611148018ff52bee12ec08b81908a971f743104535833a118a285c6032951139e1f79220897f1814b3444bda1623bec11b908a826317940988568896b02fc47c8e8688ef457c23ad19313d9118e22384491041114e1f0962f2ce504ce03d921c816302c4099445198b632ca21dc6591a9510de2fe816f23b50f1630a85ed0bde2f021ddc6150c2e17b423043b599c6572cb8b43778ae615bc7cf43718682517c0cc41bd87f206f21b3c2f729c90d8e1e4917886af224c45c888b225a10142f6873513050d4e28f955e86933e7c7d2856f1f45006600c8d36864700643f742ad8032201a13ec0190e4109d600c845084bb006443d42598032275212bc0190789094600c8786841b0064106424f803209f2126c0192c7d05f600c817c84930064391422d80321c5a115c01908a505be00c816e843b0064388421b80321c1a109c0190db105ce00c81728417006435f420980321a42103c0190cfd079e00c8d3a83cb006433b41e38032194a072c01901c9076e00c862e83b300642ed41d38032142a098c0190261073600c862a805b0064016406980d24b4a0d9c1b703720efc0cfc5c323b505de25f934882b7178c98b4159807a23ca0aac02b2ba90516a9e8145210e08cc77b4145848208d476141339c7e3c2a081d13501970f84b0f40b18e5638fc56840a79d6e41bc82a82331da102462078940811b0c8c1dd8102811314548f140278bde29aa010c51f27350066013808d01620b9c010843d087200640d091770b92594a00cc08d01620b9c00c80270196008421c843d087e0ba44ac88990112068c8bb8a351b82357c1188c708113256404680b105ce006401380cb00421d243a882e905c21934323863f0ca22dfc6278c8a8043023405882e705c2256432686470c7e079400c8651004e05145bf80a7004202240658133012225b43a18968812335740488437198d04ce01081e5131e264c4b08133133102264ac808d01620b9c01081450ca218fc32682e10c8e2dfc05381e507e60224a76815501ba5aec4cc41559ede277a044c1e503c63d147a1808904622612053c2e705d20b844d8898d033a26bc13883eb01ba00846bb8d79136a0ed4417954d12ca0fcc0539177138a10dc8bd83491e8d051604680b105d227044ac808d01620b9c20b81a30032009c0a280cb189e02420a2c417034607941f990e922ee174451a8dbb23b608cc0c08d3e826702f41088f0681c35254a4940b1816203847b78958816302c452c40e18162296404680b112b21f9451280e1004200ac4e4888d226a326437989d081c32564046875103ca078c1728853138102c60589525114502c631f86510ef228940ec80b10cd214c42da80e08163023451281d90bc652841f080b10c7e19443bc89590c9a191c4fe89a5148e056c50b802105b62dfc4f280dd1ea503862f1861f1476173493e40b1944a0764a4785fd011a178c05892370c461d4407081e503c605fc0c5818923b61f343e883fd028a26dc4dd8e33036503862f18019004e10d42af92dc816317f42da861e814f06841f981e6811b023452f409582965d1a048cd5f0876331a046c9590c9a18fc37c86eb0a2e404a044cd771af245da043c1ed1f9102067ab8ca51e3901762a584632b2101568e58cd2806f1ac404584b480630ddc1b883d68007356c12e800325be4f0c39540038ce21a6c25e80511eda356c7f993fd1d3a4b7c7878031201e015425280370a6a405c9548fd11136227c02f88271022023c05f92df00060c24103872a80ab09747f9900f27fa015401b8fd080ab4ff474e805f1fe6403ca218f6d0a6a129434d805d113e204402a932480bb19c49ac92e9202500de74e8037094a4b7c6e7808102ee4bcc7b68f4b038614d402d808f101a465c9ac88e720250156117869b0ce21b2c3a8901a8077041c03187ec8067018c05380e0801300247fe901909ca139c8198f1b20820aac500401b96ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118c3158577051a1664258859d146e211c4b844b18702118c31585b3149a211c4bc43818aee16cc1468381145e1c5c1c084630b66293425985770886112432984b089671d0c2bb85b3023e54744fa44b1870216cc3a18463149a0a3451785770c561c442218449088a111c45784b12e62291437586b109da26f445a8a53117e27d408f853c87031d0c23184b30afa176c2f9856902a62874209814b033618ac1d08f9b07821e741c04569833615a22edc5f303361d0c3ce890e8afb15dc146859d146512ce146857d0966267a2bec57708c61c443a184b313565cc44d186eb0d7a1dbca8e89968967118c31587110e8615dc20b84b32a1a257c50280bf0f0e51dc7d344b3851a193438884452001118e3a18577088611243e685f10d0e066c2ed88bb0966118c2ce87970e6a14f429d814b0f1a045c08f876926d6266c70a899688c717c423188c30e860a344cf936b029615f4a478a0a89671f342f885770d0e066c231883b0bb620bc3158743051a12ccb1094d9141653bc4f944b38d0e1f342bb819b0bb622ec45687110e86110c22484450b3a12cc3cb853d010a052c08b811f031e0e9c4ff46878f9a17c43a18577051a110c22486b9033a1a1c45888b5118222fc36c85e304b24e444cf81170b3a14f236cc7430aee0a34224844512e2258c2ce899526d51a1e38887430886111c27684ef0dd61a1a35cc7cd0be21c443a18443088e176c35c88b109da13bc343c6f3016a51944c082e712cd18ae2d98a490c56261c34385f10e861f7c0cd85db08c6249c49c8a6129a645fc4f382d913a51a1e34387428c571d0c3ee81a90bc609649c8811714d21f343a1862b0aee0a342218449088e28cc4d3859d033a1b62388c7110e861f7c1468a330a1e2982388c28d146649ec31285990e221c8a3cec7830e691c8e287851114d21d0cb9889528e23178c39185b30e2217c428889508e231e740a589870aee11242218447110a22fc29e811f0f9a1cd43c187430aee14c42d9871121ee27fa3e6c5b314911e762d9879714911c8e28887228bb7112422385f110d915de2bb8a270bb628f453487dd0bc24c5239ac449088a1cd2343c7dd14d1176e3a185db2c1228f22edc5db130d18ae2d985f10bea25e412c89a08bb71a1c3a187bd147a18ac2f085b52622066c22484470fbe0fb42ed46878e8616cc9b5948f02961a1a3cbc5f10ad1008e27780230a791e1e2218447017e13ba2d9c5af0b651cde06e95d28d73110c22484470e6d16ce3a194f908860a343c387970fbe1ae43ce85b3130d1e764a9877d13011e5e8138fff28f22134233902f009212bc75447878d720a344b885b30f2d1ae614686b90f0e14443cbd51b14611e1e14686b92a36254a3bec443088e364a3bcc4af1aa118ae31589a68e9b1f7431247438aee289a39bc6eb11051c8e0cd89428ad3112422285688c9b4a3c27f8be28c7f15ccafc45778c9a298431f8577297d1c8623485608d9b1f642fd871b24f2578c30e923f0d4a54da31fc63f0bc215dc8f9425d87f2449c06384350192097235fc4430892524c33fc76f241518fe31f81c10aee0a3439b867e8c7f29a431f8a3d0d9a1afa38bc59d14911b362f1828d14661674a508a488d7f269c4c3819b080a15dc22484470bea21b42e086cd105e052c1c49351222918fe2bb86bf0c7e53e44ba463f851a28b431f894e8d7f29a42218449088e269c0ce85f510da20bc45d89270a7614f43b481170d7e178ca49961313fd1afe2bb828d0886261ca6c960d13fe3fd419989d28aef1afc5348721130e1c5c39195d50e4616bc2cc89a7033611242228403149217cc23185c11186054c2bb8a190f0657ca39bca330c7e256a39ac463288118fe288863e8e4719343ec8a608e43056c38bc64d14c11c4651e8a490be21ef414684430892111422387a514321e342bb88c3117a208429e819b1c82045c4c3943f25b91be640e91e48d7f1afc37c46518f7a0d1c32847078f4a002237cc7bd0b5e269c2fe914f0f4a0024524878d14311b6e23384650026315236cd4050a791afe2fa819d080a16642218449088e1b642f1886d111622ec35f853d022e10d41ec84308db316d42fa819d080a1664224844710da118c2e0882f111622ec49c95f9088611244c38a3d222a58344ae94d90a76045c4e98389069e27fc3b483f529a22862366c19d0892111ca9585448d7f16d451e46bd88861124223859d09da008c29d46218886111c31046a98dd61aa235dc129043919361468443088e1bac1f0961f0c9a24bc45b84ed0a1e253235cc50f146516ce22184470b651aa620189828d4f1f8c312469188f246b2343ca19149217c42be88c5127a5212310c3e10c4119361f0864c8ca31e943c68008851b16e4146464d8886111c28b86218dd65304b0f457985fa0e74a82428d851a269c146867f0ca2256c2bc96cf0c9a20dc49986212baa29a2326c4290c9a5894b678831111a479c34387d913d60b6c4eb46878fc6278c50989cc8af30a3433f86510af20a344d38677149115e60cd8449088e17c42bc467f934e4d7c4c34677a46e059c334c5c512391946328895a89e74794379892f116e13ca32cc8312dd9194e45e853c8ca3289c32885b90c4a1f7c3268a608ca30a344d38259130d193622184470a2e16ca323c5e30c4518fe22184471b2e5b3a2bec449088a) (ReplayFast.packedGroup 6 0xebe09a80c90ee10dd66768c630c56544cb6a86d9173a308459b87ad084a068c30483f9234e453c89f91db19ce32f406a8525080e0ebc64b870307ce524c17b9639233e24cc1ba85bf2d0a221a403c5f50806326c1f08983173210c437886e5111644b4a6e95030d161d5c389c7131206201a40cd6251871205e20283ff19a11ebe3d791c4902b10142018bb484bb0974406c403176509761f08431111a44d4501961f1a4500ee2f1825c800b001401d4033800a00ca092c00502490476002811c80230014008400d800a0032403c005119d1fe600288d08fdf00149724635800a18d23f6c0050ff11f5e64d8743880610045be4437993610041ff8b1b18b20fe421b472b817e1d0a278d6ed106621943c98c7a896b5bb441988b7017e145c2788c7b176616f425a44f18dd613c2058c0b10e551f362e0917a8f3b5b5463c47978ede47da1d8c709075f1bac28b91d90e760ec41d791428f2709c447b478fa23a4e623c3c7870f1e349a07fc7251d1e03fa3c7cd232de631ea3c3cbb51762242c5be477f883e1df63ec897c8e8703740808817103244bc459948b1d0d1cd68f3832d18f91c8e1ff8c588e2f1c5c4f78d248e2f1bac1ab89830e23100463e46e789ba5bf236cccf318c6024467746d78dae008c63e46d7880a055a35fd6ed1062237c8af46bd87c214544f746b9ac4a2c42359cccb0f4a56fc004468795ca194eb6a8d228c9f471c3c9463387ce467a318c5151ce918beb128c3c8c5b00141f584110c2a20b446e88df225a44d4afc94e70f721d5c345865f0dce23aa315cc63135a33ba314c3e1004d03de07b864e8c431454306c61511be44d48f245db987600846cf8b4a8b83196441d45b39a4626b463d4595aa16089403e938e8aef108452e91db02ba039221bc5e323d610d4025841d086e02a49754525a5a253f4054821a833f4b448ae94fd026e1714063821b033e0f2408a821c89e73a5449844ef8fba46721aac411033a44bc896835511010e6e17e839b10290d5e1ab832c89db10447a68be5128d12de2b385252d5112ce439886907fe0844b534005800a256a224c82f11ba249c9cc96bd0c290a3620f879f03ed0016002828d0a2a1df2223c66f04f9110e291920087671da455e43818f3e1c72011c40102ad0016011800514b509463f580b683ef18142764005800a261a0a0cad90c2904862418de0801f06ec1df9562800b00142798a3c800b09441c08449088e14c40fb84b7000a003c5348a2713fe38ec1f3876f134e37942f7885f233e24c453094e705ce274a007c531026e330ca1d90b5144d00161288531096e16842cc84430892111c3b4870106120fdca7e83b3016a00140078dc30aee21b2007c04f24750016128859b0b4214c41c08443001e00142248447116222ec27785410a26050409041f783ee045c09b89ff088611243b79493088b48242a041f784a20e0425983e10b3616842988443001e001422481f7124e24b449988bf112a16cc2a0814102420c243808ffb28763f241898432828318cc22186310c5a208c412891711ea1e3c3598009088a1d6c0a08a1b1fed050633c846d02821dfa222c443088a40247fd8595205516ce22484470a6e3614436860d1ed907de29880050c6218b422291e50f6e524c3b4853719863daca1d8f6703ee46dc47a86b31ee2165625c884c8aef17bc4d3438184a20e0425b84f3a34e4c3405a84f313a512de524859b14790e062f68449088e0e040dd91a7261a5b6c1df83d9016a1da4ab187b7124e21b40ce8576870309442cc8a3d0b420e04b0181672ac655a41fe83b3096e11e44f98a1f141615a63b7838b08a512de2f68449088a111c2c987830f8624e46e48820877302a40c88a11008600b21d9c1d102ce04dca7e8299032202a41568a32870317b42cc8381026e0a64a7e80b507660e9c0c98199029605ac021802d018e0ee420885c08773110c4a489910a2a35521d9d15d0b8617144d385ed0f7a1124223819d0822208449c883b0f861e0c2c8814b0c510e061d985ed0892111c4368380876706744d34381924e524c4ff43198f861f143c187030c5d09461c089870ad20a3452485ed088611242228447077216549e586130766237c89a87b71b86374c6e484b70dae46ec6d9942904a2361418c89968afb1794291857c8b2b298c51342518c06110c2228973082e1dc405491db04a2013c7fa85851fe115a61c085688afb16a42b24569949229a414683b91c76269a276c7d30fae1c6c3f544b38a2618820b8cb8723c904be2958171025e4e1a1dcc5ef09d90e064c384b307020a344ad85eb0886111c1dc85150c1e54d446f89cb11660fe4a8a84ee877317ac1dc4381851a12cc4ad85eb07021dc2259c1370272008c2598139026a110c2248445088e17ac9e58dd31b8615a46e444b3896628e21c0c5150886111c1c044f38886111c27945778886111c27989908ad312dc23343b987c2112422393cb0772477a29ec417040d073e21080e5039d13b62248447033a4f2a259c6bf13f112c603a8c550b29118e20b819f27210e0605a84ef11664b32146ca5b00471d0c2d984630702008c52694f312f1008e258838108c61c443a18577051a262c2f19465272202d408b84430892111c011428d8e8653cc3a18711070215dc14689712e62260437586bd0ede54744b544b18702)) (q (ReplayFast.packedGroup 6 0x6fc21bc0c7086d13c60b5858f00ea064208ac72b0c62045467f41c18bfe3784aa7858c822b1cac08a84110a2a13c208ac72b022a10442f7856d0382166431c86131fa6036446e88df11d244d444a875c8383210c0e0857f11ba14541e2457f8bfe17bcb0089890b8a14ac24185b28abf164c3c1948d01aa4c7a08ac3f90376210c208860b0fca1d0c4d4872516e21c8c06a814b04f21b9c2ff855f0b321e447e987830e064cd4241857f005a04a421a81150b8e0f2418182d72e19157e813855f2a85110e30a844311b91d7689695f9225e444cb398c990a8a1d5c32f8b3900191c8e625872318c11d0e89788dd22bd1cd61f089ee825f558c1fe81d102ce180c421812e8e57112c5d186bd178104be097915d026e53f42e280c7077200b42cc807b2e8e1e42391d4932322457a38bd4b32a2e1422388c79f02da43da36bc76f17151b36a498ac08d730584016468782c204a40c946538b62194a331c4eb07ad194e01682ad2a59173e933816b172516ce01680c7037913c62ff85ed1086457414c94fd0b8a031c016816b0906165c4118de0896b0e2c54b444b90860876ab183c903a2059c073821d0d76544220ec3f9089508a6ab183c902ce4214109416585fa0e746a4956502ca107411495d6886f032401643798fd2406a19cca512bf1073e1f0893b1ad103961bc87632ecd021e09b8dca8037108413c83f91086006c0e780e50436173c89f401b82ba04a400d405984220aea013c059004e0b84043425d8c764d82043c687010d009e043805915ca009c17384f11875009e0438059004e2b9421b84b50672145c12e44b58fba02fc25a8c79176203743c785110c4a16e468244379a462b9401380592c16035404381a9086e349c1d88c7a886f105c2fe8ae50fba243ca8e960520d61d6c3168625141a5c141f880d10b663c6219ccc7917621f34692425d87da097419c96f30f390ce6a6d8b7c84bb31f45da86eb0e55021e5a6802700b2021ca438129026a0fcca3285e32c12068420a85f90c32000416c80cf04fe02b41eb85df0eca14ba043c02700b2021c12e8b4d004e01645729465016a52443c3425d84b22d32043d4f3169901660138ae500b2021c678825d067220540ab4339a91e205c0ab425d99e2009c02c80870562075440a825d0bc654948f985b5067109764bb8af9100e2d3a043c1d504ba33c202cc02715ca016467880870dae281c57284370b7231ec5d98d0701ba02fc288878e886f1df420f87d924f2591c3c1871b0bf62b94366861d2c22035400a862718f6333cb7680bf105e5bdc57b8085118e2fca043ccf100b2009c0438437169918be2da8856886f178ca92949d0e220ce63168b98857b178c42183f9039a10d400e86ba810f009c0ad8b4c80b301640138ae519e2021c63c80231695021e57282bd0fae5b5421b405985de009ca9285e3050e210c8d381cd037a1c04316805905e2474c152822f013240c47e48ea50cc600d48fc884b101e024c24384671ff6128480b4027804e10a404340279a3e021c1f08ae50c5e009c76088150eb9009e317808715ca009caf682db101a0ce2317c1d5004d0ce64c183e10ff60ce215ec5b30d7220643758afa804f347c6788ae50ca6009c57282bd0e2e1cd444988b922be18ba15ecae50e2e1824961914f0296055421284bf0f06589460c82bd18151c5e38b8735111a20c43a187228e23101438847438e6a223489a967307c2469c28a89ef1a2a067c3b78cae8e2f0f842128609229e1c5c218888d1062211c391d6cf1699194e6788ae50ca61d0c41346538ca60bba38bc4010e45194e6788ae50ca60f8428a87168ca72b9442986531699214e2128847840e210e1fc8a54804f0f8463d80271765209e1f085152742326c5d8462b87e618aa412d26911dd208e3c18599128918ae8a7862b2ac9208687483ab05d91fc68be94928bb7031c2e2821d04360452043c0870bb633c2316ccad0ede344a2edc2e10bb518163ed95268bb7347c16c860515ca07542ed85ef17622dbcb0d8af88c0b2b9428a82d903aa582420a82b115ca2ecc2f786050fc254343164605ac12185446f88e3226a206c41086050e5a0fcc16e8415074e457409b94fd0fe2171c05a83cf05fa5de4080481d8fda1fe2316c61511be44d440e8d3d148618b469248218c1a20766179493181520262118e5c8d674b5caa643bb84863b1a1bacdab10425c52151c29b05460f5a043cae506ea33c41dd80870d6631dc5a48baf2dda20bc897973122f63482359cae52e622022043c3bb15ca58241f986b301c632a4228870105d20b9c5f8829f010e30da359cae505ce31ec61d8d4317650eee1dd8d1f15ca0b9c06885b319190eee57283f32e620eec3599565229e0b9c315c5c32ca10eeeb9896090c5614541dd88df226a479461d48098a2a20248af8bb5169e31f405f80dd0f1d202646e88df225e20c4b768b1b13522be22d9c0c1017e2c421bacae506ea34746778c790a2a16cc5d886d98bde20244d445b395ca347428a8c792a2630e43158b4b017e5bb43c7883101aa237c947915f1a490dd657283750db22ecc2d98d1e8db32b9428b86d90fc2406a36cc41715ca145cb5b86092d26406c7e8843f1fc21b64171862b103a08c411c8fc1202220863388e88903b5b5458346d98dfa3a5a315c417075e081a292c1370325) (q (ReplayFast.packedGroup 6 0x166403380d503a6066404285150119019e58f8b3300ce2c2a2d1cc5100462caa2bfc5ff0b322a3c576857f0f82157a064c701019240fc22580c91edd10be2d885ce819300bc30587e52d7e1bdc21780c90b3201dc8d7442f8c16020c37b802f0fca10bc2d880778e362f3c26e84790a0a2e4c03b82db01e510beb5f82db085e0cc4aa185150c2e237c3af913526ba2c5a217c42f0cf2146c30b88df11d244d444a868d0b451bde3058e3b0fc91a368f3949318a1168e8f38c72885f0ae41f09157085e223489a8d032926328a2bec5150db115a67578a9114f22b0c56e850d0c2a237c4748895039d11c662f847f08e217b4a6e893f112a10bc4ae921e88e32b0c55c8acd00ce2a821aec35d0bda537449e88b91b210d7662f835d08e226fc011839117a511c60118c5286bb2c845968b0d166a019e108835c805f15b401785310a4647fc2d583a5090e11e448e816d204e40342d1806685a701249a3406788e6489c23880671fba1a347ab82d3207500be01791ff0af9133627b8580874b2b6480d43458bde185432188dd11a62b120dfc1bf068a123471b4345a00a129c74d41bf9fe23fdc24d8e98805f00bc2d8860b0fd6406c28d851f1a1901ae0248053032100be041856d0e82121c23c91ff005e0d1c0b691e9123a14ac8068f9900d606fc239855f114e0d1497a8f770292012c04f8f1d1d5203ec26680f52b7506fe003806b105500be8ff874108f2020c2b683a5123a14ac806802f075a06fa223c91d0a5211e42c98447126a2e4a223c91d0a5217642eb85d50b8a4a3c3ce809f088d0e9623c856d029605840b3900d005e0eb47f7852d05e2467428a864319ba0e9465f402f890e08bc0518ea900c211cc455881101264c9401781491eed06fe0cb8193013e05220a1c51f1779021e380903e81070fe404185230bca050c2d58139022a06fc06385b31239020e0418087083e1e7c30581f6896b1eb413c8ce4810f020c71d80870c020fe42b482db0e3615fc06481370ded032606485ef096a184a2bfc5990b9e46ba2b4c0830e8216c42b4875d123a17142ea85290afe026c223c479179e448422384d08ebb021c0418e3b02962a3c56593af0c8515a60438acb15aa2b842b48ac08e83182c267cad91dad12d646f9135103103260648a8488ff11fc25a8a9488ff0e441c78aba88bb0fe421a4087810618041fc80870bca050c2d5922902725b6c08a845d037e031c2d992a52952497c23f857e810f020c30084cf0b32021c71d82db0e821c6cb5f85cf2a86145433c82b915ea18542f78ba68b9f11e42e74741810604dc04383f90e811bde72e802b0ded19e62d08c730c7318a45d540878106182c3f591e91c7657b431c8515010e4eac73a8b99083b1b5c5d54087899e182c3f580832bda14543ae82f1026e3e0c1c4822f03f2021c20e8fc1252219b433c90f32186128c9f9475d8c161fac04195ed0a2a42a4366c3a905e118e65d185150bde185446e912f135231a2267c08307f21b3426783890dea0b6c40f96bf0eba208c31c80dd18ba0e2c6284823870e23a444a91e71701207e63483870ebf237489789a917451d760158e5d026e49e41e48550899f133c3ae87010662145480b475d826e020c1fc86f50e8300ac38d8e5d0def49e462183c90f2a093c1008eb906851bd630587eb1edd1b3671d8082899f10cc44988b9070f145430b436da5320e1a198cc9d0ede33a200cc4250dea1bdc13a80190e8258e20e2c40511ba546447440c995122a0c2b48a808107020c36680c8822b133c91440c98106032408a856d235e074475781c50c26237446f88e9225e44d444a8a8f15da2dc4031912d2a061d7456a408381920fe419885e5028616a491481392db619e40df80c70b66020c92e875f12f6544421b408382860fe42f28139037e031c2d996db0b520a642bf8773055a11fc4bd808306da0652198c0c9022a16c40e88a8f15da208c198847915da36bc40f433195da052c1988b70904711e4064811503a216c440f878312f64c3c2bf481f951e4a140a5855e8aff0fe409b82990afd04be2e2940081930fe40dd80d50c161f9408a80c9025e15f240ccac129262b822bec701207e112e570876f158108b6ab5925d0af9032623c8115019208b422586cda452050c267d4b72db5112e30587e5235e409a097c60b0fca04548d7812f038908b606a81150b32112c0e2ceaf0c2623748978a8f0c721c9456b412f866604bc7ff8ae308aa2b720decaed10aa2b52064c0d507f216c406481bd2452179409c81432db606fc92e80c70b66164a0dec115038a180c710914f02ce06f442185290a56164c06387a3055a08b20e2ceaf151e07743c1859302960714198cae1107644d436641bd9c4217140de41dda91a2bb2064c5b1090e182c3f281150ada53f406380c903ba0a642d983b8845b18dc34c846d099d0776191822d201a3e6403780791d523f7434a9225126e22ac7f78811066207747e6438785fa0e1a1ddc3bb0979205e50a86168667583c1994815807e5ba2406d5491a8e39bc85947d7acde0d0a3cec1e30a56247c6f0478f8c2e207c08247879de23d7c07a8f3c8efb17545e747438b8e02ca395c0c70b651c8ea4986e7926622540eb46b987b647821cbc3db072d16ce0b586b8874b17fc2f683a52b76185446e870301aa58042ea949a8aff) (ReplayFast.packedGroup 6 0x55a41404061800610e421f839500b612f430585151fc21f84243856d1d3a11e4800806108e622ac42c80af062e3f443498695280e00242c38f8c872b000c173805b08f216c4221431788f217fc26891211b7e4be2155d43b1bb10a06a06929900f2499a057d2990501024e31d86d280b712f4001805b01264ccc00a82ab05ce1b4421f8fe120223a74057900f0b561b448088fe10486119c5828ff2815f090c0574093ac06000a02dc5ff097a000c17386d1087e15b4b94805b0556024c18b818303123e347b6839527025c921cad0111fc23f441a28394862f110ca06834517fa2fec5e896f316d10aae00182e715b1024e00184bd0bfe5ca402d82e70da210fc2b68fe120220aac38881651fa20d143448093030606247c689071ed90aae25e800305ce10fc2ff972900b63f8404985990b5606243808f6d202e0c5c22340938da2110ca06834517a21b645b4405b887e0b9c36881c3054a49cc5f490110556404c32b8fc1050e3a7482e91f91096203c7a5805b012630fc36c8bd0897b0b8c00144838a521e8a23fc049008a158a238c07100ea52a2221c5ff0a0a140c98484db0885111e62880831715110e34f922e8777120434b8b30874b2c0c1d282392dc90e967e282311fa90e1e25e83bb1da208ec83743819f820e0411f823120f50e06850823520d10d168088fe104723f42127c637277d08967f08e9d046e3f4210cc23d1f81077672190230a723fd20e7c1a5236506be8cd92450b2505968cd950b29660894a8b96b0810717bc73689a8805f16c448e4019895e128c76a400380322b540018f6e8057144c8c4401980320b6c0b240038c161f94001860b00561faa00cc019010600bc2d885892035020e30580030ffe006430585b1099d01de0c08ea88033000c03b813f28d205941a2808305ca148c3c1824f1be200bc1fa85ff09e206bc9e38fdd084e006423c842f0e3224d4b3791c70aca47bc9a44019956e2bb400c81dd04222a1a0d7d569035d020e0018077039e059203bc3450f06093c8138165010600bc00191af08f201dc10c857f0712059c0e8817d032501de71d8076868b0e04291927f049e059401785ff24f24a0cb8392a71d5e052c2c483448703093c8138165005e46bc23c92790b26059c2bf43458c2a0d1447495fb14fd093e1278165a3fe00bc1d28003010629dc0b28a8f275e39da1acd24d055d093e1ac8002843329dc57689e91b1d07762868ac680cf11e45c9402f800600bc37a8067039f0fd438d802b1cba310c3e783c90f2a093c1008775027e0d0a0d7c52307ea04fc14c81672ac649fc109850b079207fc35287d6805f077416d860b0106086444481dd039e03dc1ef800307021fa46f8916506ba00bc2188893117206ba1c0c1dd06f3182caf6435d880a0ffc5cb402f97520d5c01741dd8432073c07b83df03ba3b4c5c0421983aa08620d7c88d035e147c1ae41af87be34bc2f681ae86bb20c488a91350c2e14dcb3942278a3e2a6210cd569039e0f7c0ee843107fe100462e41ddada2073a0ecc3190379073e04181d9039e2374897821905b6077210cc60b010607640e788dd225e14541bc860b2bda077658f89a915fd076604181cf11d222540ea81d882cb16c423c81a307ea059c71084470b8a175c17e938d02ca19ec3ce41d9a3ce2c7a0e7c083039e145430a85ef15fd073e28a81cf0106185430b85ed16b6166400181670af2111a0e7c083070e06f65a185a1168903263cf8382811b18041c0402f968e03dc5d640198bda2f32001c02f0192000c2d4808d003201dc0de8a852aa22b5a0dec02f000603242d48083011a006403b8523123a17fc23c858d0f0606f438f850501aa077454741bd8f0605b423880a30d8e2f2a046c02f000603242d4808d00ee019e3058066811b032400180198a4611e4710400380062b540018019005e145416d8ba318d217bc3af86148007020c046800300322a3c2f7861311be23a444a8a77039e2b02046c0c9000614542d5900e8007000c2cc8083003203240468eaf0ad22a3c2c48442811b182c00180678fca3dba001c003005e5afc17283ad08fe16247f04003805e0b6c7b78083005e5afc38d87bd003203242d18515202a000c3ca879b03b20b948098227075a3f447f0852d07220e2c38a95ba80071c6c2cc85230bfe4a9425f858d00ce0efc1e580d52e1e4d048dd95bb00063fcc80884a3174d019e0b585230bfe141c9aa84dd0b66074c2b18049009e070a00cc0670032020c56a8cff0d7e2cf2033c08d0032032429185ab24fe019c3c181bc811b17fc2cc80c902ce52a424184810a4649fc00c802f0c161f9404680190b320324291835d24fe1e0c01782db0106317c53b8ac104322bb21aec59900cf00640648523005e17fc041860b0fca059c93f94a90902120c033808da71a1e6407384ff049e07640e987531d725b82033c52324fe1e0c16d82e506b90066064802f01065afc00c928f01da039c0468067005e020c94780e701da5afc16d96932baa03241728ad517ce0eb42cc851503a606646b2977d1f821d446c685cf817e2cf2033c02f01064a3c07380ed01925afc00c8067011b16ac0e982e5075a06647f4977d00922d82033c02f0e3658e43c18083251e039c07680c92d7e0b6c2cc82e500ce11fc1d681d303323fa40248cb10acd019e2d182e5075a)))) (q (q (ReplayFast.packedGroup 6 0x10a493b8ed3111a1b4e89a86d2845708ac8ea47ff98661684615401183ee1fac32080108f77153c55641e98f76067c0f4850a8f7707a420087bb0afe1fe62f587f587c210c48f0888d1b1229da3ddc40107c210c4446883114ee44644a341e98f7610042148b990ed2067cbac81e88f771eec2bf87e9880202223ddc4010f76022401347bb88020f84218888d1062222c896842902ce1fa43dd87ed96b6553462447e9880217b43e28a630e6a1c0c2cc851b00ce2d7a3ddc15505dd07a6a55974503d11e2e20291228eaf0f7c2cf465f95c6521456442a9855253f2229c7af0a5d10ae2f683ff07c2531421584530ece197c44586d5225a363c3ab878b0e250a261f1840d05110e562d5839486b71f84374430d82a60d6c887430b82be5dea148c3e70ede0c34290859d29c50a2613886ed05220c2c14494f6861b1dbc3dd423384663ad4831823b20990a464308291061a219446a47b180321ec23ebc3c10fe908d600b801302f108ce119823504823b12119d08904663be23e5c7cb0fae08e41218ec28faf421c11b8ef68f9f1f3c3eb823d047e3bda3ebcecf048242ba3e7d05320c2090c75940198f9e00643a047cf893a12a42558ed88f9742bc767823b20d91f067748b19092e3b7a3d8cf851dcd1ea602984688f333f9c7518f932062002c7e3479587823252096c303025a52c23bed34f12b91d661cc82fd11ca1b2cac6869916a11abe1b9893885f70fa4a8442b79906335c1088bf8848f34b43d295a30011091621f86e883df10a4083c75d1965030e28788d88173063c2c38198811f07b45ec401183464a3c21295d901a658f434f400587be17d420284312ede222c4468891128e4454897912d10ba02e40618b710392540cafc810700c60014386870b056a0adc3f6801110161fdc1aa87590ff20bec0f78391048e0914357808e8ebf0ea488844b389660e3c44589288df70bf437d475da6da2fda091c50f024504ae095813b0059078641c962083bf077c0f088808ea711e491f8a668a9f1bcc2a745658bc21592062c0c52e3e58321acc40107160bdc52b83588e87451ca6e45ad8b5a44823a0d0bb21ca1294774450189a61a6c2654125820e0492227c3890a890db60d083f909690a6e934844e84f70fbc735420184223eea0edc29b0a0105be0fc87ad07ea2bbc13d841f05fa068c5aa820103fe076c0b7963906da4dc238bc41f1cb91a7e34f864e8e2b09fc36c471187ba0f6c60846f7879e0f0c19f46f58e9e02c227ec4fd197d02368f4808d0fd5040eaff810311bd1b7e3798b728db3106c91046d3a3ca303a141c6f305051aee1ee8af08d632da40f68b7488930fb422446ab8a2654d2352c5130a2a2ad21b9c40f06e513ce28f84f31a791a8eb988bc08d2b5cc45ad468da3ca2aaa33cd51316e9198e8f28b768caf2ab4328cd9f14ed025623c80948c2f49549c24095a25a44bc2ff904716e257e42ea80948c1b29d4b068aaa844b08bca85843f04490ca628a832889670e3c25945d9826a1aea01bc51d006d175e19a88148a4b0e9c29245a98b3657a2273c41309cd168e2b68650801700d4005435d88060d722cbc5e30c3115fe0018026896312ec258426384c64ff214ac3dd052915a61ef899c8ac7100c5ea455f847e516a29bc40108062e02286c401080a100c5c1450b88e62ab223dc51308f511669ae87572732566406180b90dca1bc440e445788b2115c40e44dfabf623a2019c107006512f65ba8473880228a2223c60d23ca1bcc2de947088871004ba8435987ba24a20b8c3e102e10a0e3758c4682cb44fc1e587430f61058626f828280ef544c613402fac4a3042001c00305b2000c173802e80b71a6c2c6402f897a000c1f881611f36059402d83591fba580c285844308f216c4017902f15da2a3c11c823b0abe01dc7f744438da240bc57586b115b50d66001816108325434b01805b151e17bc2bf42a7887e0d120b0c6ab0bfe000cb0184bd00b60fc43d684190886148c2d596091a8a11cc29b859706ea11c42b184791a6a4a0c04f835902c21f243cd87950ca613ac1d28447034e1374153850d0dbe2dfa2b1c6d10ac5110e00187ad0bfe12f422182810e2e11ccab985c50baa176494c90488887000c02d84bd2c062a7c20c85ff07e215a423c85b10b2e0dd404d85a306b317fc6df86cb0ce219ac221921706b1168e2cb805b097a2a7c1d282a7054a50ec0584597887e000a2bfcaeb0c662b022b4c00300b612f454f86d1087e158e56c83448a6f2a7453d8c0d14dd00be2d884790bfe12f443c877d005e14d62c6816d0f9514a6024846c8a1b0a6c10087a888e705942ff940d2ae61a8cb5c84728a172a74549802b1541140e9ed86628907120c2c944ff8b6600ba02dc05b1edd13c620987ae89b7036406b87ec899f0c547de405b80060b6402d44738c021f242cb44478b62148c94187c929361374156839583a6066218bc2a507490a06a0696ab02da14d2125c55121ed02be300957280c31344265866f23f9016e00182e7072a018403784bd015e016c23c85ff000610fc125960324ce14541a293b31fa257d47f0424b800610fc1ca806100de021425e80af01aa016c23c85ff090e15b4b0192670a2a40047e888171fc2092c981834725720022030c4bd072a02bc2ff80030c1610fc21c806106ea1f82057c5ff2a16) (q (ReplayFast.packedGroup 6 0x24601382a30122004413980db04fa5cc4001840d0bde15f414b8a71155e0fb4224912f225a07240e395f9109e0ad40a5878306aa07f214bc57d0ca109f600182730022036c2be8aad04e6004406d94fd016a04dc206819d074e0fbc13891e507d61bcc14b41fda1ee2a9206dc0032e62036c0fe83d11b3e1afc53e40dbae62000c1d3915d026e53f405a8dbd0156237446f88e3225a44d440d894b0cc61454207884f0e0604140428199031e16147b140abac9e0f12048c273012202ac00186fd0afa182c6168e4c815709cc048857d0bde02ac00180db11be57fc34691810c19036e61691352b32193a055c2a30afe02aa048c2730022024400181fd01b6544cb6a8b7283fb29b4a898af081b729f43778a8c81230a8c13980110afe53f405a80ab012229f42318a8c8123544c5b9809116ed02aea7e915d0b8e00441d38dbd293602ac61186fd0b8604dc0d083ef04e610642bc8cf911e20bb411787c90012471c13e81fd2ed609b40518ad920263d2c7f08fd1185a036c48d43238646065a279cfe52ac112f62798bbc88c709c44128d3c852f249c497888110ca0bd4b40829685470a8c01343d196ee367c58042a385460f44139857f0afa142a226c3ed0bde55f407e86132326018a1e8c273054615f456a42a3802209cc15180030979020e28d808286cb346c2d08d108553477c6a686ba851f02d414742a380222e8a139c12518a1040628f8100833f34f428c9494824b04940088b81074e0fbc55b819f18e6582458f82a3180a15fc2f782731b210a8e55b82278bde18820cfc3a707de067c2bf8227163e166c2f7861304e7237446f912f294a588417e8c5c844f15fc55b816f18ba07ee28a8100833f2adc2f78621180905be8ae85c9026e06841d383ef08260bf415193c8824b00445c08c6907c21fec55b406380c604948b0410182a6190a008c16f0022314463484172c06009c1d381fb05c6067c98d8b1f02aa17ac94780d5156e145430a88e3103602fc08041fb844e09cc20b950d251e1f6c06a81fb15465b54601427384e6204458f4273882e54341d383ef03461eb4b5b928f01421f6cb4983d705da2c7caf0813729fa0aa4139929525225dac1364227ac060896b90815483f732142f38ab682ab31ec3d2800919121e3462e401180222b040fd801102de089c2bf85eb02aa327417196b7251e035465a851f20363024042822517ad05560fd82e702a9089e0088cb9002207ec2bf80032e421e9400481ff8f1a32420fdc1fb00222b020fdc01103fe07ec113928f01aa2cac65a851f1246303a12ec5152abd089e0fd81ff0c1210943d6801102de068c8a792c32d260574113960907e6028438083d7060e4f6c12e853d026a051c3b8903300860bb41d585150899089ea898c0683ff00440aa960303f6089c0ff42d18eca0c1a0ffc02705a207fa113c60b0fc220820fdc22702aa580c008802703f60b4628a85eb2abe303a113c1550022145431583f305a20eac14f82270b2a0f4421f836487a306040c3846286cb3f8c7e042d187e643a41748751053e089c2ca8380844f544c5e141ff961e2cb41138b2883f7544c58741db961e00845944155802205bc64e40a1a51e1824212963d05a2445cb1c4011814210940d1860b1c7600441fa8155074e5adc171928f2586067c0a583d10a7a05f40ff968703b60cec3b481fb0eea471c17a827d2c721e0c5658a77153e4d742038211124e21cc1b243d1884a4b0c0a5928f2d6e5a4c1d3819f05c60b9c1fa86090346182c29e817d03fe5a1c0ed833b0ed2471c0fd87751d1209f4b1c878303fe0f441d296d517f50f461fa81ff06760bd45998b0b080e08443e88365008621d4a5a91350dc21eca0fdc6092522591cb1c84fb07a10556008816f0142055456a81fb19f65b541fa81bb167907ee71d921515aa33ec28f80270bd6067c59e861111be1b344f0401181421824212801107de0e9cb5b950d251e5a4c3ed82ed0a7a05f40fd809d0cf630041368199060236fcbb594210b6e1dda008c0a102de0554008928f01aa1c9a008c60b1c762cf4304842507ee453c008415582aa0282393cad5184a33ec2f3c51f124516262798b5687a3179c1e840a182de1c9c20b950d0c161f8440a84172a1a0e9c17487512636165429e80a1013e011c54f85890701207e2d18aca902b105ca869603004e182c3f08815082e54341d382e90ea24c6c2ca8bfd2e2a0e94023853c902b02442d188152e42336240ac4172a1a0e9c174875126362f742ca853d0142011c1d2472795aa33fc2078727000620543c1884109f9205628a8bb68e4f1c9c28a85ed2abe3092393c8150e4d207617387e0902f166c5a24815882e543430587e10e9e14f40508049008602c2408c4172a1a182c8ae94fd033e1f842e19729252a0282393cb3d19fe067c09b96130b86453c39387a509fa0022393c3f72ac608741e4867b05d5089e37682268cb31e34565464f94ea34f4538464b8a2a17ac274c6150cb2237a147c3dd051d07a61ef864b130613a48f0416f83d231440f48ab703d210a40d1860b07c22044212815503ee1fac64280d30a3e1c0c39391390dda301400183f50afe193c2f591e30c2a0ffc46f88e918ba44d444a816f2ce610cc3b483892cf920460f486bd1911202eb128c0483d307a45608401101602242bf480b83d2) (ReplayFast.packedGroup 6 0xfb49cc95990dc61fdc05d84db04ed070620a83a707de17bc30988df226a23740e0956129ce1da459982fd1c2a0cf401f800a8383307417e8705059e31243d6800a81573094ab08b3c811702040038085011604dc0ea8ba30ee202d428a878e811702040ea8ba316ea2bfcab084bd09e617a43024081810257840ea80ab01162a3c20185ef0b320f848d78431111644bc88981c902960354bb4915a815718c421481d50381022e7388081026e0fdc214800703aa022c21480aa81170e2429682fd059d020632b83e10ff6020421481d5011610a457f8b7504ae1e2c29685791781022e2cc9649027e095c57f8b7507120d7c3b4969a81030f84040926d085207545318111152102061f0926d010217b421481d50116009c13d852d0af22c042798b7681170f842f5926d010310a40ea82a90c26101412488de800f001c1ce83a7071207540458599010204dc0c8814b0382088c65f8ad50a2a190a111c5ef047907065d180fb96ea029eb128a8e8103022c2cc8007074e0e2411185ef014e04fc0c8814b047a2b5409f81910296182c08887e501a23aa40408f1d01aa03ec2ee40a78446022c2cc80a7000e0e9c1c482352a86044423c8cff03820bcc2ea871f179d08d62f7859907c2100c2a28563111622340a5912f106206440e4811701aa4454bb481bc8447001c1d3838903aa095a045c0a7000e0e741d3838903aa182c11b85ef0c26237c89a822317ce08d43f28ea9204e16c4366808b154d08de00383a70712075411b94fd016a02ac5b68a850543145422340ab8866224c45c8111015508de00383a703aa0e2411b85ed04f60444aa5427b83aa10cc446824990620444195423d87c2158a11bc61311d222542198248814f001c1d38027073a0e240ea8111014e08f411b425795fe2a3c5d187ab16e909265b689051509090666084fd1d5508f611e8cbf2dea33fa11ec433111644bcb10911309ea337211bcbc117462c745ca4235874e0442111c5ef13e102e60a98562814f17ac053861311ba23a489788952c42198c65f40a78c2623a444a8663174501f602794b6800f182c05c820b00fa001c0cc8137027645440cb80b9204e3aa47f780a70442090c12040f9a396227434e84d080fb07540038199026e02e4305820b1d5201f454f80f904923d5a110c41b02da09ec306420baee21f9203ec07d078906fe23096490b365bd4664400b85fa0884005812a8173001c0cc813b22a2065c211811107de02e43969287049246ac16a83cf04fe16ccb2391992ced044630588092bd902e617e82210f5a002c0958551250d01f646f8831046d001e0df80070b320754305822307de105422087e100fa0684b04813729fa308c3b0818f02f2161c2c2856b0b621424004889d0da21aec56c82c51fa20f448088fe1200219545ed407d837e001c2cc81d5017204fc2d585b7031e009c368807d041502e6305800704460fbc20a84410fc224540df81d501720444300856b0b620dd444e86d1058205ac939818f141e175a088c60b0b76121c088813b02fe08d49fc8dab05925634473869d0cda22743cc8db5038630b211ad2732e2a59d419382cb2c8e095a088c18f00fa08d408840b98c16001c11183ef082a11043f081bf0b32075410580270e5a4a1c05c858304921412111c1bf000e16640ea860b0fd64674111420b8bd6184c46e88df225e44d42aa962117b906fe17e82210836001c30582f307de1d6422089150fc2002c2bc812b031e2af49e4974927d608f42db87732042082c0df8beb2e2a46ac12bd1b10ba6468211ec2fd07de5d2420d85510542470c15f864909e20b2c2e98256800f16640ea880905c2001c11142378c222f22111c60b0fca3aa47f7852d0446063c0a5823d046e090c7ee824186aa40ba11ec0fd082210245ef42238bde04ec30988e9112a088c121823d205e4fe47e6422397ce5bac5e4400785c2001a005c1a70e29001e17e841b101216640ea860b0fca3aa47f78007027e16ac2db850b031e3b048108fff02964034247861311ba44bc33d823704863f7481782232ed61b3a003c8090c161f947f78ea911121bec2cc81d50562001c0a5816d1d8216ec243800b17ce08dc120823d1fba40bc7e682c905962494b2c8f57207640344528f1c8017184c46f883111ba44bc8898e7d080a0caa003cfef1d5237c41a385990612182c0c78f990c9e0f6419b8335207e3f343338035047a002c0fa8487108a21242dd882910fe15b4003926d07251b3647488950d9a579c67146cd97223054b758cba8cc7198c21946bbac1e54fa346d4fd0ec2308c0bc407da4e65c5403e8179113a005c9ff450b8aa6142a33dcb6322262f82331ce710a59193e17e91550c7918ae0c192c28c232c2caa68a9e8c1b009c3058461242a205c2cd8405279e448c61945e780123e342ba900088570cb42158b3911150cae5808a912a9a2dda163c3e92e6a3d3a120cdf1048608ec1208fef1fba3f34163832a858b108c10582c5238d15ae394879b0a11086610c8fe08aab036c5ae451985fa1b6401f833c8a174fac2aa83408907125486e446390021eca195c2c106550f460df85851d3e40741c3c4a71fe90d5603e856a856b3ebc2ba90ce814f0e1c9fc80a682e71dd43b9817285472a5ca428aa0852f120c2c7427d8fda2bb20fec47b0bd6185206dcd3d1779))) (q (ReplayFast.packedGroup 6 0x4fc2d18c16827f5534417912d290a3322092cd15186a17ac23095608157075400880fd0336036c5598ae501562aa208ccc35224a31d2088c0db15c103f65a280db81b6044407e85ed001653644178831225a237c2d486130b320754013960302320c642078c688233580caa140fd800e03f441888df0b52009cb018cfe8223036c0ea8011023e044420289da82230044a6c8831111a0f7c7698c8881fb5364561954d1821036eb9080fd01b6580c59e40db96b617b406d861311ba44b40139485166503f6303914f03aa004407e85bf0bda2c5459a8359164103f60ea801102220f6c218888d1062222c8968119004e03f42cc81d904f904662f5859b01f904462008405164103f61ed91de81f75214894839681af0e2c59940bb80c62d6a055d72115c62b24357865e81230ab42dd40818b360382031c78d1665002e0ea8010800f002caf080630612001c008814d0612035c031c0632bc2002a031c309000e018c092808108e602aa040c309000e02440318125081a17ac58981e91849018e00583092c12001c04883ef024a103429885eb010248cc3b480631b3e29dca7388392c55018e58983ed00c64d72040d6090102367c5998a772dea26b434a8b56810315f4556400b8612001c00880910bd6002c5ba8621151d002e0058309000e02442b681250102456c314921481030c2400381250122002c2f586131d6223a456a889508862ab2005c309000e0244092800b0ada022c6a1915a80170c241d38007024a103400580910ada182cabe8eb101fa035453b814b026e4574292811102ee16ea005c309000e02442f5856d0022002cb2480fb0231002e1848007012215b40088125081a002c17e839d027e02048ad95e901fa237c474814b106222546098443022e2b541f7824a81031accb15400b881a15b400580bb0102456c07e8153159502062b68141010102ee2b680ba810306a40408eb0828315b47589731037d04fe2b6808b1d622ab208cc30901af001c0088b74817702ec06b8aca817715b4305815301fa035c9e7400b881a15b40458eb101fa054c5524007800e002c0ea95e115fe367c05d40fbaac22a3a05dc0070175018e4938931225e20d403140ab9b3e2cf2031c1c7225e06740e481df00c5001e00382df0155036601f93c88157001c2f7800b015604640a040ab91d222540eb88df226a001c07d813f0736036405581e0827f03ec46e912f11be001c1d485ef001604fc0b984092c4207040e34173a26a34f466c40fb81563092005c1d5001603ec00581d5000e0b745d141118332063c2cc829c8017002c16f80068017002c00380d985ba0442005c0d90016082c0ea8007073605cc1ee84110bde071466c859f159507160e2847b078905ce06c820b0bde02ac67d802115a9002e2cc800b026e05cc1b2420b8b32002c09b87ff02e71d7c00340d981b202ac0b985ef0c26237c89a8d3d19f5078669e8cfc81b302ac7388c24801703640058aac837b07545d141738bde184c47488952dd503666cf800b14ed02ae16e80068017002c055400d81b20032005c173044606f416e800a837b088c16f82350446082c0de80a3075216640b982b10c161f8416e81970442078211ac4231cba088c30582dd2bd9082e0b985ef04b907862f7802116762d644bf842b19b105ce0ea8b75029b367c57f40ab800e0b740a685ef0c2623a444a800b2dd602aa0a6c1d5029a17b40b981e102222c020f0c11109e505ce0888b76829b05345ba40db902e2d3206bc5ef2a9a557c417851f225e348cb108cd8811708d461d4081a42a009c07b881680172c4c07b8c24800f036caf0800701b6035c09b83f70016022c2cc80810c1646bc56a915b013e0e9c20a915d0ee2149406784410b8a170c94a805504fe082a06dc0db0016194206dcaad0017088caf0800b044e036a005c223027e022c2cc8081000e021405d8c2507de0e9c20a800b05fe5a6c1678769079e05cc0f080270a4617fc068847101d200b423f85c72e1a03542f78515181107865898c1d03c24d72111c08b0b32020400381d50c16088c1fb813701ae09041d3841522ba1dc429282cf088217142e19295047a1a32120d2152a860a6404f82ad08f217fc0f28b78847b01541e7820babd6082a111c0070116036c1138222846f5cc468c4223846a009c11187fe846b166c619400b800e182c0058df305c22452111c299055a034407440db810207545d18b7515fe553441b893305c2036a045c081000e022c1118ad5026e45743b882e118461bf494a8043185a02940bb901e8447022c0408ad507de0e9c11185ef0c26237c4748a7710624e6489a819d07da5294acc82f505fa2ab4145888708122b2a111c1d501162a3a0e0c02702965bea0a6d56115fd02ee0ea8b748117001c05d808b026e0fdc30583a7082a45743b88441252a082c39693548117022c2f7861311be44d446e912f000e02ec06b80810c1604443f28c2529ce1da40a682990382063481341c181ae04dc1fb82cf2a821bdc1e4804728ba079431b96cd05e61c7c16a414d804e588412040d7826e0fdc17e839d059d002e1d383ef05fa002c16740bb811617bc0408007015602ecab082e10b1102ee0e083a707de17bc30988df0176529458940bb881255f406b80fd029a17bc30988df226a20c40ce82b105ea0b8458989cf188a) (q (ReplayFast.packedGroup 6 0x15c00b80212c1217bc3108a768033166400c4057802e019cb98802100ae005cb04800f15fe2f0423b8a8e80af005c0109609001e015a033c0170042582400780671b3e2bf2033c017004258240078aff2c362a3a026c5ab033100860108c33002e008402680670bde001c05087010ede524c4938931207e036c45c87db1876184c62480950ffd019e0108c450dfa019c00387010ede144c37590f480cf0084050404d801e2dd4010c04d044e00840078baa809b2b84010c00f000e020c01080c3009a038407c876f292624b44388227002e003c0338b95014e0ba45b4406787e6019a07cc2271715038600b804d0106030c0038021001e2b041f18a8f033a524c49383f305c22adc138840d11020bdc56580679f361d24033404d81860084041801702e20384a498927126220d4aa6804d012a1a52070c017001e001c0708b2b2a9a20bcb9880951971038657986d706bd030e0108017001e001c01380c301b6166c5c58eb102ed030e013859b0bd6001c0078ac101c22a3c0ce8118804300842f7862115d6030c3b780070e021bb437e847b21e9030e0038ac08043003c00b8021000e2e2c54780c305ba544c5c040c38e020fcc14f86fd01f1008606185ef02e20574bbf80c30bde05c40108b5682bb001c12e815c82e3001c560977f14ed030e0078007151e030cbbf8afe81872e24b0d8af28107003c0b88083044e2e9a041c171002e168428d80c30bde020c0b985ef01c205de170827282e7146c2d0860f11be44d400380e11a7a32d2061c00702e2146c2d08017001e030c5c580e10bda1a8a061c007001e16845de8b8b2926067c376892f0b7a22dc0614171801e001c5478ac10bde55c454580e082bb076c539413f86460662098c0b9124d03e65de86b117561bb43b7906480f301e407c41198a42479449393bb027d005e00b8c25002e2b5406082a081df33a422a8ce2814f0f8c0f68130802f03bc2f780a702ba005c08c861482bf0a343f2415d814e0282077c0ef014f292c00780a6829b05b48a9413f8cfe479209ec59b1a3104c61c6831a80cf16c40b68066825b057c09641258a2a0492090c16b024103be0078b74817344bc896863f16e102860038c0e81170e2c05c4057800e2dac6cf8af2802f23a444a8016809b003c57f401787b603ba007c007009a002c00796092e6214f4068801700ae2b640454057827a117c04f805702e2134a045c00b001e075402696092c06009c003928f002e04fc32680a1087a022a050c0d101ae3cb479d856f1e65005e00781d500165cc4050804d0a7a005cb04928f2d6e001c31585b715b20534098808b087a406a098c64d15b24a3c21286090f5a068c00395d92c7210f427d83d70a4e0c1c2ef863b0a9a4e144068d0d01e35b545a1400f8016109430487ad009a068c003888f097e03c400785e5229e4a3c976930d040e445cb2380e7009e497c09885d504560932078c00b084a223c25f800707f64a3c078808b884a558c21287ad03464b0cb5b815d011505c60cc826108be159ca398056827f034409f414d8dfa30b4809413f9e7a035e8df9118811719049ed94388017002c0459603004d022e026800b004e16ac29181670242001c0e880e703a655a40c88193045202741d6400b8016035c045804d2c125c8428a856d0f4a182c3f2873509fa43ea005c0d7011601340dd83bf2c12181cb90800b23b604fc0a58acb05ee0e2c2054141a3b60bdc1c5845a827f2a9c8868ac481af022c026930d03760f0484283c707b20efc09c85e52c12001c0ea972103ce013c06b83290b6e45a425b836881af17ac67f8c5f23c1022e04580d70233145455640d78116145406b408b8232022c2f58007027e303c23b8aac827f001c5578c11024b11d430a41199626022e2f58ebf16b6046449c913501150466a4297211665035e576800b14ee035c0cd948512720dcc07ec1d5156d035eb908aca81573ecc876857121b1022e8f28b12809b013471d96b70156009c2f5800b03aa046449888b901ae5cc407e851518e6022c30740fd9552456c3558ade81af046449888b901ae022c307851515922aa407e8ace8117022ca89915a81af035c5594119a3ca30ca07ec38b02e102ae02692c30296109471d81d50022009c2f5859b01565cc423d80e08157182c0fb87830af6200c47085a8809b013457080ab2a2630ca055c04d03aa2b8405585ed01af18845ff40ab986a544c63a404d8156001c30580d703aa004407e80272c06059c38087e5043a04d40d9804d24e1044600b8135077206ca07ec0112e4203f428a859b0bda038207ecacb0fe2521206bc0d701fa580caf78ad7184e544c63540fd804e17ac2cd81d500222bb428a80e081af001c38880d7004e558caf783fd002238a421840d783aa166c2f5972118be001c38891de8157035c07e80ab2c0633a2055c0ab01ae03f45708027168a30cc2f5956106a608dc90a40fd83aa035c5708c33168a449463940d781ae0754bbf801081af03f4b018b3d01fa580c05581d50022182c14680d71c5210ca07ec1d50022009c06dcda50b5102ae06d80fd0156580c0ea801107ca044408c85ed024a307c630954d2abe5584207882f0a361664896831919bd04962f684050f162ffc769888b18fe477c896851b0b320c646144119823233aa055c0fd01b602ac09280272e42) (ReplayFast.packedGroup 6 0x2543834063880a03e2014c003167900460cf800a8007004400180290d7a028403140d98b462e52050c00f05b6002a031c00b001e006c0b985eb04f20fe40d080810286067c30a8ba111ba237c31986eb225a44d45c287b3171e0e743b485188053000c005800f0036076a001c011001e002c16d8003005211ec0b985eb0c2a237405c8e70800705cc01496f5001e000c005806319b2147c93082d909f9018e0148173082217ac005800f05b2145430a8bb711ba1e0c8978b71029618f464e800b001e0b640b985eb022500a6005800f05b600a40b985eb00c607ec040810319b5018e01484030016003c1fc81a10102018c050813722ca0e7406c40a1993632da031c081080605cc2f581a31a5d00a6007800b05b605cc2f5800f07f2002c040819f0a2a33f430a86eb0c66237446f8c9f225e44d409b96210f660ecc66040118016003c16c81730bd6002c0078ad507c2467c0df400b80520204008857f001500462b6801100520204112402b8bda10140d140118056003c014960301be036c05080112e4215fc04087a5001211dc03140df805202840079721103e15fa015c0df014217b401480110056036c01481250021037e06d80a115aa103c2f687f481b70764014402b8a2a00aa050c0a1001e0204305881d0052003c171808117fa0fc420b8f9b088233742ca813c8143003c2bf81e50fd2075a044c081038a009c2f580a116b500ae20086b8805300a45c0802b0052003c2bf8a8f0bd6028457f402b81b6103c0158029001e15fc06f9609011206a206fc00f000615fc207800f2c9202245d589210f222e8c5c5878d02de2e5206dc02903b500ae547802980561cc4007857f0052036c13981b3082205748af40db805200ac314800f05ce06a2014cab7025a036c0eb800f0afe14c453b895707da10342f7819d089244bc89680b916e21c943e287c32bd200a4226815101be1c34385878511be1bc408e8634825b036c09681e082bb0f9c2f7819d11ba237c89680b903be44d43e287c300521edc3c487850daa1db4389412d82e6003c06d960901b615f41fc815d018e04e40eb96f515aa2b2c1f093a1025a49b454584370b3202e415681691116113c0ca41e5810233fa0f0c2732c122adc48c8c6881b700ac0f081c5004e15f4398800f05ce09cc0f2841101b6277463085150dce3264b39882d176e1bc4372876b0d161c4a06dc0db04e50796040857d04e6036c63a41e18056003c17381c522b639c456a402b80562ef40158081038a3b04aff88dd225a076ca698b8083b702045e0411d90620f948da8d730239075e0408aec805717bc0ce802b0afa09cc35283e70c2a237c89a87b70f721db43b581d708222edc4168d730d161b543f786331201075e13980810c66321a0d9c0811911068e1ed859e805717bc01582730c662ad2015c08115da00ac575408183ae068c0d9800701020b6c00840818366075c40481a304e6020420081b3000e15fc0448a8f03b602041f081b303ae001c2bf85eb1596054c2b1838f05ca2a7a040c1a304e602040d4c1a915a9076e0d9871703ad06ce0d981a304e6003c2bf81e10fd2076a00bc1e5002d075e0eb808106f1005e943872d002d078604081a31939075e0d181d7001e15fc0fe84df04e5076e0d18ac083af068c008808103ae2e8c0d18273010226b456a41d982ca003a0ebcad3174215f46334125838a009c2f58b3d024a2b520e2c003001d06fe16d8aea8347068c0d9c081001e182c8ce82db0fd5068e00781b302ca068c0078003004e17ac0df87e901422c7a0dfc00f0006009c2f58a77156e10040f441b38346003c001802701b606cc8d38c730c722b820d9c1a30a6e06fc0d986290383055c57f41bf801e000c01385370ff106ce5c080f7163d068e040800f0006009c06d8ce90346469c59e41a98afa2e8a0d1c081001e000c013864b15a9020600782d90101067e16c800e82e715fc00740818102003c0b2973102e6321455b8177adaa2c7a0b9c0812e62003c00896b72d260b8c0b99603004e17ac319417399b22fec360813d84221ed2040c00f2e62000c01385eb02e6582409e82730d4a0204639413dac120b8c00180270bd65cc40bb813d135a57fc28f88e3100a2eac5b480db0dd62e2c39e83a7026e05bca7e86ad19ea0c5a09ec13d1d622ef20bbd6090006009c2f5915b0c26237c89a8aeb103253f415290b50ed21bac2314173801e05cc58f8177156d05ce0b9819f2e622bfc4d68b56833f05cc00781778006192c013417394ee05cc007800307da009c2f5919e82e75cc45754017802e0d8a0b2c173025217640b2801d086d05ce421820707920fe40db85db086905963038135025217640f181648223074410e8167022102ee05d8b4c82e31964576415d8bca4bea08cd26f28da06e2061c2710185025604a8cfe822718cc67d40f987ca237c8a288e881c30bdc1c680e081cb14ac27f40e188120c32062c3ef0eb1030e1f480c4814f10a43ae40958ada13f200bc681002d020e08982d080cf1794116405783461e72010c5ff085d005e1e780e4801f015c0108017001e582404a80830bde019c55680a18a2a13a2041d7310105025602b8c4500ae005c00780212c122dd42f780072bfe237c89a85d10c662c3a041c00716d62bc45bb847714f9019e02b80170042582458940579b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x1eb4007841b0bc615b40d091eb037610d405a8ae1025214843b790512e82135413784530bbd049620d821f07460c141be837f02964ca48ba81ca823b029c00fc00f002f15b40d083f9039a210c25a801f002d029e00180a71965046ea4986ed0535029e00780a700060fcc17082dd05b20a7cb0484510e02000c07c87fd0dfa3194832411380062fda05cc5f3033a14843b79493124e24b4897912d017221b445f81c729ba14ec26c84d702a21e243c2845681ef000c66a40a7800600a40088007001e03dc07c82df014e040637980c1052a479207cc003188103de07b80118006004207bc2db001d036e0018bb8801f003c06d952518a2036ca92800f01ee0964a798ac1171632e4b799491196903de06d9525001e03dca4780f9020232e42f881ff29ba0af4369893881ef036c00780f7020254945c585f301ba44ca080c0db001e549464e40f781b654940078ac081b7003c03180a18006038c5734063800632ca007c0a100c603dc007935f0b6a31ca050c00f01ee02840808063291e036a080c259140e0bba06dd493124e32247ec8c5c80c7003c07b810101b6018c2f1948f23e616d468d80fb199104263758c3080c7036c050800f01ee523c29085e323e616648e79493125e21942008b9f1c66018c60e40db801e03dca4782590ada040406d4103877e5942080c25901f3281c0b282ee81ef000c6408003001e15b407c80f7001e000c961814b08520c24b5b9765084a0f9c494888b10e607dc3c188d719a903de00180f7001e15b407cd721048d03de00196b300060d6c00183e7001e0c24b5b802900ee5824380845101ee05943fe86fd23ee39cc49389f7290103de001951302ca306a050c165001d01de001825080c7045c189828f0371003e00780771702018c5d591a70cf1018e00780630bc614843b79493125a22fc2cb91f3174e02262cc8b2680ef2a3c007c00f07ce17cc03b8089234e29ac4054077801e2adc03b91a7261a2ab405a854e80ef01dc57685f3033a018c184881915c2249c49685210ede44b445f886d0b2e17e4a8184d515b61c0c2ce95cd2a4214fa03bc0a100ee03dc8d38679170103de05080630ada2eac29080f70b2e2e9a07bcbab292624b445f876f1a722c9a050c06302b6003c03185e308520284075c5b5299d028603b800f011317cc20183e714d610c47148c7280ef2a3c031815b001e018c2f1859700ee469c98680b50f762ada03bc403033a2bac5708ab715b614842ce8e33239e0a2408b845d1559018e0018bb9001e00a400185f307ce29ac64040118fd61ba2007c063002252440074063974600442f1949d19d2003c008815b18d215b406d800f0022018c56a815b05d60e8c2f194ed01ba1d3ca498927225e44b404483c1077e416403b4089a92624b445f852106121c0419884352ca2045c7b28f5d09ca1502031d1a719d231a429080110bc60fe421a811715aa449c05a85f3033a037420680a11d590046007800700062ee4001960906121c0422882e7005203dc07c800319020fcc184856d2e621e9407582e9053e004483380890006018a07cc0032d8d03de001960907e60f9c20983a11f361f6c07b89272926345a07bc0030be60674897886901025c6c06e81cb029607c44fb888081d7000caf840a18ede0284442886d117e249c2a084e50f2d02863b784e309c211143cb4089881a06741f3815305ee1e3488787c7107620fc41e87f710d621dc15980ea801f003c04480f72c1231cca4381170a42473c2ce859718dd003e044800f01422ef41f380f90be221ba07cd4f3178102865d1800f8142022407b9609001e3464a4381170a42165c686859d239d003ea3280b5081a03742f9800e81ef03dc8d382ee81ef02241778ce919f603862f183f9086a045c375829101bf165c67140a1811202845428a7f151a5824a798a89152217c43f894d281432adc0448ad529e617cc1f38aeb10de2bb2044c0031772000c0448c808123046c0844089800600a405b80892c121faa044c0890051023e11f91368113000c20680dd0be6067405b83e7061215b40d08cf71a52345c1a5891508a20fcca498419124e24b4499912f10d221c488781cb19aa052c1d081f1110e09bc13883d718820c0c171808917ee045c89b831d047e0c7a044d6090ee2064c0c780c7012102060018c8080c7023c60d402980062b9a008c00315d22eec64182b717f2335c06e80e0801f145c756400b800634b2003ccf70007002c0ea800f000e002c16d800302e6004406c800f000e002c16c8011000605ccb7a8cd906ae32fa008c00b001e001c13c82d907ea020430587e71be237cc36c4003801e002c00382db0006003c003800b05b2182c0b985eb01021f9c6f88df322ca00445488bbf174a0d743ab4011801e001c00582d90c1602043f38df11be64594001817300220d7407b8acd23825882008c00f02e6001c00582d901022b5c67e81011981000e007800b000e0b64001808114f22c043188b3e801f0284008802900c61afc014806307da05cc2f5800f233e2afa031c00f00062ca41ab8b22805305cc2f5800f0006002c0408ac3165a00a465b402b83aa2e2a014cc9f01ee1d5c5c683ff2d42324a007c0110016003c16d8173005217ac0fe811300c6000c040808915d900a601480810006002c0078a7716b600ac16d8b5681b7) (ReplayFast.packedGroup 6 0x5df207dc5e322ba00d202ec01d09ba0172075c075090903860018b52817313e42c0408d999a45ac0044087801e009c0e881032ac501f6380844b15b62ab457084550de64332033c7c902c209d2015c02b1939013615c8ce315b604046154035801e009c6558021801e009c0108035009a041c91484c701c100d60078027006a01340338106809b00843a887ea806b008400780270b6200d402681390332064406f816d0d8e0eb2026c00308a21c0481f8035801e009c2d880210fd61f943a286c7015e0eb40cc8139022900860078027009a008401a818d00fa1794b6d8523245211fca5b407d8006013401a818d00420e243808451010e01f48849103000e02346508d011a161014719408d895243e203ec087009a00d4007802723d201f2043c04d006a003c013815f00fb09941d640358042003c01380670006021c010800f004e00d4033d6db261a01f49144035800602240268389001e009c3f28e3b08a2008401a80eb000611443808ea51a1e40aa01ac0b90fc9008600780270b62008409c852300ce4a0a010c00308a21c0481f804d0112003c01381a1248e1f94300803500425b6c986922908be5d0c2a440358b6206040c380a3075a02343cf8281025e1f5c21a40218006013400780270fca11442d880fb0fd61c041d6822f006a1804010871d0b161342010c00f004e1f9471d87eb0e36008201ac00f004e16c40448731090e3e5475290232056134c9318fc9006a19741878779101e002447d87c90d6e1a0c81b40fb801e009c026808901730e8c04682ea809b003c01380fb01720384001804d010d02e607d80a3017201347f740fb809a003c01380fb0b56041e001808788a2021a07dc003001e009c0cb819902da04e4bb28106809b003c01392470fca1804026811901f603862f285230b56038208cc00f004e06842d8809f01461a1c32981152db64c3491480ad0a91045600180b9020f1c042288fea809b003c01380fb0272013207dc003001e009c380845102be5d947f540eb80063384b2e8e3480331ec400c83870e82128486240e188fe045206fc0030dd102e600181068123000c6844089801e009c6558089003e022e173800306b5022600180910172022400f83af001e009cb0487ad08320b9c3cf808b048a0fe40d086870ca60074281408b80060b9c380845101150246171801e8113000c00f800f004e582438084510172022409480df086e46342e292830121037e05c800f2932009a05cc003003e58243808451001e009c2d8809185ce0242053c16b031201d421a85c51ed10246171808b80061dec368902a8113210c1fc8435036e1cac097408398da31341b38c56803f007c017c5e3001e5284013402b99d20d9c65f401f801e009c014800300ee0fe40dd870108a240fc3f296bf2eca3fac17283ac801f003ca9280a0801f003c053801f290e04d4a3282dd05c2005c2f1802b0232308c37e814717ae00bc2cb93110da2029421f87ce805f16e40c4818b0da21f3a015c00f05b2007e00b80a7001e007c5018089010600ac1588ac1005e27ec4034089801e0b6c00f4083802e327200fc083002e327400f8ac08107029c08e87e329d9007eb128c0e803717f42bb4017802e582400780a7290e045ca3280b529e60b74170825905b2006c5de8b691756046c5ba401b816a006c00f808315c22fbc0f6973c81071484a498131239d007e6198521239e16742cb8c2a803734bc68d8bfd0236312200bc0a7001e005c5018089003e022c048801b03aa020a00dccdd17820e2c00d8101189102465658aed151e17f4210814081170f6c0078a030bc617cc0458cdd0122527466440918ede0d42044c00f014e005ca47801f01120244a498bab234e53d2048ca03178210141ed8933112a10b41c882df16d10226053800f0bc6037c04482db293a100cb1289cf18661484a4980b9124e053c17c80908113029c2f1949d014e2b8440c85210ede24b445f85e30b2e47cc0448ada81bf280c57687231a36469cb128c48803f003c05380170bc62b54a4e8ce9292624bc45b82db184a1bcc060812701bd005e0078017003e03ac0ea80e106ba0f9c2f9808b19363362075c01f002e33ec65f8cff290a24e489a978081c32f04041c0fb1729007e05385e301d6029c2fd80170bc6003c00f808301c233245708bab0716006c0808c3281c3524c499889503aa0e5c5ca408387ce17cc041808b1991020e2f9819d07ce1eb40d085212926249c499886d112a13542ef808306da5bac0458c1c803f029c00b85fb0bc6003c0d08ce90a42524c49381bd225e32fc0ce85f3221e21b406a84d52839005e05385e3001e523c20d8017003e1f8c38080e1024a2f045d585f1080a524c719892707120e448968b690f8a1f0c10f82d70e061e0c1bf836307825942092c6a91a321dbc81f40e1814e005c00f87010fc60cc467d8ce901c2309437686fd2215007e2f185b50fc64c4200bc0a7027a029c0928017003e523cb128b750e4630ca00bc0a7027a029ca478ba30be606742fd87ad0bc6003c2b681a119d2005c2909493124e21b426a85df05e61b7410f83a3060a14ba092c0a7291e2a3c05385fb0bc6188c053811d15aa17cc007856d155a2bac09683c10786049409ec5b50bf61732092c40310322b844938e33225e0e440928a9e825b1bb42f9819d0bf6)) (q (ReplayFast.packedGroup 6 0x2d0c5d380910246338c3ee81372e62343209ccba7012253cc0918ce2826f2e9c56d80bf2dda20cc40d8737233a31ba091cadb0806031e06381571685031e048842901f503063228806814f15c4804408b8f3e16bc0b6815e803f549400f402b880a00aa016c469278a119a007c08b0182003c3ed811500525b54070400f875e582406083f10112003c09b94fd22ba05bc1d38027018e171c14c85b3005a14940c780a700de1544180923d2a71030609c8028802f005c060400d806e1dbc00640178ede00da006c017001a18b200bc123002e5cc41984017806e048c0938a0318e6005c5a296cf105e44bcb158a070839048e68d80370182005c1988b45080a589401189bf186631cc1c882d7020100360608035168a0cc4006841d2bde008c639400d81820cc4201856d006a2d1401b876d0ed6049c05f96ed105e20cc418912f225a21944468db10202048c68d83390bea1c945b88afb09da00343e241238fb246741728c730f2630ca060c037024e048c20e80c10c5a04a62d7951a8183005c0608b4482471f7c6478d032c06523c09482e71a26332406880d70a225cc43d28d1b0f1a3cea060c0c1107620c44f640c18be63a1c1708c72806f030401b841d031606c2060c1270182048c3ef8cb50a2e112a091c127018218942dc8ca30a22112a060c037083a049c56080c10c5a003c59581230be631442e08e868247030431684ef1972168c64883a105ba0b640808c0f2a9a02f44198f0f103649bc10c8104818316bca50951b0bc632d4b6a8b2a806f075462881af020e2cac09396030c5a582c06a8ca7158202fc0dc8ca308aa16740608c0f05c60b9c0808cb5006e1bac45788b3024506e62dc951b0e9a32d41d88cb8836f1f7c64741af835e06c601a8b2a835f0cc4093948f1922101c0ab844a83170cc41f084030862223441881b1017e2b0209ac1b7037606e40de8ee0822334bc8c38cd8820718ec397410197de1dbc5eb4033882200ca077c6eb0de62f1a076c0810e41039634793308107034406b8f0e81031584029913c80fb1784925405781a202c2026d23f24f501166428b57004633ea015c3dd0df10046b01802b0b5e16ac71d8011005616bc050402b82ce0204a478e3b008a0134015975502bd01360408e3b2c061a9a015c07d01ca015c0408045005657bc0b3948f03a2558c1e583bf022238ec0e496030c06057c080809309021e8c3248755009901f607280572ac60f240e881670322544409a404da91e045c0be804d032e0e2403e808307c2062c5978b25173e2d0203ec26700310136054818704b618949a086ff01da01f40268269038d01f615c851100f903b61178fc101ae3ccc7938f390cca3c92072c6770101015e04080450222074471d948f02ce580c301815f0d4e0404049919900ae05f41d6810280af558c1df83c9291e059cb01819113b20dec1a183ac808b180c317402babde059c040948f03a203b40d780e72ac60f2408881c92c0600ac0c895110152078c156809d197e2b545f385cf18d2338c1088f1f1e461274790402b8102523cb0181d102fa059c02281970712039c07681d3022e00aa022c08103a2039c07681d302fa558c1e681111c76523c0e481672c0602a40c3804500ae078c09780e52ace0cc47f582b915aa173c07785111e4d04d604e81e28103580c00395ef026a072c0404135ac06028409a41cb804600a20e4ce3b02ce01ac0b381d101ce078c29580e51bc21204ab48a0925fe2824842809308d506563f98467009206520e3c1c72122424c2549094838f071c84f849f2155071e251849d214107161ef818b9c3a3b4a060c0c10de6219c3c9403387da062c2fa8032837f1b2c28086d0837b06ec2498ef2837706dc0dc84a909223b8a0dcc4ad0956120a0dbc7c1163212bc24c90d0836717149fa41a9a502299c23541a386ee42720d0c56f0ae23ee20cfc7390e6640520c5c5f510dd00e633a803882eb100c4ed4173a81a4a6c91f41698da20062030c061247d05962e3939482c3171c9c1415f825e52820aec4050e85056e2fd854a812b013c9b9408f89fa0254679403383361bac019403f82820204014815b05b203e417080b7007e0b6407183eb02be32d437686fd02ba023c7f3415f85c200fc0f682d902bb049437e8fc682b705040894153834a34cc0ba830a828703e40f68062816f0b8405b403f85c200fc05bc43f01bd00fe17082d9024a0b8401480b705b2028493794f1087a4f8401f829f28ce050c10a811882873a8c7f38243205100fea788ddd27c251b4a33803f02361f2c0c7820500630b04018414185ba0204056c2dd05c6301405681410dda0b8c1749772815b0b7455b82dd05c6050421e82e90dfa050c1f5815301a236f42f19653015a17e4a4b87030a0d054e3768d8a8287041cb0d8b1e81eb3a8c78a80f51ea1050617482dd190904f63758bbc82730b9c05b4107ac060086007802680231f94083400381420044003800300420b7c070808107be3b4c446893b00c504d601080e08073014c236403387da17446be8afb124e00e489781df038e00cc0e441319eb64a4a096c4c7009211aa094c25901f5000e00181ee824f000c22840b7800602da092c0030ff9038e00180e2823b000c2d2411b80062f1208cc003161104560018d2882072fd40cb4101852e1c645c940a98152) (q (ReplayFast.packedGroup 6 0x44e9a58112823f0ea4005411b97ba1e345fe41198146002a089d239070503fe9aa927a81870d2406190990aea42b2061c5710345029e0538ac0802f02b40149491002d02b608980ad05ce03fc8df80d105c20ba401f80c301423c14a31946727c23c1c789823b1cfd030e08c80c3023502b6056811381fe005a056c2e9015903fea48803f2c120b9c07181272e7603e207bc6f31559029e53b8ae128fa2ab200bc1292e6217e431787df036e0b9c06b80d1014e53bc3808f19002e112a053cf0f0f4a00240eb80d280c70fc47cd400b80c6002c0c6843f0c4902466428d2f177a1f345ab4063812204bc0c6800b023e4edca5f8187031a03fc03181dd073a02440058181175604f409897551eb607b40af80ea8123018c08f80ff0122002c0c0818d030e0e240d281e5036603dc15680a7022609fc9d281dd073a078c2e48bab027a1da4baa8325065e00240af83d7011e02ec1fe856883c7186400541dd8e0204f45d540a7831a002c08f81b303ca027c03180ff0302061c25d81e3004e023408187a50c4e0e741b58565014d044e07f8063030e06040c6800b023e06cc07b81e5034a026c04f838902260e742fc8781083a1c0409e8b9b0a1a38d2089c5f90f02187c2e48bab027a044c27582ea827b330c0ee411f81fe02440058181031a061c1c486a7258617ec42b811f073a2bfc5d18b95027a0ffc1ea411f8e0210747b98aff1756047c5c541a5834e0694156414f8d3e1f52053c41d2046029c7ca40ff829e03fc097c00b0bf218bc1de40ff825e03fc0a786d0825f04bc0a78181031a07b41c28009004e07a40f741ed83e2401480e819b1fed04be0c3800b029e063409780ff0da205740c3800b029e063409781e983d2072c0ec900e83d33fd40a18ff282bb40747fb816f202105468138fff03b240ba097c049005903fe0978091001606340428b3d0c4a1f6407f412f8122002c0c0818d071207b48f986250fb20544097878303d229e42fa83e102b90546005818d0c4a1f640f6838902a2009a0f8c1f1037607647f841f1a00606847fa415182a22bb20f6c091001606040c681ed08060e248f9812f0c4a1e0c3ec81eb01aa52344df8b5a83d707ac31241ed801606341c480270be6189410180d503d71d2495041518be607c20a7c091001606341c4808503d6009c2f981ed03ca07dc0a7815103e30f842a2876711161c0c897951f2c51054646d84030a8a222c897962901aa26fc0f88b20829f2bb42f983e10a8a158c0ae888d14ee255c0a781510f1220c489a845883ef079459e80ff95aa33fc05f81f701fe1c946c4883a83ef035406e92a10e3e31a20f8c71f254107b60c6800b03da1a9a0f7d01d0ae63e420f6c1ed15d61aa456a41ed83de0e240c6800b012207ac01381ed2daa33ea0f7c389031a002c04881eb004e07b420189be83db17cc59e85fb23e6236c2e3820301aa141c3968b1e83d7002c0c0818d03cd07a656a877d15d9079e33491f283cb1f6464741e38bee12ec0d9858e83c3432c0b790fe82270eb42138325065e0f5a07bd76310260eb2048c0fb0015018e0c3818d0302002c031818d0302002c2fe91db08420f2c1df804700860bc417593410c49018e2fe91db079247cc8fa8212801702441ce83a1006a00a40c08113000e018c070800b2586036c20180f6801700a404883a1000e044c1ce803501c2018c005840501ef5b446d840b78362403a048c02903c20e9c00793e1012203dc08980b7007e4f8c1004091874e02420f0c0e307590476243811c8077129401d41db894e00ea0ecc4a30075075e288803a83a3147401d41cd894200ea0e5c49f00750726255803a838f167401d41bf893600ea0dec499007506ee24b803a8373125401d41b1892600ea0d7c491007506a6247803a8343123401d419b891600ea0c7c4890075062e257803a82e312b401d4143895200ea09bc143026d057e2d7815e82731d1430b40e5898604e2032c06501c904b6337812c800b066c002416f893a00ea0b4d69106764f245bd8178828706847db8575220102360468d6c827316d442641379f5a43742b990e2826b1bac36f40e781ce086a091c627035102e634d80b90909041e0df80198032134c01d410582d200ea078c50f0075034e0b88ae4818f134409a803a817b115401d40ad81c602460078143022500ee56d803b1a2202446718405018d024604880ad1a1a02f4a488b42817b02b468680bd05ce30aa05ec091015a34343ef80bd174e105caef85e11a0651f4a868ca2817b02b46868adb007634443e682e118dd02b656d80ad174e041c07840ad8076344456d96f318de0b6461591e5012200ec6888adb1856586c5a19465016a1bb41f596f30e6224bc40d88650dfa0a4c28b9137206a07ac082843f015a49d45f5403b95b6034c615803b017a343201dc03b0769034e04881230076338cb0580d526d6052c8eb8703121e1e0c3ee842507e20b642208c6f05c60e241b78beb06c2331205ec0bd012200ec67194f31686048cb0580d523ae1c0ca7584ef18dd02f6048803b19c653cc5a183b701a630ac05e86ed058d034e09180910076338c9b587dd121e10941f882d9088231bc1b78407198900ee091809101a61f646868adb19365894b6a840118562d0c01d8c6e81a72b6c09180d30e060f8409b94971a1904deaea81238272) (ReplayFast.packedGroup 6 0x53404e85af074656c404c808b002203ec8f986a700ae052401286dd01e607aa045c08b000502be00180af00ae5282057c0030b5e05b405781972b622fd4a8785e301f601b41f98d2a815f000c2d7816d001606443f982110c49025e3a581508007000c04b801701bd025e0148003001e0e84008816d007e005c06d80dd022a1f840e880af01921c0c10782bb10d22424092873a8007000c1ce800680070a343f280031fdd0166368801d230900ce019801715d500ce1f686eb2c3e249c89680330aba02f405c83ed0dd61574b0f892f10ca249c434809705f62ab45658029151e582c06a82e300b22a7a05ecae52d82025a019c0330e12025a05cd569151d025e07e8a8e811300a4a478a8e80f71e94069800880db5494044404bac3603e201ac2852c7a4d9a003c035000d0116951801d270901063ee96d6803f1a449958752803b19c410e8fc1003e099c337866b0cda1b0c36286370082007406f4041845e428c85e90f5008209a412a82251dd641f4237803b138e07a200ec66f0bf2007c3368671043a3f0413386c50caa08bc00e8e251c464294848822b008209a412a81f51d9641a4492805f1f4205647bd8045108a452403490a70ab2160c03d81032c8e4dc47ac834712aa107c955837d042e13dc1e78547029e112c06e841c808b388c71281f323f23c94143804b01a2308c92480cf0bc6487426e9048803b19bc2fc801f0cda19c410e8fc10caa08bc1348255040200740f9941f23f23ce4143864701a10076338821d0cde080400f82670cda1b1411788451092212c8a4887f101e490c77880a103e2420c49286931f6a43ec1e994130ab210a400e801300f603ec0668786803f19c410e86c504ce19bc336822f003e11bc0228269026221148a4806d04aa0602022c01f08de1b14337821d04ce08aa00fc21d04ce3f843378139003e19c410e8fc10c36025c3ee86c5000219b41178ff3202e373c80080410172507c7a5884b101e16bc07d9379243a3a745f687a71e1d007e04b81390cda19ac133821d0ce219bc36186c5045e3f0400f804504d207d41008195283e212c4078c2d217a439c3df8eea808b09a4362866d0cde087414386711f821954117820123f2212c40780bd0d8619ac04b8139003e3fcc575822f008a1efc3758eea817b19b433789b30271011602280bd1a31011637590e6803f089c3ee80451366007c11486eb24a508de2018156846b071c114d6d51689011600f82d70089089e3ee89b3044e08a407d80d1237e3cdc79c8f270a6630c2114d0e7217202f4618422781f603448df86eb1e6d04e636187eb02721b0c1718124827310a4338821d1f82099c337866b0cda1b1431b822f214642f487a8041062a507c424887f0271025e335821d012e404a09cc26904aa3bac83e81a90076504c0f440978d861f8c17186c50d86087414187e3012e050416e87090272405204bc09704ce08747f041f5a122427c01d8eca812f0874338866d046a025a0cac227217d025e361825504d21b14133821d0ce219bc3368655045e32d43f182e305ba065409c8093046e3f04100809703ea249442280090452452403486931d2108de65a811515d617e48f988572542178c6188311237e02f479342359f820c5480b422d84463fca115d091212e09a41164229a0d241fc7ce9081069e516a04bc671043a099c337866d0d8a08bc04b8851236e09a4098409784ce087433786c5045e09a40c08097046906061148ebc812f08ac0368edf21aa017c349868f265a0604a038347046e3eaa036c22b00da22849678097068e0604b2385871d2206a47d442378b0e591a0f8c1f1218504c67e082010262507c11ad091212e08b60d48eca8347068c01d81bd1fe108ae11590b91daa06f4859422b845600ec0d490ce84573b7c0cd8ee6844b089485e4229a0e606a483a41598a720562113ceed007643aa112d0d303523baa111ce9d0352400210ec6c30d8a087410d42219d3206e47f8421f839a3a8a10ec6c501e1086e0eb8aea841705c4105884d21f9057e0fd815f1d32072c750415f82e2057a10ccf6d1ee205c4745415f9fee07340af4215a3ca3092098c13121ae3bb40d490be829b16bc0a642138bee472c02a8a3e842300643a88104841707340e490c6840b0664101c7f3003108067e0905d00823b52098c131216e06e476e4131839a04c20ffc751018d046e3d280090aae046c5f941fd837e3a720a7c14f0fa507ee0af8e9c83d3439c8698f891f61069675081a51d3d02860508ffe832b0e641f782fd11ca005c368918502bb09545a840a1a04e00ec754402b8aae2ff45e4802b17cd015e05085e10b5e05b42e285c30b220e742c781fb032e56c403a80572a1d05460f4815c80af05b41ce85af2b6204ec0cb81fd032a15e4134939304b6366c5b291990ce6015c17287e302a107f61ce82fd07de384c2a8819702764e4a0d0c1a103fa3fdc0c7900483fb072c0d88ff083f7178c05040078052000c070800703ef5b4421941a1a0023fcc0d0901083e33bc40d490da817301ec05c400d801a112a055c0ab056a15cc2b78faa83df0c4c7c041e39e663a0c0c58f3483bb3cb40dd8f34834b076474c41a39d36066c74c41879e4e3cd40ec8f328303430486c81a91ddd057e80881db1fe504c6772818f1dd904be2fc812926c64e2a094d3892431)))) (q (q (ReplayFast.packedGroup 6 0x3fe4079810d034e3774025806500fa213487781c9034a082a032cddd0db6003c07890ef0bbe07242a190fc809746ec08681a709f213dc02592390db6003c8778145039243f42a9942920c23d848829087220e3e1c032914b20bd012e27b84f90b8e04340d381a50102012c877408181e603243379373109a0824040875b06421d448c1410d834e3b6c77b866f08ca11a40788013243a043401f41a7834e3b6c0d28ef502863baa0d3c1712025069607e80f90db5062e26283bc82a3038c0c940b7816e4072096c12d1e65053e31b87a8827b03c4a1f40978d3600ba01dc1a50076076c0c58ff480831d3c0208097029e0b4c02b813c829f025c127802f034104f680082231d3a3fcc0df80e52021025e12780968107015c0414097805e010402b80f901fa03ac8de81fa808304f404b814f005e1a6c020414f827a054204bc097027b069c21f82d3027a46f4078814e827b1d2c09e41a7a8de0b4c0cc403b8076069209ec019015e46f201dd01d00763fda09dcf2903963cfa096cf2f03623cfa090c1c715c208d468c40af81e200fa020c0af0081040603386d10202047e13480288203019c31b86d104ce09a43d48198812706dc02a809f003e11bc07c8115036608042c7816d00bb045406681b30992049c049858c80ab028c00f846f01f204540d982010a6a163a016c3ab0015007e02a801f014602740168467278205ec02e40ed834e4d5a04dc0f903d9015600f80f9014609a40a8401f803e015408f86ad0279007e02a801f1fee03e404d81b3022a03b40238263014a04842c640ed81f2040426080ec820303e408a81b300aa04c4005858d0b1e423c82b91ab143605ec83890b7068208c4080401f80aa007c08f813d09824004272900682471d140f94121ae7e19c402d81b72615047e07c805502a203e4076411d899e07ba076c0cf0ea2026204dc05501f2045403880750136378400185c50192047c0f640558262012402a867d024501566ac8fbf00aa35640058fde80ab04b46ac9005027604b408a80f91ab20124005856d0cba08fc07696dd2b62064c08e81b3119a015447d81210d125b2a076c0f91ab203b209dc0f91ab204ec7be80ed82f603b209dc0f91ab204b486e823f0092002c08b91f12dba46dc47a801f219e437c39c834c824341e47bc904523e2232c08e403d807a157a08fc6d10b261a6408a80e1052d017e7518ff91fae407c818805f1a9d016e08f847900b5047e02d869b005e041607c80678ea2033a02dc13b026203e408a81b3019e163402d866f109a1d7c3a8930a80b7045407c81b30b1a033c09d812100b65dac049801d023e0384265810480b7045407c81b30b1a033c14c801f03760384033805b055a132a0ddc131022a03e40d9858d14361a6409d81210f46085c3b181bb0d9e132c0058341067e0fd4a2e41bb87520b941b8413b81f2045409d81b30b1e05ec0d484cb005106a63378122824303e40b680ed8366378202ec1a90376148c07c8115024224740e9800100ba03b204cc05b005e17541dd405b822a00bc02c805a804b00940f081430396432201cc26d05be466a00fc0f9019e007c1178131013200e4113401f8262026401c80f9003e054209ec0f9003d026604c8673042608a41158131027a1c3c486413dab9208a204cc22901f204c404c86e1043604c409e8b451a622b82109c22901f2033c109822f8e96093c9d880a3005d084e0988701045208ac07c95b1013206cc0a8809f0146084ca5783a5027a2fba115c131013203e4005811904d60542114c0f9026208a48de9619045204c433a91bd01f2066406781b3022a12e43a595b90b1908a607c80cf0032089e3a5866b049e448436440419fea400c0c7900e800f0104003406d80da001a109c213000d07960f2800683cf079c00341b7836e001a112d3a5000d03fe07f800683d707ac003412f825e001a094c129000d056e0ad800681cb0394003421da482001a040c081000d00b60168006843732ac00340ed81da001a03ec07d000d013602680068247048c003416582ca001a0d9c1b3000d05860b08006842f1a9c00342118c5e001a107c77f000d08063a6800683eb323c003401b8036001a07dc0fb000d07ce3a9800683e316b400341e98b2e001a0ecc90f000d074652e80068377158400341a9a27a001a0d1d611000d066ea508006832b54740034191a62e001a0c0d465000d0566a3c8006829f533c003414da542001a09cd1ad000d04c69408006824f189c00341258f02001a08ac5f7000d04362d3800681fb16d400340f98b5e001a079c5f9000d03c62f0800681c716e400340e18fb2001a06fc5fd000d036e3ef8006819f189400340cd8c3e001a064c61d000d02f630d80068173178c00340af815e40040cd8ff2815f06bc0b78ff0815b40040a1900480ef06bc0dd90108097072487e403fa3e6001a00fc01f000d00be368801d0d9100a60d18e9f200606a47fa4007800e00a2007d21d00264dca003c00f015a038c003400f80ee00bc0708077001e012c08a402f805e00fc1719609002e00a40718701024e1bf40929030807f00fc1588017001e0bb204cc6750a51022e5eb8b0b2efe2fba02bc0f10435009687890bf03b243aa001c0032502000c2d78025015e05b4209814d013a0e8cad88cab23e6015c0a4810d27260df2012c0af0006) (q (ReplayFast.packedGroup 6 0x5c0018012801f003400b8003001e004e030803e801f00340028021001e000c1d58199022e004a00bc003020200ba007c0050006080402c81031aa6132c0cc805300c9003600280030d36003c25c80cf03d2080400687a502061e8420981070c920b8c079803f0b9610f416e87af0ab600d2006c69b0006003437e82e32761003600280250332045c001800d0027076400481110dd635f405d400d801e033c21e8025032e01fc01f85cb0b9203cc1088199021607640b084b900065c840068701036a0524028802b26b60abc00d82dd0282005400980168037000c00d904b00bd00ae01891c8804b10fc067400f8d36000c0174005801e000c00280f901310016001800f004a0eac02a800503e50096007800300aa03e4091401b9b5603ba00bc18101ea00ca009cc2d026a051c06e8dc502123d4c2998f48801f002c009800f002e007c237809a802f024c1de400f801e10fc07c80ce801f03e40cc800f0026080a007c0f9032e05ac007811501e2148c0768394802703e40499618801f17240cd400d82ba0312005c0f101fa00fa002c697005e47f433781f08007002c0f2800f001606dc006800501f62cf4b76800b036e000c5d1800d000a20bc41b912f126658ac63482db0429003e1f08013001e100c0068005033a10c444581df0181004e0078403001a001400581b701f6055c5ad400f8006002c0db800d000a03ec5e084050381000e00581b7001a001407d80032e4207943d2800f013e006c00481550176008c047400f801e002c0f280032e421e940db80fb01c6066408b8013027e074400480bb011e07140aa4013801e002c0f280032e42037c09280e303ea003400287510032031ca1d81c3007201e408d400f8016079400197210f4a003400281b701f60e2400480bb03ee023a006c003004d0016001802114ee00146cf82e51559001654f800d07c2003c0098017226a000c010908d080a06746b98a77000a0b6c55b4017911a0cb2009c00f001a002c0db8003153e022420285f10f7a0f84069805d0e85003e00581e515d9003600581b715a9002e0068017019e003c0ff800b04d6004a007c017001a000c012800f04ca002a012c0cf026601140a6400f8006005c00c80af0db5003600180250056003491c91bb001e4da4136400d801a0094001802105ca035a006c025002e003401e8269025a07740d781431e6100f601e80471e5a06f47414047839206bc740403d9e663cbc0dc8e8480570094001801700420034015811f03d900ae01582e5006f035c0c3813b028605bc795402b82661d443a381a2804b005c00180370056009401e923900320dec1d24025831e009201ed3790ea20282015c02b006f00940018017004e00dc0c78067018e012423480a500e201cc0e680c3026e06c40a1823920ed00de0128d5925c6000c91c91bb0fa2063a014d2390032061c1bd8381153e02fc58540258006005c0d9803d0052012c0c982252dba011c7e0802b1baa4de47ad80250682047401b404baa1e01d40378138805300a400c819700fe487201ec003002e009c01e805326e6012c0cb80c7029e3752025cd5902f602ac9708012807b066402496dc802f005c07e802b031601340b2402b809a068200bc003005601d400b402b8056003437a8003243a03f40df402b800603f42588017804202c2006c003004200ac00b800d01ca00f40218080807b48d4094402b802e000c90e802117d9005e015800d016a000c0d2815f010a06340c1934b008601d400b8113038e002407d807b01765d5c097402b801a03f400181a1027a013c8a6846b285e064408180090056402480090051f7e05140c6818303123f7c0dd8f6b069e00f2015c00d034204f40c8800301fa013c2358103001245340138575037606140c1817f021a051410c9011202e10ec74e4013802601dc05b4013815a400a006c00d0086000c0108bed015204ba006c00d00520254063400d800600845f68485243a18dc98280190152010c097400382e2041402d8003001a04c48dd83bd109a583c2338465237a012c009863701ee0ccc172844b113a08cc54f400d801a016c0828131077a213407c801108ce46ec0f580e101b6005416482df05b608141c4802a801b0564082805b2c1e119431b8467002621341de91bb000605b406b833305ca22740068233011505b602d8105287e21341de80f903ae078a082c05b01f2041400c81d303d9017656a838f1595016e071805b00ba048e0cc8479018e132c02981a880bb038c0d980cf03ca027c00f846f1bc205b4091805c83a711bc00f405b81c6079c08c80e302da58640db86c700b60eb20e6c103041e591a0e3c0e124f101363a88747009905960a281c6816306940af921d0266057c0798bed0162010439f81650a0d0206040822c839703e401381830bcd05c610d802080d31a1435a921300d105160a281b902e240120e3d00103fa40420dfd01b205e072c0b88fff09623aa208ec11d1f9d06ee7c58f9103623e320d3c2530f2a0e7a019c03315d9043608681a7212e05c484d41a7837e06e4850418f83ae2a7a019c03314ed051675081b11d3504367658ec903623b32040c221039a063c74d407d80ea13349b14065824e00fa025c04b1d4606e4809404ba00e012c032821f1dd5019602581cd2025012e0d3804b1cce38f4337820c8097) (ReplayFast.packedGroup 5 0xe5ca628ac3071252140048026801b02e4036808680172a3c00186a915d500260b380078002001c0cb400181c603f40048003109a000400c400981c6003c000c1830001001e00280fb0002001c08c8193022e00240428003001a33ec56a800b167900360068aeb177a08dc5ab400d801a2a3c0ba8a76801b002c3548afe8017145c05f911b0359001e001800100ae403c003846f003e03cc01380210006084409040078006001c02c80010b260234013400780020684035800b08cd000607e800703160002003c0e301f2000c9bc805900ae072a000c0e30342038c0018057000e063407180f900823fcc7c690132022196c0004009800a000c00392c30fc5001e00180cf01c6015c80d40058006001400380e3001a002400b8019010a060c98e8013002a09a40d0838503b2015c00d401580321b4499981a101d61a8407f4013800e000c07180170032060c0098009001a018c00a401b82aa01ec00d8e690be617d4693401b976603645e04017800e03f407180168013001401380070026038c07e800300ae010480980171fe6198400c81831f1a00042f38059034100066e78001017a4de491c838500fa40447e883450012067c03440198102025c0af401781ca062c0d28164802b069c1764013800e000c07183ab0da200b4007c165034a057a006c00500420b64001800701c6020a003c005000600340168021000e033c1008439087a00fc2e4800f00ae004c16c80d101d20ab40a987a50012145c08840138006003c00b80050402001c01085170121003e0798211000a0034010800f00860344054812905b20b8c2589379281a006a007c0f3042200140068021001e053409c9381096201d49bc93630146006a007c03f0b9617240798211019e10f421c8005001a0084016800f05ba03a416682c3043a0f5c2589379002600a2007c01701e6084401f8201000a00340108003002a0064051800f003a08742649255024d0076006806f007e001401080f30422005c00c80a302e6000c100800f0962006e067900f054e3fcc5f78d6f1615006699983bd04d20b8c01b4017819e10e41008005001a008401680032772075410380a9013a027c024800f00ae00a40f64013855a073c0878150800f00140068021005a004c0ad8195000e03c41f880a6802700140108032801f4de443c821c801b0014010800d001e00fc0fa85c90b9603c400c80c7087e11f40cc81970216014c29e814902f20aac273400f81e60014006800f0026032421f8199032e375431b87a90075004e002800d01e21b6c01d400f818e00360d9800f001a5c8400b8013003a0b7401f8139099600540934013801a))) (q (ReplayFast.packedGroup 3 0x2bfa004c00f01722cf4b6a8000800f0004b678831111a055c74683ff172900060028ad50016003c078801115c2000c57580cb124e44b4005972115ca075400a8001159a5b045584001800603cc00581d515ca003c2e38aeb019624cc44a8931106a249c89683e1001a5c84a428a791572097c4948009155e0e241c783f5000e0a8c0b181f9000249640b483cb022e04ac0d580b28003001c000801301cd0056001800b03aa2bac0658933112a0f84b908001084a4a3c961820701aa052c5658ab7173e12cc4948ac1153e0e24009c17d013a0662007c0f300020332004c00315d6032c4998895124e44b4375800b07fe) (q (ReplayFast.packedGroup 1 0x3c42e585c90172002468c8b5719f6008cb12977f190a311465a81d522ca001a004c001001e02e40048c9b0806100400581d502ed002e00080b92daa) (ReplayFast.packedGroup 0 0x140008003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36857 : (runProg 6 (evenMask 217) (s36857,get4 s36857 0) p36857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h38 h60 h62 h64 h72 h76 h80 h88 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s36857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3331,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u1 Z3 1)⟩,⟨Z927,(R (R Z4460 u60 60) u124 124),Z927,Z927⟩,⟨(R u29 Z1555 29),Z5426,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),Z6384,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3589,(R Z7610 u104 104),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),(R Z4771 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),(R (R Z5578 u60 60) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2575,Z6722,Z2575,Z2575⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3820,Z7821,(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1287 93),Z5072,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5769,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2786 u102 102) u126 126),Z6907,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R u76 Z599 76),Z4175,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1409,(R (R Z5232 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2220,Z6164,Z2220,Z2220⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7269 u104 104),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3401,(R (R Z7470 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z979,Z4531,Z979,Z979⟩,⟨(R u93 Z1593 93),Z5458,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2484 u80 80),Z6500,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z183,Z3642,(R Z7706 u104 104),Z183⟩,⟨Z1127,(R Z4798 u72 72),Z1127,Z1127⟩,⟨Z1831,Z5612,Z1831,Z1831⟩,⟨(R u113 Z2613 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3861,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1335,Z5114,Z1335,Z1335⟩,⟨(R u45 Z2084 45),Z5856,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2827 103),(R Z6963 u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4231,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u76 Z1445 76),Z5264,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2253,Z6252,Z2253,Z2253⟩,⟨(R Z3046 u124 124),(R Z7345 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z45 1)⟩,⟨Z1005,Z4671,Z1005,Z1005⟩,⟨(R Z1655 u80 80),(R (R Z5500 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),Z6561,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3716,(R Z7746 u104 104),(R u38 Z263 38)⟩,⟨(R u88 Z1175 88),(R (R (R Z4835 u60 60) u72 72) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1854,Z5662,Z1854,Z1854⟩,⟨Z2666,Z6812,Z2666,Z2666⟩⟩,⟨⟨Z502,(R (R Z3963 u60 60) u124 124),Z502,Z502⟩,⟨Z1357,Z5150,Z1357,Z1357⟩,⟨(R Z2161 u46 46),Z5976,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2868,(R (R Z7053 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨Z724,(R (R Z4302 u60 60) u124 124),Z724,Z724⟩,⟨(R u93 Z1485 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z6308 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3527,Z7552,(R u1 Z92 1)⟩,⟨Z1030,(R (R Z4711 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1754,Z5535,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z6640,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3760,(R Z7781 u64 64),(R Z323 u39 39)⟩,⟨(R u88 Z1236 88),(R (R (R Z4886 u60 60) u72 72) u124 124),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u38 Z1925 38),Z5712,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2734,Z6849,Z2734,Z2734⟩⟩,⟨⟨(R u76 Z542 76),Z4122,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1384,Z5197,Z1384,Z1384⟩,⟨Z2183,Z6052,Z2183,Z2183⟩,⟨(R u113 Z2933 113),Z7158,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4404,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5363,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2356 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3311 u124 124) u126 126),(R (R (R Z7436 u16 16) u80 80) u104 104),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3339,(R (R Z7458 u16 16) u80 80),(R u1 Z10 1)⟩,⟨Z932,Z4474,Z932,Z932⟩,⟨(R u29 Z1565 29),Z5433,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),Z6408,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z148,Z3613,Z7620,Z148⟩,⟨Z1101,(R Z4777 u72 72),Z1101,Z1101⟩,⟨Z1819,(R (R Z5585 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u49 Z2579 49),(R Z6747 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z429,Z3826,(R Z7841 u64 64),Z429⟩,⟨Z1307,Z5083,Z1307,Z1307⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5780 u60 60) u124 124),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2796,(R (R Z6935 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4180 u60 60) u124 124),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1413,Z5243,Z1413,Z1413⟩,⟨Z2229,Z6184,Z2229,Z2229⟩,⟨Z3016,(R (R Z7296 u16 16) u80 80),Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,(R (R Z7474 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z985,(R (R Z4544 u60 60) u124 124),Z985,Z985⟩,⟨Z1606,Z5466,Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6512,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R (R Z7711 u64 64) u104 104),(R u65 Z221 65)⟩,⟨(R u88 Z1135 88),(R Z4806 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1835,Z5638,Z1835,Z1835⟩,⟨(R u113 Z2617 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z486 76),Z3874,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1343,Z5123,Z1343,Z1343⟩,⟨(R u109 Z2121 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,Z6994,Z2831,Z2831⟩⟩,⟨⟨Z671,(R (R Z4244 u60 60) u124 124),Z671,Z671⟩,⟨(R u76 Z1453 76),Z5294,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2270,Z6272,Z2270,Z2270⟩,⟨(R Z3050 u124 124),(R Z7354 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,Z7495,(R u65 Z65 65)⟩,⟨(R u88 Z1016 88),(R (R Z4683 u60 60) u124 124),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5507 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6580,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z290,Z3725,Z7751,Z290⟩,⟨(R u88 Z1180 88),(R Z4842 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1865 u104 104),(R (R Z5690 u60 60) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2675 u124 124),Z6830,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z510,(R Z3983 u72 72),Z510,Z510⟩,⟨Z1362,Z5178,Z1362,Z1362⟩,⟨Z2170,Z5996,Z2170,Z2170⟩,⟨(R u88 Z2875 88),(R (R Z7072 u16 16) u80 80),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z748 u16 16),Z4322,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3242,(R (R Z7408 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3536,(R Z7580 u104 104),(R u1 Z102 1)⟩,⟨(R u88 Z1034 88),(R (R Z4727 u60 60) u124 124),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1761 u102 102),(R (R Z5539 u60 60) u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2532 49),Z6660,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3764,(R Z7799 u104 104),(R u103 Z342 103)⟩,⟨(R u88 Z1245 88),(R Z4897 u72 72),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u38 Z1940 38),(R (R Z5735 u60 60) u124 124),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u62 Z2745 62),(R Z6857 u104 104),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u76 Z546 76),Z4134,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1391,(R (R Z5205 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2187,(R Z6070 u104 104),Z2187,Z2187⟩,⟨Z2946,(R (R Z7192 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4412 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),Z5378,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,(R (R Z6340 u16 16) u80 80),Z2382,Z2382⟩,⟨(R Z3315 u124 124),(R (R Z7440 u16 16) u80 80),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z18 1)⟩,⟨Z941,Z4495,Z941,Z941⟩,⟨(R u29 Z1569 29),Z5442,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6424,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨Z164,Z3617,(R Z7689 u104 104),Z164⟩,⟨(R Z1117 u24 24),(R Z4783 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1823,(R (R Z5595 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u49 Z2589 49),(R Z6771 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3847,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1317,Z5096,Z1317,Z1317⟩,⟨(R u38 Z2043 38),(R (R Z5787 u60 60) u124 124),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2809,(R (R Z6939 u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4195,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1424,Z5248,Z1424,Z1424⟩,⟨Z2238,Z6208,Z2238,Z2238⟩,⟨(R Z3021 u60 60),(R (R Z7301 u16 16) u80 80),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R (R Z7480 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z991,Z4575,Z991,Z991⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5490,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),Z6528,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3671,(R Z7722 u64 64),(R u65 Z233 65)⟩,⟨Z1148,(R Z4814 u72 72),Z1148,Z1148⟩,⟨Z1839,Z5643,Z1839,Z1839⟩,⟨Z2647,Z6800,Z2647,Z2647⟩⟩,⟨⟨Z492,Z3878,Z492,Z492⟩,⟨Z1347,Z5133,Z1347,Z1347⟩,⟨Z2136,Z5874,Z2136,Z2136⟩,⟨Z2840,Z7003,Z2840,Z2840⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4258,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1470 29),Z5299,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u76 Z2277 76),Z6288,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7372 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3500,Z7516,(R u65 Z69 65)⟩,⟨(R u88 Z1020 88),Z4693,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5518 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6596,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3735,(R Z7770 u104 104),(R (R Z297 u72 72) u102 102)⟩,⟨Z1190,(R Z4853 u72 72),Z1190,Z1190⟩,⟨(R Z1869 u104 104),Z5697,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2679 u124 124),(R Z6838 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z530,(R Z4027 u72 72),Z530,Z530⟩,⟨Z1374,Z5183,Z1374,Z1374⟩,⟨Z2175,Z6012,Z2175,Z2175⟩,⟨(R u88 Z2884 88),(R (R Z7077 u16 16) u80 80),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4358 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5337 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3259,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,Z7588,(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),(R Z4753 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1786 u39 39),Z5550,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2552 113),Z6676,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3774,(R Z7805 u104 104),(R u103 Z346 103)⟩,⟨(R u88 (R Z1252 u72 72) 88),Z5058,(R u88 (R Z1252 u72 72) 88),(R u88 (R Z1252 u72 72) 88)⟩,⟨(R (R u38 Z1948 38) u46 46),(R (R Z5740 u60 60) u124 124),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u62 (R u38 Z2751 38) 62),(R (R Z6862 u64 64) u104 104),(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨Z551,Z4151,Z551,Z551⟩,⟨Z1400,Z5217,Z1400,Z1400⟩,⟨Z2198,Z6092,Z2198,Z2198⟩,⟨(R Z2970 u60 60),(R (R Z7196 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z905,Z4430,Z905,Z905⟩,⟨(R u93 Z1528 93),Z5403,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3319,(R (R Z7444 u16 16) u80 80),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z22 65)⟩,⟨Z958,(R (R Z4503 u60 60) u124 124),Z958,Z958⟩,⟨(R u93 Z1583 93),Z5448,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2467,Z6440,Z2467,Z2467⟩⟩,⟨⟨(R u76 Z175 76),Z3633,Z7698,(R u76 Z175 76)⟩,⟨(R Z1121 u24 24),(R Z4788 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1827,Z5603,Z1827,Z1827⟩,⟨(R u113 Z2603 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z465,Z3852,Z465,Z465⟩,⟨Z1327,Z5105,Z1327,Z1327⟩,⟨Z2047,(R (R Z5847 u60 60) u124 124),Z2047,Z2047⟩,⟨(R u103 Z2819 103),(R (R Z6943 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4206,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1440,Z5258,Z1440,Z1440⟩,⟨Z2242,Z6224,Z2242,Z2242⟩,⟨Z3041,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R (R Z7484 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z998,Z4655,Z998,Z998⟩,⟨(R u88 Z1641 88),Z5495,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2507 113),Z6544,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3677,(R Z7741 u104 104),(R u38 Z256 38)⟩,⟨(R Z1169 u24 24),(R Z4825 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1847,(R (R Z5651 u60 60) u124 124),Z1847,Z1847⟩,⟨(R Z2652 u60 60),Z6807,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u76 Z498 76),Z3882,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1353,Z5143,Z1353,Z1353⟩,⟨Z2156,Z5964,Z2156,Z2156⟩,⟨Z2852,(R Z7013 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R Z719 u80 80),Z4275,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1475 29),(R (R Z5304 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u76 Z2286 76),(R (R Z6298 u16 16) u80 80),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),Z7386,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3506,Z7524,Z88⟩,⟨(R u88 Z1026 88),(R (R Z4698 u60 60) u124 124),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u38 Z1730 38),Z5526,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2524 49),(R Z6616 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z305,Z3741,(R Z7774 u104 104),Z305⟩,⟨(R u88 Z1229 88),(R Z4864 u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u45 (R u38 Z1880 38) 45),(R (R Z5702 u60 60) u124 124),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u49 Z2694 49),Z6842,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z536 u12 12),(R (R (R Z4038 u60 60) u72 72) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1380,Z5189,Z1380,Z1380⟩,⟨Z2179,(R Z6028 u64 64),Z2179,Z2179⟩,⟨(R u49 Z2908 49),(R Z7120 u104 104),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z830,Z4370,Z830,Z830⟩,⟨Z1500,Z5358,Z1500,Z1500⟩,⟨(R u109 Z2324 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3298,(R (R Z7419 u16 16) u80 80),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3577,Z7599,(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),(R Z4767 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1796 103),Z5573,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2556 113),Z6696,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z360,Z3797,(R (R Z7816 u64 64) u104 104),Z360⟩,⟨(R u29 Z1260 29),Z5067,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2016 103),Z5746,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6871,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z564,Z4167,Z564,Z564⟩,⟨Z1404,Z5223,Z1404,Z1404⟩,⟨Z2211,(R (R Z6112 u16 16) u80 80),Z2211,Z2211⟩,⟨(R (R Z2994 u124 124) u126 126),Z7218,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z920,Z4451,Z920,Z920⟩,⟨(R u93 Z1534 93),Z5411,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6364,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3325,(R (R Z7448 u16 16) u80 80),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3333,(R (R Z7454 u16 16) u80 80),(R u1 Z5 1)⟩,⟨Z929,Z4466,Z929,Z929⟩,⟨(R u29 Z1556 29),Z5427,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2421 109),Z6388,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z139,Z3591,(R (R Z7611 u64 64) u104 104),Z139⟩,⟨(R u93 Z1088 93),(R Z4772 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z1809 103),Z5580,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2576 49),(R Z6723 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3821,(R Z7831 u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),Z5073,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5771 u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2787,(R (R Z6917 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u76 Z600 76),Z4176,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1410,Z5234,Z1410,Z1410⟩,⟨Z2223,Z6172,Z2223,Z2223⟩,⟨Z2999,(R (R Z7271 u64 64) u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3412,(R (R Z7471 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z980,Z4536,Z980,Z980⟩,⟨(R u93 Z1594 93),Z5459,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6502 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R u76 Z187 76),Z3644,(R Z7707 u104 104),(R u76 Z187 76)⟩,⟨(R u88 Z1132 88),(R Z4799 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1832,(R (R Z5614 u60 60) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2614 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z482 u12 12),Z3866,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1336,Z5116,Z1336,Z1336⟩,⟨(R u109 Z2110 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,Z6964,Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4239,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u76 Z1447 76),(R (R Z5265 u60 60) u124 124),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6256,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3047 u124 124),Z7346,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,Z7490,(R u65 Z62 65)⟩,⟨Z1009,Z4677,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5502,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),Z6564,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u38 Z265 38),Z3718,(R (R Z7747 u64 64) u104 104),(R u38 Z265 38)⟩,⟨(R u88 Z1177 88),(R Z4837 u72 72),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1858,Z5666,Z1858,Z1858⟩,⟨Z2667,Z6813,Z2667,Z2667⟩⟩,⟨⟨Z503,(R Z3979 u72 72),Z503,Z503⟩,⟨Z1358,(R (R Z5154 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2164,Z5980,Z2164,Z2164⟩,⟨(R u88 Z2870 88),(R (R Z7068 u16 16) u80 80),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4303 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1486 93),Z5314,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7404 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3528,Z7554,(R u1 Z99 1)⟩,⟨Z1031,(R (R Z4712 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1758,Z5536,Z1758,Z1758⟩,⟨(R u49 Z2529 49),Z6644,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3761,Z7785,(R Z326 u39 39)⟩,⟨(R u88 Z1238 88),(R Z4888 u72 72),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u38 Z1927 38),(R (R Z5714 u60 60) u124 124),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u62 Z2736 62),Z6850,(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨(R u76 Z543 76),Z4123,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1385,Z5198,Z1385,Z1385⟩,⟨Z2184,Z6060,Z2184,Z2184⟩,⟨(R u113 Z2934 113),(R Z7162 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4407,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),Z5367,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R (R Z3312 u124 124) u126 126),(R (R Z7437 u16 16) u80 80),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R (R Z7459 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z933,Z4475,Z933,Z933⟩,⟨(R u29 Z1566 29),Z5437,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,Z6412,Z2435,Z2435⟩⟩,⟨⟨Z160,Z3614,(R Z7622 u64 64),Z160⟩,⟨Z1105,(R Z4778 u72 72),Z1105,Z1105⟩,⟨Z1820,Z5588,Z1820,Z1820⟩,⟨(R u49 Z2586 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3827,(R Z7847 u64 64),(R u65 Z434 65)⟩,⟨Z1309,(R (R Z5085 u60 60) u124 124),Z1309,Z1309⟩,⟨(R u103 Z2029 103),Z5782,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2802,(R (R Z6936 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R u76 Z607 76),Z4187,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1414,(R (R Z5244 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2235,Z6192,Z2235,Z2235⟩,⟨Z3017,(R (R Z7298 u16 16) u80 80),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,(R (R Z7476 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z986,Z4551,Z986,Z986⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z5470 u60 60) u124 124),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2492 49),Z6516,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3651,Z7712,(R u65 Z226 65)⟩,⟨(R u88 Z1137 88),(R Z4809 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1836,Z5639,Z1836,Z1836⟩,⟨Z2626,Z6793,Z2626,Z2626⟩⟩,⟨⟨(R u76 Z488 76),Z3875,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1344,(R (R Z5124 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u109 Z2122 109),Z5865,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),Z6995,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z692 u16 16),Z4251,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u76 Z1456 76),(R (R Z5295 u60 60) u124 124),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u76 Z2272 76),Z6276,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3051,(R Z7362 u104 104),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,Z7496,(R u65 Z66 65)⟩,⟨Z1017,(R (R Z4684 u60 60) u124 124),Z1017,Z1017⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5510,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6584,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3726,Z7756,(R Z294 u72 72)⟩,⟨(R u88 Z1181 88),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1866 u104 104),Z5693,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2676 u124 124),(R Z6831 u104 104),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z512,(R Z3986 u72 72),Z512,Z512⟩,⟨Z1368,Z5179,Z1368,Z1368⟩,⟨Z2171,(R Z6000 u104 104),Z2171,Z2171⟩,⟨Z2877,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z750,Z4327,Z750,Z750⟩,⟨(R u93 Z1490 93),Z5329,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3243,(R (R Z7409 u16 16) u80 80),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3540,Z7582,(R u1 Z103 1)⟩,⟨Z1035,(R (R Z4728 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1762,Z5541,Z1762,Z1762⟩,⟨(R u113 Z2549 113),Z6664,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z343,Z3767,(R Z7800 u104 104),Z343⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R (R Z4898 u60 60) u72 72) u124 124),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u38 Z1943 38),Z5737,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u62 (R u38 Z2748 38) 62),(R Z6858 u104 104),(R u62 (R u38 Z2748 38) 62),(R u62 (R u38 Z2748 38) 62)⟩⟩,⟨⟨(R u76 Z547 76),Z4139,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1394,Z5209,Z1394,Z1394⟩,⟨Z2188,(R Z6072 u104 104),Z2188,Z2188⟩,⟨(R u62 Z2953 62),(R (R Z7193 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z883,Z4419,Z883,Z883⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5379 u60 60) u124 124),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2383 45),(R (R Z6341 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7441 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z19 65)⟩,⟨Z953,Z4496,Z953,Z953⟩,⟨(R u93 Z1580 93),Z5443,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6428,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z165 u12 12),Z3618,Z7690,(R Z165 u12 12)⟩,⟨(R Z1118 u24 24),(R Z4785 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1824,Z5597,Z1824,Z1824⟩,⟨(R u49 Z2590 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3848,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1321,(R (R Z5099 u60 60) u124 124),Z1321,Z1321⟩,⟨(R u38 Z2044 38),(R (R Z5840 u60 60) u124 124),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R Z2810 u39 39),(R (R Z6940 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4198,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R Z1434 u12 12),Z5253,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2239,Z6212,Z2239,Z2239⟩,⟨(R Z3023 u60 60),(R (R Z7302 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,(R (R Z7481 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z992,(R (R Z4579 u60 60) u124 124),Z992,Z992⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5491 u60 60) u124 124),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2502 49),Z6536,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z244,Z3672,(R Z7733 u104 104),Z244⟩,⟨Z1161,(R Z4819 u72 72),Z1161,Z1161⟩,⟨Z1840,(R (R Z5644 u60 60) u124 124),Z1840,Z1840⟩,⟨(R Z2649 u60 60),Z6801,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z495,Z3879,Z495,Z495⟩,⟨Z1348,(R (R Z5135 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2150,Z5938,Z2150,Z2150⟩,⟨Z2841,(R Z7009 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z714,Z4262,Z714,Z714⟩,⟨(R u29 Z1471 29),(R (R Z5300 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2279,(R (R Z6293 u16 16) u80 80),Z2279,Z2279⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R Z7375 u104 104),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3501,Z7517,(R u65 Z70 65)⟩,⟨(R u88 Z1021 88),Z4695,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1712,Z5520,Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R Z6604 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3737,(R Z7771 u104 104),(R (R Z299 u72 72) u102 102)⟩,⟨Z1193,(R Z4855 u72 72),Z1193,Z1193⟩,⟨(R Z1870 u104 104),Z5698,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2680 u124 124),Z6839,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z531,(R Z4035 u72 72),Z531,Z531⟩,⟨Z1375,(R (R Z5184 u60 60) u124 124),Z1375,Z1375⟩,⟨Z2176,Z6016,Z2176,Z2176⟩,⟨(R Z2887 u104 104),(R (R Z7079 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4359 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1495 93),Z5339,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2321 109),(R (R Z6321 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3260,(R (R Z7416 u16 16) u80 80),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3572,(R Z7589 u104 104),(R u65 Z117 65)⟩,⟨(R u29 Z1056 29),(R Z4755 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1787 u39 39),(R (R Z5569 u60 60) u124 124),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2553 113),Z6677,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3793,(R (R Z7807 u64 64) u104 104),(R Z347 u72 72)⟩,⟨(R u88 (R Z1253 u72 72) 88),Z5060,(R u88 (R Z1253 u72 72) 88),(R u88 (R Z1253 u72 72) 88)⟩,⟨(R (R u38 Z1949 38) u46 46),Z5742,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u62 (R u38 Z2754 38) 62),Z6863,(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨Z555,Z4152,Z555,Z555⟩,⟨Z1401,Z5218,Z1401,Z1401⟩,⟨Z2199,Z6096,Z2199,Z2199⟩,⟨Z2982,(R (R Z7199 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z906,Z4431,Z906,Z906⟩,⟨(R u93 Z1529 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3320,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z23 65)⟩,⟨Z959,(R (R Z4504 u60 60) u124 124),Z959,Z959⟩,⟨(R u93 Z1590 93),Z5449,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2473,Z6444,Z2473,Z2473⟩⟩,⟨⟨(R u76 Z176 76),Z3637,Z7699,(R u76 Z176 76)⟩,⟨(R u88 Z1122 88),(R Z4789 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1828,Z5604,Z1828,Z1828⟩,⟨(R u113 Z2604 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,⟨Z1329,Z5109,Z1329,Z1329⟩,⟨Z2048,(R (R Z5851 u60 60) u124 124),Z2048,Z2048⟩,⟨(R u103 Z2821 103),(R (R Z6944 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4207,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1441,Z5261,Z1441,Z1441⟩,⟨Z2243,Z6228,Z2243,Z2243⟩,⟨Z3042,Z7323,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z999,(R (R Z4662 u60 60) u124 124),Z999,Z999⟩,⟨(R u88 Z1643 88),(R (R Z5496 u60 60) u124 124),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2508 113),Z6548,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z258,Z3707,(R Z7742 u104 104),Z258⟩,⟨(R Z1171 u24 24),(R Z4826 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1848,Z5653,Z1848,Z1848⟩,⟨(R Z2653 u60 60),Z6809,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u76 Z499 76),Z3883,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1354,Z5144,Z1354,Z1354⟩,⟨(R Z2157 u46 46),Z5968,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7014 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4286,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1477 29),Z5306,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2289 u124 124),(R (R Z6300 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7398 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3509,Z7532,(R u1 Z89 1)⟩,⟨(R u88 Z1027 88),(R (R Z4699 u60 60) u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1736,Z5527,Z1736,Z1736⟩,⟨(R u49 Z2525 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z306,Z3756,(R (R Z7775 u64 64) u104 104),Z306⟩,⟨(R u88 Z1231 88),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5704,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),Z6843,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4039 u60 60) u72 72) u124 124),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1381,(R (R Z5191 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2180,Z6036,Z2180,Z2180⟩,⟨(R u113 Z2921 113),(R Z7127 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4378,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1501 29),Z5359,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3299,(R (R Z7421 u16 16) u80 80),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3581,(R Z7606 u104 104),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R Z4768 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1797 103),(R (R Z5574 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2557 113),Z6704,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z366,Z3799,(R (R Z7817 u64 64) u104 104),Z366⟩,⟨Z1278,Z5068,Z1278,Z1278⟩,⟨(R u103 Z2019 103),(R (R Z5747 u60 60) u124 124),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2782 u126 126),(R Z6873 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4170,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1406,Z5224,Z1406,Z1406⟩,⟨Z2212,Z6120,Z2212,Z2212⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7240 u104 104),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z923,(R (R Z4457 u60 60) u124 124),Z923,Z923⟩,⟨(R Z1552 u126 126),(R (R Z5412 u60 60) u124 124),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2411 109),Z6366,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3326,(R (R Z7450 u16 16) u80 80),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3335,(R (R Z7455 u16 16) u80 80),(R u1 Z7 1)⟩,⟨Z930,Z4467,Z930,Z930⟩,⟨(R u29 Z1557 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6392,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z141,Z3594,Z7612,Z141⟩,⟨Z1091,(R Z4773 u72 72),Z1091,Z1091⟩,⟨Z1815,(R (R Z5581 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2577 49),Z6724,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3823,Z7833,(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),Z5078,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5775,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2789,(R (R Z6932 u16 16) u80 80),Z2789,Z2789⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z4178 u60 60) u124 124),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1411,Z5236,Z1411,Z1411⟩,⟨Z2224,(R (R Z6173 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3011,Z7272,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,(R (R Z7472 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z983,(R (R Z4542 u60 60) u124 124),Z983,Z983⟩,⟨(R u93 Z1595 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6504 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨(R Z190 u72 72),Z3645,(R Z7709 u104 104),(R Z190 u72 72)⟩,⟨(R u88 Z1133 88),(R Z4801 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1833,Z5616,Z1833,Z1833⟩,⟨(R u113 Z2615 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3868,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1337,Z5117,Z1337,Z1337⟩,⟨(R u109 Z2115 109),Z5859,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2829 103),(R Z6984 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4242 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1450,Z5267,Z1450,Z1450⟩,⟨(R (R Z2267 u12 12) u60 60),Z6260,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3048 u124 124),Z7351,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,Z7492,(R u65 Z63 65)⟩,⟨(R Z1010 u24 24),Z4679,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5503 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6572 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3719,Z7748,(R u38 Z267 38)⟩,⟨(R u88 Z1178 88),(R Z4838 u72 72),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1859,(R (R Z5669 u60 60) u124 124),Z1859,Z1859⟩,⟨Z2670,Z6815,Z2670,Z2670⟩⟩,⟨⟨Z504,(R Z3980 u72 72),Z504,Z504⟩,⟨Z1359,(R (R Z5175 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2165,Z5988,Z2165,Z2165⟩,⟨Z2871,(R (R Z7069 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R Z746 u16 16),Z4310,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1487 93),Z5322,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7405 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3531,Z7558,(R u1 Z100 1)⟩,⟨(R u88 Z1032 88),Z4719,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1759 u102 102),Z5537,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2530 49),Z6648,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z340,Z3762,(R Z7797 u104 104),Z340⟩,⟨(R u88 Z1240 88),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u38 Z1936 38),Z5716,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u62 (R u38 Z2742 38) 62),Z6853,(R u62 (R u38 Z2742 38) 62),(R u62 (R u38 Z2742 38) 62)⟩⟩,⟨⟨(R u76 Z544 76),Z4126,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1386,Z5202,Z1386,Z1386⟩,⟨Z2185,Z6062,Z2185,Z2185⟩,⟨(R u113 Z2939 113),Z7164,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4410 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),Z5368,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2362 109),(R (R Z6337 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (R Z7438 u16 16) u80 80),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z15 1)⟩,⟨Z934,Z4493,Z934,Z934⟩,⟨(R u29 Z1567 29),Z5439,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2440,Z6416,Z2440,Z2440⟩⟩,⟨⟨(R Z162 u12 12),Z3615,Z7624,(R Z162 u12 12)⟩,⟨Z1114,(R Z4780 u72 72),Z1114,Z1114⟩,⟨Z1821,Z5592,Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6766,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3829,(R Z7851 u64 64),(R u65 Z440 65)⟩,⟨Z1311,Z5087,Z1311,Z1311⟩,⟨(R u38 Z2041 38),(R (R Z5783 u60 60) u124 124),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2805,(R (R Z6937 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R u76 Z611 76),Z4190,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1415,Z5246,Z1415,Z1415⟩,⟨Z2236,Z6200,Z2236,Z2236⟩,⟨Z3018,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,(R (R Z7477 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z988,Z4563,Z988,Z988⟩,⟨(R (R Z1628 u24 24) u64 64),Z5472,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2493 49),Z6520,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3652,Z7716,(R u65 Z227 65)⟩,⟨Z1140,(R (R (R Z4810 u60 60) u72 72) u124 124),Z1140,Z1140⟩,⟨Z1837,(R (R Z5640 u60 60) u124 124),Z1837,Z1837⟩,⟨Z2628,Z6795,Z2628,Z2628⟩⟩,⟨⟨(R u76 Z489 76),Z3876,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1345,Z5126,Z1345,Z1345⟩,⟨(R u109 Z2128 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2833 103),(R Z7001 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4252,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R Z1461 u124 124),Z5297,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2273,Z6280,Z2273,Z2273⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7364,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,Z7498,(R u65 Z67 65)⟩,⟨Z1018,Z4691,Z1018,Z1018⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5511,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),Z6588,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3730,Z7760,(R (R Z295 u72 72) u102 102)⟩,⟨(R u88 Z1184 88),(R Z4848 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z1867 u104 104),Z5694,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2677,Z6833,Z2677,Z2677⟩⟩,⟨⟨Z524,(R Z4011 u72 72),Z524,Z524⟩,⟨Z1369,(R (R Z5180 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2173,Z6004,Z2173,Z2173⟩,⟨(R u88 Z2879 88),(R (R Z7075 u16 16) u80 80),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z768,Z4355,Z768,Z768⟩,⟨(R u93 Z1492 93),Z5330,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3244,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3559,Z7583,(R u1 Z104 1)⟩,⟨Z1039,(R Z4751 u72 72),Z1039,Z1039⟩,⟨(R Z1763 u102 102),Z5544,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2550 113),Z6668,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3769,(R Z7801 u104 104),(R u103 Z344 103)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R (R (R Z4902 u60 60) u72 72) u124 124),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R (R u38 Z1945 38) u46 46),Z5738,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u62 Z2749 62),(R Z6860 u104 104),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u76 Z548 76),Z4142,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1395,Z5211,Z1395,Z1395⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨(R u62 Z2964 62),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z894,Z4422,Z894,Z894⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5381,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2385 45),(R (R Z6342 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3317,(R (R Z7442 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z20 65)⟩,⟨Z954,Z4499,Z954,Z954⟩,⟨(R u93 Z1581 93),Z5444,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6432,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z166 u12 12),Z3619,Z7691,(R Z166 u12 12)⟩,⟨(R Z1119 u24 24),(R Z4786 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1825,Z5598,Z1825,Z1825⟩,⟨(R u49 Z2591 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z455,Z3849,Z455,Z455⟩,⟨Z1322,Z5101,Z1322,Z1322⟩,⟨(R u38 Z2045 38),Z5842,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2813 u39 39),(R (R Z6941 u16 16) u80 80),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u76 Z615 76),Z4202,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5255 u60 60) u124 124),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2240,Z6216,Z2240,Z2240⟩,⟨Z3037,(R (R Z7304 u16 16) u80 80),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z38 1)⟩,⟨Z993,(R (R Z4580 u60 60) u124 124),Z993,Z993⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5493,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6538 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3674,Z7734,Z247⟩,⟨Z1164,(R Z4822 u72 72),Z1164,Z1164⟩,⟨Z1844,(R (R Z5647 u60 60) u124 124),Z1844,Z1844⟩,⟨(R Z2650 u60 60),Z6803,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u76 Z496 76),Z3880,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1350,Z5137,Z1350,Z1350⟩,⟨Z2151,Z5956,Z2151,Z2151⟩,⟨Z2843,(R Z7010 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z715,Z4266,Z715,Z715⟩,⟨(R u29 Z1473 29),Z5302,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u76 Z2281 76),(R (R Z6294 u16 16) u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7376 u64 64) u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3503,(R Z7521 u64 64),(R u65 Z71 65)⟩,⟨(R u88 Z1022 88),Z4696,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u38 Z1723 38),Z5521,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2522,(R Z6608 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z300,Z3738,(R Z7772 u104 104),Z300⟩,⟨Z1200,(R (R (R Z4856 u60 60) u72 72) u124 124),Z1200,Z1200⟩,⟨Z1871,(R (R Z5699 u60 60) u124 124),Z1871,Z1871⟩,⟨(R u49 Z2682 49),(R Z6840 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z533 u12 12),(R Z4036 u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1376,Z5186,Z1376,Z1376⟩,⟨Z2177,Z6020,Z2177,Z2177⟩,⟨Z2893,(R (R Z7080 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4360 u60 60) u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1498 93),Z5342,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),(R (R Z6322 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3261,(R (R Z7417 u16 16) u80 80),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3574,(R Z7597 u104 104),(R u65 Z118 65)⟩,⟨(R u29 Z1057 29),(R Z4764 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1788 u39 39),Z5571,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2554 113),Z6680,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z354,Z3794,(R Z7809 u104 104),Z354⟩,⟨Z1254,Z5062,Z1254,Z1254⟩,⟨(R (R u38 Z1950 38) u46 46),Z5743,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2764,Z6864,Z2764,Z2764⟩⟩,⟨⟨Z556,Z4163,Z556,Z556⟩,⟨Z1402,(R (R Z5219 u60 60) u124 124),Z1402,Z1402⟩,⟨Z2209,(R Z6100 u64 64),Z2209,Z2209⟩,⟨Z2992,(R (R Z7200 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z907,Z4447,Z907,Z907⟩,⟨(R u93 Z1531 93),Z5408,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),Z6352,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3321,(R (R Z7446 u16 16) u80 80),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R (R Z7468 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z960,Z4511,Z960,Z960⟩,⟨(R u93 Z1591 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2482 u104 104),(R Z6448 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨(R u76 Z181 76),Z3639,Z7703,(R u76 Z181 76)⟩,⟨(R u88 Z1124 88),(R Z4795 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1829,(R (R Z5605 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u113 Z2605 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z476,Z3855,Z476,Z476⟩,⟨Z1330,Z5110,Z1330,Z1330⟩,⟨Z2049,Z5853,Z2049,Z2049⟩,⟨Z2822,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2822,Z2822⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4210,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u76 Z1442 76),Z5262,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2244,(R (R Z6236 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3043,(R Z7324 u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,(R (R Z7486 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1003,(R (R Z4663 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u88 Z1647 88),Z5498,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2509 113),Z6552,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z261,Z3708,(R Z7743 u104 104),Z261⟩,⟨(R Z1172 u24 24),(R Z4828 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1852,Z5657,Z1852,Z1852⟩,⟨(R Z2654 u60 60),(R Z6810 u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u76 Z500 76),Z3885,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1355,(R (R Z5145 u60 60) u124 124),Z1355,Z1355⟩,⟨(R Z2158 u46 46),(R (R Z5970 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7015 u64 64) u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4291,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5307 u60 60) u124 124),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2303 45),(R (R Z6305 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3211,(R (R Z7400 u16 16) u80 80),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3512,Z7546,(R u1 Z90 1)⟩,⟨(R u88 Z1028 88),(R (R Z4700 u60 60) u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1752,(R (R Z5529 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u49 Z2526 49),Z6632,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z308,Z3758,Z7776,Z308⟩,⟨(R u88 Z1232 88),(R Z4867 u72 72),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5706 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2720 113),Z6845,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u76 Z539 76),(R (R (R Z4040 u60 60) u72 72) u124 124),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1382,Z5193,Z1382,Z1382⟩,⟨Z2181,(R (R Z6042 u16 16) u80 80),Z2181,Z2181⟩,⟨(R u113 Z2927 113),(R Z7149 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4393,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z5360 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3300,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3582,(R Z7607 u104 104),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R Z4769 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1798 103),Z5576,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2558 113),(R Z6712 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3800,Z7818,(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z5069,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2021 103),Z5749,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R Z6886 u16 16) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u76 Z594 76),Z4172,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1407,Z5229,Z1407,Z1407⟩,⟨Z2215,Z6136,Z2215,Z2215⟩,⟨(R Z2996 u124 124),Z7258,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z924,(R (R Z4458 u60 60) u124 124),Z924,Z924⟩,⟨Z1553,(R (R Z5416 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z6368,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3327,(R (R Z7451 u16 16) u80 80),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3337,(R (R Z7456 u16 16) u80 80),(R u1 Z9 1)⟩,⟨Z931,Z4470,Z931,Z931⟩,⟨(R u29 Z1564 29),Z5432,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6396,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z147,Z3596,Z7618,Z147⟩,⟨Z1095,(R Z4774 u72 72),Z1095,Z1095⟩,⟨Z1818,Z5583,Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3825,Z7834,(R u1 Z408 1)⟩,⟨Z1304,Z5082,Z1304,Z1304⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5776 u60 60) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2791,(R (R Z6933 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4179 u60 60) u124 124),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1412,Z5242,Z1412,Z1412⟩,⟨Z2225,(R (R Z6176 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3012,Z7278,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3417,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z984,(R (R Z4543 u60 60) u124 124),Z984,Z984⟩,⟨Z1604,Z5463,Z1604,Z1604⟩,⟨(R (R Z2487 u80 80) u104 104),Z6508,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R u1 Z195 1),Z3647,(R Z7710 u104 104),(R u1 Z195 1)⟩,⟨(R u88 Z1134 88),(R Z4802 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1834,(R (R Z5635 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z485 u12 12),Z3873,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1341,Z5122,Z1341,Z1341⟩,⟨(R u109 Z2116 109),(R (R Z5861 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2830 103),(R Z6993 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4243 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u76 Z1451 76),(R (R Z5274 u60 60) u124 124),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2269,Z6268,Z2269,Z2269⟩,⟨(R Z3049 u124 124),(R Z7352 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,Z7494,(R u65 Z64 65)⟩,⟨(R Z1011 u24 24),(R (R Z4682 u60 60) u124 124),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5505,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6576,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z281,Z3722,Z7749,Z281⟩,⟨(R u88 Z1179 88),(R Z4839 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1860,Z5671,Z1860,Z1860⟩,⟨Z2673,(R Z6817 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z505,(R Z3982 u72 72),Z505,Z505⟩,⟨Z1360,Z5177,Z1360,Z1360⟩,⟨Z2166,Z5992,Z2166,Z2166⟩,⟨(R u88 Z2873 88),(R (R Z7071 u16 16) u80 80),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z747 u16 16),Z4314,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1488 93),Z5323,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3237 u61 61),(R (R Z7406 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3533,Z7564,(R u1 Z101 1)⟩,⟨(R u88 Z1033 88),(R (R Z4726 u60 60) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1760 u102 102),Z5538,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2531 49),Z6656,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3763,(R Z7798 u104 104),(R u103 Z341 103)⟩,⟨(R u88 Z1242 88),(R (R (R Z4895 u60 60) u72 72) u124 124),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u38 Z1937 38),Z5732,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u62 Z2743 62),(R Z6856 u104 104),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u76 Z545 76),Z4131,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1388,Z5203,Z1388,Z1388⟩,⟨Z2186,Z6068,Z2186,Z2186⟩,⟨Z2942,(R (R Z7188 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4411 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5370 u60 60) u124 124),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6338 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨(R Z3314 u126 126),(R (R Z7439 u16 16) u80 80),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3357,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z16 1)⟩,⟨Z936,Z4494,Z936,Z936⟩,⟨(R u29 Z1568 29),(R (R Z5440 u60 60) u124 124),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6420 u104 104),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨(R Z163 u12 12),Z3616,Z7688,(R Z163 u12 12)⟩,⟨(R Z1116 u24 24),(R (R (R Z4781 u60 60) u72 72) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1822,Z5593,Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z6770,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,Z5089,Z1316,Z1316⟩,⟨(R u38 Z2042 38),Z5785,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R Z2808 u39 39),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4194,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1418,Z5247,Z1418,Z1418⟩,⟨Z2237,(R Z6204 u104 104),Z2237,Z2237⟩,⟨(R Z3020 u60 60),(R (R Z7300 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨Z35,Z3451,(R (R (R Z7478 u16 16) u64 64) u80 80),Z35⟩,⟨Z989,Z4567,Z989,Z989⟩,⟨(R (R Z1629 u16 16) u64 64),Z5488,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2496 49),Z6524,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3653,Z7718,(R u65 Z232 65)⟩,⟨Z1146,(R Z4812 u72 72),Z1146,Z1146⟩,⟨Z1838,Z5642,Z1838,Z1838⟩,⟨Z2644,Z6799,Z2644,Z2644⟩⟩,⟨⟨Z491,Z3877,Z491,Z491⟩,⟨Z1346,Z5128,Z1346,Z1346⟩,⟨Z2133,(R (R Z5870 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2835,Z7002,Z2835,Z2835⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4254,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1468 29),Z5298,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u76 Z2275 76),Z6284,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7370 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3498,(R Z7500 u64 64),(R u65 Z68 65)⟩,⟨Z1019,Z4692,Z1019,Z1019⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5516,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),Z6592,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3733,(R Z7769 u104 104),(R (R Z296 u72 72) u102 102)⟩,⟨Z1186,(R Z4852 u72 72),Z1186,Z1186⟩,⟨Z1868,(R (R Z5695 u60 60) u124 124),Z1868,Z1868⟩,⟨(R Z2678 u124 124),Z6834,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z525,(R Z4023 u72 72),Z525,Z525⟩,⟨Z1370,Z5182,Z1370,Z1370⟩,⟨Z2174,Z6008,Z2174,Z2174⟩,⟨(R u88 Z2881 88),(R (R Z7076 u16 16) u80 80),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4357 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1493 93),Z5335,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3258,(R (R Z7412 u16 16) u80 80),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R Z7587 u64 64),(R u65 Z115 65)⟩,⟨Z1042,(R Z4752 u72 72),Z1042,Z1042⟩,⟨Z1765,(R (R Z5548 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R Z6672 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3773,(R Z7803 u104 104),(R u103 Z345 103)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z5057,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R (R u38 Z1946 38) u46 46),Z5739,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u38 Z2750 38),(R Z6861 u104 104),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z550,Z4147,Z550,Z550⟩,⟨Z1396,Z5216,Z1396,Z1396⟩,⟨Z2197,Z6084,Z2197,Z2197⟩,⟨(R u62 Z2965 62),(R (R Z7195 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z898,Z4426,Z898,Z898⟩,⟨(R u93 Z1527 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),(R (R Z6344 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3318,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z21 65)⟩,⟨Z957,(R (R Z4502 u60 60) u124 124),Z957,Z957⟩,⟨(R u93 Z1582 93),Z5447,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6436,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R Z167 u12 12),Z3620,(R Z7697 u104 104),(R Z167 u12 12)⟩,⟨Z1120,(R Z4787 u72 72),Z1120,Z1120⟩,⟨Z1826,Z5602,Z1826,Z1826⟩,⟨(R u113 Z2602 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z3850,Z459,Z459⟩,⟨Z1323,Z5104,Z1323,Z1323⟩,⟨(R u38 Z2046 38),(R (R Z5844 u60 60) u124 124),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u103 Z2816 103),(R (R Z6942 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4203,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5257,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2241,Z6220,Z2241,Z2241⟩,⟨Z3038,(R (R Z7305 u16 16) u80 80),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,(R (R Z7483 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z997,Z4587,Z997,Z997⟩,⟨(R u88 Z1637 88),Z5494,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2506 113),(R Z6540 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z249,Z3675,Z7738,Z249⟩,⟨Z1167,(R (R (R Z4823 u60 60) u72 72) u124 124),Z1167,Z1167⟩,⟨Z1846,Z5649,Z1846,Z1846⟩,⟨Z2651,(R Z6805 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u76 Z497 76),Z3881,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1352,Z5142,Z1352,Z1352⟩,⟨Z2152,Z5960,Z2152,Z2152⟩,⟨Z2846,(R Z7011 u104 104),Z2846,Z2846⟩⟩,⟨⟨(R Z718 u80 80),Z4270,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),Z5303,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u76 Z2283 76),(R (R Z6296 u16 16) u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z7377,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3505,Z7522,Z87⟩,⟨Z1024,(R (R Z4697 u60 60) u124 124),Z1024,Z1024⟩,⟨(R u38 Z1729 38),Z5522,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2523 49),(R Z6612 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z302,Z3739,(R Z7773 u104 104),Z302⟩,⟨(R u88 Z1228 88),(R Z4858 u72 72),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u45 (R u38 Z1879 38) 45),Z5701,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u49 Z2688 49),Z6841,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z535 u12 12),(R (R (R Z4037 u60 60) u72 72) u124 124),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1378,(R (R Z5187 u60 60) u124 124),Z1378,Z1378⟩,⟨Z2178,Z6024,Z2178,Z2178⟩,⟨(R u49 Z2895 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z776,Z4367,Z776,Z776⟩,⟨(R u93 Z1499 93),(R (R Z5349 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),(R (R Z6324 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R (R Z7418 u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,Z7598,(R u65 Z125 65)⟩,⟨Z1065,(R (R (R Z4765 u60 60) u72 72) u124 124),Z1065,Z1065⟩,⟨Z1789,Z5572,Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z6692,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z357,Z3795,(R (R Z7811 u64 64) u104 104),Z357⟩,⟨(R u29 Z1255 29),Z5063,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2015 103),(R (R Z5744 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2773,Z6869,Z2773,Z2773⟩⟩,⟨⟨Z557,Z4165,Z557,Z557⟩,⟨Z1403,Z5221,Z1403,Z1403⟩,⟨Z2210,(R (R Z6110 u16 16) u80 80),Z2210,Z2210⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z908,Z4449,Z908,Z908⟩,⟨(R u93 Z1532 93),(R (R Z5409 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),Z6360,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3323,(R (R Z7447 u16 16) u80 80),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R (R Z7469 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z967,Z4515,Z967,Z967⟩,⟨(R u93 Z1592 93),Z5457,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6496,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨(R u76 Z182 76),Z3641,(R Z7705 u104 104),(R u76 Z182 76)⟩,⟨(R u88 Z1125 88),(R (R (R Z4796 u60 60) u72 72) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1830,Z5607,Z1830,Z1830⟩,⟨(R u113 Z2612 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z478,Z3857,Z478,Z478⟩,⟨Z1332,(R (R Z5112 u60 60) u124 124),Z1332,Z1332⟩,⟨Z2050,(R (R Z5854 u60 60) u124 124),Z2050,Z2050⟩,⟨(R u103 Z2823 103),Z6961,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4215,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1444,Z5263,Z1444,Z1444⟩,⟨Z2247,Z6244,Z2247,Z2247⟩,⟨Z3044,Z7344,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3464,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨Z1004,(R (R Z4664 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u88 Z1650 88),Z5499,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2510 113),Z6556,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3710,(R Z7745 u104 104),(R u38 Z262 38)⟩,⟨(R Z1173 u24 24),(R Z4834 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1853,(R (R Z5660 u60 60) u124 124),Z1853,Z1853⟩,⟨Z2660,Z6811,Z2660,Z2660⟩⟩,⟨⟨(R u76 Z501 76),Z3886,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1356,Z5147,Z1356,Z1356⟩,⟨(R Z2159 u46 46),(R (R Z5972 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2867,Z7016,Z2867,Z2867⟩⟩,⟨⟨Z722,Z4296,Z722,Z722⟩,⟨(R u93 Z1484 93),Z5309,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2305 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3229,(R (R Z7402 u16 16) u80 80),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,Z7548,(R u1 Z91 1)⟩,⟨Z1029,(R (R Z4710 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1753,Z5531,Z1753,Z1753⟩,⟨(R u49 Z2527 49),Z6636,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z314,Z3759,Z7777,Z314⟩,⟨(R u88 Z1234 88),(R Z4885 u72 72),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u109 Z1917 109),Z5710,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,(R Z6848 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u76 Z541 76),(R Z4047 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1383,Z5194,Z1383,Z1383⟩,⟨Z2182,(R (R Z6044 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u113 Z2928 113),(R (R Z7151 u64 64) u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4402,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),Z5362,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3310,(R (R Z7435 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,(R Z7609 u104 104),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),(R Z4770 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1800,Z5577,Z1800,Z1800⟩,⟨Z2574,(R (R Z6716 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z375 u16 16),Z3818,Z7820,(R Z375 u16 16)⟩,⟨(R u93 Z1286 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2022 103),(R (R Z5751 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6902 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u76 Z595 76),Z4173,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1408,Z5230,Z1408,Z1408⟩,⟨Z2217,(R Z6140 u104 104),Z2217,Z2217⟩,⟨(R Z2997 u126 126),(R Z7267 u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z926,(R (R Z4459 u60 60) u124 124),Z926,Z926⟩,⟨(R u29 Z1554 29),Z5424,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6376,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3328,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36857 ok36857)
