import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s41231 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 140753461166112) (lf 57349)) (node (lf 99517413531813) (lf 900827139937992756) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120437257) (lf 7896026204447548293148) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 1130533261190987832) (lf 1990851) (lf 1990851))) (node (node (lf 13356032135) (lf 3359067) (lf 1153052357631524902) (lf 13356032135)) (node (lf 1062952877763625100) (lf 1144037459110920259) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436399631) (lf 1008905284121002036) (lf 5436399631) (lf 5436399631)) (node (lf 1941613) (lf 140746615422984) (lf 1941613) (lf 1941613))) (node (node (lf 148435076464646) (lf 11543904323) (lf 9003056051943247773766) (lf 148435076464646)) (node (lf 135802102669479) (lf 963869285968166964) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 9371900852629469298742) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576213) (lf 140746884317196) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893331) (lf 107213659275292) (lf 10268893331) (lf 10268893331)) (node (lf 17114325167) (lf 123156980498528) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 1130533258775068692) (lf 6241820701) (lf 6241820701)) (node (lf 9335178535360133824700) (lf 1153029266813255702) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1204363) (lf 3211577) (lf 8560172045895129923620) (lf 1204363)) (node (lf 1324114369164140578) (lf 954863187500105782) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 114912455598217) (lf 123156846411872) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 108857557303323) (lf 16443580645) (lf 16443580645))) (node (node (lf 92919001325701) (lf 3342691) (lf 8560226100085774745656) (lf 92919001325701)) (node (lf 12148170899) (lf 138548666826876) (lf 12148170899) (lf 12148170899)) (node (lf 663629) (lf 1144052855360962684) (lf 663629) (lf 663629)) (node (lf 1135037413930598572) (lf 1153029265873731592) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114358941237384) (lf 117657408553027) (lf 8781713142954398154832) (lf 114358941237384)) (node (lf 12416639157) (lf 963882480107700300) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151126) (lf 1130485978969063432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975031351) (lf 7305793436785970806798) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094462613) (lf 1144021518205829148) (lf 101715094462613) (lf 101715094462613)) (node (lf 46734412161093) (lf 963880281621315656) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338135) (lf 140754333909014) (lf 6510338135) (lf 6510338135)) (node (lf 17249067233) (lf 90165859352608) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 1071946878650351652) (lf 4630814725)) (node (lf 128104447402149) (lf 1144024269602144328) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053954476615417994) (lf 918834390816620598) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927719) (lf 140754334384208) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3277175) (lf 9002902928456405270596) (lf 9597722763)) (node (lf 101716973740197) (lf 98967321968692) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329702032) (lf 1135017068938100808) (lf 123159329702032) (lf 123159329702032)) (node (lf 139654017630382) (lf 1107960283043397640) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10182981046450943836164) (lf 11543969859) (lf 8781713156148537688168) (lf 10182981046450943836164)) (node (lf 1548467) (lf 819740904289386524) (lf 1548467) (lf 1548467)) (node (lf 48934106603593) (lf 140746616168456) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249001717) (lf 7674584206371291693076) (lf 17249001717) (lf 17249001717))) (node (node (lf 85837127663781805736280084) (lf 123156577935456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7822338331541218279556) (lf 94569275555868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106389051217826615441096736) (lf 135248185573408) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3514795) (lf 107758045659168) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 7674737338654227218470) (lf 4764803079)) (node (lf 11745468587) (lf 1008922877850550356) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 1135023665605214292) (lf 130306155323589) (lf 130306155323589)) (node (lf 1621353597059760200) (lf 1130538762238869612) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112710479093899) (lf 3441023) (lf 1153051260133146692) (lf 112710479093899)) (node (lf 9002857885867424759972) (lf 123156846215264) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 7822239241346715402292) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 1153012773467504652) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626117) (lf 116558433779779) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389107741) (lf 11678351512) (lf 8389107741) (lf 8389107741)) (node (lf 1810635) (lf 1130511268139532302) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 1153055654958497812) (lf 2056315) (lf 2056315))) (node (node (lf 122058542596238) (lf 138550008840259) (lf 122058542596238) (lf 122058542596238)) (node (lf 1035937878814244998) (lf 810743600907714588) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 827427) (lf 1130504672680280102) (lf 827427) (lf 827427)) (node (lf 3277077) (lf 1071971067906097184) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3260711) (lf 7305658340891777351716) (lf 548871)) (node (lf 125906229469349) (lf 954862082686738484) (lf 125906229469349) (lf 125906229469349)) (node (lf 57730333810761) (lf 9371846795140289593372) (lf 57730333810761) (lf 57730333810761)) (node (lf 1876069) (lf 140754334187576) (lf 1876069) (lf 1876069))) (node (node (lf 1188989884648439812) (lf 3490139) (lf 882806687940509752) (lf 1188989884648439812)) (node (lf 131404458746023) (lf 1144052856904466556) (lf 131404458746023) (lf 131404458746023)) (node (lf 7449862215) (lf 1135007173199233078) (lf 7449862215) (lf 7449862215)) (node (lf 8389501029) (lf 1153011673687425032) (lf 8389501029) (lf 8389501029))) (node (node (lf 96216999387271) (lf 98965710602275) (lf 1153051260267364422) (lf 96216999387271)) (node (lf 135801968320663) (lf 900819990696493110) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 9371900862525073948744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549813) (lf 1153003977508569102) (lf 16980549813) (lf 16980549813))) (node (node (lf 12282175639) (lf 878300893853155356) (lf 12282175639) (lf 12282175639)) (node (lf 466977) (lf 900818891721736244) (lf 466977) (lf 466977)) (node (lf 15101305045) (lf 140754333892628) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544365527102) (lf 1153030366324899862) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597587) (lf 3391803) (lf 8560181053094384680996) (lf 1597587)) (node (lf 96218610196615) (lf 963877534855512118) (lf 96218610196615) (lf 96218610196615)) (node (lf 936859236700815496) (lf 109962841096264) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676933) (lf 1130533262130511942) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187435657) (lf 3309929) (lf 1071957873766629432) (lf 110511187435657)) (node (lf 16308920467) (lf 95667981778972) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395977) (lf 1135006073821823028) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135037413527748780) (lf 8707754990291166740488) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10134659219) (lf 123158389719136) (lf 1153052360450097232) (lf 10134659219)) (node (lf 101716973658265) (lf 1135023663994601556) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804116164759) (lf 1130511267736879112) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114783987) (lf 891790797451083790) (lf 17114783987) (lf 17114783987))) (node (node (lf 84122707067016) (lf 98967322124340) (lf 84122707067016) (lf 84122707067016)) (node (lf 97926090784102505085681668) (lf 954875281389813836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523604055) (lf 138001863180320) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 936839987327189024) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 9076861023945032040484) (lf 13221568645)) (node (lf 101716168319113) (lf 963882483530252364) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 918844286421270600) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 138005084799064) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3187075) (lf 8560226106682844512324) (lf 13624270987)) (node (lf 134702322573477) (lf 116559508013140) (lf 134702322573477) (lf 134702322573477)) (node (lf 7718215763) (lf 1008918478394753100) (lf 7718215763) (lf 7718215763)) (node (lf 909421) (lf 1153049057083326472) (lf 909421) (lf 909421))) (node (node (lf 86321931657363) (lf 13087654040) (lf 1153052362329145452) (lf 86321931657363)) (node (lf 1564843) (lf 963856092365504540) (lf 1564843) (lf 1564843)) (node (lf 1549291054346977364) (lf 1130504670935449612) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17249001657) (lf 7305793440084505690132) (lf 17249001657) (lf 17249001657))) (node (node (lf 121506572181645) (lf 139651064332414) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 954855490448949276) (lf 1630279) (lf 1630279)) (node (lf 12986944727638820388896) (lf 1130494776941264932) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260681) (lf 1107993268392067104) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617434119) (lf 3473749) (lf 9002902911963730853926) (lf 2617434119)) (node (lf 15772016811) (lf 1144030862041055299) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629957) (lf 98967724851252) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638241481) (lf 140754334629998) (lf 15638241481) (lf 15638241481))) (node (node (lf 112709673787525) (lf 107212852977692) (lf 8560226107782356140102) (lf 112709673787525)) (node (lf 9002857885867424645268) (lf 100067236249654) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 7896107282434980642868) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 1153022669072302092) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6641530511650192507012) (lf 117660831645782) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992669) (lf 112161730003020) (lf 12684992669) (lf 12684992669)) (node (lf 2056415) (lf 1130534357884059662) (lf 2056415) (lf 2056415)) (node (lf 2089211) (lf 1107967979624333334) (lf 2089211) (lf 2089211))) (node (node (lf 319523) (lf 109964250431560) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 954858788983832604) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 137999850078246) (lf 1892581) (lf 1892581)) (node (lf 3326231) (lf 127550328864800) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 7231952429390097743908) (lf 1138821)) (node (lf 125906229436549) (lf 1008905283517022260) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135754527527676485877828) (lf 9298113862040845713436) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258149) (lf 138001863344196) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432583) (lf 3440993) (lf 7674737348549831868472) (lf 84122371432583)) (node (lf 1071952929991475342) (lf 11678187664) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322848423588385046542) (lf 963882481986748492) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104127639757) (lf 7305739390291907379208) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783705509597364358) (lf 109960827043907) (lf 1062963868517204048) (lf 783705509597364358)) (node (lf 9076626847213796245654) (lf 1008906381753581622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232775721031) (lf 9298113888429124780108) (lf 52232775721031) (lf 52232775721031)) (node (lf 139104664461525) (lf 738668410120208398) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782161559) (lf 918841536836894748) (lf 118209782161559) (lf 118209782161559)) (node (lf 581699) (lf 1135006072345428020) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 1130511268676403222) (lf 14832804045) (lf 14832804045)) (node (lf 140204310388959) (lf 1153035863883120662) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 8560226089090658467876) (lf 1409359877)) (node (lf 127005875364007) (lf 1144021519950659638) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249731208) (lf 138550143418492) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15369543845) (lf 140754334302278) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379382255801213173892) (lf 3457393) (lf 1153051259327840312) (lf 7379382255801213173892)) (node (lf 31339638464533) (lf 918820095554846748) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 954863188238303286) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735147) (lf 1153030365385375752) (lf 8523735147) (lf 8523735147))) (node (node (lf 14161207443) (lf 139647641436227) (lf 1108013059601662040) (lf 14161207443)) (node (lf 833265998702641304) (lf 1144031962760986710) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804116066455) (lf 74775045799944) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783959) (lf 140747018534926) (lf 17114783959) (lf 17114783959))) (node (node (lf 101165338624136) (lf 109962438402120) (lf 101165338624136) (lf 101165338624136)) (node (lf 117111747322053) (lf 1135023664531472468) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843423) (lf 8255111200) (lf 1843423) (lf 1843423)) (node (lf 3260675) (lf 882806686598234144) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 7231952430489609371686) (lf 11074183301)) (node (lf 828755251310133384) (lf 1135019264605519939) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939109294114947084) (lf 1135017068535447624) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577847527) (lf 1130534363923857512) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 3416479) (lf 1044942872669519940) (lf 42333143932933)) (node (lf 101716973625493) (lf 139649252196478) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 1135023666007867476) (lf 14295916691) (lf 14295916691)) (node (lf 7315726417) (lf 1153055654153191432) (lf 7315726417) (lf 7315726417))) (node (node (lf 117108525670547) (lf 100066498117686) (lf 1153056760509939822) (lf 117108525670547)) (node (lf 2056363) (lf 11678318744) (lf 2056363) (lf 2056363)) (node (lf 778333) (lf 1130531059214909452) (lf 778333) (lf 778333)) (node (lf 16443580601) (lf 8560181044298291658772) (lf 16443580601) (lf 16443580601))) (node (node (lf 120958896808076) (lf 107214464712756) (lf 120958896808076) (lf 120958896808076)) (node (lf 6912925767) (lf 95669055619100) (lf 6912925767) (lf 6912925767)) (node (lf 123709958095056) (lf 137999715860516) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195149) (lf 1044943972181000224) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 1153035864956862502) (lf 10134560903)) (node (lf 130303739125925) (lf 1135024764781297750) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 116559910895700) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976939) (lf 1152998479547695112) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 10201727043) (lf 1044943972181147718) (lf 95118293049477)) (node (lf 65424767508503) (lf 117659422294102) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762089264516544363790356) (lf 7896161325630509187124) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 891789697939456012) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7822230220957683957892) (lf 138549405089916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564735) (lf 138550009069692) (lf 1564735) (lf 1564735)) (node (lf 1126021967398977738) (lf 1130493676355878932) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 14020088513050675216444) (lf 7305658333195195957270) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368227) (lf 123156980588640) (lf 1368227) (lf 1368227)) (node (lf 48933703852103) (lf 1144009973333737500) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876131) (lf 1130537658029604902) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 135247849783328) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1153022670682914852) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1144013269854871604) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035271) (lf 98967590600756) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 1130537660042870852) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370119) (lf 3539297) (lf 9002902921859335503928) (lf 110511187370119)) (node (lf 1466419) (lf 112160387760204) (lf 1466419) (lf 1466419)) (node (lf 12322920488879004368910) (lf 1135024765385277526) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139104127590573) (lf 7674728314962298044424) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697043081) (lf 116559172468820) (lf 140751447720016) (lf 114908697043081)) (node (lf 3825655861) (lf 1008916277358231624) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 16845045787) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298262528114529304756) (lf 1153012773601722382) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429642887) (lf 1008892084880957468) (lf 14429642887) (lf 14429642887)) (node (lf 1630403) (lf 1008906382290452534) (lf 1630403) (lf 1630403)) (node (lf 14832738461) (lf 1130533258909286422) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099197104318) (lf 9076861016248450646038) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 9076734923155465437220) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 954873085252239432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 614411) (lf 918833291304992820) (lf 614411) (lf 614411)) (node (lf 7986815079) (lf 1071971067906097179) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379454317793767399556) (lf 3309941) (lf 891820484265033796) (lf 7379454317793767399556)) (node (lf 93089501971846011145191444) (lf 1134992877669023772) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734856) (lf 918844286823923784) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017663206) (lf 1044909887320686600) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 29139004465171) (lf 107212853936156) (lf 1108015258624950360) (lf 29139004465171)) (node (lf 1007679) (lf 92369446961180) (lf 1007679) (lf 1007679)) (node (lf 1108003719927611542) (lf 1130534357481406472) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577650871) (lf 936830091722489876) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888187405) (lf 116559507521571) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571875973) (lf 1144031963297857622) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843297) (lf 130849265942555) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1107986671322202144) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3457357) (lf 7305793449980110340134) (lf 1105927)) (node (lf 1044936279962468488) (lf 963886874261880899) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886871749) (lf 1135019267558703180) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577781927) (lf 1130534364192292972) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 3539325) (lf 140750642413636) (lf 86321394720907)) (node (lf 134702859460773) (lf 109962706681928) (lf 134702859460773) (lf 134702859460773)) (node (lf 8929188018558074372242) (lf 1135030263077634144) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657385143260479568) (lf 1107962482066194444) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 117108525703317) (lf 112161126023244) (lf 117108525703317) (lf 117108525703317)) (node (lf 499741) (lf 117659019706454) (lf 499741) (lf 499741)) (node (lf 680011) (lf 1130485979371716622) (lf 680011) (lf 680011)) (node (lf 140753999134904) (lf 1044916484390453268) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 12751913102) (lf 117659287601219) (lf 12751913102) (lf 12751913102)) (node (lf 118210990497927) (lf 954857689472204828) (lf 118210990497927) (lf 118210990497927)) (node (lf 140752589652176) (lf 1098968477287219236) (lf 140752589652176) (lf 140752589652176)) (node (lf 3244303) (lf 140750776483872) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 1107976775717814310) (lf 11208351879)) (node (lf 1062952877763674276) (lf 1144031966183538774) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 139649655079038) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 882780298318970888) (lf 15906726059) (lf 15906726059))) (node (node (lf 7526974222789667537028) (lf 107212853870620) (lf 1107994367903858758) (lf 7526974222789667537028)) (node (lf 93696104730989123407855638) (lf 819754097892048948) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 7822338321638029361206) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101521842143284) (lf 8781587004781436207116) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1252047976952643590) (lf 139648916717694) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12819292335) (lf 109962840965192) (lf 12819292335) (lf 12819292335)) (node (lf 8389402717) (lf 1130512368053829652) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 1153022669743390742) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1315079680977813508) (lf 139649654702147) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 48933166964745) (lf 7896017197248293535772) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892515) (lf 1130512370469748792) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 1071986461069115424) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 1108019656671526944) (lf 155653)) (node (lf 95119098552453) (lf 918833290969448500) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745221) (lf 9297978754052024352796) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990819) (lf 1130534360702631992) (lf 1990819) (lf 1990819))) (node (node (lf 1122313) (lf 3391835) (lf 1153055656166457382) (lf 1122313)) (node (lf 96218744414351) (lf 1144037463741677664) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747471) (lf 1135006073687605300) (lf 7449747471) (lf 7449747471)) (node (lf 8389501035) (lf 7231862342004387381256) (lf 8389501035) (lf 8389501035))) (node (node (lf 9731956875) (lf 13087637648) (lf 9076843028238220197958) (lf 9731956875)) (node (lf 135802102669463) (lf 1008905282241953844) (lf 135802102669463) (lf 135802102669463)) (node (lf 990909030104334484) (lf 7822338331533634011208) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664576181) (lf 1153049057351761932) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615582834835) (lf 95668451639324) (lf 100615582834835) (lf 100615582834835)) (node (lf 2089151) (lf 138550143287420) (lf 2089151) (lf 2089151)) (node (lf 8389369933) (lf 1130534358286712852) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 7674737329858134196246) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3277113) (lf 1153029267752779812) (lf 1335435)) (node (lf 1324114368157466630) (lf 954863182198366262) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128106595131529) (lf 139649520828542) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 108859906261062) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187370117) (lf 3178857) (lf 1153035866164822072) (lf 110511187370117)) (node (lf 16308936883) (lf 139648178454654) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 819754099905314868) (lf 6510223433) (lf 6510223433)) (node (lf 1067481769849749676) (lf 7674737322161552801800) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114358941221000) (lf 117660831580246) (lf 9003074071839315427408) (lf 114358941221000)) (node (lf 101717107875993) (lf 1135019265948090444) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511432038389123694614) (lf 1130493675550572552) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13798732086116386390102) (lf 882783598196326414) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 101715094462601) (lf 11544101027) (lf 101715094462601) (lf 101715094462601)) (node (lf 55531042086981) (lf 1008916277895102536) (lf 55531042086981) (lf 55531042086981)) (node (lf 794719) (lf 137999715434528) (lf 794719) (lf 794719)) (node (lf 17249050849) (lf 1107975676205760544) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 1098968476817227812) (lf 9463472261)) (node (lf 101716168335497) (lf 954875276826345539) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 963870387090407478) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 138004279394392) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 3309943) (lf 9076689904751377694788) (lf 11476770955)) (node (lf 101716973740181) (lf 100066833596470) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229187940496) (lf 1144024268192858184) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1144045712696983726) (lf 140746615881736) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10182981059645553156114) (lf 13087637656) (lf 9076861061328427384936) (lf 10182981059645553156114)) (node (lf 1548459) (lf 900805697582202908) (lf 1548459) (lf 1548459)) (node (lf 53332287348809) (lf 140754333794312) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896681) (lf 1153011674492731412) (lf 16577896681) (lf 16577896681))) (node (node (lf 85837127663781805736280076) (lf 123158389915744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412634141899923931268) (lf 819747501627588636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738600517664) (lf 138005219033120) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3547567) (lf 1044942872669356064) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543626759) (lf 3375445) (lf 891803991590617126) (lf 1543626759)) (node (lf 11611234443) (lf 1135023665269669972) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 1144030864859971668) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257865) (lf 140754334613612) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552835723) (lf 3473791) (lf 1153052359644790852) (lf 112711552835723)) (node (lf 9002857885867424759956) (lf 138550009004156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158293) (lf 7896026217641687826484) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 7231952416195958210572) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670533) (lf 116561320018004) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058221) (lf 98967590469684) (lf 12685058221) (lf 12685058221)) (node (lf 2056413) (lf 1130512367651176462) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 891795194289324054) (lf 1024123) (lf 1024123))) (node (node (lf 6509830173) (lf 139649520484419) (lf 6509830173) (lf 6509830173)) (node (lf 8486466154191170060422) (lf 819750800162471964) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942183) (lf 1130511269750145062) (lf 942183) (lf 942183)) (node (lf 3162391) (lf 1098992666072973344) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 7674593222366639472676) (lf 155659)) (node (lf 125905424130181) (lf 963869287243235380) (lf 125905424130181) (lf 125905424130181)) (node (lf 48933703852041) (lf 7822338307344378200092) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315726437) (lf 1130512371275055172) (lf 7315726437) (lf 7315726437))) (node (node (lf 1188989884648439812) (lf 3318163) (lf 8560172056890246201400) (lf 1188989884648439812)) (node (lf 131403384938639) (lf 85772108693532) (lf 131403384938639) (lf 131403384938639)) (node (lf 6375923727) (lf 1144014372453990454) (lf 6375923727) (lf 6375923727)) (node (lf 7315693645) (lf 7305658325498614562824) (lf 7315693645) (lf 7315693645))) (node (node (lf 11745239183) (lf 98966986424372) (lf 1153052359779008582) (lf 11745239183)) (node (lf 7010591510958326464662) (lf 918834389206007862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 9298122893429356281928) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443547861) (lf 1107963581577822222) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429659287) (lf 819740898585133084) (lf 14429659287) (lf 14429659287)) (node (lf 1441185969646010400) (lf 918833290231250996) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 15101305037) (lf 1130493676490096662) (lf 15101305037) (lf 15101305037)) (node (lf 115457101795695841518534718) (lf 936831191771381782) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 8707755005684329529380) (lf 7158066364012550996100)) (node (lf 127005338443943) (lf 1008906378532118582) (lf 127005338443943) (lf 127005338443943)) (node (lf 8560226109437932765320) (lf 112161864351820) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 1130534361642156102) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261177481) (lf 3342697) (lf 1107986671322464312) (lf 110512261177481)) (node (lf 8929043885775664726162) (lf 810733704497758236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 1144013273076580404) (lf 5436448841) (lf 5436448841)) (node (lf 1957999) (lf 8781541966586139164680) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 138549405024380) (lf 1153055658985029712) (lf 12013707411)) (node (lf 12416622761) (lf 1144030863249358932) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068487) (lf 1130512367248523272) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577880279) (lf 8560181040999756775438) (lf 16577880279) (lf 16577880279))) (node (node (lf 101165338640532) (lf 107214464679988) (lf 101165338640532) (lf 101165338640532)) (node (lf 97926681079912863791333380) (lf 1008918476918358092) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1040479) (lf 138001997414432) (lf 1040479) (lf 1040479)) (node (lf 3195139) (lf 91265370996768) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 1153051257985663012) (lf 10000375941)) (node (lf 128105521160357) (lf 1008918477656555596) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 954873083440300104) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 138005219033176) (lf 16577798375) (lf 16577798375))) (node (node (lf 909820592747806859) (lf 3219847) (lf 8707800059272789360708) (lf 909820592747806859)) (node (lf 134702322573461) (lf 117659019640918) (lf 134702322573461) (lf 134702322573461)) (node (lf 5704933395) (lf 1135019267961356364) (lf 5704933395) (lf 5704933395)) (node (lf 7449944145) (lf 9076861008551869251592) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516071190675) (lf 98966247473187) (lf 9076897092324469669996) (lf 99516071190675)) (node (lf 2056383) (lf 1134992878205894684) (lf 2056383) (lf 2056383)) (node (lf 1549287205854937160) (lf 1130511268005314572) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16577798329) (lf 882786896731209748) (lf 16577798329) (lf 16577798329))) (node (node (lf 103364630315148) (lf 11678351523) (lf 103364630315148) (lf 103364630315148)) (node (lf 5839069255) (lf 1008898685977493532) (lf 5839069255) (lf 5839069255)) (node (lf 141302345490641) (lf 1130504672546062372) (lf 141302345490641) (lf 141302345490641)) (node (lf 3293449) (lf 140750642249760) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3539285) (lf 1153030367398641702) (lf 4764917767)) (node (lf 15771984011) (lf 1144030866671910996) (lf 15771984011) (lf 15771984011)) (node (lf 121509793800333) (lf 100067236479030) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241449) (lf 1130538762775740532) (lf 15638241449) (lf 15638241449))) (node (node (lf 95118293082253) (lf 117660831105059) (lf 8707800060372300988486) (lf 95118293082253)) (node (lf 1499191) (lf 109962840899656) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 9371846808334429126708) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 7305793435686459179020) (lf 2007157) (lf 2007157))) (node (node (lf 7822122132367603810436) (lf 123156242301024) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16980091053) (lf 116559776514132) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 1130538755930636302) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 7305649325995941199894) (lf 2056435) (lf 2056435))) (node (node (lf 352291) (lf 112161864310860) (lf 352291) (lf 352291)) (node (lf 48933166964805) (lf 963865988238589980) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925349) (lf 1130531060959739942) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 129749620555808) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 7305739405685070168100) (lf 1204357)) (node (lf 6641602578041397330052) (lf 1008905279020490804) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912455614661) (lf 9371900838335818137628) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852630117) (lf 1130531062973005892) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454791) (lf 3473761) (lf 891813887195267128) (lf 92918464454791)) (node (lf 1071961176664260750) (lf 98966248226868) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322920481182422974478) (lf 1008918478260535372) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 139104127639725) (lf 828737104132898824) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 79724190736521) (lf 109964250185800) (lf 1071971067906162768) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 1135007171320184886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 9371909871923351961676) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 1153011674090078222) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282159251) (lf 954870333855924252) (lf 12282159251) (lf 12282159251)) (node (lf 614467) (lf 1144013271600185396) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 1130512368188047382) (lf 16980353237) (lf 16980353237)) (node (lf 140203773386943) (lf 1044917583902081046) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 8707800041680603316260) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 918844280247222339) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 139649655046270) (lf 1663051) (lf 1663051)) (node (lf 9003074085041038983332) (lf 138002668650576) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 1153052358839484472) (lf 7379454313395251101828)) (node (lf 64325255864357) (lf 954848892573876252) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724066449) (lf 963870387493060662) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523735143) (lf 936823495189987336) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161436819) (lf 139651064135806) (lf 140753058463832) (lf 14161436819)) (node (lf 499739) (lf 1135030261064368224) (lf 499739) (lf 499739)) (node (lf 1108007568553951430) (lf 137997836812296) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783927) (lf 1153049057485979662) (lf 17114783927) (lf 17114783927))) (node (node (lf 237595) (lf 109964250382408) (lf 237595) (lf 237595)) (node (lf 112713432342661) (lf 1144030863786229844) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587351) (lf 16845045792) (lf 17114587351) (lf 17114587351)) (node (lf 3285391) (lf 891813885987192864) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 7305739406784581795878) (lf 13221666949)) (node (lf 1044936279962468516) (lf 1135019269370642508) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 114912724082885) (lf 1144024267790205000) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911047) (lf 1130537662458789992) (lf 16040911047) (lf 16040911047))) (node (node (lf 1206980094170578948) (lf 3441021) (lf 1062957271447437380) (lf 1206980094170578948)) (node (lf 134702591025317) (lf 11678351504) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309215443) (lf 1144030865262624852) (lf 16309215443) (lf 16309215443)) (node (lf 893033) (lf 639588118806249484) (lf 893033) (lf 893033))) (node (node (lf 117110136283283) (lf 109962102767688) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004373065187498) (lf 109962438312008) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761931) (lf 1130534357749841932) (lf 761931) (lf 761931)) (node (lf 17248886969) (lf 1153030366190682132) (lf 17248886969) (lf 17248886969))) (node (node (lf 990895282651824268) (lf 112163273670732) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 5839052807) (lf 810742501396086812) (lf 5839052807) (lf 5839052807)) (node (lf 140752589668572) (lf 1130531060825522212) (lf 140752589668572) (lf 140752589668572)) (node (lf 3244301) (lf 1071965570347876384) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3473751) (lf 1044926379995103270) (lf 11208302727)) (node (lf 130304812884133) (lf 1135024762163740739) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707800064226900869260) (lf 117659422523478) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742795) (lf 1152999579059339272) (lf 7315742795) (lf 7315742795))) (node (node (lf 112710479093893) (lf 13087473808) (lf 1062958370959065158) (lf 112710479093893)) (node (lf 65424633159703) (lf 123156980432992) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 9371900851529957670964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936101522781798452) (lf 8560181039900245147660) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7822230220957885309060) (lf 138548666662979) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 516151) (lf 139649520697470) (lf 516151) (lf 516151)) (node (lf 1810525) (lf 1130494775867523092) (lf 1810525) (lf 1810525)) (node (lf 14020088513050138345532) (lf 7305739397988488773654) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1400995) (lf 123156980039747) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 6715425576528734748700) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925351) (lf 1130538757541249062) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 17180590112) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3408183) (lf 7305793448880598712356) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1144021519816441908) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614601) (lf 100067102228534) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564517) (lf 1130538759554515012) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432581) (lf 3162467) (lf 9076689898154307928120) (lf 84122371432581)) (node (lf 3691421747) (lf 116558434271316) (lf 3691421747) (lf 3691421747)) (node (lf 1712209) (lf 1144031964640034902) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 882780299661443080) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724123619464) (lf 116557896908867) (lf 8707908152260916215888) (lf 79724123619464)) (node (lf 171527639580724) (lf 1135017066924834888) (lf 171527639580724) (lf 171527639580724)) (node (lf 65426780905495) (lf 1130480481410842632) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 7231952417295469838350) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 1134992876326379548) (lf 14429905047) (lf 14429905047)) (node (lf 1663171) (lf 1135007171857055798) (lf 1663171) (lf 1663171)) (node (lf 16980353181) (lf 1130534358420930582) (lf 16980353181) (lf 16980353181)) (node (lf 9408965512754617893054) (lf 828752495148040224) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 1153035864822644772) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 963880284506996808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772262603) (lf 954862088324022324) (lf 15772262603) (lf 15772262603)) (node (lf 7047274567) (lf 1130534362313244752) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 3162487) (lf 8560181070686570725444) (lf 1138699)) (node (lf 93091568025198314593337380) (lf 1144000076923781148) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008921229187940496) (lf 954873083842953288) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1144045712696983726) (lf 1062924286098604040) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46731190509587) (lf 11275534371) (lf 140753326932056) (lf 46731190509587)) (node (lf 417819) (lf 94568470216732) (lf 417819) (lf 417819)) (node (lf 1108007568553853078) (lf 1130537656016338952) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310421687) (lf 1098959680723746836) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 33537050976269) (lf 116559507521603) (lf 33537050976269) (lf 33537050976269)) (node (lf 125908377247941) (lf 1135030261601239136) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332690018337) (lf 138004682096672) (lf 53332690018337) (lf 53332690018337)) (node (lf 3416479) (lf 140749836845088) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 882796792335859750) (lf 1006706695)) (node (lf 1044936279962452104) (lf 963886881576763476) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 112713566560397) (lf 1144026466813460556) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 1130537662727225452) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743115) (lf 3359103) (lf 8707908145663846449220) (lf 95117487743115)) (node (lf 134702859460757) (lf 112161729937484) (lf 134702859460757) (lf 134702859460757)) (node (lf 1744981) (lf 1144037462332391520) (lf 1744981) (lf 1744981)) (node (lf 7986913395) (lf 1153011673955860492) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190661) (lf 112160387203139) (lf 99516071190661) (lf 99516071190661)) (node (lf 1024061) (lf 123156577845344) (lf 1024061) (lf 1024061)) (node (lf 104576584825608356753915930) (lf 1130493675953225742) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135256306679992) (lf 140747421188116) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 14899396750) (lf 123156846370912) (lf 14899396750) (lf 14899396750)) (node (lf 127008023044231) (lf 963864888726962204) (lf 127008023044231) (lf 127008023044231)) (node (lf 843877) (lf 1130537657895387172) (lf 843877) (lf 843877)) (node (lf 3260687) (lf 114355115524128) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13355835527) (lf 3277145) (lf 140748629147686) (lf 13355835527)) (node (lf 1062944631225090188) (lf 1135030262339436640) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436432455) (lf 900818893063913524) (lf 5436432455) (lf 5436432455)) (node (lf 16040943819) (lf 891787497707929608) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046280383705464964) (lf 11275624592) (lf 140750776631366) (lf 7527046280383705464964)) (node (lf 93696104730988573316399126) (lf 900818891184865332) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206597) (lf 7896125297933001785398) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549875) (lf 1044912086343942156) (lf 16980549875) (lf 16980549875))) (node (node (lf 1252047979033059346) (lf 139648178307139) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1564855) (lf 112161864220748) (lf 1564855) (lf 1564855)) (node (lf 6510321693) (lf 1130517865612050452) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131196) (lf 7305793441184017317910) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1315106070263537698) (lf 139651064381566) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 57729259986953) (lf 9297969746852769595420) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 1130517868027969592) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 1108015258624950304) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 140753863868448) (lf 90119)) (node (lf 125905692598437) (lf 918833285130903604) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166948361) (lf 9371765730346996776988) (lf 48933166948361) (lf 48933166948361)) (node (lf 1597603) (lf 1130537659237564472) (lf 1597603) (lf 1597603))) (node (node (lf 145136138895364) (lf 3440987) (lf 7305793459875714990136) (lf 145136138895364)) (node (lf 131403384971431) (lf 1144052854756982908) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449698375) (lf 1144013272942362676) (lf 7449698375) (lf 7449698375)) (node (lf 7315742797) (lf 7305649318299359805448) (lf 7315742797) (lf 7315742797))) (node (node (lf 96216999387275) (lf 11678277776) (lf 1153049061244076102) (lf 96216999387275)) (node (lf 100617327796375) (lf 1135006071808557108) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 9298077857433082495048) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549861) (lf 9076861010750892507148) (lf 16980549861) (lf 16980549861))) (node (node (lf 118207768879251) (lf 95667981148188) (lf 118207768879251) (lf 118207768879251)) (node (lf 499769) (lf 139649654915198) (lf 499769) (lf 499769)) (node (lf 6241755165) (lf 1130537656821645332) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902529118) (lf 891795195497594902) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597579) (lf 3309881) (lf 7674737337554715590692) (lf 1597579)) (node (lf 10847144912192639614982) (lf 954870335600754742) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035209) (lf 98967724818484) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 138001997561926) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261111941) (lf 3211625) (lf 1044936275599753272) (lf 110512261111941)) (node (lf 12282388627) (lf 92369446895644) (lf 12282388627) (lf 12282388627)) (node (lf 663625) (lf 918833291707646004) (lf 663625) (lf 663625)) (node (lf 1135037413930401964) (lf 891787498916200456) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1204243) (lf 123156242235488) (lf 9076861048134287851600) (lf 1204243)) (node (lf 12416639145) (lf 1144026465202847820) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 1130494775062216712) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086116386390070) (lf 8560172033800502018062) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 101715094446217) (lf 11678318755) (lf 101715094446217) (lf 101715094446217)) (node (lf 46734412128261) (lf 1135017067461705800) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523620447) (lf 137999849668640) (lf 8523620447) (lf 8523620447)) (node (lf 141304291885280) (lf 140748494503968) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 1107975676206186532) (lf 10000343173)) (node (lf 128105521160359) (lf 954875284275494988) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162629) (lf 1008906383364194358) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 138004547862616) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 3342711) (lf 1153030369411907652) (lf 13624254603)) (node (lf 134702591025331) (lf 109962438246472) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 954875282866208844) (lf 1728595) (lf 1728595)) (node (lf 7449976937) (lf 8707908112678497615880) (lf 7449976937) (lf 7449976937))) (node (node (lf 10182981059645083369476) (lf 11678277784) (lf 1153052362060709992) (lf 10182981059645083369476)) (node (lf 2056381) (lf 918820096091717660) (lf 2056381) (lf 2056381)) (node (lf 53332287332425) (lf 1130484879725854732) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577896633) (lf 7305658332095684329492) (lf 16577896633) (lf 16577896633))) (node (node (lf 85837127663780156267462668) (lf 138551552704636) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670170696942895236) (lf 900812294920405020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600452128) (lf 17180131355) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178761) (lf 1062957271447273504) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 8560181054193896308774) (lf 2617368583)) (node (lf 15772000427) (lf 1135023662652096579) (lf 15772000427) (lf 15772000427)) (node (lf 130306960662733) (lf 1144031964371599446) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638257833) (lf 1130537662861443182) (lf 15638257833) (lf 15638257833))) (node (node (lf 86321394720901) (lf 3506559) (lf 1153055658179723332) (lf 86321394720901)) (node (lf 9002839869819446395028) (lf 139649520631934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51133264076869) (lf 7527172400960118521908) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880243) (lf 7305739392490930634764) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136348821) (lf 117658684162134) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058205) (lf 100067102097462) (lf 12685058205) (lf 12685058205)) (node (lf 1827027) (lf 137998239465486) (lf 1827027) (lf 1827027)) (node (lf 1040507) (lf 936831191234117654) (lf 1040507) (lf 1040507))) (node (node (lf 158336117121052) (lf 98967723991092) (lf 158336117121052) (lf 158336117121052)) (node (lf 1035945575395639430) (lf 900815593455288348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942187) (lf 1130512369261789222) (lf 942187) (lf 942187)) (node (lf 3211543) (lf 1107999865461932064) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326247) (lf 747687704002871332) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 963869282075697204) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 7896125283639350624284) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 1130517868833275972) (lf 7852597349) (lf 7852597349))) (node (node (lf 145140366778374) (lf 3375457) (lf 9002893914660080746552) (lf 145140366778374)) (node (lf 855780147877691534) (lf 11275534480) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7449665551) (lf 918844286689706056) (lf 7449665551) (lf 7449665551)) (node (lf 8389501005) (lf 1153012773199069192) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745222795) (lf 98965710725172) (lf 1153055658313941062) (lf 11745222795)) (node (lf 9076653869361651925158) (lf 954863186225037366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9371909869724328706120) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 140747018076174) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615582834823) (lf 900827138327379996) (lf 100615582834823) (lf 100615582834823)) (node (lf 1597507) (lf 954862087250280500) (lf 1597507) (lf 1597507)) (node (lf 16980386013) (lf 1130494776001740822) (lf 16980386013) (lf 16980386013)) (node (lf 141304358953199) (lf 8781587010278994346006) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1153030367264423972) (lf 1089541)) (node (lf 127005875314855) (lf 1135007172595253302) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044945627757707400) (lf 117659422490710) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547845) (lf 1130537660177088582) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261243017) (lf 3285391) (lf 140749837107256) (lf 110512261243017)) (node (lf 1482805) (lf 819740903752515612) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 900819992709759030) (lf 6510223437) (lf 6510223437)) (node (lf 909419) (lf 9002902895471056437256) (lf 909419) (lf 909419))) (node (node (lf 14161191059) (lf 138548129792067) (lf 1062977062656868440) (lf 14161191059)) (node (lf 12416622745) (lf 1008923973939626070) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 1130517864806744072) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880247) (lf 1153030365788028942) (lf 16577880247) (lf 16577880247))) (node (node (lf 828746454143238280) (lf 100066833752118) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681115941660810297348) (lf 1135019266484961356) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321431) (lf 138002668584992) (lf 15101321431) (lf 15101321431)) (node (lf 3219847) (lf 1107976775717404704) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3293511) (lf 1153052357497307172) (lf 11074117765)) (node (lf 128104447385737) (lf 1008918473160097859) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947140) (lf 963880282695057480) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 17181925464) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3375485) (lf 8781587035567761784900) (lf 1155085)) (node (lf 103916265447589) (lf 123156577779808) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430150867) (lf 1144026467216113740) (lf 14430150867) (lf 14430150867)) (node (lf 909417) (lf 1153051256106614792) (lf 909417) (lf 909417))) (node (node (lf 117108257235091) (lf 98966986489908) (lf 1153055660864077932) (lf 117108257235091)) (node (lf 1466539) (lf 1144000077460652060) (lf 1466539) (lf 1466539)) (node (lf 1549291054346977352) (lf 1130512367516958732) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 17248985321) (lf 8560172037099036901396) (lf 17248985321) (lf 17248985321))) (node (node (lf 120956816359564) (lf 11678351427) (lf 120956816359564) (lf 120956816359564)) (node (lf 6912811079) (lf 1134999475544096796) (lf 6912811079) (lf 6912811079)) (node (lf 141302345474257) (lf 1130511269615927332) (lf 141302345474257) (lf 141302345474257)) (node (lf 3326217) (lf 936857579513495584) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 936839987864404006) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 1008923970718318659) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886822541) (lf 109962841129032) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638012073) (lf 140754334679156) (lf 15638012073) (lf 15638012073))) (node (node (lf 112710479126669) (lf 139651063988259) (lf 9076734941847163109446) (lf 112710479126669)) (node (lf 31339772698647) (lf 112161864155212) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 7822338320538517733428) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 882782498684698636) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7822230220957885309074) (lf 123155503644739) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16980091037) (lf 117659288141910) (lf 16980091037) (lf 16980091037)) (node (lf 2056403) (lf 140754333843470) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 7674584207470803320854) (lf 2056427) (lf 2056427))) (node (node (lf 417827) (lf 112161863598147) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 1008901984512376860) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 1130533259983028262) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 130849266401312) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 7674674287159932289060) (lf 1335429)) (node (lf 8412526040113757855906) (lf 1008913530995081268) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595147973) (lf 9372080982320913285148) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 1130533261996294212) (lf 7315693637) (lf 7315693637))) (node (node (lf 110510650499207) (lf 3490145) (lf 8560181064089500958776) (lf 110510650499207)) (node (lf 1071961176664227982) (lf 100065759854646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879407054862) (lf 1144026467081896012) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 130307900154029) (lf 1153022668803866632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697059469) (lf 112159850332227) (lf 1098992666073038928) (lf 114908697059469)) (node (lf 9076653868811560468630) (lf 1144014370574942262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 9372081013107238862932) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664330421) (lf 7305658328797149446158) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14429642899) (lf 963856087936163868) (lf 14429642899) (lf 14429642899)) (node (lf 680003) (lf 918834389742878774) (lf 680003) (lf 680003)) (node (lf 14832803997) (lf 137998776336406) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099734106302) (lf 140747555405846) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 8781587017975575740452) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 918844288233209928) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 630859) (lf 819754099502661684) (lf 630859) (lf 630859)) (node (lf 1892455) (lf 1130531063778312272) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793297612932) (lf 3195253) (lf 1153055657374416952) (lf 7379454317793297612932)) (node (lf 64325255864341) (lf 963856091828633628) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085556881) (lf 1135007173333450806) (lf 123709085556881) (lf 123709085556881)) (node (lf 140203773485231) (lf 8560226073697495678984) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 945853788350218387) (lf 89620667891740) (lf 1071986461069115480) (lf 945853788350218387)) (node (lf 1007677) (lf 1144037460319125600) (lf 1007677) (lf 1007677)) (node (lf 999917328870719638) (lf 1130531058946473992) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 9076861011850404134926) (lf 16577781975) (lf 16577781975))) (node (node (lf 221195) (lf 112161460944931) (lf 221195) (lf 221195)) (node (lf 125908377215173) (lf 1008923974476496982) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827031) (lf 138004279394336) (lf 1827031) (lf 1827031)) (node (lf 3293443) (lf 936849882931986464) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 828753596807315494) (lf 13221798021)) (node (lf 1044928033423917192) (lf 1144026463994478659) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323595) (lf 954875282463555660) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911015) (lf 1130538761970434152) (lf 16040911015) (lf 16040911015))) (node (node (lf 1207006482449645572) (lf 3473789) (lf 1071964470836396100) (lf 1207006482449645572)) (node (lf 134702591025301) (lf 98967590404148) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134419) (lf 1135024765519495254) (lf 14430134419) (lf 14430134419)) (node (lf 893009) (lf 675616915825278988) (lf 893009) (lf 893009))) (node (node (lf 86321931657349) (lf 109961363914819) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548349) (lf 112161461567564) (lf 1548349) (lf 1548349)) (node (lf 761883) (lf 1130537656284774412) (lf 761883) (lf 761883)) (node (lf 140753999134952) (lf 8560226080294565445652) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 12819030159) (lf 116559776604244) (lf 12819030159) (lf 12819030159)) (node (lf 98531217821732469624815622) (lf 819749700650844188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1153045214564942032) (lf 1130533259848810532) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293453) (lf 1098987168514752544) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 1062940778773020710) (lf 13355786375)) (node (lf 130303739076749) (lf 1135024766928781398) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132620) (lf 123156980662368) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 1153002877594271752) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 89620667826204) (lf 1071965570348023878) (lf 112711552835717)) (node (lf 93694038668630720082395158) (lf 138550143221884) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726246480931749908) (lf 9372080995515052818484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13724936101522781667380) (lf 1153030365653811212) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1237015) (lf 138551552573564) (lf 1237015) (lf 1237015)) (node (lf 1040447) (lf 98967724687412) (lf 1040447) (lf 1040447)) (node (lf 6510321749) (lf 1130504671472320532) (lf 6510321749) (lf 6510321749)) (node (lf 114852565098911132447113276) (lf 828744800714293270) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1466531) (lf 138550143377532) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 7527082315773431414812) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990887) (lf 140754334040102) (lf 1990887) (lf 1990887)) (node (lf 3277089) (lf 1108013059601661984) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 7674728330355460833316) (lf 1335431)) (node (lf 1368103) (lf 900827140072210486) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 109962706878536) (lf 128106595147913) (lf 128106595147913)) (node (lf 6778560549) (lf 140754334285892) (lf 6778560549) (lf 6778560549))) (node (node (lf 92918464454789) (lf 3195235) (lf 1153030368606601272) (lf 92918464454789)) (node (lf 3691405331) (lf 117657945899094) (lf 3691405331) (lf 3691405331)) (node (lf 5436448841) (lf 1135030262943416416) (lf 5436448841) (lf 5436448841)) (node (lf 139104127393965) (lf 8560172030501967134728) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 936828446616682632) (lf 116561319952468) (lf 8781695128555888640080) (lf 936828446616682632)) (node (lf 101717107974313) (lf 1144024266179592264) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215151174) (lf 1130481580922486792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975260727) (lf 7305739393590442262542) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 7896026202252887867526) (lf 1135014318951071772) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1728707) (lf 1144014371111813174) (lf 1728707) (lf 1728707)) (node (lf 9298167940976408625308) (lf 1130537656955863062) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249067261) (lf 891802890870751264) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 1044925280483475492) (lf 2483200005)) (node (lf 101716168335525) (lf 1008916280780783688) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980235) (lf 1008905283852566580) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 1130537660848177232) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 3211639) (lf 8707755023276515573828) (lf 1006739467)) (node (lf 93091568025198314593337364) (lf 11544101008) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912656949392) (lf 963880283097710664) (lf 114912656949392) (lf 114912656949392)) (node (lf 131407344877742) (lf 1071931485487562760) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801187861) (lf 11275624600) (lf 140753461166168) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 95667981844508) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798001593970114710) (lf 1130538755527983112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 1107966880112705556) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 51129237020685) (lf 116561320149076) (lf 51129237020685) (lf 51129237020685)) (node (lf 117111747289221) (lf 1144037460855996512) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332287299617) (lf 138005084799008) (lf 53332287299617) (lf 53332287299617)) (node (lf 3449251) (lf 891820483057057824) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 8560172046994641551398) (lf 1543577607)) (node (lf 1400875) (lf 1008922875703066708) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 963886879764824148) (lf 130305886871693) (lf 130305886871693)) (node (lf 9076870068535266164902) (lf 1108015258624950299) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112709673787531) (lf 3383707) (lf 1153049061109858372) (lf 112709673787531)) (node (lf 134702322458773) (lf 116559776448596) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369477) (lf 1144052855495180412) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 7305658327697637818380) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235077) (lf 112163273506892) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094074909) (lf 138549740634236) (lf 4094074909) (lf 4094074909)) (node (lf 1827037) (lf 1130494775464869902) (lf 1827037) (lf 1827037)) (node (lf 140753999036600) (lf 9076861015148939018260) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 14899724438) (lf 123156845822019) (lf 14899724438) (lf 14899724438)) (node (lf 1035945575462789314) (lf 1135001674567352348) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 942181) (lf 1130538757407031332) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 1044949469739221024) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3293529) (lf 9076861025044543668262) (lf 11208417415)) (node (lf 1062952877763674252) (lf 1135030259721961539) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6376005703) (lf 918833291573428276) (lf 6376005703) (lf 6376005703)) (node (lf 16040943787) (lf 74772696530952) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046286980775231620) (lf 13087604880) (lf 8707908146763358076998) (lf 7527046286980775231620)) (node (lf 105015777091751) (lf 918833289694380084) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510330671253) (lf 9298077847537477845046) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662549) (lf 1071933684510818316) (lf 16443662549) (lf 16443662549))) (node (node (lf 10256777044238822162438) (lf 139651064201342) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 17114325175) (lf 116559910731860) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 137998642118676) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 882787996242837526) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1315106069256880132) (lf 819754099167117364) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 48933703852101) (lf 9371756723147742019612) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925315) (lf 138001058037816) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 140753326932000) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155655) (lf 3227943) (lf 140753998102560) (lf 155655)) (node (lf 99517145063557) (lf 918841538447507508) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259970569) (lf 7896107269240841109532) (lf 57729259970569) (lf 57729259970569)) (node (lf 8929278100447367282850) (lf 1130538758749208632) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1188989884648439812) (lf 3473755) (lf 7674728341350577111096) (lf 1188989884648439812)) (node (lf 131403384971407) (lf 1144052852273938499) (lf 131403384971407) (lf 131403384971407)) (node (lf 5033746447) (lf 1008906383632629814) (lf 5033746447) (lf 5033746447)) (node (lf 68726792478797) (lf 7674584199774221926408) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956871) (lf 11678122051) (lf 9076861042636729712710) (lf 9731956871)) (node (lf 135801968418967) (lf 1144013271063314484) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 7896161336625625464904) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549845) (lf 1153055654421626892) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893319) (lf 810737553593761820) (lf 10268893319) (lf 10268893319)) (node (lf 499745) (lf 819754098428919860) (lf 499745) (lf 499745)) (node (lf 8389369885) (lf 1130538756333289492) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902398014) (lf 8560181045397803286550) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335443) (lf 3359035) (lf 891802892078989348) (lf 1335443)) (node (lf 100617059377319) (lf 963870381587324982) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044949476249747652) (lf 100067236446262) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443613413) (lf 1130531063107223622) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001391241) (lf 3260777) (lf 1062950674377670712) (lf 92919001391241)) (node (lf 16308953267) (lf 94568470151196) (lf 16308953267) (lf 16308953267)) (node (lf 794705) (lf 1008905284255219764) (lf 794705) (lf 794705)) (node (lf 9298226494919463764140) (lf 8560181037701221892104) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 123154966773827) (lf 1153051260938453072) (lf 1543675923)) (node (lf 12416639129) (lf 963886878154211412) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 1130504670667014152) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798700558169410289718) (lf 1153029266276384782) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 828746454143238280) (lf 11678318659) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681115943860034904130) (lf 1144024266716463176) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778327) (lf 107756703186971) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 882796790993436704) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 140748494929956) (lf 11074084997)) (node (lf 128104447402121) (lf 963882476215304259) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 1135007172930797622) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 138004682096728) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3449251) (lf 936856480538820676) (lf 11476787339)) (node (lf 99517816152213) (lf 112161461502028) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839167571) (lf 963882482120966220) (lf 5839167571) (lf 5839167571)) (node (lf 7449976913) (lf 8781695088973470040072) (lf 7449976913) (lf 7449976913))) (node (node (lf 10182981059645553156100) (lf 11678187587) (lf 9076870070726705397868) (lf 10182981059645553156100)) (node (lf 1564851) (lf 954848893110747164) (lf 1564851) (lf 1564851)) (node (lf 12691792317210438565960) (lf 1130494775330652172) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 17249001705) (lf 1153022669609173012) (lf 17249001705) (lf 17249001705))) (node (node (lf 103914386137229) (lf 139649252048963) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412670172895966150788) (lf 918826693429919772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 12986944728738332016672) (lf 17181925408) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211529) (lf 1098986069003108384) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3424597) (lf 8781541983078813581350) (lf 4764852231)) (node (lf 11745452171) (lf 1135023667417153620) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323533) (lf 1135030262674980960) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608430249) (lf 1130538762373087342) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95117487743109) (lf 3539327) (lf 936857580050448454) (lf 95117487743109)) (node (lf 9002857884217955877012) (lf 98967724621876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 7822320306140008218676) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 828739303156154380) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283269) (lf 117657945423939) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091061) (lf 109962706747464) (lf 16980091061) (lf 16980091061)) (node (lf 1827019) (lf 1130531059349127182) (lf 1827019) (lf 1827019)) (node (lf 2072827) (lf 82469277925398) (lf 2072827) (lf 2072827))) (node (node (lf 303139) (lf 100067236405302) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 918829991964803100) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 1130517866820010022) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277079) (lf 140751447654432) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 1153012775078117412) (lf 1106053)) (node (lf 125906229502117) (lf 963877534721294388) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745161) (lf 7896161312436369653788) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258181) (lf 107758045659163) (lf 7047258181) (lf 7047258181))) (node (node (lf 145140366778372) (lf 3408225) (lf 1153029269094957112) (lf 145140366778372)) (node (lf 1071961176664260774) (lf 11543969936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879407054918) (lf 1008916279237279816) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 68726792429645) (lf 7231952413996934955016) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11745222791) (lf 100066498052150) (lf 1044949469739286608) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 963870385479794742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106587207) (lf 8265096220299510841420) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443416757) (lf 7674584203072756809742) (lf 16443416757) (lf 16443416757))) (node (node (lf 118207768879239) (lf 918820090991370268) (lf 118207768879239) (lf 118207768879239)) (node (lf 565315) (lf 963869286505037876) (lf 565315) (lf 565315)) (node (lf 15101304989) (lf 1130504671606538262) (lf 15101304989) (lf 15101304989)) (node (lf 141304358887647) (lf 9076734915458884042774) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 872488965) (lf 3408193) (lf 936838888352776228) (lf 872488965)) (node (lf 100617059360903) (lf 1135007169977540662) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044949476249747592) (lf 123156980629600) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16443547813) (lf 1130538759688732742) (lf 16443547813) (lf 16443547813))) (node (node (lf 6198790635083801870468) (lf 3375473) (lf 9076861034940148318264) (lf 6198790635083801870468)) (node (lf 31339638579221) (lf 900805697045331996) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223433) (lf 918834391219273782) (lf 6510223433) (lf 6510223433)) (node (lf 1040495) (lf 9076689871766028861448) (lf 1040495) (lf 1040495))) (node (node (lf 12013723795) (lf 138551552508028) (lf 1071984262045827160) (lf 12013723795)) (node (lf 12416524441) (lf 1135024763506229334) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068439) (lf 74772696489992) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783975) (lf 1044913185855569934) (lf 17114783975) (lf 17114783975))) (node (node (lf 101165338640520) (lf 107214598897718) (lf 101165338640520) (lf 101165338640520)) (node (lf 97926681115943859833552900) (lf 1144026465739718732) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114603743) (lf 5905842203) (lf 17114603743) (lf 17114603743)) (node (lf 3227907) (lf 140748628738080) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221601413) (lf 3342663) (lf 1153055656032239652) (lf 13221601413)) (node (lf 128105521160329) (lf 1008918479804039244) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344237589254090412032012) (lf 1008916278968844360) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 1130533264412213352) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 3391869) (lf 1153035866970128452) (lf 42333143932939)) (node (lf 103916265447573) (lf 138549740568700) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309199059) (lf 963886880167477332) (lf 16309199059) (lf 16309199059)) (node (lf 909393) (lf 1153052355618258952) (lf 909393) (lf 909393))) (node (node (lf 99516339626131) (lf 98966247596084) (lf 1153056760375722092) (lf 99516339626131)) (node (lf 2056371) (lf 11544101016) (lf 2056371) (lf 2056371)) (node (lf 1549291054346960968) (lf 137998105247756) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 17248985273) (lf 891794095985967124) (lf 17248985273) (lf 17248985273))) (node (node (lf 120958896808084) (lf 98967589773364) (lf 120958896808084) (lf 120958896808084)) (node (lf 4899528711) (lf 1144006674798854172) (lf 4899528711) (lf 4899528711)) (node (lf 1153045214564942032) (lf 1130512369127571492) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178765) (lf 108857557303328) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 8560226090190170095654) (lf 9597689991)) (node (lf 95119232770189) (lf 1008923977362178134) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 112161864384588) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1049465172316979368) (lf 140754334695542) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552868493) (lf 10939990160) (lf 1153035867104346182) (lf 112711552868493)) (node (lf 65424767508519) (lf 116559910666324) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632900) (lf 7896125296833490157620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329415221) (lf 8560172032700990390284) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 7822230218758660702340) (lf 123158389784672) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1135011022027194524) (lf 123156846280800) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 2056395) (lf 1130485979774369812) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 1153011674626949142) (lf 2072701) (lf 2072701))) (node (node (lf 1351843) (lf 116559910174787) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 1135002774078980124) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 1130534359494672422) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 134148203937824) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 828752497295687716) (lf 1597573)) (node (lf 8412490009117514285188) (lf 1135006073083625524) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 110514274869385) (lf 11678351528) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 1130534361507938372) (lf 7315693605) (lf 7315693605))) (node (node (lf 92919001325703) (lf 3514795) (lf 8707755016679445807160) (lf 92919001325703)) (node (lf 8781505959233624260750) (lf 109961364504648) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879407022094) (lf 1008923975818674262) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 139104127590605) (lf 7305793433487435923464) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 114908697059465) (lf 112163273441356) (lf 1107999865461997648) (lf 114908697059465)) (node (lf 1515577) (lf 918844284810657864) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 137998775836694) (lf 65426915254295) (lf 65426915254295)) (node (lf 134705544077493) (lf 747675609374965774) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12282159239) (lf 963877533110681628) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 963870386016665654) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 1130531059885998102) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099733975230) (lf 9076843001849941131286) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 9002947946860493013028) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 954873077803057219) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876619) (lf 900818892795478068) (lf 876619) (lf 876619)) (node (lf 7449944167) (lf 1130533262801600592) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793767399558) (lf 3277173) (lf 7674737355146901635140) (lf 7379454317793767399558)) (node (lf 64324987297813) (lf 1008892088102420508) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085524113) (lf 1144014372588208182) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773452463) (lf 1153035862943596552) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 85772108062748) (lf 1099008059235991640) (lf 1220629)) (node (lf 516123) (lf 1144052853481914492) (lf 516123) (lf 516123)) (node (lf 1108007568553951382) (lf 1130533257969762312) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 882786895388737556) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 112163273637964) (lf 1286173) (lf 1286173)) (node (lf 117111478853765) (lf 1135024764043100246) (lf 117111478853765) (lf 117111478853765)) (node (lf 2089183) (lf 138004547862560) (lf 2089183) (lf 2089183)) (node (lf 3318163) (lf 101160975794208) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 3440973) (lf 1153022670817132582) (lf 7231862348606289805445)) (node (lf 8560118005452542083208) (lf 1144026468625399884) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724082829) (lf 963882481718313036) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781959) (lf 140754334580840) (lf 16577781959) (lf 16577781959))) (node (node (lf 1207006483456303108) (lf 3506557) (lf 1098986069003272260) (lf 1207006483456303108)) (node (lf 103915996881045) (lf 100067102031926) (lf 103915996881045) (lf 103915996881045)) (node (lf 16309182611) (lf 1144031964774252630) (lf 16309182611) (lf 16309182611)) (node (lf 860241) (lf 882782497342226444) (lf 860241) (lf 860241))) (node (node (lf 99516339658901) (lf 109964250251336) (lf 99516339658901) (lf 99516339658901)) (node (lf 499765) (lf 116559508078676) (lf 499765) (lf 499765)) (node (lf 778315) (lf 140754333827084) (lf 778315) (lf 778315)) (node (lf 1153056760913526968) (lf 1153035863748902932) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14966513807) (lf 116559775957059) (lf 14966513807) (lf 14966513807)) (node (lf 127008023060679) (lf 918828892453175324) (lf 127008023060679) (lf 127008023060679)) (node (lf 140752589668560) (lf 1130534359360454692) (lf 140752589668560) (lf 140752589668560)) (node (lf 3162383) (lf 1107994367903711264) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134610055) (lf 3178841) (lf 1098969576328855590) (lf 10134610055)) (node (lf 846771849111306380) (lf 1144031961552699459) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 138550143451260) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 1153003977105915912) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552966797) (lf 85771571191836) (lf 1098987168514900038) (lf 112711552966797)) (node (lf 93696104730989123407855654) (lf 139649654849662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 7896107283534492270646) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724904574675183108148) (lf 8560226075896518934540) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1252030384766599174) (lf 139648178307107) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 8523341879) (lf 100067236315190) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 1130511268542185492) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719085) (lf 9076626829067826954262) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351717) (lf 138550143057987) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 7822230220953321111580) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 1130511270958104632) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 140753058463776) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 882795692824231972) (lf 1597575)) (node (lf 1324087979878400006) (lf 918834384642531382) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 128107132035269) (lf 117659288272982) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 1130517868967493702) (lf 15906709733) (lf 15906709733))) (node (node (lf 110510650499205) (lf 3309923) (lf 936849883469054008) (lf 110510650499205)) (node (lf 12282405043) (lf 123155504037984) (lf 12282405043) (lf 12282405043)) (node (lf 6510223437) (lf 1144037462198173792) (lf 6510223437) (lf 6510223437)) (node (lf 1135037413930598604) (lf 8707745983091911983112) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 936828446616682632) (lf 117657408552995) (lf 1153049061915164752) (lf 936828446616682632)) (node (lf 101717107974297) (lf 954875280852942924) (lf 101717107974297) (lf 101717107974297)) (node (lf 103366625961301253300994070) (lf 1130484879457419272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 65428660084791) (lf 1153022669206519822) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 84122774184073) (lf 1144000075715338268) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 954873082366558280) (lf 1613893) (lf 1613893)) (node (lf 1826911) (lf 1130538756467507222) (lf 1826911) (lf 1826911)) (node (lf 141304359002337) (lf 936838887815544864) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 1062939679261392932) (lf 4630683653)) (node (lf 92919941079177) (lf 1135017070347386952) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772246155) (lf 900819992307105846) (lf 15772246155) (lf 15772246155)) (node (lf 7449927751) (lf 1130538760359821392) (lf 7449927751) (lf 7449927751))) (node (node (lf 5033271307) (lf 3252619) (lf 8781541999571487998020) (lf 5033271307)) (node (lf 93091568025198314593222676) (lf 11678318736) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159329734800) (lf 1008916279371497544) (lf 123159329734800) (lf 123159329734800)) (node (lf 139654017663150) (lf 1098953083654438920) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10182836931262867980292) (lf 11544060056) (lf 140753863868504) (lf 10182836931262867980292)) (node (lf 1564861) (lf 810733705034629148) (lf 1564861) (lf 1564861)) (node (lf 53332287348821) (lf 140746615382024) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372058511608756486326) (lf 140747420729364) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 85837127537679366701088780) (lf 117660831776854) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8412670172896167502018) (lf 1144052854018785404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 135247849324571) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3482023) (lf 936856480001851424) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 1153029267886997542) (lf 2617319431)) (node (lf 1342130965958639626) (lf 1008922871206674499) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 121510062301381) (lf 1008922876038611028) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908841) (lf 1108015258960576620) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049483) (lf 3408255) (lf 9076861041537218084932) (lf 95118293049483)) (node (lf 6936804533563976614036) (lf 117659288076374) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327135158341) (lf 7379517383576880857140) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662547) (lf 747674509863337996) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136316053) (lf 116559172534356) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107765) (lf 139649252262014) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 1130504671069667342) (lf 1810643) (lf 1810643)) (node (lf 140753864818872) (lf 1153051256911921172) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 14899724430) (lf 123158389948512) (lf 14899724430) (lf 14899724430)) (node (lf 963880284776317062) (lf 1144008873822109724) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827459) (lf 140754334023716) (lf 827459) (lf 827459)) (node (lf 3195157) (lf 1062963868517138464) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355901063) (lf 3342681) (lf 1153051258119880742) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 1135030264486920288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747527) (lf 963869287847215156) (lf 7449747527) (lf 7449747527)) (node (lf 9224444023324234301610) (lf 1107960283042938888) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 11544060048) (lf 8781695123058330501190) (lf 1171471)) (node (lf 101717107859607) (lf 954862086713409588) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470204565) (lf 9298113876334496874550) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 1107962482066653196) (lf 16443662517) (lf 16443662517))) (node (node (lf 1252047979033059334) (lf 92369916755996) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 1564847) (lf 117659422359638) (lf 1564847) (lf 1564847)) (node (lf 8389369941) (lf 1130531059751780372) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 8560172038198548529174) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773348927598900822020) (lf 900818892459933748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 7822239228152575868956) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 1130531062167699512) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 1108016358136594464) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p41231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc46188834706254c060318178a4eb079c93a52f783d24bda97fc80b25fb07a411152fb83d2088c0808807117e1f6297cc1e904464a7404552f78c7a01a411243dd87320f7297ac8ad0fcd4bce03d83e085d3081c0b382e585d20d0417252f18b124bbe2d685d0a39b02048e652ed831616d429b52eb82b2165428252e989624b8a45ec5e70e46227446588bc8f2b1ccc3ca52e783de013410952e5825205a2971c5890ba11aa601080e122f51a9635485eb0d494b862b381dea5bf18ec33052dda0761d0481b52db8c62086a96cc13500554b5e27c8570a5ab0cfc969c5b103bd4b462c592b484770dec1bf823aa59f163c95a52cd86f20c2a889d113221e1b1488852cb8ed21afa0fec1e7007207f2964c12902dd4b1e06080faa58b077c09480c100554b0e2b48352a31f463c2b852c183e24afe32c823aa57b044413180c104fd17661cb85890b160f1a2ebc5d90aba175a95dc5b50a654ae617c92b791c22076463881ca56b16c42e852b3818203e2958c4cf0dd14abe42388b5919622d2956c78d0d714aae0f9826300554aa61778224a54f007430352a5872201b41ea52a38ffa22de45688b6a54307c432a8606a53f089494ec6c10f894a6e04487f98ff24a6646587c6a52f1b04451529581124a4e422929191921f12947ce0505623612946c4ef2517234c433c8c710cd4a2602483c4919f181c3b586e30ae11eee46787bb111e170a1d5c38f07554a1e4648844800b001406a528585de30fa941c1e703f94a0603880b0a4ef1dac93b527f871e183c1ff83aaa4fb1f4c3fd527b83722d1a93cc6bd04c20d4a93bc6df0ae149d61588611007a07fa939c60f08061982938c31b1006232440f526f8e2a1df2936c12902d549ae0ee838306fe1afa934c4350aee113a933c18b24cb16d40f052638b6e0e0c3cc517186f645c2930c591076211c292fc7690b661cf43cb47018e221c04303525d912a225c419525b8aea15142df52598ece164c3838780a4af06cc2e184eb03811dfe2cb877ea4ab1abc89441738ece1df43bf86dd0c4e181a0b6c16d002605ca929c1ef008e18bc1698249043102e61b481ca816f02e400780b68f5b014c1e047ab801a1eb43d552518cf61102925c07f2495493e3b487290f2e1594374524d8b8a1e24904d1631119002600480012411492e1cc85310cae0f92924c3810f35491e31183bea48b1894120866ea48707c417f8245047149062a592050f9148fe30881fca47b0a2c8ec865b24770e640cd83e48f2b0df43ca47b389ee13ec2b847a9903e208c3d487b31176229c91cc7270bba1982905c0090002482a91bc2a706a548d6387875aa467014c0b7523180a613fc0b7522fa4262082916c8c9114548ae3d9887b0a9548a6094819c8f371da43cd5227915a208a912c39703de01540155223899a15c2910c2c905b20d4a90fc4db0a954876098819ca437105490648b98c5211a41e34817800e000440b47df91961f7a3dbc7b71171486631880550785485e4458840902f051440b854aa42b21e4909c8cb0ff14846286854aa41f1064906c64d2405200602882dd02dd1ee63dc8800a417183c33091b9075948262a591bf0759481e4539205915a21ea1efc39907bd480e1cc83e0a403194c32d828ea3ef0e648fb51ff859218bc3708718a2d718ac351485fa2d6217a8fec6750d7147ee8e988cca3f31da411d86550cb21e6a8fbc65b07c147d632c8238a3e707c411d51f1896217428f7c58f0fe147b61b49156a3d7168c2bd84910b8a217642e88dd111947a60b181510055479e0a6815d005547961308292a2af16548ab51e38b22140a8f0c39907c9477e8e385c4a3bb0e648edc65b07c947660f8865b0475475e2668508a3ab20f43e9c8bf0fa5474e46e885c8fc322b43f051bd8b1611c240bd1bd0fbd1f0e3e18816a3a31d9c3bf51cf919620ea8e6c65b0471472e446886d91ba21b28e4c7ed111d1efe3df885ea38f45944474875912e21d23dec7bd10e14716420888b0ffd470e3368430a383152c8dfc83b237b232c43c515d8b3245728ddc815118e1fba8dbc59b236d1e563b48794a37320ec46588a4a36f0db40e851b58cea1a828d9c815118e234a8d8c6510d7146be130828ea35b098434d820504f146ae2fa85fb0d7146a62f485eb0d71469e3e088d691b70334340919a915f236c46e88aea34b059c1de850a91631efc45851a38eca16ac3578784a3430d3414b519f81e607428cec1f303ea0d4a8cdc26104f9466621e8570a32f1d9c1b5869d0f0145d63b19174a2f30dcc8bc5195a3020e2a407c82f0fdb23443f6425f8f52203c12f519384020d8c13b5191821e077a8c7c13103b9204e4688812a31b0e6c1ce8570a317131c2905189826e1bac2825187853e4616130836306a5460e0d98587038146068b2882ea2ff0d948bec157039d45ee0e881cd06ca05ba8bcc29b05f145de19181aea2eb161c3b8517382be06c28b8c18903b945be31683c4a2db1fdc360c8c910051afe35f85f30d8120d63e1883491371ea444d85e6a2d722cc4715169825200aa8b3c4cd0a09459646888cea2c7237446d51618aa612528afc36304f120b646d88dd1059457607b87f186d207423e0c7c10fe1456e25391598b4617128abc159039d45560d9857b06b2078c0e05153815a06c22e4c43b08dd171e2e485510b8d) (q (ReplayFast.packedGroup 6 0xf5442588ad0fce05fc994903a908b4d7c2859025205e0fdc455924d008a18ec1c8807102524c741ea884d108a222c46488a910ee152c26d816f05aa4e8481b480383d20e444018845044a0f54956c2eb0a1a06722efc8ab201601cc2859025205e4934022865f0bbe090c9a180b5015e40e42138513072e4ab429c88ab04862d6211cc65504714ab60f882ff025248a4119802b0b6a040c819c37f03bd177e812902f249a40548198f6d0a1618ec1c883f70a2a0f54426888b11524b7c2ef92ad207140ce817902502524e7c426888b1152142c1fb863b24e64b7c9d093210d9a40743049037206640d41cb84ff0cea48cc37f92a0a73f22ac039850b07ee18ec1c883d5265e143481c830903394936812902f26be3d049269039253f1d2481d524d8a160fdc289932f108a232443b854b09d64a7a924c5b3249146e601f927323724c22438c5a5249914862ad88710a414e6e9549297a52e19829ccc011022147d60f8830923e94db60f8823b03b105f69b6817c8d531664354534383e24d0a998c88f10cb23444325311855a0512984c38f0c1e4c4297fc39127754b7693b8571026213628eec08123b94b5e0968570a57f13f496b52ad8a164b7433052918c4e4e6a91cc4ed075b0e3c1d6523183d208928edc1e90c7a4c22743c07d03e20c2495f48ab9d0e40bc8ed935f1156142c207850d246240949d6923920160234285863d0f971f2c44592fea473142c20781f1239a4d6417592391eda20ac3e687e9261d22ae9af8e87205e476c285865f04aa142c207808d0a16103c3e6882b11564a4481c86390cc2183494f52918a1a48c4812865b255948e646288ab0a160bac18090390c7248e2918c50b081e0e4431d806127320f528edc50b1d0e40bc207939f2522476c9d693311eda4d64805863d27622034401882b119222ac3e2930d1e82068409492730cc24074306903705aa48c29acc1f127554cc69d6850b081e4cc480593592763142c31e8399276e4ee41f2533183e2473418090390a2e4cc28edd39f0732142c32f82550102476a986c03101154a7e81b874f20754a469cf850b1d0e40bc32f901504b64a449de8f6ca523142c207929f201607c48e693b105d640e4046929126194a7e02e850b081e18f494f53b18cae0e649d853b385164eca9dec07f0732142c36690350ca60f929cfce87205e40949cf900b04470184111539f80c2142c2079399265e4e7c81c53bb8a2a0f5296ec60d25b94ee632d92fd20154ed69da850aa76f142c04093a920154ed632993b38d9a40d29d6c05f275a07c480553b181020f929d7c55b10e321c44638884a75b017c02e900b1eda4eae17f91cca75318f497e53a7818a15c29d2c07b23c14e8e44785bea743183496f53438cb24d0a9cfc659255b142c36986cd206640ec81a867525594e7633b8570a7371ddc34f53998a160fec9abd35710894e5e456880904494e060d29380a72b4a7404245258a561492450c80d0bce20ac450539387ce480a9c8c39900fe14c41f1538f8b2214129c6c64d27170e6403a83e0a69f017c322934ea7130e6404083e0a70f192433753858c3213b437b538385de49c495447d791921f5a9c0c04501694dfe0058176904f2374413833ca6fb19ac303536b8a2a4daa9bdc5fb0d794dae1c8936aa6f30bb499a5377808a02c29bac12702ed4dce1cc864d083a0f829b8c1f123994d3e95486db0e4e4d3c406533b8e720c42818c19f0169142e818933b26bd141e283855f0a154c8e0369322a6df0e2480a536b8c8e0bb49b5536d8fd220ac43f536b87aa212c9b4c8ad0fce05fa424c7390a711f663ec8848a63b1434289931d03394d9e01d812709d206e40a048bf80ce0e4428a83d52616212400587d9917e1f6408043c5872e0f129b2c59503994d8e2f586bca6c315ac2b38532a6bf4ccc80a535b807e13a409383ad02fa20e43f1c8c90fc517862f085db26130bb411248c3872e013c9ad45df8bbe17742ed851b26120bc442688c30e4d0b3e16782c306a54c8e9979323255307a4954535d87220bcc984933526474c8c426535b88da0f0a235c46b08b615c2292c5250ae14d66401935791921f1404653558e52181a9a9c061265d4d4628683e4a69f20ac462489d919622742f348c39116230a9a6c1f104711ede3db88409177232445d534b806a4a249a4d299010d4d1e001817ca68b07a402f92a98c8a4aa2047c6750d4502360468001011d4d0e1808238a6830e3c01a83aca67f19d435e5229834248a299ec78d0d7d4cee3a9903aa67309a41a95299a53220ea99bc03525114cd60f486470449490e3279242a6670e247cf529f83d20bb494f808ca6630c9c5ac532f8722190c28983d4a65b0e0c995c5b703b94ca6179874920714c9e4548660a64b0b540b753239116202a990c60b0cc1088e0f4864707f202343e5888b1016088a98fd28711454c761819038a63707541a9531983d218f42f35289871e186427383ac8a770e6420b92888a7314e42b2853aa62f02048fb5315899a14da989c6dd0c5a181a988c4e907594c36986840f205d45be1cb916ea61b22ec3f18639261a1c9c2ee86611152222c3e5930f80ba05f4001808aa61b145c81752f785e64bda985c39107aa05e497a884aa613190c28d83d4a60f4b7c03093059152022c981c88b0f950c4e32b807507c5) (ReplayFast.packedGroup 6 0x162c2375391a40a153a9c1d28726f3228c96f536fa39e2294939536b82a604d29afc60d0cc14d7630c83aca6b34c1c5d153538092188c1e1534fa60e2d6a99ad2050a994cce1508134a653091c03980b2a64b16640e6531d8b224c66281856b08e14c4e2b385d0a6170f0c1e0862d0a094c1e2d881daa5f713fc8b752f380ea0f7a96ec07523e94b6e123864f0cdd4ac62db81e0a52f10f4065526f9b9e15c2934c7b51015498e22383aaa4bf187c33751f9a3f2002292bc06527511b763af86dd0eb9494616d8500a48f18a41e1524581b200aa921c7a10bad48fe175873ea0571b4481552298b1e073290fc84f101a4bf290cc655046d47e68fc902707d2407a8fcc3fd07e2406a006c7e100190f8e32d83e2a3eb19341f151d98af6495a8e6d18d25b946e60379202a34b01ac985519f80ca4bea8cbc05f25f146461fd9306a2f318f49cd517580be4e0a81cc06d26d540de0f891f88a170e5c28548dd87ee4e82468c05b2751232e177934e9193017c97e45e180d21782463c39726252306036935c916701b49bc48ad83ce48fa44fc76724dd225e24f9268912b16448d241c183660702445c599233d1dd63b1877483f7079c0fd41f983ce07e20ffc1e703fd070e0d981c2838b06cc0e241bf836606fa1d3c38f074d0ea61c783a8875f0e3c1d74889863245e210fc1e9043d0f561c883d4844307a4110488786fe46423c5c7650f151e1e3b287868f0b1d943c247718ec61dc23b9c7630ee51e263b28788906f100c98e47f3906e1fca414c8971051218644b889490b7225c430482b912e216a3e6c82b0f991ed644587b490fb222c43e484d911621323eac88b0fa92166459885890a322cc4284815918e20523d8c8d10f610cf6468833c90ab234442a488191ba220240cc8dd1031221645688c08feb22b43fa47d191961f423d3c8c90f4d179e44f85e68ab722142ad4883910e156a440c8810ab520a6444855a8f63220c2ad433d90520cf2006c7b100191ebe3d7800c8f4f1e9c00647b58f6a003281ac06d26690c4e1cc8312a05f0fe49a9502587324bca80ec1ef25b540563b592b0a017185c0fe4f6d873649423bfc7670efd1eb61cb87ac91730e5c45c4f41872e491a787c64f24891ba63b586e884db07cc13647978ed21e5a3ccc7690f3108de0f88236846b07c411a44418736110210dc1ef043508660f78218842b07bc10a421783de085a119c1f104650f061cb83c0878f0e5c1e3467f8eda19fa3bec7670ef91dee3b3877a8ef31d9c3bc43e387320f8a155c1f5055513661ce84d8842707bc10947818ece1e02462c36122e90f0e1cb83c2877f0e5c1df48ab80fa47d243dc657272120ee03e924290470df492f47e98ed2498a3d4c08123b11c7e1cb92188bbf165c8cb450b88c60f0a11cc34d06920c32004c009204a177c036900b03e2019c78788ab047201c43d4850b2666405417f810b0465142e3f48009115608e403887a90e3e142c32f80af0092109a3f4c7a90e3e002481288ab047201c428580b5009240741f68b528f53002481285df00da402c455824326bd1c7e455823903464d7a1f0c181005500260048399115608e403893b507c10f96081802a8503100c8dc423b8e0e1e92004c8ab047240bc004900b0a5a4054140819f0252011432d823b0a16105c80e860f07ce0e64038924b07ca40e428686390cc21ea4453831b115a0ab443d921f02dd14b61219358850322ac81780092016196c2858417203a0f9c1cc823900e23d04274931d1076232c43c93288013142c31e823b1156105c80e860f205e0f9c11c87e9249640e41408045025214b40328f0f0e3e143400484db09ce05bc81b82ad05aa40543d4831a8e3f08e409488ab008a08ec2858417203a183c1f3839900e20f940ce85f90056040c05786612416229c26d88ad02de208c156831d06364052296c50b0c1e0892140c50b0c7a22ac20b901d205e0f9c14042258c7a07a494b82248477142c4558417203a40bc1f38399047201c4175871f201607c432d937123b2029492583e5207214b431c91b91e8204a4015823b021a077a420c2cb06a51c7e1f388ab205e105c80e850b0472492c81c87e905de405431e82eb0c1e01c438f8f41008a04a4914850d0cc2229c456887b0a96136c27393248e3f08e4925903907ce22ac8178417203a142c307838f073201c4274931d108220ec44588cb113e21e42a5850d0e3e0f9498c86530d5a40d23f4c50b0c7a08e4455819f050346e47a0423984724d7a13dc27b06860a023f3c137035508e6817850b1eda08e40318f0f0fce22ac12181f100e601ac812865b276608da11ccf6d11561f9c42290390a2e090c0f885df239a0bac285863902fe1fa441588c504714a7e20b92028fcf4dbc7b6900b205e01a4285863d03d24a7c81c851702fe4e5c3f3536f9eda402c1799039253f4a7c9af51bfa51246fc2a75325a64a40da9a8c07523c14c262019308a687195c9015329a6a2152a98ec03f261148b603a91f78ca6480a8c3c07523ed200e31d8803245a4b7a461c629118540ee1bc9186847322ac4229039048601cc0f8850b20761d3c81b86db0e4e1b3417582392069493632a86b89f3f0ab40b7484580e6090c9a1480d905620322efc8ab249a177c7cf81a526dd177e2ef850b204a40bc1fb863b07224d7c4228f6d0a2a))) (q (ReplayFast.packedGroup 6 0x12402290df1eba0fac274941e828344e40a08177220e4efc90f914300e24ab41f383f107d602c489290df033e188c1e28f5d1ff6142c782827b26ca06e455352ada27205040bb9107277e487c8a19049255a187430d90df2296108c9f092fb26523d7483e803d27ee07e2956d21f228641240389405282a4ab486f812900823d74a0b88430f7207fc9ef82b1281e02baa02d21f2286412415694050346247aa0bc4e90759501603880af0162091c211907d21be01040ff93f7a7b21fda956c071280a2014423941521be01049fb88430f7207fc9ef80af048e41f40368647206a4ab41ea53df833e068c9ef541588464f8457d540580e2473c90993f721be108c9f080b103fe067c01e8f5ca7ef01041d684db09d23d740cf816ea7c301c421193e70162093c0cf93dfa15e0ac47ae521fa09218ec1fb8611243e4f7c8578661114a473c90992751eba067c0948f9f21be07ec15682b302de13fc8a5521f805a012402290df1eba13a490f53df8346184403894010162090c83e806d07ee18ec03893831006437c09493e0a77f05040239423215e0924a00538388424f729b4c70f0a0d487e201941e82ef0504a0c8176a3eb136c0b7417780e205dc8c3d425228505de038920c82833e640a08f05008605dc79a8063243e441c03a91872286107499491f5016641f4286824f215e0bb410f93691011461e90f910700ea461c31a9203243e505a8c3d21f220e461c28693df25e5461e90f910700ea3e640bb8f3500c605047828043230e41f497e880925ea4f7c058940b277d461e90f910700ea3e640bb8f3500c644e48c383e7082e437c1c7860f27064dc4175935b282a3d729c1c41721be183c20d912507ce08fc9399049114a229c02091cf240a153424f83aaa30f487c8c39106a43f3e640bb8f3500c605047828043227214549fb921f20fa01cc99480b3228608fc31d83f720920f543089382a43f145403180430c8e50148a1921f28394efe9df8f5ca83b14541ea941d07d6506e89290df0c46142aa02c64707ee50a29fbc3e71f32145479a8063280a450c31d83d5109a22a49fb91250842504e93990dea80b3cd421293f482ef050478280431f3244e40378177016602bc1f3940520fa01a4a0c91070a2a191c1ea884f101a22cc85781a51eba049c8d2540580de0504782804302ee02cc90c9147280a441c20e86cd2285501603781772432451c0a08f05008602cc1f380c11f3244e4730806b0a2a18fc1ea8847239e504c8a184232822193c86f9049046e187402083ab0506110c07d92b306d209e20bbc1411e0a3e6489c8177209250141f3941b20fa091c8a1861127be441c03585150c764e0c1ea541b87ce506c03485150c8e50a690f83d4a80b44e47cc81411e0a01bc02180b1284642bc121824f034a41f48a18f5d0c7a049ca12910707ee5012a12c6cd27f5507628a83f107a9476ea0991428fb3091c83e4177818201bc124823f049a42bc83e914300d218f48ed82ed10121b0497a88a324e6437c912812502ed050689c81411e6a1f64a0e9425284f092448f5425a83a01bc066827b15b24fa486f80490162508c19790aea8470e247fd5421808e09eaa0fc61d250647141d6541d80de03340598049008e437c13d8ad927d30ff420183eb224a4fa48a147d98fb2506e8839419883a106c9ee91428fb344e47cc87d90792145429c8acaa8271b348a347d9815a3e643ec907d282642bc124824f2092450c01c88ad0fee4f64a0bd3df220d504e18b82ed06222a523ecc0cd283105060668f99227202f40a083e728261f64a0a80ad282e41f4a0cc23f04f62a3aa0bd19f0c8e18f4883841d22855056022940b015d1f66031807500e6441c83e85150c8e1f641ea54139eba03fc0668ffb03b206e419f837f03962aa2a08c64f0c4a50369a68237043240ec10b53cd8c6208620a0c141227250347cc92f3279a441aa07c24f215d503689c85390b6a01d429b80b1099a012402290df1eba13a454d414182823d74a05c1a5123f3fec3f3c389215d1ebe1a4827c828302f47cc8063019a049c01b87e71ff606e40a0904904f6079c48080d30fa61eba0a0cf99024e44e4124804724a602cc8a5807509d6441c29c81410722145448f800ca813012421080b2a80f18c410b54058a2a4692a01d2ff0a2a48ae915884aa80301c40d180aea7ff4fd488353fd85da4dd29fdd1f7228d4fe620483f122864e3488353f789023cd29fac48122494fce90981fea7e301d420e80b2a7df01d49b953ed8902441a9f5c37b06a54fa69079106a7cf012421180b2a7cb0c5c18882ed18854f8e0ab83650b32073a9f0c2811eb94f7e20d93dd8dae44927cfc041075a07fc26d8f9ea7b71f1c909928288f3017c986447388e6158423c53d98c8e01b49ebc6c125f94f56145865523e50f9609483e4a4330a2c90c53d38e7e135c3728134a5ff01ac97f53d18db64a243938885107d4f3e2e187b1111d4f3628a8a9ca7970a9c80a47f584d2181a3edc7f50fb54f2627f83c6a78f17cc34f53c58e1e14029e1c649267d475630a80bd007603548ea83aaa78314040b753bf824e4c029dec7d7020149fe222927ea77713a42a553b9a3561cfa9dbc58d0ef14ed61a181d0a76701a48ed53b191021faa9d6c65323c14eae2c48502a7430e0c9cfc5b703bd4e6e3078660a72f) (q (ReplayFast.packedGroup 6 0x3db2136c67d04d94cd699a87c8a85f050476583e707de50bc337538987ce0fec9c49106a8cb00d404548238906478435e86bf0a1a17ec2f588232272152c26d879d0e31518e1fd92dea64f4c9ca30c02f28bf016c04451db80aa0f12241c48323b551760459327a6064c9aa26c4130a15451e30e92829cbf188c20f850a89070504765944d220e120c244c3f92271120e8a3944d220e18fc0a08ecb00c2122486f8623090641f423f92fd224a202c20f93030a1602240178f048907122486f9147289a441c0a08ecb00c2120c730807926ea397c23f9124a6eb0154a084e5f8c46107c2858f0502823b2c824803301121f1c909827b03fa07e460e861b048a452c85782b11eba397602992fa8a17013c2854489a28e5134883863f02823b2c03084831cba397c01a8089090a122423f87c70f8a473c90986c1250e1f8ca2783d520fa4dd4824861d03fa0eb41d5857d098e516e228885911054dd603c864f02823b2c0308e6128220904028934d1eba0baca2c93751f31516641d891ea8af186c0fe5455a436437aa29c1411d96102c89c541184825042a28c6232831513e32092fca89b451c241941d0d9e4492241c4831e69512ea1690dea893511c31180530786110c06a544782823b2c0168033006241247ae943184961894464c2d10431120e0a08ecb228e50c47828483005a00cc01a904921be189489c88c90f8a02341f3840b0a164492464c1411d961b04464848d20fa441ca21c0812435120e241914691931904464543b856650eaa18c1411d96451c017848389061234a219431224951160a080851d95510e0a08ecb00b6451c2469107241a0204042907d28831f14320943f8d822322a1ec07f24195076326941ca877186c0ff52638c3a498aa1cd14f0e9a452aa1bc43b0cfd50d614f830ea8674f6441c522fa45e0c6aa18c419220d507e1f3941ea8170504765940b07de013c86f54278c36509aa17c62321bd50b62029138a857145489c54278ea2452aa0ec419204948e691c914aa83701f4a085419882a0f0aa0ac753229d503e32d8236a817050476583e707ea0fbca0d540580e602d29fdc117273202c29fac03f056207fa9ebd3d70fed4fb603482ed24614fa605e919ea7bf219c2ad53bf8c5e08629c1c04107da50140ff47d9853e0de41874141828250643ec51878aba14da603c5e924051f660a080750fb2461a45fc36323351f669f7814082ef061409a414182ee41240a094270fb105068838141022604649fa8f348fb322fc0bb9049008e3c143ec821906c64e0a3ecd139220e301c8a183f70c761f640bb9049008e18c431790df22961d6c01d928910724a1c97f937f1f314e0e45f919b2272441c603914307ee1f646144c078fb2441c0bb9049028244e41268625180e0fc489281171e6a19bc324848d228d301e0bb9049049a011c31282190fb205049c18f3500de044c05a8ffb0fce3c147fd88bf06c61f648838177209244e416881a31eba072c7cc853903721454603538382ee412445f824d008e189410c83630fb205049f691250232466c614537f80e2068c05a527b849a011c0399410917f05dc8248ffb117e09243f348bf8fb2441c0bb9049008e084c10b86250c5e22fc05a832d0eb522fe0bb90490c4a450c31d91390c62437c1f5807100de3e6445f8f348fb3441c0bb9049008e050489c83e7015602a43ec90df26fe449408b8119084a3cd47829143007602f4307927b042e18bc8a59289239e4fea93dc63b21be3c1401d8ffb02ee4124023913924f60864317914b251220e441e92870fa64bfc0698f99036e06e49728f5ca4f73fec78290df02ee41241b1891f24a60b448a58f5d0a0e072c276927aa6ff441c3ec90df028202a4055849b09023cd40898f0508e6111c5aa47d988464e0c8a14177828205dc3ec8117224a4dfc21186d722854dfe89c81410fb2045c8928177022607dc13d937f220e0fc460e80a7277d4dfe037841723ee449436791468fb305dc9bf8f9900e24fa489284210fb2441c8c3842124191f6679a814127d2449408c8f05017a00e40bb842126fe3e6403880492272019ca05914326a6110c06a87cf0faa1b043ff928303f2176c9ef92fd0fb202d2a05c611115a0fdca02d21327f7229496f53e9a6fe3e6479a93e902ed4fe62de8ffaa7d301c49f4848109064fec883537f82ee3cd49bf912527d21204883807509064fea9f4c41727d94efe89293f916cd4dfe0ba8f3502ee07dc0a0913902321084782827b1ff64d647ae937f034a1f9a9bfcb6703b64c1c2da8b6f0a862db29acc0bd0072018c0dc80d3269f4ef43e7521f80c61f5c3f1937f020105de86f9139028205dc04893e921be44e490f8f5d09d24ab6020941ea43f502c0bbd21f02ee449290fd0df03ee050408c827b169e02ac049921f16cd05de86f913907fa05dc0a092ad02263fec2de934f01564d62956c49b21be07dc782827b08e6111c5b44177a1be05040bb92ad1e0a044c08c8f351ff64efc3f353e180821874a0b82b10f73210c3dc81fea77f068c89280710dae12048a19107083a093c05a52ad82ee01c4020861d028244e494187fb0ffe1f4c90b921f282e0eb41d58f5d09b6111c0cf926d224a06dc08b80d3017a3cd290fd3e9227105de0fb81410086027404d827b169d050689c8177220e4efc8248141005a) (ReplayFast.packedGroup 6 0x86410b81d5055a0d8c09f52f9890613f4468907d0c8e0504765805f24423d74018808b0f8a4a1c1ea850d0d8240d417592191e6a06c40ce523989da4d72910c26f2286120c79a81411d9613f4468907d00be0144a189219025248843e293ff0115488624184fd11a241f43238141287e3b2a137c1411d9609bc9108f5d00a24cd4168914b043218349fe5221890613f4468907d0c8e0504765805f1ff700c497c426f890613f4468907d0c8e3cd40a08ecb00be398490c94151eba00c404587c72606473c3ef88a924724d7c8a594190c1e437c02a8219042e0ab416482d904de0754910426f82823b2c01884fd1cc248940ea8125027f3fec1a9813f04de06e4782541982823b2c90c94151eba00c48c852218022031c9108218a82b3cd427e81411d964cd4094914b0c1a46449ffc035005e437c78280c124494ff631890df234b00d48c84f35890613f4468907d00f6441c32381411d9601dc7cc8f3522860fec9fe8003285646929fec1411d960fec993c64700be4bee04587c5250e51e290cc48309fa234483e8f99215e40e489c4f35890613f4468907d00f6441c03b8f99001e189410c82ad1e6a42bc908c8b305da49c279ac00f0c4a086427e807700f60cb4a3f48d180f248623d5c63d0cc113f689c87ab20fa13f486f88d102823b2c79a805b006a022498188a91f3e450c3e391cf251250e27cfc63d24e523460a08ecb289613f689c84fd1e0a3e7c8a18e5f224a514c4684f9f82823b2c20788d1a8da1eac83e81411d963cd43e286c11f3e23448a14f9f8f92481427e8f051f3e014c79a84830c92188c72f912528a612048838415078a136c90883dc89fb3e7c02987ab20fa3cd40a08ecb09fa450c31e93fd25f6452c3069139081e4c9a9fec3e727f94dee2fa937aa7fb1eac83e81411d963cd427e91430c7a5184a1f87c489fb3cd49ff8f9f2272050476584fd220e0fe43118f35017a00bc02983c3088651849c4c7c70fa2035227ec6231f3e120c3248053082a0f1427c84fd0ace48341ee807f0a6d13f67cf862300a610541e284fd28323cd40a08ecb017a00bc066805b08ea02143e387c50fa21b04a249389215d3e7e3d5907d02823b2c79a805b1eba00c47cf90af010a1f1c9fe91cf1f3250542ed86470c7a441c8a1807f22725154a2cc031080a505aa0acf3502823b2c02d87ab20fa3d740189414a7fb1f143f193fca82b1f2c04241f9856207e29c4c7ab20fa05047658f3500b64bf410f864705da441c7cc841928793e7e7ae94151f3e450a8edc63123b53e7e3d5907d02823b2c0188f350fcf016c9ca92568f5705047658f3500b61f9c8a187ab215e511c41d87511f32452c7cf8f5d285a412478783e7010e44e43e387c909d6473c902854b251214549c4542d8c360adca33514f8ff207fa7cfc7e722861eac85782451076453c2418655288a41247cf942d21bd51160289430a85b188c337841528fd3e7e3f391430f5642bca2381411d963cd402d8f9f0ffe4c0ca1680889f3f1f9c8a187ab215e1d448a5861b288e4a0a49dc61d1f3d1eae3d590491e6a1f9ca2c91428f570504765914f0fce450c79a84830caa016c7308f0f0482520486f838f006a51143e387c90fa2489ca41807d28364d34026805105d63c147ae80bd12760c6c3d5813901a5520e3f3914304823c3c0a0914f1cc22a34a3f808108325044026811ea90309047309375082a01f4a3fd139220e14e47cc851516b1453e3f391431e6a453c86f947f215e516482493ff1e1d51fe31184830caa091433793ff882a107c9ff514f82823b2c79a805b006a453c8a580850f8e473c89c84052511453e8a787e7228605043a881aea8f71b84155545982823b2c019805b010a1f1c909943b28714e2686f8415220d453e3f3945922851f9e0a08ecb1e6a120c32a914f271202343e28ffb28f64d34175921f1f3251dc3f3547d8c620154a06547ba7120504765808d0f8a4a1c040807d220e3e6431d9479a5fe44e291cc6090c6218bc91c90dea8ef01f417f934ca8eb0b443ad5389890619540a093891d95519e0ff94138ffe4c0c042533580a218bc16e8218a29f05047658f350906195402d9413220e02049c9946721be00d404487c70f8a473c90987e323c2143489c930925123d748a5914f266a049409493011f314cd630781411d9600d41d684db10024124a358f9f00963c128a7cf3502823b2ca0991070102120c32a939300b6519c86f80350112183c3e391cf27ba4784286913926123d74944914b0756110c1cc865f03e24cd42dc84bf229e3e640c281a104b6046c028862f05ba00ac06d821aa29f05040ba81af28ce437c24186552826441c040939302823b2c01a8f3500b602243e391cf2272453c944874f22954cd60a08ecb00b64cd4044547390de1472a33d41328ce441aa38c04f0781519e0409425a84a1b5c2099124a82744e431d81411d960feca3693031152504c0a08ecb07f651b498188a928ce42bc11e90490c224b7aa33c1411d963cd41fd946d260622a446e914b090244943e492050f8e1f4432f84831cc20c5c12d914f28e2136c27d84f70a9e16e4a3984bf28ea519c2b8878f047551d60a0811aa8e7118c1d8811b098151c60a08ecb28d2110c2318f05005e51be05e80d4a8db05040468ecaa8d718440fe54698c6201541e35467818a)))) (q (q (ReplayFast.packedGroup 6 0x5242a5ec0db005552ee39c8536a97318a41e2486b9052235a3e1c7c310d552de14d94a4a96b14142b58474a9670dac3d1858d0ef952c63468435295f1dcc415c82b089952b617c94aba56e1e1aa54c0ef0245529e21a844ca94b1bc4a1554a382be1412457c8af0db1527e2c7949ea94316bc3cf85d2a93f47bc0e7804b01be0524015542b86be50ac3b8549d919a474c24a548f86d2523aa4dd1630f11526625a85d0a92f16bc2e8549589a204d2a49c109051952463578788a91f163c91e548981d6072c13e827702aa5222a46c27d291709dca44c62b0431521e0ab82e2a90b0804a41877704f1520e10082e0a903133429a547f81d646daa3cc6eb05c551d607581caa8db16349ea5467886a1252a30c15f05c5515603c802aa8a7025c12d51078bda441aa25c4bd0bad512646b944790c216faa1fc0ef04f94ee632893b8a87316c48b8539386fe4e4aa19c65707b9217e42f848ea86316ac21a9426a85f0334340827ca85746cc15e54278f12217c24a5425869a09e2a11c0cd038950660b281cea82b1c243be540b905223929ffc86709dd4ff6383877ca7f316ac1e587210a82131c28e53dd8e421e1a9eac5ad0ba54e4e08592d2a61f16242e9530982160a4a96ed1a9270d21d643a88e4a527195c9c5482b9056235a920c8d510b2114291ec0eb03a148ee13b922f84ca1a7a8e0c50122d3014c92351399f8206e47a551078bf61a7a86fc051042542be113828ca0fb163c0e8504980fe0f7a7ccc05f07f2191c045929307a93c1630e81fc9d9713a401f91c1075939863128047042d247e411841d032202d2411c41d25b913f6a1d82b3245d122602d808489074fd417ec7f901190506020943b238a4a2209fc13f1e0a208c0a08ecb09064be4a1190af027e509c17e4483890613f47309219220e05042448eca827f0bf409f90490496247a7aec1d7257d3c1624184fd1cc2486488382fd027e0504765802d006600d4018802f288e412486f8f5d1e0a42bc0f78241072e0304a05907d227240e47cc914b80ee45a28a1c12d00553cd632392fc9cc30bf4336813e904b4a6c0fe482389060bf432484fd02823b2c02c805d00be01847cc907d1046441a17ec4fd0906050476582fd00b2017402f80611f3241f491e910690470a2c91d87a885fb490488391430906194c27e807b2726050476582fd1eba509473042fda482441c241865309fa01ec9c981411d963cd4782802f05fa4c0c98442fda286452c86f860f02823b2c92091071e6a3c1401784830ca613f403d939305fa412409f88a9104a198431e907d051608f43d490af05d64c2418d87c9055a4814411875aa2974904883914309fa01eca124f35a28613f403d8f35284a437a79ac2fd209201440f7839909fa01ec060802b02523e6424191430ca64e4c0a08ecb006a183c79a87c70f924c0c8e7920511524c3c8a5933722714d7609582aaa61f0bf482482dd2286120c32984fd00f64e4c330863d20fa0a2c41187a8a48313f40a08ecb248200bc78280c1006a437c1cb80311eba00b48a183fb0c760bf482481ef09064d741ea884b109e4bd440687cd275241f403c932700560bac094930f1f314d7627e81411d9649040178f0501820bf4824803521be0e5c0188f5d005a07bc9ea802b02524d729eac4fd00ee4d76a158f98a64f01e49ea5241a286050476583fb24821f143609327275241f2730ce6121bd4c9e17e9049027e08f448f52fb825a05a217ec13f09fa05040fb82fd00f2095217ec1411d96450c17e910707f6018497d8f05263700cc94d946aa5f705040fb9143027e13f424180c104aa0a2c088811527b90bf60fb813f09fa120c0a0865300f6478412d825527aa4bec17e85b503b94c2627e807b0906194c8f081411d963cd47cc924100be41f497dc19b27a949060a0808b1d953cd60a08ecb00ba022a09fc48309fa490479a81411d9604fc82488d120fa00cc02f92f9a7b60222920c13f209218448a1861b287148862d787969e6b13f424181411d960f9c90c910707f63cd48a1521980f647da79ac4830c9250ba09fc48302823b2c79a813f07ce47dc88383fb22864496324826f8c4a19ba09fc26f1eba4cd48a581411d96120c27e88d120fa017c09f91071e6a47dc89291430c1a18f402891390cc222948e7933721be18c4a3a8218a24b0504765841521be4d2c89c426f9e6a04fc88384830ca613f48f0850d02823b2c468907d00be00c413790df2272022c27492409cc344e4018930d25324c22137cf35027e441c241865309fa478428691f702823b2c468907d00be104c8929139261a1f2490293f90a9904fe79a848309fa234483e81411d96398413791430c4a48847ae8031027e486497c8f99264e0b0416982cd22964bec10b935d2472437c1cb92ab26354d760a08ecb00624d2602f9348a5f70504765803100aa4bec86f5327827e050476592211eba00c413791430c4a120c27e88d120fa086402a90df0ea2452c97dd43324714be60a08ecb24423d74018848309fa2344993907ca43304fc0a08ecb24423d74018826f22861894241864909fa234483e864703de017c730801304320b0416982cd24324bec7cc5219805204c437486070cfa4c6a09fc1411d9648847ae803104de450c312848309fa234483e805f1cc2486404587c70fbe4be40098125025e) (q (ReplayFast.packedGroup 6 0x8c4186561f853e520ab0ec34d04fd586e163827e8e6f1cb439b8606ac330d940e756178402096aa44d5f7291150b601e942c90e31d9443855d9807a576296dc42525b54a7602f929cac2b017c045556587f2559294ac3f925294e0e30e9382a8370904a0d46a980221aa2a98c62d2a6157ee2ca95faa31716848c555cb8c36572aa79c37d29e5584e2669514a9a7127ca69555f8062557aa43c365290d520e1b1948288f3103c23c41f9807a07e2931c03924c5505e01f9416ac23019497e425f83d6097a9eec37727b9579e1b395e6abc70d84af155d780ea575a79ac06d1e69530e2bf94c2a66f101499b5239807e48e291ec369247950662ca9418a9431634a5044698c5611a2095c2cb02554f2631693c8a80f0154a0355238b36548a730c24d1cc14d4e211935287c702041f1501d80aa4072b07c3810d6e08ac8d7560d8aee582e25685c4ac1316c42e956078e3e230c13b5605839e074406091e8ac07058c0e9547986c2161c3f69165038251e44625601844e4b329eec5a927b957fe2d7837d0f2d54c61df85992a6157f62d285c2abf70594afcc70f0a09527e1b4949eabef03aca7755f581da546aaf9c5a10af6170a6a7cd4f0ae153062db83830f360c9c0c494c12561003605e8037001957c62e195efa4121e1a8c5c53f231542be1bc90aeabdb16dc1c18796abd715742b294a38e1e528aaf4c18906f60c2aaf3c7090ef55156147829301825152a12c363284a0b82af2c36306560804a129482abc7161c0e155e18b3207423bfc69d0efd4d563979354a5630e0c9584469809a09d410d445988b211a42b855df806a183c8c855dd866a0ccc44155398b4e131ca9c851eabb700cc3089190abb313ac15b8144825704aca3d53a980be4ea2aebc41b2b3924ee8e7921312754f2602993c8abab108c9c655d3808218741d655d180e204a40cf819cab9f19d4ae6c6530d71572e15b81feab93003c90155c78b721e92ae2c3b10861570e35c8731286557061768224ab7f118434f55b98c3a56e23dcc61d00821ee2adec0ef0d3d56e602095b88f7348e415b87b8a28f01048a355bb8482568a953c01f254d56e61d591c5250555be20f956ea5374a6c9fa44838c3a120a9fac61d27e956de549813d151556d642195b38f9a0232ad8c60f075556be209956eab5b104cad551dfa3be1dcaad5c4610e3d568e02695a2ab531cf418a5385809604723dbc7b72709569e0c881aaab4b067c05755a38c5609d410b55a18e120b9aacfc6510d794a761768489253a087aacec119008602caacdc61d00824be2accc07b085d565e2c383610ee5503e040940eab2b0bcc659400d801a0512ac9c653267d564638f958f88c209f2ac6c7310a6540e61fc90389f3314547cc558b80821874ac58f04aacf18a402484212acd562e8e283aaab13105c90c55878f3a1df2ac2c2b318310ea694c83a8ab071bec3be55818df61ba2abfc2770d4955f602f9395289d55ee1c5925d22b549f693e80d4aaf345b4a27554780a2551a94ac061252a40baabbc6490d71248e491853f1239023e314808eaaeb014c972408f88c2023aab9c06107a955c633a92a0aadf18a4ab3556d8be61a8aab5c6390cc155a61068276aacf11841e1556580c2022aab1c51314b555861778c3485fb0bf4805555f80ba0212aaed3030119475622591d4aab7193c11b489f8b260d9c44f522b8a2648ac997547d8cb60204a3e5559873a0e6429a55578c52189c28055558b6a1ce40cd853690630dcc17a838b103a20c2aa9c76d0cf615c2aa8c1f303e20a32aa7c595019203042b8834503a14da60b39368aa9b46dc0259504aa97078c5455549832a0664015554785ba5482aa2c2670525550e1cb839b08dd534e2bb94d28e071c0c3898606aa830dec2da819b03b954fe21884290c9a4782a9ec37b03120762a9dc5b50316076aa9cc4912a6f1efc43955358b6a062c0ee553386f6065c0ec55318c5a39741e2952f81e6074aa96c56b0ace14daa95d0c91d6a0fbc874552988020ffc7645527a19e3a8420690dc90d71d8c43555258cee1102a91c36d0ef9538e2cd94e2aa0b166ca82551f865e547aa49c15705c946ce1a1833f0452524a15fd1b3057d5486317821aaa13166ca84551f84520942a8ec4b902410a5639885b30f2d0a4614a83490521546e0ac9364a9df0d94a775519898e2202a8bc227062121ae4358772a9e71cf4a79551582b2140aa2dc57d28b5544e113951184720a3aa87c18f035d54362d787a107021e62a85c58f22fd54260ab9504aa0f03b48db550586da073aa81c8e10f0d540607681cc9023206440842358cb208d2a7fc0cd039553f637882bca9f7135409a54f9a9c2175c2c584bca9ef011405954f580f208ca279c4f311a553ce0c8830ea9e316bc2e954ef82ae072aa76c62b042d51e609b9478a9d7160c3b952b7a56e1e2a10ac62b042953a63998796a9cf16249ea54e586ee5242a71c36d23a153862d787a10ba5537e1b69156a9bb1d2429c54db8c5e1d6aa6cc86129af129c2df54d5826e13c2a69c43508a153463d19414a99b533446654cf826e5292279c86709e553368b19490a99708bc96654c986ea1e1aa48c5ab2921531e4728861298b127c2df54c386be1bc43b8548986d203ac0e5814902aa024405392ab291152f607394bca983234418854bfa2c6) (ReplayFast.packedGroup 6 0x5e449aa579587f2191c8cb579387ce1302bc8c5970d2e1c143bc56c186fa5b02bc7c64d0c0d5e361a0830eaf171c1c3bc562d8f3a58b2b89c37b2e2549a603692691e695e263368258af0b5e1485757878dd6459abc2c34d2c015dde1b09776af07134426782aaaf030d4c136c28704d94ae61bb872125724f72a60c73329815b96a9e81892dca57a2bbfc2a506a55df63128218a02b1bf480a540f8e72064499d940f0a715deebb2827aaef35cec2b59260aeef1fb48b29183056a2312a7ec13d29f95dd638586fd2c795dce02381acaee30adc462576f8e161d7abb6c35d0b0204f40e054a58b0e04f4a52576b905e5da61b9838a91b70d842c387ed22ca578c46d8772aecf192c39f576580aa4f32bb1c06f022146ee8dd82bcaec3004c00d80aeaebf1c2c30347758b0e0d843ba95e2aebb09f413c804d277d5d6e20d8534aeb3008c00a80f8a82b0e741cb85008df30d9ca0a46f58e12165cba945dd8df2177437a575786ea5242b1ec6b52c795d56007816aaea70d9cb8b8780ae6749b4b99575185c60144170574f808a0942ba6c3670e2a164c3c0574b877a059c8f157498b2211dc2b58508ae8f1abc5414ff98d5e3fe2ba2d733008e0b7aba1c56503c15d062408f1eae7f099c0709296ae7b1334b9dc3b123c5532e0cb94caae73189c350421184220b92b9bc07d0521051e0a38788ae6b07cc0f8828eae670b7cb8e82168f171c843c553398eda4ce2b98c4cd0b220ec4280572f8be61a82b96c197032600aab95d72500fa0a32b94c59122cd59663b59658ae4f012c02682e4ae4b0a4c14686552699561e1b387092b0d488e2c89222ae470e0cb455721801e0442136c0c704d959962cd94e32e0e19d43f4552f8b320d94a97488bac560d942cc93e311161aa4b329618ae3f07bc0fa82e0ad9f0decb674a4b9496293c01541658e1e16540b254e986fa53a2b8ec2df0c5e0b8ab8dc37b06195c6603f819ca7d70a7c9f5416582ca459ab8bc2e10c56277ab5ac15b2d6947ce32791f2a303460446256cd853e5b32b8ac59108dd5c4e2da819b03c11dd63f98774adcb5b9418757118ada158c281570f901e0e2ab86c26104f1509e2d59426ae1701bc039828cae130634a6557078ece57b43f485b70ca25adab82c27503a55bce1b182c12de55b461b1820d2da15c0e2fb85fd0d711c4e1b187130d321deab80c56701be032ab7fc36123055bf6269872b0dfe59cab23d6470d715bee3f487492c855be63579000ac8f1db433a9646adef0fb475156f58742431ab71c0cd2dc51dd646c8774ade709c41a956f183ba01dc0ef56ef86c6058407881caaddb2334b75d16327b95ba62b281dcadcf010c05856e58cb201e411b42c7858e0d4ab71c7c12bc55b8614f873306195b7e26c9552adbb01c40ce56db841e5092b42c5b72d095b66039934cadaf0f9c33056d5808a0b92b35c3812cd55b4e273908eada303c413b56cf8e725b360cd830ead97160c2248772846b08d43d4823300fa14e2b10c29f2d3a40ec3b59620a96b1644a5a56c9ad8a0672b63d2a30ded40de2db8383206d5b16150812905bd5b0e1ad8770ad831cf43cd5621853e40ec1bc876d2c415afe0c581aaad7b1c3c0af82e4ad77194439f566b8d6e1ad4b3556b98e1a082417256b7a31a05cab5ac20705c95ace1c086b7051e1964b2156b1870216dc8c686072cf61adc14b56af8d561c6cb2156ad8abe14d2b55c06f00ee06a2b54c66d0ebd051eb1c88e68287051c0018142ad4f10d41e59538ad4b157c2b58476a4cf0dfc93356a382be0a84b4c56a183ea59ba8bec36306fe53bc8be80df01e215742b188872d2200aab4fd1a72bc550be1a6942ead031db4b40569d86c6083c38682e087c3061c1f0569b80de02cab34c0f72cd158c61c19630ad330604a4a5697836206ac03880b2ad2b133497556938b0e1dcab48c2a123095a362c383612d1a0702b3dc10f2cf55a3e106815b05c954be0b0952ead1b469c462568b83be0304b295689841e09fab43c5b722e15a161a981df018e594ab41c14f02c200aa9cfc19d03b940de81b8079273d4d8e2f49362ad0309941a9567f869a0d0c3fa567d869a0d0c170567b821a00aab3cc14b005559de2178461085959d60ee918f033959ce15186e88f6f1edc91c49df85c20b8c028821693b7276c4ef8606ace30a8c37f924ea4931cc4924566f854200aab36c70d0ead59ae1b19185233a0a8c30356298b220ec4b148500acd316640e956678452043c14854198b320d94a0c888b039e221c3549665829e00aab30c28f2cc20a4ab31c04f0861597e0e7965f03a11fd68ce87f506a5598603c934cacbf012c07d565d83a2073c02592c6acb74a9c3038025022159661518352ac3b5874173565786a646741328606ac8f0d8cb23565383ba077c03b8110ab334af4b299598acab169c24a565380de4af2b28c04f078d593e010819cac9b119c25f535188624d44213564b80e608cab24d5ed2b3e1fa2b23c2792c8b0b041a956438b6e0e0c3cd5641a2ca58fe1ad94eaac7b1adc30356058b2a5812a1bc265286d58ee1b99194ac7320d41c55637918a04dc3758506ac6b45b4918563386d203dc13e563181fe4e7ab17c6b5286d58b639995ecac570d94a0c56298ad611baa75c68d29d5589e0af8506ac4b082412d56238762141ab10c6070e6e))) (q (ReplayFast.packedGroup 6 0x448c27390caa27744ec8a658c7a42e0ebaaf7c5a52bdd63162c88500b18712bc58b51bf89ce46fabaac01b2ea96306077827aa38b47141d7513ba276139c87058bfa5461772c5ed02d07d6408ab0ec36304025872c5dc011001e028cbe3539daaae1a7c3b6939cb17316941ad83750b8a2234447889922c6459441a94c90ee20e2c38d86eb062e1d6aa30c29f063e5182c5bc37f0b6e4e840ee81812cf561fe3849890b0f715ecc3d987f0aea2acc38385df154d5e5e3ce978b2f2e57b2c5ac64d07b962ceaa08aacb163198c21347118d2e1c443c044f3a9861bc4279570586ba0702b79d6f30ac65c12b70c3212dc15aa619796a8aa2b1654a8a5565806655923bdc36b0ef55ad619496b4ad330534b4c562f84d258bab9ac5892c11572e01e95ca89af0aa426b480380da200aa2ad73528a95c3e03193bc90d70d6c435548586c652129f2c17527c90f9603b83e4a6b70e3c9ad51df8af2477ab6dc3652d065a84173549b86b25c3a310c6212db54f162d2949b0b85450e387941526d24f148a18506b15f2e9c2a18bb8b15b0dd41b98cb6b15761a4c1f98a99d360ffc75c58a79cba0b7ac52c1911091628ec508a3b0a7e28e2b5ec32d2d7962862a1854514b55c3eb8781c282ef052c0bb589f8c5a0f1ac4ec07d0cb9626e3f695e3019a0d8c13e834d28f1626644785c4b12f196c303565188da5942c32d865152d619ec338a96b12b22ac2995893b126312c29f8c4cb12715142a18c5cb05f60bc1e0570586c60b44b82586bb0d23a6cc358eb8b1230d9c3c05823b0462392af7d5ef0b89526ea4d888cb11f0d1c19f82e0b11b055c0d8588b8042004c07d5889825a05aac37c1ef30dd621e2cd8780b10b0dd44385883ae4e4acac40c5790aee3162063c0c706a561fe2bc857b15713bde7aa81b91ded61f62258a34a6d713449b5587b8af615dc5585879880e431ac3bc275292561d6b4181ceb0e70334c38c359038561a6c3490d107de43c2c37c1f304f161b6c348e9b30d70fb4752586987f6101c85c58678a8a2a6ac32c543153905de26a8176b0c715dc2ba8b1eb0c31c7c1df87ad0c5a0b92c2fc6210c4a0b82c2cd859078152ae1bb94ab05f5302e2bd85770aea302ac17c055305d61762bb85751489616e1b387030f0157c62d295f0b0b30d940b0804f0395615e19681b0b0ab0d94b5082e305c207bcb41584183de6102c29c3c3002a181ac28c0e900554dae150936a82ef0a840bb584f8e2e0b82c26c5790aee2c8ac25c1e3155d2a960f18aa4b093590c1c1984790f60772b2bc3632cad30462bc857b0aea3042c22c3470269610e0558120acf3012cb3c584183e20942c1fd0e7221e0fec759583d8c520efab28c6292ca160ee0229679016960e618b838ab06f00d4abe473b86fa1cecbe04c8d8896323296cc1a503464b62c1ac075008e02cab22c0472d350b361669644b06716842e155c180d25702c18c19f03b960be1b1804f00a65872c16c34d06860b9ac15c317035d60a62fa84d8b04f062c29a582586ca59be8ce966f06a5608e43085c4abc303b4af042f786e60bda688c5790aee15d468858218abe04d2c0fc373161960762d0851cac9f0064b27581b8b2a48f2bafc6fd2ebd60660538120af17164cbc55817b01a0782be3d1e703615a4e1b087ed22ca578cb4980cd2f8d605630f86270ead584e2ca9612a53700d494d58138b2a0742c08c325044e08e4857580f8c5e1c62c06c30706a5602e622831918795ae619596b8b0131654281566587061da41b6919d2cc96006078815503950c1e1839800ae430044b90580783460772c02c047015d1dee34c87050ef5600e21684c0af2f1a44bcb5801825e1b9637282aaafff0cbc0d757fdaa0a0524bf4953caff708ccb25807d034d5fe62c98500afef189c38c57ed8b320554bf657f58e1e5182bf9c18f00de06bab34c3692cd1580e2ca836901e2580a0bfc37702fd5fc606691b6a3770a6c8dd42bd86ae0af2bf7c05104ed5fb607981ccafd70a94b0057e9aa9a59eabf3c189035522860f488a104415f968b19756afc70d6c3b957e18e56134c29948cf8cae233ab00c3252c015f7ea82954d02dd5f768b294ea8d7746d433a86baafb732743468c928eff0dac3bf57d9840603d2ac1c36b2b055f5e1b58352afab4e3c2b597c8afa70324be45771826215c28c1d77123055f262c884772f9211d2be8c62b0d3d46ee1ae91bb2ed95c1e1c18769233a5c1c8e857cf8042006c08857cd877a015abe5c73126291e6e399879aaf930ec426057078d265c1abe3c68104f55f16102869b04f503d607a8276af871b9c26a82aaaebb0dac34e975d0bbd5f06153830caf7f089c1bc91ae828f0dd40a346e9883602c226bc4d70dd14ade1bb92b705f520c614d8830af7b140c282870b07855eeebd28788af7313047f357b786fe17e42ff86b92e6920c618c8830af6b0aa41a957b38bf217fc35c57b1804203e2ae2c6ab0f091e2e33695c482ff16a43c5417b82fe001c0bd57af8e0e177abc3d183118a04dcbc357ad86be53aa8d3d76d234e530abd5c5b526295ea6336920caf4b0d84bd257a78406028412d57a591be239cb1cd7772c714ff62c993fcaf471abc66d51bb827a46eabd0c20301ea09eabcfc04301f11aee2f486baaf3b0a941875269872249a2bcdc0ad03595e66192830caf2f) (q (ReplayFast.packedGroup 6 0x3a8278fc3891fe53ba677490d907d24462774c3c907e2413274ad8bd208d26b64d6831913512e26aea902c88b7412c325845b07ce19bc22d83e7211e1d2c3a18747216a42b48258b8900a601540248f4720323a54ae583f90ffe4274981887b2abe3de25c4c3e7078a0f0c5c48e9508160fe4851909d289a507443d8ee91e3e3de4017805b017a0214b8787c4971357541268247213a406482b83f10c8e428cab38e5f08a642c4774900b0fee1b04b088f1f022e5cd4be4445ba11e1d2c3a18747216a412c325845b1d2a01249a984232baa0f1484e8b891ef201c4956824d048e406482b861b271202c4ad981292e823ba40fe87f70d824a1c81a92a505d61434b6e5741abaa427472f81132e82428aad9c591216a3d1c9c791672b9613440ce87f705d61b0481a5389a032029c0cf96bd1e8e0adc57d52ad884619ba5c4c7470e96423c22d8e952baa427482590ad0e8642d421198c90c9619bc12390570c8e500a455c06f0161116e3a3874b11563de402e8b891dd200bc04387470e9642b44558f7908b6427428a908f0e8642d482587c50f924a1c90292a525fe152c82b863f319242cc20f866d21462344ba04b898e8e1d2c22d909d211e397c85197410e8e1d2c84790ad11563de422d909d0e8642d48258b89319256cc9564b898e8e1d2c8478e5f214642b44558f7908b6427428a866d1712415c46886cf21652e269ab92a488b71d1c3a5908f0e86020c4558f79082a2e24a28844300ba412c22d90a3289a50747748f1f005e02f49c4808688b71d1c32587430e96412c84788ab082a020c5c49451093663941e28e0931d6116cc7692beb1d7423c82584150e8e1d0c3a5808311562e241e2864b28a2639427c85911c1263ac22c98ed8a560f72c75d04b0c9611d4a19920d08761cac95358e581062e241e2859131bb459c1ee4b89a16a014c02a82e5035a3d1c80c82b71711632626d84eb078a014c7a348aba11e1d2c3a388ab213a105443d48aba11e0e5c3a587430e8e42d4856904b1156136c2758f4700a60f1420f866d3192428c8568fbb0bae16f40418123159963268518129215a3eec2eb85bd09023c7c03b80c1138200aa455c8ab2b6756cc43f48ab8e8e1d2c03088ab3192415a455d08f0e961d0c3a390b5115619b412090190c3600cc4128ee91cbe230c85186d521616326847874b0e8e42b4c6493d90f89632603098c91f7563360198088b193153c2de90a31cbe3ba4b69c02f010d4ab628a854aa11f1d1c3a5908f215a1d0c85a92ad1d2a4cdc42187cd006a6324b0a9057010e018402e909d1ef221ec33688aaa75f4ebc29152ad8e961d1c85692ad21465b4c2de8fbaa54b191c95256d38e8e1d0c3a590ad216a423cc6496d31dd200ec8df56d38e8e1d2c95690a331921d0c84790ad2da642c485a98cd203201047dd85bd237d633612695a2ada71d1c3a592ad0daa428a956d04b0c96109433798c90e8e1d0c3a590ad2da6423c12692ad203163263a58747211e42b432583e7319162fe84e83eb211d438684883eb210d413686783eb21dd412e311861f0c4a1d2c3a18747317e2084909904d2162412c87098e52299413632587470e861d2c30486690c4a188cc6898cd317e208490998eb0bd64134c6e9022b1d762f4c6e83eb00824274a1d910cb1bb423c87298c7856607eac5fd8cd31a2188c30f874731ba62fc87083eb221162fec6e98cd238a634433586230c4a18243a587430c961d1cc5e98eb07d6010484e910d287662fc27387ff0d1a631ac75d0c5211e439415981fb0fee1b0418d82eb1e6a5b6482f58e9a11e43948118f8131d2417a826d1472b861b2482658e985da0acc18d53ed8dee178c9f658dd8c964714334938ab19b4714c6e98cd0e8e43eac66c7470c961d0c3a586250c4619ac8e290d9319a1fdc360913f215a411c02084fd05d65b6479a907ab19b1d1c3128623319a4362c73d03f214e44dcc72c041287563368a39046a38b188c3a391c521b21d1c8e28ec30e8e1d2c33498d1238a42b433586250e8600d41f79047227e13f417598cca38b634433586230c3e189433486090e961d0c3a391c531ca639c7688e891d2a62fe02084e7056662fca1d58e78e8e1d0c3a586090cd21894311866b31a2187c8e28ea131cb0fe4202902321ca423c01982b303fe13f43fb87fd05d61b0445b86f30bc6431443d937120be4fb47c052a3a54607fa8e2d1c51d9a101487051c5a38a0fe4202908f218a4394811887b00663e0427e82eb05da4dc482f51c58d1a3a247688ea109ce451c02091c4b1c70f2c75258e18566435ac6fd093210a101474858dd8cd24e32c6dc075241d6346c68866b0cd21d1c628877b18396346335861f0c4a19a43a5874331a230dcc6d87470e9619a4312861f0c4619ac61f8319211e42c480c868d2b71636e334866b0e66314c334866b0e7231343a1874b0cd2189430f86230cd6634438d8c3706b616a4a6488df22ca530ca758c4b18921644280856522e22d4ac6cd3930d79635eb6990acb1ab1fb4447915ab1a714fcaf958d1a84a3072c67c58b29c1633687d887b26e23e54176907ab197162c2e956d3ada642d2c64c3eb080a6322c11d8232991632674a938b213940462c485009d1f40441f590129d0b3a3c1f58e909d073a0c1f58e84a24715ac2b085008b9f15942e750cba222) (ReplayFast.packedGroup 6 0x12c4a344d418c8e584469fd16d228d2e260398243016522d69eb9146916722cc1f683f71dd922ce77584031de12086b279652903f12b434691de9037183c1f692de8ff3139c30c86f68fc3144c32187268bcb01149c245e38ed259aa2f0d8d1215914ae1b3858d29a10ebe3f6916510c247644624385a80614542f1854b0dee22d443c400b86c64614b4086bc800f01c40229030800b116c3a390b10016001412383891f5d00163a38005000e097e7a3904d1d61001e3a3874308b60f9c002800b1e8e3de412f941d000e0f9c01a8405203244fc83d84891e1e1f1c82392132875097e872905f1d424314787941d20463c9c01984890ff250ea005c74708b6001400583891f95002e3a3874308b642c4002874b0016097c1f3840507d60e1443d8ee91d624434126861909ce3a5402082b328761fdc3fe87ff0d8222dc90b86f7075e178c22196111e5a045c25e43858e8e1d0c22d90b1000a1d2c005825f080a14ac1c2824d000d14ae3a3874308b642c4002874b0016097c1f58405221a44acc6d8ed0870b1d1c3a1845b216200143a5800b04be0fac27383851d2a3e24159852e870b1d1c3a1845b216200143a5800b04be139c30c8405070a0104159943b0a5e1fdc3fe8f910d8222dca0e86f71e12178cb0843858e8e0f9c325938b1d11097e10e83e721b244fc88c825f1e8e3b0c87d887b283a415c80c425f849a411c020943b0fee1b0412f887b21f6191cb088f31022e12f426081d73195097e17d8f9480170f9c24d8f791dd20934123882310f61434005825f21b244fc8238f9500820bee176806928761fdc360821e84bf0ff4872902331d23e0440f82ed00d21f8c9a384fc8017417c1fe907a800b42c43a3800500160bec12f907a85f70bec1f88385213a091c8354385abaa102ca218e8c85f741c412fc24728864272005c00508b61d1c00583891fcd002e3a3845b1e3e1d1c005845b07e20e247ec400b8e8e1d0c002800b0bca097c1f3887b070a116c825864b0a56411c0f791db0e3e136c29782b505f63d6a295c7470e86001400585e504be0f9c43d838508b6412c325852b081600240f791db0e3e136c29782b51eae0bee1ee839705f514ae00595d50e8e1d0c00285e504be0f9c43d8385072e116c825864b1d1207bc8ed871f09b614bc15a8e7507ba0bee395852b05f6181a297c2ed0636207c29786c10bc1179689f912b08165754768425f88b61d1c00283e710f60e14176904b0566186c12f83c509b60c6c297c821103e22d436093ec870b3e447ca840b2baa39da17dc43b257d097e01684fc801700141cb83e708b6412c3a587430c961d1c1a2876b0eda39347368e410c0e102c1f881ef03e25c7c6a18e311bbe37d4411887b05661ce46d082ed13f900161cb83e72096192c72f8005283a002c1a583450ed60d443b695c30c0e614c0f781f108c209fc14b89ca80170f9c002800b000a0f9c32595c88017002c82587430c960f141e1845f08a64afcc6e400b8a5650ca002ce5f2162116c82587430e8e0014005824d04be3c1c77a8edb1dc20acc30d93f703f5097e82583e7001601241e293530886397cab390b1049a09ec3a3874308b6001412f9083201e41fc159803920161fec3e9946f1e3201bc08b80b12d7a2b5212fc00b2162093422d874704be00e41c48fa484bf002cab387470e86116c12f82fb221a45349fb900a85f750ec3fb86c107123cd47ec425fa0960f9c02483c526a6117c2218e5f2ace42c4126827b08b61d0c3a38b89209e411c323814504be3c4c7b7806f022e02c4b5e819f1e8607347d282b503722f4a005c7470e86412c22d90b1000a397c17d85e500be1f84017939505f61d1c72f87e10e86412c22d90b1000a179402f838500160bac10f4385805e179402f90b507ce476c81694132875002e17d87471cbe1f8401787432096116c85880050bca0e14229844300be192c00580850f8e1f44a37852f07f222cc7268f951eba3cc2297c05f1c62428c95f879123561cfc2978f89100f0bb410f400b89b61d1c3a190b508b6201c02f802f010a0ad400587c6900f3d6c1fc8f528fc33c041fc8ef4870b42d41f383c30e3e00b4816943b0ffe4c0c1c245e5a0f60fe48354385805a017c04242fb8e8e001c22d4145ac2251bc3e98806801700dc3e887df028a002c06a429da4e240d212fc51511660bb440492f502f5001e1c48e80800b397c1f382471e1e40b485a800700a60f0cab7844304be00cca1d87fb0ffe1f4c981800500c20212002c0331dea0014042425f9ce23b3480580390ff613f43e982eb28de39cc99386c91d9d001e7b0829d000e39d473880372b96097c27e40078066001ca1d429d9d8643ec7ad80612859097e1b987fd116e1f843fb861b043a1c6c0038d3f1a8239d41c284eb2bb21bdc0058127053a179417d881b04be0cf2003c7ff26061ff43f095651ea65764003942ca16b44fc76883f9221942c61f3904b215b192c33750a3a0d655f4885509da13a428c87d83f52231428e1fc840b21dd42767618eb707e23ac2816ce89208e0fe48164ee99dd243bc86283fd21f53d8615882b31ec1423e2758c3aa0af101401a907b253a3e52826d0c5080a43ea80ccf31080a3c9a7bccf791d423b0c1fe8eb69ef33de42058405219d3de686c840122313d1e7a38ec307de43627a3c3eb07f2))))) (q (q (q (ReplayFast.packedGroup 6 0x18c43b6876705a6080472d8d5508da1a9a73ad3a904152306168901c8d871db41a8834b0ed2194c90c828d0d85082e426824b1bd6086c69a832b0416365c4608e751c26407478490191c4d39d68518d3491830cac125821b1a6a017c3b6876b03de2304709803501121f1c3e291cf0d82513c7288e751c4e0e6432986070c1218bc9a08e5309ce390a73acf991c85230680e8f091c4e230483f8e5484172134195832f049637ac10d8d351ff6384c01a8e75214658541cc821b1a6a017c3b6876b03de1f1c3e291cf0d82513c72886530c0e3cb4304820b1afe4d0409491f4a14710147214e759a6a384c6f58e271cea191c01a9196a10739548178e429ff740747fd907f8e92395a7fdcdeb1e12389c72a8ffb1aa200bc94a8e429ff73c247138f130c6a18c402a839700be07bc7fd850b08c6390c1f3946909b648aa7fdc05f1c6a0fd42408d6700ee030401581291ff635fa784cf130ca6394483f8d5104ea3c2283fcf130ca639441a88345019a09f4ad690718d9e38d2426c21b109a0962826ce27011240661fc8e42909b19940f7862520be4064826821b0eda1dac7898607109a382c01a8f5d20e21d1c71850719bca38bc9a2903190164c0cb0a484d909a0fbc1a8834b0cda415c14789e8909b213470d87471c3921366f19345101621348178e10a03340c410d81ef1a6a18943328f131a52417c3b6876b2032181a827cd3d0e8e350a80cc76d0ed241c48279018a0e30e7c7ae505f8eda1dac1cc978ea09b41346fb8f13206219946ff504d8436096410d8d27209a37e41f7835106961da40f7862520be199c324828f1c0641ae3578cc2a0bf1db41a8876b06961da43039057051e380c35789faa0af1da4b81504f86a20d2c355828f0cda27a2826c76d0ed607bc1cc90311bfe1894bc750318436197c12c502d8eda1da4ae650239c4a384472386531e25406635c8d38a01f101ca324f959c860fec6994d9f8e42381c6f982ed1b3d3d767ae8d331c4a0fbc7084f5d9eba34a41fc8e0a9ebb0fac2028d2a8443088470883ff1c653d6e6fe83f71bf11f5e6f08e031eb6513a110c4030812383210dcda5043608841f38f5d10f60e643eb8249049a1db43b581ef0eb618bc30386531e02100c7c4421b9eba1f5c789865304363e263668e4684370d447ae8f130ca608841f380470c6214ec124887b0fae09341a284091f02559c285827d04353e063668e3a843748d410d4f5d849208847ae87d69ef31cd42994f6f9ede0fcc1ff8e0a9edf387c1f68e0c9ec315a41a58ee09ebb3d5c7ae8f199e3237e27aec3f707e61b4c7444f579eae0fb41fb8e109eaf38942018e0a9e4f37f41c48db29e330e246d54f078d9a39a2770c11703bd1f5e12682491e3d088612687d71dc208847134ee18fae093479386c1047e3cd46f54221849a08fc12487d707323c9c3608dff1bd63b846cb876d0ade15a42b181ef1e0e394432082211e320bbc4678e549e3339443158f098d92393a783d24b1ead3b8603488069d1b106c81247d78fae36962b4834b03b91f5e11f82491d1a22948e787d70c6a18f47848ee08faf3c9c3608da525fa369411f8f27250e1f5c6f28f531e0e1db43b491b09e0f37cc9978de88faf08fc1248da51e4e3a344539205114a473c3eb804706960d3c0f78f07061a3c242f48f191ae63d746f184170a76136c824850d0a9637a27aec2811bd13c661cc80712ba2067caa483d7017602c408181011ab93c2611f8399008e1db43b585630ada07bc78986071bc618bc1048df124723c646b94f0787321db42b785690ac607bc32b887b119e3c4c6f4841b0c5618bc6f18de71bda3c246f84da59e0e492c11f82491b493c1e11f82491e0e36967ad83891b5601b46d24f5b9bf201b46f04f479bce01b470f4f07847e09240238f071e8e3d0a7a9c6cd1bdd3d1e1a58f471ea63b427abc249073209343b6876b03de194ca6d86069ea70d2c7a38f530dae37ea7a9c2ef0dae38fa7a3c071022e106c058953520913d0e2b4834b03bd3c1e1a7834b047e0924186800106a23d0c1468f069e870e641a7834b047e09241868f271d1a22948e786c10eda0d443b581ef04423d0c147865324325624303841b1bc618ac6f3927f1bd93d0e6568de90ad2158c056841b1bce36942e885bd17313cb63b6876b03de3c4c3038e130c5e48e47294f27849a08fc12488a31d1a3c7e6ff83891b693c660cf812927813c4e3b6876b03de0e5c31886069e13184c2738445074d228633888a09e0f32b40568b769d1b011c3b6876b03de3a341cc8e950c62181c32986d30d9a1b5c72c95af1c753a561cc876d0ed607bc74a86070c6a194c9cd8f018d9a385a77ac6cd1cb13a56315862f1d2a18f476dc6d31bd93a56369935f1cb53a3674a8e8d1dea3b6c7808e0b1f3e3892780c81b0eda1da435c86511c364c8c7084ef59bf2206c6fb4ee18c7618f46f24edb9bca206c6f14e8d8eda1dac0f783970c62181c3288e8d0da637b4ab38ed18dae379a746ced11d1a1b4c36b8edb264638a4ab38e1e9db704fcab38e3e9d1b381cab5860b0dae3a32768c6d30dae3a2274ace951d871b347154e958d9a1b4c72c881b1c2e559c36b8e3a9d1b3804ab38dfa9d133914ab38e329cef39dc3668d689cef1b0492b8def091a379273ace271c260fbc69a4e738c1e183470c4e71a3b6) (q (ReplayFast.packedGroup 6 0x34cc29984e70a26341c52d8d698cc6181a6b0cd29001a082c99a8d1f1a661d0c69e85131d95357e3b687670d3d1b2e105826e801b357c6b48f130c96193c1059765055a0f9c8ed800d0d9615a41a5834f0ada3584a22815f061a14cc6b58d9b1a7a0fe47254d9b9b3634cc6938d250a260bbc5cb4d9b87f237f48ba8de89ad734ac7178de522ea37e26b4c00d0d963d726b2c20b0ade158c23895a308dd35862b1856d2bf1357e6af800d0d9634d471383f91f29357e365800d1a9e35766958d5987ee34ca6a7c3fb1ced0bc6aa58a9e8427046413e41e988fe35a2006c34b001a01bc2b4807103c104961a5834f062a04946cd848d1ab104960f48d5d1abe04946b541e983d237846f9851b05e232ca0f4c48d1c06399c092c51b27c9003602386cb041600341f380b3072e3d847fd400d87ce082c02380b306a215bc006907f2b3a045c065400d8416011c1f380b501661b2c1a8856f068a15a41a58563069e15b40f7802b024a41fcace811704260ab4c1d81350346060cba2972504fa5fecab3800d1c4a353c7088d651bd200ec841400d9ac237946a68d631c1635e40f48065071e13a40064d6187d6352c6b08de31aee00dc841c0bd03d249a283fc3e70416011c05a86cb0ac615b47fd97652946476a811ce251c860fcc7444ffb9ff6408c71283e91c65408e1fe83eb1c3d3fee7058e0d07e23842365c3e720461b2c105804700ea02d4c1a839906a215bc0f78ffb2bae045c065802b042605dc979421384160d441a28213043218ac13e4ffb87ce3fec81186cb20e208841f38ffb20461b2c8388f130ca61b5c7c05071841660d410d8351068a384ca038f130e3e194c0778e5104fa559c838504d837236d2811cffb0436408c7098f098436082c7849406a0473fec207904d20463c4a826d02d1e011b2e7fd8d291e26194c69c83e7043634d43658d2d0416501c3188351068a56b4807c50b04f93fee7fd900f080607bc3b5876d0732181c811c6531f11403e7fd8403080e0f9c60380751a653fee10d83e7214634d403a8c070416086c8518d3507ce01d40239835073207bc79682191bd613fc71a884d87fa390a27fc1e9055a0e3c1a8856f022e04646b38d5101960194015983b024a35fc00684e91c85086e0f7862520bd082e105884d07ce4c5c42684ff0416090410d8d2b1c4e39de2078e24909b082c12084ff1cee389c4268ec29ea701748074e778416090473b81ef1e5a18ac3178f530cb63fea80cc6d31c6d3fee3b687691ff61b4c36686b91cb13fee01a8e531c8656d49444f539ea613fc105824103de382c7098f2d0c561b4c70a4f5389fe082c120876d0ed607bc1cb863125423cb471586cd1c4d3cb63b6876b0732625a73bc4ff0416090410d876d0ed607bc69a8d2b0732196c73b86069db715e4c5c44ff843613fc10582411a6a1db43b486cd249a34e273bc62b0da634da27fc20b048213fc80c935709fe082c1208e771e2619648414e778792018427f820b0482384c01a8e770f8a4a1c3e391cf1c864cdc8178e531da339543a08e569cef082c120904c909b1db43b4924c89ff082c3b6876b0c760fec42683970c624a8427f8e758eda1d9c99086d70d9a38ecadf8e5889ff0fec27f484dabbe21326c6c2dd08d121364268e190c5e082c3b587690da638543668e172e0655c2184c76b0ed21964184873e909b0fec31d935f09ff5574454447991524c0c807420b8436213410584791a4a13fc6f18d8d2bbe37926c6cde907321db42b785690ac607bc6c68df3119e18ac76d4d8d880e183c01a876b0ece18e4ab58281114a35cc8e782d11e5a4a2426d980f1be113fe23c820b09fe379478986531ea513fe23c820b1da211e4426820b043634946f483fb07923c4c31a8055072e0d442b4834b03de13fc01780311a8e35cc23193c91be2237445192872ae640bc97f850d1be63634328830303420a3c73b964f07ca594a27fc4790416086c6928de91e264a546f986511ea511e623c821b09fe228c3608e751e6a34aa73ac4790436082c27f88a30d8218f43b6876b03de0e6473a8d331ff6194c78986071a5218bc97e920b09ce34ea7fdc479043634e4366820a9ceb11e410d884d04160cac69983e706a20d1420184091a5234b4318944d2b224072460c687074d202e1f692388d4f1db43b386d70da634b4adf8d3689ff11e410d84ff1a5218c4105863d0eda1d9c35393211a6e1b5c34f84611a591a9e23c821b09fe34a410583e70d4d1b0e69684091a651a9e36b86d31a5a56ac69b44ff843611e4105863d0c1e206c3308d2b07ce1b343618d3888f3082c4268e75100a473c23c8ffb041611e4739820b1cea1b044519463118111e6426820b1cea202c98186c1114623041fd847900be5b4c36984ff11ba355435384691cb513fe10592df0c1a392223cc6310ed61d9c169871909fe1d3c23c8e4c918339d436088a3100a473c105884d118241fc811447988f2362283fd07f1e25230646090239ff639cc3d5840f080e1b348114ffb8ed61d9c169862f0e32136c3a78e1d1e5b183c20393409183126c4608ffb1e5923064608ffb8e9e3fea460c63d11825b5cad548c19182104c856c6d31c5123063188351068a158c2b691db0a16141413e88c0a0ff1b5c70f86531f013fee783902d1c613cb6305860d1cb638f4ad68e2c8d4f) (ReplayFast.packedGroup 6 0xe8c32f8427189613a42768e4887470c6c09b9711024a35941e4800d04160e8c63184ed1896109c2908760874704dc10583450ac6033422381d318aa2f1c276813d1ca630e45aa832d0d950c6e10585630ada0c6c99a85010745318e1058e5b2b46355262ec9b71ad126e662584e71c65205e3698e3487470e8c18d81251aca148471b820b266a38f43b38e3309ce1ede630868d18a914863b687672fa10e8e105831b266a04946b2876d0ece148422283a30c4a1a7c3b0c62504161db43b581ef1cb61d84303864908fe39623b0c9bd09ce39121d2c47f1aa50e8e2238445041600343b08c4b07460e943db88171aa2346c460c061260a206a40bc20b2b46393c8d28d368f6f082c2b4834b000e07723b0c1250792109a365ce05041626dc3b6876b06960d3c0f786250c0e193c325830d1be239ac1778c408a43082c0928d65136e003462483c90eda1dac0f784270c4a35a218dc1251aca0f24006820b1af614846249711063631546be842909ce494c6c24521841611142238d812b463512288c6d31b010c6e6be81250792003410583450ece0d3c0f79711063618bc312971d1b0a109c7b0431b87921db43b585690ada0c6c2998d870a2626fc62683a7b162181a18dcd7b0eda1da423f91b11b050496006820b0ed61d9c29086cb0c76049431793352e221c64169831b0c1e0a046ba83a71b0e1d046c443a787921db43b585690ed215b438d85131b3614cc4df8c651ae64a843578d8286370494317876b0ece082c99a97110e320b4c109cda9071237da092c6cb0c76148409283c9001a082c3b585630ece1da42b681ef0a0239cc1098e190cc2228c4539287244e4bfc6c883a709d635dc3db842d1a523d848179573055a0b4470d850d1bee41fc18d85e9247d0e9e70c856d0ac61404006820b068a0d3c625842d0f6e35dc1d38ed11bed0e9e0d18b56842714842b685630a021b2c31d81250792003410595df074e1444625842d008e084c3b088dd114a228c14091cf250e4a2497f803b1ade351408c94008ec318ec3b0451189ce13a469d82131b090e9e36585212bbe15b42b185010c7600341d384e709d234ec6c287b724e63674451928725fd0e9e3658e730a4215b42b185010c7604941e4800d04160d143b3834f189626e4630842d008e0e9c3db82e3043230ec31585110ec30a046c245118c760e4446e86ef114a228c140889b239e23046c043a78ed2318c3b38c610c760f243b085690ada14d462e85130a2a14442878d9d1a2e4d7c45291cf074e160c21a87b111be468a365c521024a0f24006820b0ad2158c2b68e13102e140472984e7189610b43658ee10f6e14d46cb851518b93b866ff8e53068a0d3c6bf8ed185c60ad461d4817824a1484006820b0ed61d9c31793352e221c6415688169bdf1b3469c4d198d5e396240bce131afe13a4768880b8a26205c91547b780e2011c10583450ac6067cc02926d02320742365c619001a084c6bf9417107e48143658d970a2a4eea109c20b11920b446f7862b0426437a365c047041615a41a58ee12801148600687b71ff6413c3658e111bfa392c68c860d0c761d849af88a5114622a48e786c1250e4c0c40585211afa34cc8518de90cb21db43b486b91f11428e03693b3044a4a946ca8f5385d61434ae845c1a3961702290c63b006a4d047a995730756131c2d384350afa1482841c061261941fe360876d0ed626cc30386591e6a378a827c7b71c9639243a08e4c9ff71edc72587491c993d866288c4b0de230da6f7c04705a20694bb0816e94cf121444047b79c221b2c3db820b0ad20d2c0ef8a672bbe34ca3ebc30d25091ede3eb81250792003410587691c863844723842d008e37bc9298e490db646a446482191afa0ab43db4def8c1e00343b687691bfa366c9268de89b3701b48bc4a67822e5912464c05111911f5e36686cb9c860496105876d0ed6158c0f78625024a1b2c6f784b31abe198c30392a7004a005cbbe914314ce1da43b686b91c8e07bc3b587d70c0d299e0f7876b0eda18943038025254e158c10580172efa450c3b486b91b363d8453387d78d5e1f5a533c7671c2e39642738a450d1a299a7b0cf610e8e1d0c7364f619cd61d347374d9b879215a43b4856d0e36144c2998d9b1cef1abc53c4def8d961894105876d0ed607bc33188fd0c0d366e006820b1c2e391c72c8e67006a18548178847239e4a24a0b8d6b9cca4cd46c14d1d925e1a3448b47d784161d9c3b48a57151229ac3468e151c8a13a42738d81266a396a365c20b0d96003456246cb841618949c3812500c20f2400683450ac63d0c08a81d10d96193c3258d1d1bde399c6a98dbb2da62f143e281b90d82360c95494450fad34767a1800d0ed21786085906a824b15a41a585e11dc2082c2f080472efa109409245e18c4a17846af820b2b461db43b48d291a3635ac25995771a6600ec312800d04161db41a8876b069607bc69c863f091a3474331965b2cc20bac6a187470e9a34f469d851327a135ae312800d04160d441a593871e1e35861478c288bc317846b08d368bc3082c02384251cc25df41098125ac8a02dc05980710ad20f241058625270e00341a8834b0ada17847878297065a14f4092421386a20d141094d619a5218546b0904f1a7634a431283c9001a1db43b585690ac615b40f7871b0a02))) (q (ReplayFast.packedGroup 6 0x120478543a58c2e4a0a169c2d31fba0fdc7e642d388120fc47e8421b8f221ae2105c4610c4e0efc27d84f70eee4e742e584b883d301041d64125a8fa00360f7876b0eda082c0068125072e18c4bb28f13055a07a43638e3305a637ec1d284db043638d429d92a11f0114ee1cb876d0ade15a42b18de70a9e14ec4678d2d22ea38fa2a7cde71c3e4c8c3668e3f0ca238ea10dc6c703d204941698dfb1c663c4c006821b0c96193c70f8e3f2646379a1d2c6c703d238cc0928f13001a0e9471a821b0c96193c2a743a58d8e07a471981251e2600341d28e3b0ca61954328854f9c3e3d1c9158e3e874b07a43638e33024a3c4c31a8631001a1d9c3b486ab1cea229c902854f0b721e9472042d383d21b1c719820b024a5d941568f130c62003416988c91c7a35ec27587b71c6a18347c086530caa194470f8f47074a38fa3dbc20b024a5d9416986311192158c2b6850523b6198c78946c784160494a038351068a1edc10581252eca1c3c10581252eca501c36386311192158c2b685051ce2476ca3484b32cd21d9c3b487a5065a0bc46e346c7824a082ca038351068a1b1c3dbd46908c6563a38ec6590eb51bde97f8d8e8d8f049478986c70cb219441059765068a0d3c171815f06a20d2c147820b16a11b1e09286c7083e082c91a97648d8f082c09283450c62501c1a895ab201d1a9e3628e628c5f0d848ca9596874f38ac73385131c8d07a636b81e8874b1b6c99792af0ded07a61d286d5024a3c4c10597650c62501c2b4834b0ac615b431781e90846393c7138e432b4635441d3925311925bcc72985051afe13ac29086511caa14cc289904d181d14863678e50874f0e9409281e90846390c3178e271e2618c41cb800d0eda1dac6ff86c71bd64a841d341e9874a18bc0928f1304165d9402a91db0d4e148438e815f016a01bc1d181e88e3b0d141a7870f05c51b1e991847f1caa194472846a7824a476c38f83a5041618c42b6925309fd18be092839f082e41c21d2c3a5024a3c4c36b8f090a43389c32486cf1c550e963b68125072e1dac31883a525423c4c32786d7074d0e960928f130c620e9435386cf1a6a192469c43a58daa0494789820b0dae1b3c2908e511cb2192cad183a51cce00bc94a8e468a4304947898635001a082c3248e4f1bd6568c6a8802f232d07a624081e889ff23249c743a788fe3942092c3a7093613fc04181250436148421893168a431484092821b09fe0e9c00686d11c2637ac01a8615088a4d241d545218f6e049410d8e4f0dae0e9a092c4ff01060e9c24d8d65024a00341058e0b0a4210ac3178e292b4635342238c488c5f04947058521074e126c27f808308563594006820b088a3122290c4ff024a382c04183a709363594006876d0ed607bc31287b71c5211143638e2b0c92181c2148a3489ff049427f821b074e126c6b286d50a4238a227fc3a7024a13fc71387b70da238a227fc4ff0e3a18ba3dbc3a709363594290462f89fe0e641d3849b1aca0034105876d06a21dac1a581ef1c9e384c69a95a30c5635447968607088e194c1478cb915da02a45bd44ff87320e9c24d8d650eda1dac2b1856d03de13fc3db8e131ca2111432986070c5e394c721850109ce390c24d85690ac636d42e885bd1a1d1ede36883a689ff1b1c1d3c7b7074e049440b8e2709fe1d4c71844ff824a1f5c331812509fe1db43b486c90d7238aa3ebc625001a082c3b6876b03de1f5c4d986068faf37e41a5834f0c96193c71787d71bc9205e10d87b7205a39441d386c909fd202e03895a48f6f0e9c36984ff824a082c27f8e0b1c52568c6a6803b0f6e389c761820b2b46353401d87b71c4e183c0068521088656c441e91cf0fa62294a378d6311a21eac6f247b78c5600343b6876b0ed207bc6af87b71a56202c6f2864f1e1e181c259970312661abc715480b8eda1da402f96150f8a1b04a2795771c551ede006820b06a20d2c21292db270e358227fc00d04161db43b581ef0732086c38e8e131c9e568c3158d511e5a181c01d8deb0c6a465c69a804700ea106cc1a84ff04311c763b687692b9a1c723b0d36f25111c76780800d03de1c7477a862b1e5a3a5238ec8a5239e003410586cd1cb2568c6a9803b1c8e20dc9448d6a874f1db43b38d65074e049470f821b102d1b2e36a8e4e87471db41a8834b0ed21ae435f865505190c6e70686d71c250496092831b1aca1db43b383a32fa238521d1c125063638341d186d11c250e8e3128125063638343b6876b03de1b1c70b864920ae181a18dc1251aca0034105876d0ed607bc1d186cb0c4a0c6c2228c5d18910c6e365862507460c6c09b81251aca003410581ef0e3a5c443b587670e321d0c1568e331c7e13a4405471d826e1db43b585630ece15b42848e3d137213b462e868d18c11b2e1d1831b026e04946b2820b0ac61d9c2b686cb0c5e142438e86d11c7a13b43db471d9c6a394c22284ed18a91b2e1d18615063600fc0928d6507220034105876d0ed61d9c3b481ef0d9638d42228c59136e26d462d83ab0d06181c41c86c70c6a1b04728889b254219446f58e550e3a40d2365c6d3074704946b2876d0ece0e8c1d3d7d11c6d0e8e18d8137024a35941e4800d04161db43b581ef2e220e8c31786cb09d2312c4de83a68d971db43b3869f1c890e8e18d81372e2204941e4800d0416) (q (ReplayFast.packedGroup 6 0x17f42f7869f0d1a3ff46db8a448eeb1dd44dc83991b560fb42758db4937326e4522839909d60b4a522c39b073a172c2e6857093731dd41cc8fd907d63fca3f0c3971af51dd661c8399072e1dd2224c44907320e5c27587e11f7a3f0c1fb8fc08fc3112427587e107d60fb47f447e188920e642758fd108063f3a275c3e70bee17bc1cc84eb0fc23f64337874d000a1d4c7ea8fd71f9e3ecc36d84051cf609347ce82b30ff11f8627583eb0fc23fca415d16d28751f8627583eb07de0f9c2fb85ef000a1d343a98e7d1fde3fc47db86430cde09341238fa11f56010403682ef2c6a50ea275c3e70bee17bc1cc83971f963ef4337874d000a1d4c7e38fc91f823ec436d864307f239e41238fa700da0bbc27592308eeb3ef41f88fc089d7202444287e0867b0cf41cc839709d513b620396f689d7138474b83f11d3113861fe83eb1d450cf620289b883db0e641cb8e851d2507ae0f581ed067911f62c3882b2b2d112623e84ed089224a42708399072e10a4054896e89c313b4224877514c224a4275847d06c2161c0db81b30ede1d8c2fe85ef0052007c00b80250966292c2ce869f086a53ac34688cd11ae36dc3e0918d2dfe167c27088808893112423e8a45150712dc95a44498eea11f45228399072e12dc21480a909d611245418c5512c529163ba84eb089229145418c5512392a0e7ed85cd1fe529162758a4518aa36cc6a94a45923a1dd669b877493b70dfc0ee477589da1dd44ed8591002e00a4012801f14962a0c3b785fd0bde5c0c34f868d1ff11dd627689db0aba1dd46318a6e93b70e5c1ce8d0e8eeb13b4494839709da112423e83610b0e1dbc2fe85f70bde00a400f80170c0200943ba84b314961a7c21a94eb0d1a235446b88590f821144b7f80cd026e276c283870f12de31949df827a8eeb13b452284db08920d842c381b30ede1d8c2fe85ef073231743ba84350d3e53ac34688cd21d644442878880948b13b42cf8d370b562a0c5228c6387320e74ac64a458b4e29ba276c4490b0e45646318a4509d611f41cb888f0fda459427696ff2bc62314acb8137019a1bac34097491ae611ca631c4eb18c6223c3f691652bc6112cacb4c638892161c8ac4a458892161c52285c50b3e3512522c4eb072e223c2768c63148935161cc839d0b8a16842d28a492b1a295a275cd65089230e423e8587072e13ac631888f22b235aa275cd8109d6112461c8d4514c136062758449187211f42c3839d1b02231446b87c110c25bfc09b973b22b229826c0c4eb0dd635bc23e8d651ae712cc48e4d6f8b225052632c399072e19b4056842c89d735942248c3908fa161c6b784b31252168c2e2888f0fda4594b7f88c509d631926b7c4db1ae6112461c8587036e1dbc1cb859d1ade168c2e2888f0fda4594b7f88c509d635ee708918c9ae711242c381b30ec6167c6b785c5111a223c3f691652dfe23146b984e309d622042fe85f707320e5c86c90b9090a43543c786b89ae70e6c1cb859f0892161c2ae8d6f0b8a223c8b295970d021fb4af180cd08ee318c6a2cd45148935be6b28449187211f46b5cd6b125135161b08587103e53ac3468557105530e66a28c39072e172c2e68da9231935ae1b085870052007c00b8025096652c45254d6990b211326b2c4491a8b0e5c7df4449889211f268bc88f18b131765308775149d31662d185c28fe70dd41c54449894e126c62c896f0892162c62e44498ede17f42f7869f06c211243f988d929d62572224d5e3019a11244ae4c5989360e5c1cc84a7085202a462c8c5d0b1624a262cc1b70ede17f42f78017004a1a7c07c8917089331641cb8d1708923f1268bc3971dad25a66a28d1712d1351629f89631a2f02a44914c638fda4594b1b96fe978f19b4057447d9aca28f42c38c63147211f45e3888f0b46171424d8775093e28d2687cd450a013166223844518b111f61cc83971f823f3c23e888f0fda459468b95e32b2e1644c3e447d9aca28f42c385c708fa170a631cd65147a161c0db876f072e136c6318fc11b6613b444785c70b86126c2cf8d0f0b3a4632276c7ed22ca5bfc27688c498c7359451e84a718c535966b2858b146a34dc51c876f0bfa17bc1cb869f0d1a3fac62a8fc49acb17f42fb94e114821ae43578dbb1aa716c48c64d37872e0e742c48d371a8b140c69cc6eb026e5a3269bc397073a404268dc7690b5e463268bc397073a1fb48b296ff118a04dc37585089a1f31742c585a3147931961cb8fc098c7136c2bc8bc73146223c4ab85c50b3e062caac4c5d87360e5caa184710d02316e0668c59ad3e565a62ac4e709d25a3261cc3971f951dd61cd8397073a1644280971508e21bac34080cd0ee92f1e8b287ed072e2314b7f86eb026e13ac2838a3893730e641cb840b07f242da4dbc0432cc5050e0dc8142936b185c97c49b38cea19e414948cf8bd255b23fcc61b00824a8c3fc483780e64e0240bc05d31991f5e3eb863b0232045c7768f23017a205c11f919f20b5205e08c8eed022e3c8c24690d5017a18ec0238817012a3c8c70893a1233e46a482d86552819205e791919f20b6195403996d9016a06249b647d78dae431a3dbc06100664be23c8c1a32db91b1e223958a85a70b4c7f48fdb07e63f3a2a7c54f1ec6145c7eb454f8a2a144c7b4453b8a763cdc2738f3a8a7713ac2748fc689f7) (ReplayFast.packedGroup 6 0x15c42fe85f7043644bc2db86b884371f5c0f681171166029c537839b08ca0e743f0857108861ab42fe85f70052007c1cb824d048e093c53a8d0f1dfa3b7c77393c304361ae4c088eff0b6606741778c5d1451343e05e83971a1e4034697c647233d343e01c946f0faa1ffc94191470bb6051482d4a759e463b4c7888f1727ee3c12537c78f0d5a22cc0f6839714ea045c537824d048e12347918ed31e223c5c782806d2af129be53786ac94eb0e6c3eb8465073a1f8453a857098bb3bfc28d8ed498ab1e947f94a7587ce29862d884c08fc317f42f78767068a0d4400682770d411e3e3eb84650d5a0fb43f085fd0bee0e5c36690d50d721e3c86c47d78fae2982537c48d1e5d29861f387fa944b0e641cb8f571c851fee2f78d5f14e91f5e35688b303da0e5c51287d71f823e841f6824d1fd11f5e51285fd0bde1a7c351947f0fae1fec82347d7916607b405386ad0052005c1cb824d040205a453083ed0fad298677d8f59037224e2512c5fd0bde1a8c34f836b03ee09dc1a481ed022e0f9c96984b88ff717f42f7869f0ece0f9c52284b88d5b22cc0f685fd0bde0e640148017072e42e45129063047e091c81390f100820ffc8738a6f0ff61f4c53080a7022e04647e78f291de21b4c05e946f21f643cc0698443036e06e434f8f4f0eee1ab40b54a6183da22cc1cc8a2520c6091c878839714c242e253ac4c3148a512a537c399072e42e402088ac94b729bcb084a2587320e5c85c88b303da289487383ff21e2093c84983891f9d28961cc88b303da296c878824f212628948138a7521f529fe30285fd0bee17bc014801f002e180401284c1097a044435c858b050e5ac253ac399072e42e4020874d0e8e43dc87c82ef09f9296e1cc8a25204e07b41f38a5b022e04647948ef124ae29be8b6946a944b0e641cb90b9116607b412690f107fe18f48738a6f022e04645124a6f87320e5c85c88b303da09348788a6187fe439c1f38a5b8732389487d8a4f948a1302459c3e70bee17bc33788b3002e007c1f381ed01660e5c5278a5b0fae434252dc1ed002e007c1f380b3072e293c46581172b3a22cc00685ef0bee50341f690731df6191c9f48f2e949f005c459800d003e17bc2fb8397073250340f683e7016642e4878906307fe18f4873959d022e289677893e91e5122ce1f385f70bde0e644598a250cde43c2512c3991166409c1cb90b90082005c00f81ed07ce02d405985f707fe439cace81171de23f3c794946b017a1fdc3fd86c10fa6495c069906303724d347a782eb033e487c7c248b387ce17dc2f7866f1165258e1cc839723f122ce00b801f03da0f9c05a80b30bee0e641cb88cb2b3a045c4b183ed1166407c7918039017a51ac3fb87fb0d821f4c92b80d320b644e49a6819f05d6487c7be49638bee007c1cb90d1207a3cbc6a090732a7a4d32475c3e70bee17bc33748cb9196431c1f6910e91970fcc1f490d08ce74cc4278433d8ffa22dc37941ed91d607b419e83891a1d07b619e81ed07320e5c84983ef21110cf61cb839903da22f419e83e70bfa17dc2f783f9080a19bc47598df04be00143a690c32182232c4b18a6109be35bc34f86732179258e2fe85f707320e5c63197470d7242fa465c6db080a0fe41cc83970a86151446590590482406c019861b28760accb6348eb872e0e640f688bd0ea6097a45ed86907f2103c20290ba8ff30fac1fb8e9c89bf1c1c35641ed87320e5c26f81ed30da359475c41ed89be07b41cb839907d6100c6b28ea68ce7293c3468a7e89bf07b419e85fd0bde0e6426f850d0ce60fac2a18a611ade1ab4527869f14fe1a3475446ad872e0e74bfc46738732638c26fc1ed067a0e643fc8ea51d7e18644b186ad14de296c26f8a250b460f343c1833d14de15d44758c5509360e5c1cc986d1d7234bc698838d04be001492d879d1d8222344478a750db622f4440916506b619cc3b94a2594f217f42fb8c5c8d5b17dc3fc83991d7e3a940f685fd073a289476085330b661ae43568ebc91db1abc53546ad8db6190c30c838d0d5e23b435688bc944b1fe41cb839930da001475c49638bde1fe41cb839930da3ae42fe839d1ade14042ae85930d3e3aec4b18d448ff307b419e85fd0bde0e641cb839d07d61fe45308d6f0a02164c34f8d451d511fe61cc81ed07d6100c7538ead072e0e743fc85010aba258e00285328ff317bc2fb83e7073207b41f584031d4e19bc2738963065e62947488a2507320fac2018ea7072e0c640028eaf0db60bbc3fc8e8b04823a0a530d8a114de15045304d658e9a097a6a2ca490d1a29d20f6c3971d360e6412f8e9707ee3a743a981ed071239e2631c5b318c50a76177829c9a6f100c753433d9a8a0cf41cb83991eba34da6a2c39707323d7462a8d37948a097a687c399072e3f047e783ef1cf9317635c86af1d7931561cc839718aa3a6c75283e91d6531561cc839718aa0fd420090b898ab0e641cb90c707de439a61cc399073a14ccab1813e94af1d04299477588921dbc2fe85ef0eea295c2c5858f0d3e264434684a11fbd295e3ba92b4949711fc7ff49b98d5e3f823bac9b90eea11244c6858f1a3629042fe85f71496291435c96f8949726e43ba8449131a163c68d8a410bfa17dc52549b9889217f42fb84b1137226442c78d1b1aa6295c525c6b90d5e36ea4dcc76f0962)))) (q (q (ReplayFast.packedGroup 6 0x4e8400f80250222240c2f78601072e22fc38c913a88a3163c68d444b82f2112c2288a3f096e24ba228c5fd0bde114434f844b0bee1ae40bc84eb0b9a190c35791490d1a28d425b8d1c8c87290425b893289d716c42fe85ef08a21a7c22585f70d7205e41cd839d0ba615c432186ad148212dc27546ad801a0d443578e5904f21ab2228c44b0bfa17dc35c845102f20e6c1cb839d0b1612c452086af0b62174c2b8874d0ea60034392ce171c8e399470181411bad112e968877515121abc1cc83970e4a10a42fe85f70d7217bc00b80250d3e294c2509121219a112c77c92cf01f202a44ba4775a56a0e641cb87250852175c22885fd0bde15742c4858b0d3e1dd405487470e9a257434684a107320e5c8759111219630e23bac66d11f91c960bc86f3122513ae27585fd0bee1ae44998d1d1a3111460bc872512261c942fe85ef07320e5c216842709621e9c34f849b122e24bc68e8583086a0d6c3ba94eb119a23548b1885908a25d5c49987690b5e346c522858f11f206e41c188f31ebe0774a9a94392ba11e9e2c687671aa51c961cc83970de612dc21346f382f24e4c4f446c58e321d7a356c68d13a5190e1a28a4489d712c425a8912871b28e425b891c8437153c7b341ed8b5a14d20bcc6c504361bcc1f8838d02f2190c1cb83990ea61ab487041798d8a0e5c0f6838d04361bcc1fb8e13148a05e4bc941ed87ce05e41c686c5072e1c9427583891bee293a0bcc21b0de60fdc1c6839702f207b4356c38909d507b61c48fc282f307b408c811704361bcc1fb838d0d8a0e5c0bc86ad0e4a090c7928eef20ba02f469746ad8232045c1cc83970d5a3b8c78d824d048e1d347479051211a191cb08916d28ad05e610d83e70bee17bc0bc866f0d5905e600b801f03da0f9c08c811704361bcc1fb838d072e1c949bf93811f863c947778f7f1e9a019c05e8515024e06e401b81790fca1f4406946f3871a07b41f385ef0732007c00b83970fba1e9c05980b52b3a045c3798eeb1f7a3c84842937f27023dec7a4935920360cb410c47a7872e0e341cc87a721761f740f687fb210a0924121901b20b218f43fe811702323c8452d8eea8ffb07b41f3801f002e0cbc05847fb871a1bce1cc83970de51e9e1c68399072e1c943d347dd872e0e341cc86c50436190c3a987a7a10a1bce1c48fbc871b086c1f5840307fa07b41f38399003e005c1c680b30de61e9c874824f21211e9e00b83e7003e07b405880b304360fac36287a7065e1ab23d3c017003e0f9c0f680b30732093c6fc8a4e8de7086c1f5840307121bca1c6c21b07d6100c379838907191bce1cc84eb1fa10e3610d83fd08060fac3628399071a43a43a99090871b086c20183eb0d8a07b41cc86f3071a1c947e8438d83da046408b821b08060fac36283e707321bcc3928ef31e5602f41c68249048640a48328f0500ca4ef43fb438d87323bcc05e803b0bde0e3400f8017016a4dfc9c08f871ea24d9c031812703724d643ee90290f4e0864a7788e88e4b07b412788ea8de7046408b840307d60f9c2fb85ef07320e5c84a8ee51e3a19bc3a6824d048e1d1c84c8e8f20a6426ca2b80650c8a4f5a362c6c5043623ac37946c5843607b4362824f0de70e5c39246c584361b141c486f28e4b1c941f583f721b91c961cc8397218a100c88246f384360e647ec839707d63f2a362c399072e62fa356c3970d5a0fac1fb908a8d5b0e641cb909508064212321c399072e190c85d8409216d190e1fb83f12191086e1cb81ed11661ab410d88cb0d8a093c32183891f811b161cb86ad043622cc0f688cb049e190c1268963048e0e641f4804120da01b477480050e9a445c39291148c8742241f4909e8437086c45981ed0d8a093482386ad0c8601b410d81ed11661b1412383e7072e436472691471a821fdc79886c1022e513c53f913c8c87086c0f688b30d8a091c83d421b8d8a1d1c3a688b303da093c123824d04361ab41cb86430c8e01b43fd92fd100a484c379901f2112435c30b98c68de722cc0f686c5048e093c1f387470d5a086c126874d0c86191c379806d25fa201490983970ff60e3430a91471ba23c4480b9043208a045c36d82ef14fe228482047fba1a640fc09f90a7226e0104392c82b25511bce35688b3043607b4362824d048e093c3a687470c86191c1cb9611100a484c37998e721a51bce35688b3043607b4362824d048e093c3a687470c86191cb08880524260e5c24686f30c2e07ec6a098e121111bce35688b3043607b4362824d048e093c2fb874d0e8e190c3239611101222142fe90172086411417790410db61c943c186b88c870e341cb905b20aa403483a907720f2079c30e804125060acc36d86430fee1ff444d88b70d061bca362c39704361ab436283ed0da6434a362c6c50d5a3cbc3fd848d225d1fee10d912d0d8a3cbc1cb90d10d5a22cc0f683e70bfa17dc35c87fb02323fa477d8a250076112c839864702892896121838921491fee25e84c10b16346a3f0c28b02211b1636281ed022e28941f38a4f22651f5e3a087e88d8b007c0f68117004a044435683ed03da045c512839707ce1b1486a828b14fd1b1610d83970d5a0fb436290d28f1f0dfca9a421b83da0f9c10d811908ce1fea232c55d039d086e3eb846507ce0e6c1ce87e10ae22984537839b0fae11941ce878f0fc2) (q (ReplayFast.packedGroup 6 0x10246a18e4100ea18023fdc76d0ed6188c95392028fcb15a41a598468fb3005c0f8876d0ed60fdc1f58e571c3a193c31186068de738241c48dc68d4f19443b587690e7e14341ea83f7000a395a300d1f72ace1a9c73445f7808a01c40cf80b08bdf3874731800d06a215bc1a285631aae09fc23b8c8c825b04b48c7833f039d17961a6834305bd137e02a9407117e4f32242c64b238a19ba224c01701ba61421d4c01701ca49121cec0170bca00ac1ccc0d902d10e5e5ab8b5b0a7e2d621c6c0170c5655c217ac035075202220bcc31f0fb100a628d8fce802f0e3417a8029002e05e437984df13390e3649782f482f305e40148449002e1f9426f82f5802e0e343fd8601130200a42fb839905ea3f3c7e98e770a7e23b217ac017071a1fec3008981073a0bd400b838d0ff618044c0839d142a005c300898114de00a42fb85750a7e131c7f68db11b5e0e5a1cec17914de00a42fb8399314628ec51c8fed1f9e36c46d784c70aea0e5e24293ce80530e343fd80170c0226041ce85a3072e24bc2f7985d005229e4524849f119616fcbf2888c9197005cc5182f598ca26fa014c601072e24bc01482f50a7e5d5c53542f5872e24bc00b839d0bde617430085a3094e16fc447916510ca223440c88cb14d6131c4fd810b2a7a005c3008a3106e60e5c4978a6b13020e742f7985d0bee28f4085837f0aba07648bf8175147e286ca828319053604dcae881a11d260bd427898372151232ebab8029873a0e5c49785ef11ca218401480170b46617463284a70b7e14fc4de4029802e26041ce85a3072e24bc2f7985d0052628c2df439d872e24bc00b8601123a26042ba8a6f12460e74a6c88e4873b1804bab8932872f0e5c1c687fb03c623e21cbc397071a1fec0f1817913190e5e00b8399073a0e343fd81e30c02232c4cb838d0ff626842d1801701520e641cb84a72eae237c472916510c2252421484df096626424a4c38d0ff62524527899292af5354a824943821654f249cc86710ad24be497801691e716a43b284c70aea16fc446916310da1e1c3c2851d066e299a442c8d710c2456a302c57b2bfa497462e4017802e23ca1cdc10b06fe4792014c49b073628d2012c37f2611005e0bc8016803f16d451e401794a6180449c89430aba167c2da895712fa005c1ba801f09be2214a5f888c803f18042dc85f70f4a5be200bc6050052007c00b8397073a00944a491430a06137c0b48c6313852526c2e8c63141d24e61c687fb127215744a1ca3d129124e649c923d1285318e259839a98bb0d643f94c3988fe3f92544c68129a529fe075827694eb1d342804a6f8b4a168453c4a618f761dca52dd1210d9a446a4b4c35112d1294e1c687fa949f14fc2df4a4582165c4a51ac49f094628d2520c16f03a528fe5448a1b298629aa438c37710e128a67508a291d6128f6085903291fb042cb92439b87360e5c47e4a2987da3b2250ed15d097d25a600682788bfb54a4a9341bf826e03340df45f78bfa17dc30086b891fb16644b44601870616dc47e8029003e318c30096430e664e7a4f4c10b274126464ce963f1321180647e85fd0bee4e8430088f292270c94a8b48fd82f24e8447e810b143a27a247ec17911fa31944894a25afba20ba50ec5fd0bee0e641cb80a9021610b435e845188a21fa250acc65137917be07691b70bdd283e2bd85751325281e25698c294030fec74c49d390b2224a42ec85d0b7d274692e838a9273078c49c49c98aba14224e2c3830529270e2bc857714a526be2508435248126ae006940c93130dec0c4943492df1c3cb13495dabc251fc4ae47fb8ff625ba497c159125d26061cc839d119525d6155978092d303b42384963a8fe258a2f7c5fd0bde0e6c1cb859901da11dc91e86a092c7541c351495d8d46538a497c397073a6022494c36d03a5245e1c1953492071664a8048eb8e120d9c17148e98706594a465c5b5304d22ce05481b0901f203c0e0482b86561ff610082e48fcb28fc63289c48de71f941ad838d07360e5c1ce87fd142a15e422486f31312283ca8a85a1110a223c8b287730d02207c50389d10b3203dc23b47fd90561ff44158c6508922602415c38d02f20e5c1ce8a3d08921bcc4c695150af220ac51c88a1911e4594a6147fd8ffa15e43798397073a3194a8a89bf137a1684a6191c7110b05e44158399072e170c2e2849b116610a23f2c7e5089205e44c68c6513011f96196801f002e0e74afd836502ae1f9444286eb2926521c1a381cf03624f8ca77855d03be228408992c7040202ca459c96931452286196839d2bf61f9444286eb002e524c2f78c65042e57dc47e47e5871a05e451e87e51251221637981790af25b0c46b8861105631944df89bd0b4214fc2e1482b9476628cc19477586fa5b82379c179073262943798a1d18ca26ba379cc6302f21ff43ba86f28d5b0cb435647fd871a1fee0bc8a3d18ca270a3f2c0a931191dd60bc87750fca0c645008c6513551f962d2857906b65da441988610fbb129c2e247a78f4a1d623bac449065a05e43ba8c650d5a26323bac32d0d5a2602379ca4118ca2722356c1572d7d190e2d294c88c03042c35e44eba41216fa228c7472c85112e1268218871b1e9c22592430896633c1c684b70de50e360bc844b0bfa17bc34f8d1d1a36162400b8451004a03e43b48a45071a) (ReplayFast.packedGroup 6 0x15a41a58f43300e045c037800d1ba602dc0588243009237ac709864700da22d2069c05906020bd411281e71a6a0c0c6b3902d1ca2126c1a8834b262e0a3c6f5852d0c82584440292130fa200346e98351068a1d9c6a88277007202f4a3786c91e0a10d4069847d18ed0c0e2b4856d204a195c979853703460c0c2f041e783ce1d2472a93171c4e390c0068dd300664a520f3cdeb0e9e1d247298e551c861b6c32283a7001a374c30d8deb00be020c12a81e706a20d2c1478e51289e30a44d38805080a484c44e8e1328ae19c46a888c31c9d0e9e041800d04aa15a41a58769205a389c72183f90d4d016602c83a7081e353c8168f88874f0e9c006830100b2020c12a856906961da431c86a783be2b1408586be8c730d441a58d608bdf017cc664059874e0bd402c902d1bde0d441a5902d051e36947a181a30bc301d49fd453d8d9a1b4c7238e590806559c70b452d80ea575c197852c80b30bd402c8d5d1eae126cab390ad07ee1b4c7448f5680b30e9c17a8301044a1d3c3a486010a7a228c36080591be63cd471740598ada15a429985e10ada15a4299800d0a7a229445192130d8201646e78de528d6495c97b8d4d1ac6364c08c804300de068c0584059a50e01649ec8de880b30034289932f189a4a9402c832f1b9214b4a358d468bc3003412a8d2b1a66144c62643a785ea126c112800d0e9217bc98b83a71a4634f469581e70c2218e41c88d5d0e9e4b7c69d8d33114a228c36d8513250e22ec44e87270e460f541bb80670d6210dca1343a7a62e353c35382250e920e9c2b4856d065e14cc5d043a7869615a40ee82ff03be4c9c35382250e921da419783a70bc22a5a353c5ef0ad20d2c35382ff03b91a9e2b4834b26e21aec6a786a68d774dc46958d590ad20d2c353c1df29ea042c56245ef8ad20d2c2f781dc8c6718e414045ef80e6090c1a8834b05fe068c2f74601801a18443068dda8a7b1eac33086391be51486361840d081e38ca272cdeb1bca0fcc6f343a38ac615b498542f586020bd41d184e50d9638d2272c3a30dae40621d1c31b0eda1d9c31486a0863700341a8834504ee230c4b442f5860200342728dd31c6a384c30e82f5063634d4200959b0f6e017c71393171bd50c6e1a88345001a09dc6e9861d00820c6c6f592830fee1ffc90b93d91c4e0e8c0d28e431afe0ff4a0b43a3808615a41a580750162044c0ef42f5860213947098e35109a0bd2181c35106964864147865b23710bd618084e51c2638d418185211c6a390c0068dd30d8e35443b685630ece1da42b691b50d761a94b9c85f12aae110c72983a309ce34d4625825505ea0a2c02d8d6689cb0c0c36b8f811c1a003400484e51a5a101c006800900821db43b395b9115a110c3ff869f242e189c71e93371c651396272876d06961d9c96583a30be2554434f921908863dbcadc44e5801a0d442b783450ac61d9c27243a38a7a0e8c00b8043069e15b408980c125b202c229ec06f07451396238957e8637005c021834f0ada07c4121883700e62e249bf813529790c0e180831b0602089418186d30daa38d2181ce371c9e0ffc3a780171c9e00343b6876b0c66396c18186350c7a181c0f88dec860700346ea80410ec23912180c75304490b563578cd6844b089472b82d51c621bcc2b4856d06021d2c18185331c9a13941fc83eb1a863874127804926fd13966d08e6f06960d3c1fc87d91a8637d418a824f05e6310a180c2251cae0b5471886f306020c0e3a58e6f0a263932180c2251cae0b5471886f306060c04734863f09ca213c406853d1bea01b4a27453d8ad215b441d853489cb4a941ea8df500d620ec6d04301802e0c0c1128e5705aa38c4379800d1bbe1db43b585690ece15b43248301136231443a886071cda18243118e1d0f7236242728847254a37d441d8837238a14f2272c041239e484c0f486f103fd0c0e1128e5705aa38c43798c4d060309146fa864700da50a2112c2d51c6215a43b4856d1c9a0fdc1128e69060239bc29985130d5e3432180c2251cd20b547188e4d0de60fdc31d800d1bbe18443a286611cda22944519213250e572c97f848d1b1236846b681a102520c0c03b8803033a37d428688452ae6350a112c2d51c6239341fb863b0de61dac3b482251bea19542728301108a1d1439f8d431cda1434ab9931f11b9139600b876b0eda0b547188e4d044a37d4950865503e20fdc32f86f3062e15a43b3856d1cde14cc2898d0b0eaa1c34375975f0c5a33a46838e1d09ca13a4a15829b19ee0c94626422587ee00346ef861100da0894737956b263e4cba112c06d001a377c1fb863b0c221eac11288a305d64a1c35345ef816e23f4b2542d585aa3932296c1192dcd0b563f28e6f0ad20d2c1a7856d0a5a387416a8da10a6e145c1f18df5062a0bcc67b8403080a395c4118d4285ab14b43f28e6f05aa50f472b42d5801a377c70e861d00821bcc3b587670c72100c3b0828124e639b46c488a505aa04a40d091cf127607a402584db2fee17ba296c52d0c9a194c7838e568a5b1f94737800d1bbe15a42b687fb1cae1844300956b11461b042968da10a6e4bdc1f18df48a5b1f9473787fb1cae00346ef86110c0255ac45186c1114a484c2968d43006622b2296c07f0de600346ef80490a5a068c6fa80b124ae51ac6b681131aad18063fd8e57081e))) (q (q (ReplayFast.packedGroup 6 0x19643308533114a484c0008c3719d633a40ff822d007a337c3908d868003005c109861100b2082c110876b0eda07c40f382250c5a181c31a866111464a1c45292131cba19640f4825705e64cbc00088ac85e737e41588d7884af0e9c7034225802e084c02c820b03ce07c432f876d0ed60894314871d0c0d089602c82130c22082c0f482210cbe08947008e291cb618ec96f82b3114a228c90992870eb607fc97f80011b320f542868308844b005c006834f068a016417082130c22082c0f481e7044207c42b4834b044a18e415b863b25be014c45288a31152484c943930320164bfc12b8d491b1e01f49624257802e07c415995651aaa367469d807d0252067c015839901610896006834f068a0164170822112d231ea0f4c1e70442084c02c800d1ba237f430882571c4a4b7c452921324ea35f472e864103f5079e110820b0426079c7089317001a374430885111c49079e00b8221041607c41098059044a15a41a5825705e618440f48df71c1618ec96f88a5114622a49099287260649d497f95651aee3644694804500fa04a4015946b03ce352a0f4c1e91bf218ec30895df25be0a0469388a5114635d418192870ded07a6308814103d21484aef8e2d06160e8a290c6111a56144696f88a50617484c8a341e9828218440f48e2d06160e8e452956b0e8238ba185d3e1061635e20f4d3e1028218443b5876727064b7c15688a5239e07a426d830b1b0a1c643138510861715a41a581dd060704a40cf804512750bce00683031b95095e98b820a8443082c10982210426082c12b93170cbe38947ca86d32045095e20783f708124c5c6958e1f2ace42b2110d3171ead082e109865f00b208940068351068a0d3c110825707461484185852d05e619146918d331a76100c694862d1cba082c28582df0c02347a322c00d06a20d141a7840f080e37447248e110c5a3974105850b05be35f4300c27f05623062296cdfd081e349a185cd25081e37a2179c00d069e0d1437582e10cbe095c1a5852d1a4634cc15983f705e634ac43d830b1a420bb461a452d801a0d3c1a286eb05c2103c1fd8dd11c4a00cc320943b0a5a1fdc43d86c1276636521d1c2130cbe0164006822104ae0d142b18767069e15b432282e107463d84280831b18390e8e300800d1a76376c1d18df08c8b0164109865f001a088412b834f069608943a0830d187e1bac3b48c530ece31442b6864516a60c640d88c3702ae2f1446288cd22c64f749768c4c8c8b00346e58d271bc214f630883a3806618f402f945c862720d4180c3192ed10886109865f00b20894006825304420c6c60e834b069e0c04185800d0cbe094c2b4856d07461d0418984e5a52614d2189c34f06960c2c3b5876906261cfc328853d06a20d2c1478f5b069e0c2c006865f04a6139461382ed0c8a362a1d1c65f0eb615b42b48537063600341a2834f1cba0b7c9798f5b0ed2306c6118c1f18321c841d3422180b208941098301001a197c12983a30e8219c47ab8221205a14f2338c76918a60d2c1a7830b187e15a42b685371b3e31321d1c05906960d3c112821306020c2c006865f04a60d142b187670ada0b8428083a3187e3d847028df105da36721d1c0590426197c7ab80750ce10c06006865f04a60d142b1834f0ada001c16f83a30a061a9c15b8c3718763d5c43d83008d4f00341a883450ece1dac1a7800705be15b42b183a30a061c6431382790bd201c49018f5718390e8e00380710ad2158c3b3876900920e8c05994990f4919c69a1875a8c8b15a42b6853506960d3c185800d068a0b847ad86450ce237a471292111b2919c61fb8e2d1bca364c29782ed0a82338a322c64107ee18e2320cdfd0566392231cce2d056637e2180c34f06960c34006834505c20c0429684e71c0a37c4ab08e6a8a5b0d3c1a5830d1bfa37a4ab08e4a86030d3c1a5830d1bee378cab08e1a85eb320c3468c7c85e734f4693834b069e0bd469242138602084c3b5822500b20bcc3a6800d0eda0d441a2852d0c82188c30f82790ada158c280800d0ece191431c86711ba2376c6e684051ec118e62b685630a021d9c70286391ec119c660e8c19056638642028e488c8b00346938d232b0a34ea320c76b0eda14b432085f90cdd190600b876b0eda14b49c3905f0c0e193c320831b06a20d2c327828f0ed61db42968c168c830d441a59387051e1d3400687691eba41ac392452d802e610429646399bfa37dc2028d2685e700341a2834f05e5084e1808059044a00341a2834f04260bce3a682e08427089402c83011b4a01c43a683450ac615b4109862300924d4c1e28505033e02c4af092e4842701c43a682f30ada158c28082130c72190479346398c723812320c4e719ce0fac9068f1885e70ab43a682b7008a0d142b1856d0e8e0bcc038819f02524b94058816f2bc24d4c28042f38ece1d341a585690ac61da41a7830f0f4a17442f0800d05e61904181c3891b450bce2b685690a6e0d3c1a5830f1bfa363c6f08e0706060bcc28b8117161d19061598639871236f215bc00d056e372c6ed82b51ae10ade94782b3056e35d22f0c64f048e5b62296c66526f90e9e0068ddd0562361a181c35106960a347038dfd1bc2145caca430180b23c7a17ac30d2ac1079e06081de81a7498c94c96d280b3089418082f500b2034c71381e71a6a) (ReplayFast.packedGroup 6 0x1f060f191a706b207bc18b83271442310c4ea4295804e00540b8801d1a7629ec5088a5d234e24d44b58925014e270200ec01d128a17e448c8a79067e0d8c14a87a10f810a5614a87c0928b17e46868918927f0dd41b98a851a5228b22fcc919065a00742d685f903de54d40c5953b067e623c0d7893f0e8214e429b855f1d1a4ad249fc01d0b5a175c2e981170b16346447f46038d1a44ea16fc36305bd007600e83830c0624643b485f10bf207d43dc87a10fd217fcc6c88fe8f8307c40f989cb2f660a3a16fc1f503de0b8469c82de803b0074495939313e9007669d8919003a0cb43e0894518f51f062c3835903e607d40f7836305c20b7c37581370ee2235c3e0942304ed007648c85f90c06007439f8321123229e41b1893e803b246400e8d0d865624f200ec027003a2464686819d14f20cfc2d881dc9a1b07c41908d0d062134ee69d88f492ff25fc63b88f49a77349c4c14d3583e207d419395e89a6324fc1978c6311fd261e4c381e3142134be0f881f506fa5e62696c5792d8534ae8c0838a9a530dec0f881f5033656a2693c1f103e60dfc6904d258b4a1e2268dc769070646725abcd1b12bd24a62cd892892a32d5c4a84d23883a14ca690c10b0519347e34e836b30dd25ae68f8d21126b25ac0f189349a43348419781e312fd348619789c09a3f347c0d8896a9a3f078c0d889349a3b0c6414d92b89a37253409e89349a3317fc2f881f303de5d6434f827e9a1f17fc2f881f303de61bcade82769a1b07c400e802703ea5c6c0ce4d0b8b1612d495a4945a726272a48cc91911de4e4c4a24d0782ea4ae267bc7ed22ca5ddc8c18f9a99d70c646214ce78bfe17c48ae83690d3e61ba671c3cb0a8254e266fc7a129f125f6197897c923324649c98c8d98ee2692641c29b0632529248cc8fb2872243c48583190b620cbc63d8c190be2005430187a129c24c3c2ec871931ae246263dd7b7120931de1978c6298cb0cbc0594c63814e6102625c58929c1310eb49976a987f1e844e24c3b83e207d41bd819b0e720c5261bc3250cda1d6a61ac1912675308e4729490983f1e8ca364c1b8e0e459a60cc7a30b1a582260bc5330a6a1c6c0ba94ac971316ccbe54b578632253253cc015004e07d40f782e105be1c3c0b54a6f8ece0db48ce4a6b863246ea533c4a128cd2986050820304a1294e35393a094932b6c3468ae2947f0a4c303828c89c322f4c5584e114771fe474b4a3992de1c7cb5e4a35847e5b624e9c019001e274a518c69d2c65286e2d885d4942b0dfc9694a0f8796125a4fdc37f02160762474c5b711d126361bf898c92931e844a449d38b620f8408381da9387077cb788634937f168445a49bd89aa065429b49b18042006c3f247bb8b4a15d43dd94c2871b09841c649a784c247941c6c28d23360e3413b49a1865a06aa4cec3cb0a3d203e1ac880f18b9265e3f691652f0d264e28295750a0126462e289d3089926362d892d3002e07724c0c7ed22ca5bfc8c4877092fb029c0d841738b5e16343cb81730f3125a61ba95f09293163ca78493b84e209cc1a9493381460264015477d8efa15743cb919d0c111ece01d83ac83af075c3d9843d02211f8603c87e0925f0304025801692471014046491d83be23f619f81d091f316342d8836d039e41f4aa692d303ba030400b48ed86d6560c3bd91d10d260bca0b9c65123a219d40b948dd8e6657fa465c261235e0cfc13c48c780f60f7a45fc6750ca60bca45dd2770f661c6245ac5750b8522763b48383231d222e26385a10a3d17562c584b50ba921ee0c1818d0891213e0279651078e18b43c0484d8cee03142204017802e452a422c0172f2d200e00b98b68ff7005cc5d47f5802e61d23f2c01730a91f6600b96da8f73005cb2b47b7802e616a3a5c0172d411cde00b97c68e4f005cb374725802e6092391c0172cf11c7600b96828e07005cbaf4701802e5cb237bc0172fd10f8600b83e08de7005cbfe46cb802e58f2361c0172ee91aee00b888a8d63005ca0c46a7802e59ea2f1c0170bc519c600b87f48c8b005cb3f4641802e45f231cc0172c4118d600b96048c4f005ca2a4609802e4d52303c0172ae1180600b949e8a5b005c39b4521802e5522288c01723cd13ce00b87028897005c8f443e5802e52f21d3c01729110e8e00b83e48733005c955434f802e4a82184c0170e0105ce00b817285e7005c303402b802e00aa15bd2030be6110212bc1172d3508b603a929e844b0144a084221808e112a109c3ab28b60eb2105c5790b4a29820f4c4c703cf15fc279405980920f02000c20b262e005c0f481e70442082c0f882130cbe0164006876d0ade1dac2b485630ada0004937863b044a08b412b86590c0e231c30482b725be014c451928725fe0f546c580671d0e04a4b3d8d5a84af005c2b6856f001a15a42b1926f044a07c43b6876b0a6631343ad862d0c0e08ac65e422d841607a4000856d0ade00342b4856324de089402c821303ce088432f8345069e08b438d853319d2629c3ad422d802e082c0f480010ada15bc00685690ac649bc112805903ce08840f8876d0ed60d141a78ddd0cb2181c463862905c233a429a8e872e1a31ea112c00d0a1a144c28a8ddd0612362a000c01700b2084c10581e7044207c4006876d0ed60d142b48769069e15b430882250c5a397430382df0c6a)) (q (ReplayFast.packedGroup 6 0x23445258fd680db126c01e80830816048c04688c30f8e04fc90983a480cb01b47eb81191cfe01947e495d51fea1f2c08c8e7f00da3f5c0328fc92baa26924d4c90504a1019603289a91fc901960328f0b023239fc0368fd70d9e3ffc90c841d136126a60328f0b023239fc0368fd7283a26964828ff504a31b347ff4065823239fc0368fd700ea01947f286d726e63fd2032c1191cfe01940368fd7120a3ffc69f944e823304647e485ef02323f2402f959a8233017c0368fd702323fd4128944f24ae3ffc78592191347104c3e5c6d71fc9094601988050d82484c4e0946b074a0f9c0feced9118604fa08cc03300be01b47eb841502320944785945f0f8e1f1490986c1074a4bf409f85db118607f476c425180da3f5c90c89a31ffd04660368fd702323c2ca0e8fe508163fc208cc06d1fae1054326808303ee087407f8ff108163f9472f81190236094492f827b157917be2028ff0823301b47eb941d08321934aea86231cbe046c907800f0ea613041ee94e7078901b608c806d1cfe0fe47f8406d823201b47e4824f87d63fc20fdc6d50ee501b608c806d1fca0fc47f8406d937a191c03695671cbe04fc76c93d7201504664de81f70bde39fc0fd8fe5023210941278fc92ace397c13d8ad8849f26f42f78e7f03f63f942128119079226944d48fb9049e068c05b45ef8c8e01b43e585ee937b3fd44de83f71fe1272e36093a8938300cc3e28088937b18449ec937883f707ec4d8c6d71fe907ee2408f0b00de26c476c93d902261fdc8a38fc90846230c9f3813f049e185c1d28fb9007a07ec79e82b31cba400a4d8c6d71fea401c3a693d920061fdca2b41198c8e046408b8ed91e1600e4b0881451a8220142218fc924264d4c4568ff4935f11fc2468fe5022e3c2a4d4c9a91e7a26b69f08ff09353191c0368303100a211c9188f53254926964d2824f1fe2269e29c854f189926967b4821d1f720c441768b08934751042f74997a5fe3da2069c0d325363b644978f3c930f412cbb7446b8b661334235961293071d64002875e92ff0db4c4348fd83b607642ae88fc92f310149a549718026003c0ce496b808e501227fd253049213fa4b2c3750b4a5eea4afc137038925762c1868d135e1dca117c37904c20a34117876706d62574bbf83e492bb0dac3b3837904c248dc4d349598dd62334b6149538632203a445c53f111524ee006893a913b16dc44e4225801a08923fcc3f90ff113b61ff84ec92a3017cb69494d801a4dd24a2c00d283524f6006941092570c9c61a49258b26306a405c045101524662da89bc91f329bc47c48dd802626c241bc243106d1c462cb871085bf0d2416f484d801a49ea312c7a111b9117622e884c84431894110490f8d2a50da482c41b245923eeb78967491eb1d9cb5b46b1a7c61ac2477c21d27c920c6c1e982e8feb0d943fa482586ae20c2322c36129f918e619086388c5f00e441246218b6e61222ffd62b30b117e630f8620859b003416645f1865a5fd21a8c36b2e0d0b7e1a8864483eb1e749fe41f38af215ec5e6857518c2620456795f516b905ce99583a3274103deb5e940712dd009e4e885c280471e7c0b9401d86d61a74a1f401592a2008c00a895119ce009c00e8d1b2f6d009e6738363003a349c6738919124a078c47a401d9306078c00e89f0804707cc0fa802705290056011895105be005407b42df83e607d414a80f781ee241214ac7672fad03de0f781f3128a343c1b1862f1a1e0d8c0f781f3128a007469d89f513e217c414a89e68047008c69388ee8047254469381ef01ee008c4bf835912560b7c18b8c4311f60c8c48742df804624ac2fc897f03de0b7c31785f1124a0a5448745f186b233aa07bc1f303de0da413b80f730de17fc2f8893d0d3d25161b48a7e927f169440f4935807249f49414027927a254c49e8027002a251449e8d3118c624fca3f8934928b24fc1978934802b005419f893d1a4e0dec4ac894d06e20cfc0f981ef1396347c13b80cd1289256649e8d27130624f44a9d47f12a334c44d1494d929a254438489ac92a307d40f78317129a0b844d6494d862e07cc0fa8d3118c652144a8494593d61614a4d40279a4e269200ac33f127a00546938c8c802b4ff449f8945002a009c0fa81ef126a05ac79f95a116ad251649e85ff0be2257249ec02314de0dfc48242bd86320a6c15e48ff8e12177a07cc7ed111e5832011c015004624f447f8d1f01f124fe2958918927b07cc0f788ff06d609da485c57b22b51f06193940e861b163495a42958c5e0a5469d8359002a009c69a837b187605a43e0890b061a1c6c4bc83752f4a190a186c1f103ea0c3418b8c5d12f1242e2bd882f10661fb48b288612bc6259406685a12be617142a1849b2d96254cbbc89588f8334d43998d2f127918be14a801d1a76261c5088a170c5e34d44a6462f93fa18bc48589508c5f0dcc2bd83591a565da4317949b0dd620bc4198681019a1fb44309155026e1f0450185912e920ec44cb89ff1416150caf947c186b22894bb442959a760d640f8829503c61f045318a172eda1fb4417888f31a629c449f838b12e20c5c18c8c3514591f063e0894d121726a463b890a8f83078c8d3895f03c6469c0f881f50f82251418c896a928b078c8d3835903e207d44a2976912d757a4510494583c60d640f78cf7105d) (ReplayFast.packedGroup 6 0x3fd431184231fe2397480180651f5a193c42692db106e01cc12382372db23e8c7f28fb9016a001c0bc98a505660fc42a78ce880cb022c01880bb1fea3fc40448e7f0846049c003854f0a723da40328fa3288a23bc7dc412781763fd40448e7f024b09340fc40bb8112049473f408da5be3f5a045c0891cfe5754116408981123fd40468f6901163f5c03f921a8117022c7d180891fea00c4029808d1ed225147d682231fe1023601880891fea3fc40458fa3288a3ee40418175035e02347eb85390a9e40e47d6824116b1023601880891fea022c7d19445010605d40d78fb90c46014c20a921b2886514472e83c500363eb480184db0a5e0ab480e915d02d1022e0448ff501163f5ca2181d6811702247fa8ff107f20184093803300ca3eb40468f6901161f1c3e29213250e4bfc31f8fff01763c2c24081451fc902ee14593c3074a04fa046c0651f5a07c401880891fea3fc409384430066014c094883b00fa3ee40159565011a02ec3e390030fa2397420f8fe509f607c449780d51db1049e0eb803101123fd47f8805328a23f5c9e49003011a3ee431183c3083e3f941e384db07ce091441d8f690a72153c40b8c570f92481424f8546811b186c01995650566453a044c1fd1fae0224aed8fa2811302340448fac811b02344e587c4811b07e409383e712a23b64018808d05a211a4047408d824e0f9c32f80830062023476c84131f5a096431e853d12a23e8c981933504ad104e09383e703fa3f5c030931b01123e8a046c1fd01190e16ad1808e85ff3da44978f0a811307f47eb80610c76049c1f380311b8618c43668fff011a3b6401786d3011204fc981860711524d7c80193c92a8e1b8436f845912761e4c14486be811b3f5c31d8083024e0f9c32f8031085e023423193032792095e454935f200509464978ed883fb268c09341f980ca3e8a093c127062e197c0188e5d0eb5049e0188e5d200618347dc81f91f4607bc8ed812709b6092411e8ff11cfe3eb420787ab0d9a228c45388a91ffe1b04902930324ae25447858ed9243224bc2a7854a83f33ee40328fad03f2090c73f803304a200c412b8f6900ba4c6c4da81fc84af07c40298129034201f417f819d005616d412b84f9262e14ca12bc0530f5a1aa4936425183f2075c1218e7f07f60c220fcc0651f5a07e473f825704a23fc212bd5db064e4dc47eb4251881e2d4a0fcc031106e075e0328fac824f18c4464408589f63f92036d3171f5900c6018806d1fea021421087ca818f04440ea80c6810b049c7eb806d1fea3fc41fb863b006207e47d1863100aa07bc0428f0b1b86476c38f84db0b22094428284ff28063da412b823f1f5a1b347ff875d070a2de403780a703ad0e1638384db07ee1b0c79a87a5101216e49c84257a46a0862128c1f91f46476c26d81271fae01b47fa8ff107ee00c4318805509ee400c306875b04924dfc10c8f69055a0e12093c25700630214785806d00623f5c7fa8413024e0942209c7cb1fe900c673f806d1fea1f2c2098f3d006201b48c88ff4882701b47fa81f91f461b347ff86310c1a182c801813f08c219d434f8777200d0946209902483f30214785806d03f209d409f8e7f00ca3eb47fa82511fae0fec36b80611fca4c6c3668ed91ffe030408a87e084a301947d68ff504a2196c145933e83f33fd4092c08f2ace1f2a042c125010a39fc20b842103f1021609283e7010a3e8c0368ff51e7a00f4a2f87c7242622b213ac6d31fe904960428fa300da3fd40928e7f00b61b4c09f88c31db24c6c13a86cd07f6003c7ff91f71fad04960248275024a3b62184d3171fad09d630880bd126a1b4c2219247027d0496461808f8da604fa042cf3d0c62021401b80311db239fc12b8fd709023f94210850a810b18c402a80851cfe09d411f8073024a023c4d54275810a39fc318806d1fea3eb492b88050fa2095c7eb84811fca108438f850b088651bc76c425780da08b67fa822d024f194c128408580da02147fa408f9fae195412b4085810a023c4d18fd6811f1f9c7d680830c6203fc369848d090204fc7ff8fe5011e19d432a846104ea1ae434f811b294212fa042c7e71f5a1c7c98b8fd70da6120409f84611fc901b679e806d1e1602147eb84152baa39fc01894431f5a01947d180552436476c03f84db1ed2049c94e955f1f721f1c12587df26225df2042c06d1e163cf41848fe51cbe107c76c8037028a4d4c38f8e7f010a3e8a0a2c1451f5a397c76c80bd083e188c2218461027e03543ea87ff091a3ffc9c3824120163e8a0a2ce5f1db2107c32380651f461c7c2218144861301b427d4257891a3ffa0fccfd709023f92036cf3d00da01dc037807b00f23da473f8fd71f5a00c47cc8ff080db01b47f841198d9204fa036d21b1fae01b47d181191cfe25347d68f3d00625e5208cc055049a108cb4d95d51fae108c31189af270e3ffa036cf3d00ca3eb40368fe5283a107c7eb80851cfe091c0248256810b00f4030942d010a400c3e3921303f21d447dc406d9fe23cf40328fad00da04641848e7f048e012405943098106102c5628a97048a06c208ccf3d00da10547eb847f1ffe2344145824522a62a42036c49b0c9e07c401e862300da0f9c21184151cfe048c7eb806108fe26d4a168fff027e400c33a965108da0c2434f406d9fe201b473f82472baa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196036805d80623f2401f8ff500ba3c2c30792570d82228c3d5405d80ba04fc01f8ff500623f240308fe5022e12f422184671db200ecad891cf114a3e7c7f84061807e26c202ec03f04e9016e2fd86a2807f016c7d681f91fe2017473f806127de3f5c73081ef00ca016c7d680311f9200fc79e9445266a020c801850d0a72186427392a500e204a4405884707ca473c043403f816a00fc3248fff00ba39fc03093ef1fae01940188fc909d2016c7d6864728063da40358071026e39841108363008e400c17186190e963b2c2868085091a02cc0818f0a80d7017473f806127de3f5c023937f084a30e201fc05d1cfe01849f78fd704420ab4023806500b63eb40188fc91b7e370403584251fca01e4a2292531e7a400c29d803f247220e441e883f250e1f4c45b92a50902153c2d3850f08f63c2ca0081131db2111c06b81bd037620a446b81fb0bb901e6035807900ba39fc03093ef1fae39840f7806500b63eb40188fc9010a143429c92a5108e212c8e7920527763cf499a81291016400c1f2861909ce021e3d98ed8810b017473f84251fca01940188fc901063cf401f80b52006129c8df408380b63eb402e8e7f00c24fbc7eb86471cc208841b1806500623f246e193352006139ca018f692ba208e49f5407980ba39fc2128fe527de3f5c03784fa80d70184137406580ba39fc0188fc907ce3fc41f5938d1fad018602e8e7f00b604947d6405d8116016c7d680311f9200d4030903100b9018601885ef1f91017602d8fad00623f2401a934900ba3e8c02d8fad00be00c47e4803500c23f5c0328f6900fe3fc490793371fca400c03585db25f901ae0188fc90756505c22284471e7a04fc6c68ed880cb016c7d6805f100d018e03b80c680c3016c79a8fac80bb075c02dc0311f92016c1238e7f0bde017479e80311f92016c1208fa30c3a091c73f81f100c63f5c030862f1db2019418587c680cb00c47e4803528be205c17f406380623f2402d82471cfe00d41228fb904823e8c03187c7242650ec05d406380ba3cf40188fc900b6091c73f803504823e8c0f8945f102e3c2c7b4941d125e02247f2405d80623f2402d82471cfe00d41228fb904823e8c9fa87ff26061224785805d1fae50747f28401090501761f7908280b7018c73f80311f92019479e803f00ba3c2c02d806b10861f342f7808680d701740318e7f00ca3cf432780311f9201ac09f925f028a0f9c7dc81b109062a347d195bb023501ae0318e7f00ca3cf40188fc90c2a51647f8405d80ba018c73f80311f92019479e803f283a3f5c1f78061010e1f1c8e79239017501760318e7f00623f240328f3d1fca100402e8fb909063e8c0418079127a0134091806a81073f94031805d00ca0484035c1b1151901760318e7f10763da402e80311f9210040328f3d007e021c3e391cf24720502031c0311f92019479e803f0c9e21347d180631db201ac78580831e163b647f280311f92111ca3787d3107a498c1fe8ff08107109492f813f01063f5c48286c91ffd020e0188fc9049e4752035c0730c9e23447ff806b1fca109492f811880d711fc069406380623f244268fa30c3a01ccaad864f2db20de417580651e7a010c041806311a20a0c089862727e24ca40578fd707ce060c7f88f6900d60212041c4252b39018e78580731fca020c03180d3a6e63f5a031cf6900c600c47e4884d1f46187432796d905d6019479e83c907d23fc4042c54f26b5020e02180311f9221347d1864f2db201cc0328f3d10763ee448f8fd707d200c44d68fc880cb193c0f880311b8601942868127010639fc03996d9008a208c7f8955b06f2153c094819f10160c1401583a303be099c2b2855d0ace0d4c06581c7073a49449364083824e3f940188fc9006a10040418f6900ba02147d193352006186404387c7239e0eac2228447027e56ec76c408581063da409380851fc9022e0458fb8810b00c47e4861d080200d49ed881681070194286864f00fa020c8f08fd6810701f41128fa310763ee40188fc9024e3f94200808303e20f2403080d31e1610a4042412780623f240bc8e7f024e10647f88fd700c225e405d41279fe205e473f80311f92019428683e31fae0fbc327925f027e07c42a7807d044a049c7d18f0b05fa09420bcc0650a1a10944118ff1000e153a0a2c0311f921d447f89337200505063a8900280cb0194045c753200d02167f280ff00623f24200808302422b12032c08b1e1602140328e7f024f0c240188fc907de00d4a2f87c72426451c2468fa3224a3ffa045c08500ca39fc0188fc900f223441128fff1f46049c7f2941d1fae0fbc030808a824f23447ff847f061102167dc83e7010a3f5c0408ff1044a3e8c0188fc9028202ee80180b58e9a401a042c0651cfe01841f380311f92021403c88d1044a3ffc7d1808b8c7e0f541858846810b3c2c04280651cfe0f9c24d8ff100c200c47e480351b7e3704243848b124625e43e387c52006473c9099287266a55cc7d185db136a574c78284dd042501960f88073008a556c03280070252202c212841d005604147f284fb1fad0196039955b0c9e5b641bc884d1f4601140f880311f920c3c152802b00ca0f9c212841d1fca3f5c2408f0b018202263638ed880cb3fc40188fc906120f241f58539189900c60188053011239fc0458fd70176) (q (ReplayFast.packedGroup 6 0x245c3178541148d196e245830d0cb6162c51986b114a912d6320848b12b612d42c5830d12aa525c35346b1894a1482353c4a50a4225ea32dc65b25691986af0861d06ca283232dc48b093612d42908a548c9700042b846478f461dfa320c30d1222129466f89310a4316ac1c883930a4118fe1ee83df0bd2003c1e14639906a317231ac36923de037c0e780f105fd18be1c7839121b243ec1e083bf001e301a30ec38f072a530c378928c8c2b12f4967460ba5da14d439a902488f711eca394601a65a23ecb278f6c8bbb012403a80b08a5b0e3c1c985dc8a2329dcac38a0c891714b424586012942267c1ba85108c0314b447c837f07060dc44fc851187220e4c25085ab0a225242296c4ff0916266c4f0948f1259142e3d087e889ff0e3c1c9868d0b060d6ca7588d510b21284226448b8886122c28584ff0c0224c4296892c891716140d993930c1652849c9848a8c131d941ca83930c11122e24589f88c17128430089f68c1316a4a0593dc89170dd43b28395072616ac2454601871e0e4c23e45f9a9d65f94466430d8b6213ec18684b7256a0c342d88a3d0bf21afc25b85730b1e27e43b28395072616ac357975711be1ec40d98e390942263a2fec0a903164bb43a481ae8bf314f4186c30d0962126c1c78393122a13fc498852d125a17761ad85830bb914b62c6879f06a2240227fc5ab0a590c3627f830c8be71bac277430d861a24b22f7c29f2d9d177634694ae8bb75334a61455b853e0c7ca79445987621164375962922461a0462d926089ff4b3c47b81b3248624c42d884fb0b5613fa2a3c4a1284d14f625b92428a771bac3b986812c5114be5239507132914b61c883930a161486bab85118d5e217a287c0ab0f1513fe1ca839309fd142e250891489ff24542c1868d10d513ee2c591f089ef02a40d444f385da418a26ec68d2b2d11f6346847c891b1d8c1ca8393105221ac47286c90f11122e4148c228913267c52a95f51261121e9ff855a890716d4a40448183f20782203c40721ba0fbc8824407880e0fec862447f88a64b5c919447b87260e543d8447986f2544a232c36123bd11662c8968d118a04dc46b96e32631112e2c8870722461404b8a84cf0d22034a224c35b2c765b0a223c2b3276a032a222c149056505ae02597b102d5107e332820122be17e4a1282650dfe034a20cc4613079104e0c4953d034e040c0838140825b04b42b843e592e24dfa1f1c5170a263dca1f0c5df0f4905a6015816902de037cc0943ab80a25df21d4c34723410e9633186650c9619241d586650cc60ea4627865f0f060f840f18bc5158a0f8c1f28c510826312434683a48827457460e43e5a8fe541c46794e287c717cc2f4874d0f4a258c4bf43e18f06199433183a9189e197c1f0874d0f4a1abc25383a5310a1a042bd897f17890f8632496f887ab042c14843abac86314a1d4c6650cc62b149c98c28874b5d5c35784a7115d0e8e7b98f770a263dd203cc23f12d5005600a807880bf005402f422f802a08ba0b9c01502e50e7600a892e870b00544e9430f802a24ca185c01510f50c2600a88be8607005447642ff802a2632011c01500450bf600a8a5285e700544e142b3802a0ea2144c0150891005e00a8016850300544224275802a200a137c0150ff5095e00a87f484a300543ec424f802a1eda126c0150e6d091e00a8722848b005438e4241802a1c0a11cc0150e0108de00a86f6845b00541f04225802a1bca111c0150d95084e00a86c283fb005435d41fb802a1ac20fcc0150d4d07c600a864083df005431c41d7802a23d20dec0150c6906ee00a860882f300542964145802a14820a0c0150a2104fe00a84f2824f00542254125802a0f9208cc0150c01035e00a83a281a70054179402b802a00aa063c93b042d02ee0e581cd067e02d62ae81dc815f1cc4b21408f8966048a046c58f25dd022ec47983105c902261b295e0810f549c2fe911f080e3ada042c5792892530a041c37f05290206102970c80f31654225916680db4dc4c4a406b8b2e1e02032c7a3276d0186106874a80bf043c086802b0e025faa01fc259008e094a018c60d2b81001e01f8ff500623f2400384071cfe0ffc7f283ed13523f5a02ed88b2fbd00d623281dc800f3fc401f8ff50d9a3ffc047803f00620174003842d00be3eb432a808123c23f2473f80351fea19d4ac995cf05160a242d98f0b0f2e517c3e391cf266e56c480184432521017e0188fc9007e3fd430787ab00ba39fc0188fc9007e3fd402f847880bb00fc7fa80311f9201747d68ff11f3e001c0308fe508363f5c02e8fad27b2228a02ec007007e3fd402e863b1fae106c3e5405d80623f2401f8ff50c1e017436686d71ffe3f94482808d00623f2401f8ff50c1e22948e783ad09b6228c943800708363fc47eb8761282e4bfc8018f3d1ed2067c181812910023e8a02ec0311f9200fc7fa803b1db201047d1823f0709001e02e88a92606228c36080651fae00c47e480071cfe00d401f8ff528be3c2c812865b27523eb2032c0311f92001c73f8035007e23047fa405d80623f2401f8ff50c1e4b7c3308fd7007e3fd431e806c800f00fc7fa80651fae18ec02e8fad00623f247f88007047e090c7d18fb927c2206c79e88a511460c0c9438996800f3fc401f8ff500ca3f5c31d80311f92269c00382811e79) (ReplayFast.packedGroup 6 0x2ee3d580ba8aab246c00f89ee818b16d4b1584cd0b2a15548b381cf0a060734385833f068a0edc45d81dd018a05122aac5b5099a05440b1851d2a9e051401583d9090514762da84cd0b2a076c0ef891d028a0d2c9d344998f6e23c219cd15d12810cd619a84990672155428e87010c8223c4a9a833f22ae246c38186ad1219190632080bb12821e5e1b494748177062ca9a953b01760d1c19f8107039e608415946418b4a1d9432080530f2e1ede00f89468c8304dc32087b70b2a05440b185518b6a1cdc0ed8551123919061c78e0f0c811ede4b087ab82aa1e5e0a487372a751c063808a0d0e0629644b391ed13b11c064b389212bee276228ec51d12e6147419c855509321c043cb950711e113c61c783950aea13c23cbc5a50eca0e3c1ca83930f2e256c2bb85bf111a223c4408855089a1a044bf93c91c1d1e5e24f895a8e03541424c4673a2ba275a297c38f072a15d433988b48a3b155424c83350e0229cc49094df0a5e296424f851c8e03062ca9a953b068e0cfc1bf870102aa052439b89068e03541405d81cf125a03942af81350e6d155624c830d12da249c186870114fa1edc186815702b21552380c30d0b3648f44ee4661861a0c644b69171145519061ca83930afe4f7c320465b82b225b2320c38f072a15fc278455181b20512277c3830e7a5b3219cc499066a13bc2a8864114e61cc432d8a51125a0c3453e96430dc24e843558a6501fe168c2ba83388cb70c3453e85772c864e8435580ff0b460ce2320c30d0c8229b4493830d003e27ca320c6410a5b12b429646418af219041c1865b2a6a256a32dc65b122e23c232dd32d0dc2066400f81fd13ca1c0c4f74641948e2484370866114b1187644691d307220e4c2d1848e8aa30cd453b8931003e27e20a7c4d5032a053c999451fa2ba278a277c4ef0aa21e7428f455189de599428fca552a0e24c2277c30d09de1e745408a77095a147453484cd0e0e4bac4bd451d8aee0e3c1c9851d2fe2113a28ec38f072a215c433895689df0db4a71952327fa1a04375966508861544186838f072a0e4c5408a6909de12b46b4886889330c344cc8521133e0cd44ca8917126d0ce61c883930932129c42e4335866a0ce428e830d066a26642d0839507220e4c99693a102ea03fc28f88730f7e129c248451d933e196c47b898b031227ec4c24335861a0cd449383390e020cd428e8915093e541409b815912365fc4320451d925a147430e87970b42245424f838f072616fc447890110aa0da4a7f844e8f2f0c34493465b8b520e541c8865a8c3b1874496479390aa4e8a30ec15902ae147448d861d121915563e58a5e866b0ce419a8487a2ae546c1a0833f01ca0364243451d861a15e42c18a4c890f5a6439b822d03b10cd619c8701090e5414aa681490aa214742aa86a70f1629a4511876506691556a828137071e0e541c884f110c621a44368859303a54140a491b7019a55341c786a70f1615543908897143d15561c7889714a91476a828149026e5534186838f072a0e4452f84f10d4e1e2c4318a81145621b42d487210a391546186879314be15f45264487861a1e5c2b985510aaa34448bf848714f91e5e186838f072a0e443d5813702aa05243cb8a7d14ca1cdc3c584f1274228bc4318a8710da1c84c0e47978f5605240aa8137071e0e543b187c509e2218c436879702ae0c343e487cb8e06284a3e4c14902aa0e4444581750f8f1cdc47e47c5861a297c39b878b2742288c53483358e420cd23d5c7ab0f2e072c1b489d68f571eac3dbc7ad061a1ece0e5836913b91eb618680eb13b91eae3d58a510f5a039406c822d13f627da3d6c391072607340e580bb0aba0cfc0ba81df01fe127ca9c47ab8b420e541c8879729de072c1b487ab10de147c0ba80ba8f570e3c1ca886509de1bc44e7479781ca0364075822d13f627323c9c5750aee290a243c30d14be121c50947018672166438080ed12061b1ebf6814903a20cfc39b81d9123a061c363822c8e6f041c39b478baa7a11ec39bc10300551c0619c87010e6e1c8e0ac91572fda1c8a39bc92d12364f8c381890c8e47546c1a080e12d3208b4015833f2d56076238ec37f03f20762381c57f0c39121e3b1838f072a0e4c2bf86f1090d1c061868927067214848db954d1262038437bc22d26590ce6186896d067215d42bb857912c2256c4b987070bbe250219cc30d12da0e441ca83390e3660743de88910b4216fc18684a712d90ce619c897b265a05d41c1830d12da16841ca83910726147c43987bf0b6e590c0ef86ab01fe1262379c47b06f616540ec81df0326159c15984470d9511ee083953286730c344b685a1061a25b41c883930d5e129c42e848e866b16841ca8391303a11ec3de83372a050cce1ca83930b860ce4446833506662202290c4a70a410ce61ca8393004e0cdc19c93ce8dc317549d046df8af2170a365c12726c91b1e2b384468bab041c2ea46c386da166c427892900a64f241e3862912fd1aee3df963109311ac61ca8391303a472c4df46a7a65a46dca82839d274119061c783950726190232dc3770e4214743de950288f70e541c8847a8c8315f4227893909e118beb7f8587276118869d092190c4117560818127120512d6a9b84988917050401583bd0a050c3632084b509160c3432d85af0f4217549878a331486))) (q (ReplayFast.packedGroup 6 0x8dc2db9171161e09d41c8877111a62b2c40a80a1036204dc0ad82bd16010e461c88b2f2a9a61ec1c9d4a116590e462c38583156a5fb4590423786b20d6c55a8237165d0cce2c88289077a4c620e3c6570a3d02d6290861d016a071c2bd81b3072a0e4c22685a306660e44543876311022234b05867314a90e461998707038e113429085a30c8229542ef89e28667071c22685210c3a02d41c8839312f6129c19991eb13f203fc93343338a421134534861d016a071c2bd81b3072a0e4c3048499279e14bc199848d0ec604dc18b8a19150e1c244e387fd13c5113605a84710e62590c355844c88e313fc33b86610e3611c430e81c7144616f45134471891213fc30e81c70cc21c6c05a83590cb65da418c85110b7a29944eb861d038e198438d85110b7a160427f879d08e21dfc52145bd8a7e1ac2238c61d038e12b423885c10d0214fcaf38a088a23160424485210c3a071c5398a0d0f3a1444af385970d0211c452344898cc21c6c33b84ff0cb6160405a83610ec618740e3857b03660e541c883930b7a4f3c44087b1026e12243f5888d119a21bc46291d914b2288c2a185232ed228dc0ba83172f3626ea33bc7330cc3590c35580b5089b18740e3857b089913fe27f86610cee24b44f489f68cef196c30e879d03ea58b4140889f06aa287c1808a048cc3187405a81c707220e4c24f93a101fe47aa27fc67709fe198233bc1c70b4619ce05a83610ec618740e3857b03660e541c988810b7a1fac44688cd026e578c2e288c50ee6033424d86eb0d0252d2330c9ed13d2245232dc83310c2187405a890b038d12662908499038d1906290861d038e11c434089e306d64962317c70f2e61148629081c68c3b02d40f181c68c13071c2d085a514ed17060e385a1016a071c2bd839507221704c0e45818b46071a28fd1e1249613c603d92b0896b0a9cac0448d838e02d4bb6813d0fde219c278430d8e6a1cac06941c7861a25b418684b5149a02d40e3858114be161c2468a7c838f0c344f9830d038e2a0405a81b306fe54d44938a6d1286147a25ac30d016a12d41c98395038e2a043b281b30b0a20a447297568b7b02d40d98395072618ba28fc609145512d618681c70b562a020e3c30d0a3e29b40e38a7d265a05d42db838303be03fc3ce85a7072a0e441c995ed0fd21c6c35584b50a45147e18681c714fa13d63ce89c4871f19dc8e843358d321e020e3c30d038e1aac1c183350b4e29b4a9a896c866b02d42c3876303660e541c883930d76220a0e3c30d124e590c38d873114da169c0e3817513e6042c95841c983162e220e3c0b50b0e1d8c0d9839507220e4c9d740b5861a0cd44cc80b50f6604dc18683350b7a297c4cc80b5236e29f42bf851f1426055c4b640b5861a0cd44b6830d066a266405a81c9026e16f452f838f072a45fc509861d22e228ac0e38a7d0afe1bc427a87c30579071e1868335133202d40e4917f142618748b88a2b053619840a4804b0d4e2a0418691711456071c0ba818b257229b20e3c1c703b518761868335133202d40e4917f1426052402585b50b6e29b454081c72a7a28ac18c829b257205d438e89f2816b0cd418689990c3a157c2ae89dd01e2037c4b6822d016a076c1a381350c81187619a830d0c3a26622dec30d066a26642ca85bd0c3b249c3d681cc8b7b0cd4186865b1331071e18681f913e5058e0e381630a3a0e740de807b090516ee33683308aab16d40a281e0891b1c1c2ef89dc866b0cd44c283350a4212344cf452d83f2077a246c33513d223da226c4a70899122624489608673129cc4c43358a42123419a833914d214fc4bd8a77017624c219cc33506721234353852c81c30384079802a8a5b2a1c532853f0a5a25ca246c3390a42123454389732a3624b499693a10302039439b452d922e29ca246c36d03ea537c4bd4471871e0e4c2bb84ad13210d161d884b3224611c219cc3450671122629f8966867314b419c895a88d71884299444d8c3a456a1a2c44d066a12342dd83450b7a19cc29f87b70d8e245c4984345891a0cd422685bb09b6455ca8d84890f9a0d1423595f50f6e150c2aa46738d8e246a2deca551486245c29f8a468b7716f42dd870282e70e0c0b9448d866a1134296848c8a3f0e3c1ca86f129864a2c27a448d891a147c52a448d891a1f143398a428f8b14fc48b87c48f930cbc8a9449994ee14fc534448da2ae0cfca9a85a302b2136c2bc848d0f9a57d41d889210a862442246c763071e0e541c98da70a0e22044ac444d866a1264246853f0f921f2c3e685790b4a127c22647cd9486121c48a47cb8b4a15e44ad87cb0b7a11323e5c53f12c258ac4a7835f127d1f2624685430a7e1f242aac55511e224441d891572fda546ca8a833f01c2159426896f100551f26af0833f01da1b1c4b089550baa12cc97092608d8f240c07685990d8d123624687c5948e1ede3db80ed12411ede2cc932512ce1b1c490448d891a16f42d287038af21136346838f072a0e4c226885911aa57743b9448d8b4a1e0c2bc876f091a0c343d28dc48aab248429f891a893312642aa8701a2ae0cfca9a4555893216942aa818b2a6a54ec05d833f06e20dfc356870300f6044406081d10abe1c0497647ab86321122381c5a50a721c0638d878711be4594a61890c8c8303040d496ab008600aa246c3750919) (q (ReplayFast.packedGroup 6 0x34a440c55f0fe121ee1e3842c90e70d34b0d4315853e0c5234ac69b0d2a034a41fc83f005521bebbe9765085921a6130827690cf0f1ca3486230c525662432c3692a6220c242fc7410e920b8a163c00d058d13b6a9584ed140242da42ed6fd07ae217438680d304ca5b4242ec20d06d20b9c1a696d08adf06640a28399019510feb7e814f033220e442e819b06d205841228399019615bc21f82cf06a604ac42f830d20961e943af485fa6c21d6c427920c9073037c41c485d8b3661fc3498699061a5bf43da87090ece24a40b082450732032c16793610c9a1d6a42bc55f09aa2902101c20300ad213e331866901a520a63958741105112061bf8480909b134c29b483daf5620f492c4807856e15c2203c40714511f563ea97cf100d212e3ac87552f520cc2423d553121d21162668241061a210e1dd98c4907f0e6494b483d8d321a4c186483981e2051241bc561019520a63da897e900f4e640b7430186ae0c020c7c18f100d1f2e06f87ca90470da42af84d50fe2073c078816e8dd301d4374481b86322e6a40bc3492de20e62409c5b506fe077c0ee819503f1112618c86f10891202e06988098d7e243a403c18500550ceeb77833a900b0e641a9480380560c3ca8747018a8a5bd21c8c5a30e010cee0ab817729de037c015818f13410bc62da954105e20da48ae833b06fe09840ef81dd021a0e440a280f12dde072c3f880510ac609fc1a9910726b9200613b827b0c3e48ba380c4ad01090cee19d8a9082c70da42ca87f102c6073a262c0df019615843f8438781be095a19dc2f10e024574c3187f50e36176ca9d95410fde1ab4a9a83710692062c48b83690b6a1ff406680df02225fcc03d96ab062e14d409b84c5070e2b9c57b87650b4a1e1c46f88551002204c15c833b05361ec421a8b0a900307dc13c8a89158d1ff61b4948c8ff70c6456147f58bb654ec0c5853912324bb403d855f005603043f847ef8bb654ec0c585b5065e5afc0d797f3029202b401580c10fe2157c29a92930a6d0bc62dc87ef06fe54d417847938f26534a3f7c1e315511f9e38d95c505211f861a9805b82564d744bf85ed00b51f6611582548fab006c007816e88d35484234897e8fa71abca1347d186d64ff23e6c51105191f2e078802a8f8b166c0ab8709065a61fcc3b89288f871e743f495ed2f221b8a3dbc79d0ef61fa4af686e38e52088a098c6e3026213623dac6990d26034a3d9c3250e12587a189c89906ae0c4a31cc88f11325ddc31c47ad86fe09841b485db006a1c740fc822d2e02077a01ac181029200d2389c35d03851c0e2c585cb0962192a35dc6812d49113e1d0844e8d6305740d54677819a04dcbea46738312530439989128cc30dd466b465b876611ca2edc369300102d62ed80b48c835d9423b46358d7a590a30ec76b246d18262c786348bcf0d8c13e40b5816a179a2f1c0b51135176e05a87b48b831a04bd045bd83f25cfa2c0d6912076067229dc10f037914beb4098172f9e0aaa290c35f103d126644783958fda4594a3c95e3285e565a153c53b0ee108de8cd8277071a0a9c49d41f183e230645978a9d03e208dca858b010b1e50e4587831905362b7c8ae836923da2c840e78b270b06533a11bcb2f156a2a7411b8b3106ea161c1ad8adf072a2a740f8823716620dd42d8949111be2b2c8b297e30d025e84578846586fe28540ee818103f10e5659094cd29d507c624c81f0872354141ce91b683e32cb417f8b3115e2078c55a8a9d06fe07c459787672a0a55341b682252a1205240fc871d045a099caa2835306a346ac9ae41f195be0bfc54e81e3156a0dd48f681f1164e176c580402386d6008a17fc49905fe16ac59842ff872a2cb417f858d07222cc43cf835115bd0e461ca8b2d05fe0e4455a88f906fe2bc21c8ca9d072a2cb417f835928722c3c357814706320e4217fc395165a119455a858f15be0da48f781cf01e2037c17f8af088cb2cbc2328b31093308dc54e446595be0dd4a4888df2f4a2b2c58082012d250e561ca846515be148424c452b84c25efc85786ab01fe299a290c5b90f06116c2ba8577164e2c8428fc77f0476177a182c3050a2304bc24644998d4e2cc21cac465165e0d6c40f839515bd119624c84650f3a61ec22d8b30891b01f40ce4465b0f62ad45978adf091a456c2538b01111e11943f691650d025bfcaf188c5026e0334375961d1595126655a8adf09322cbc3bf8b2109122cc43f483512bda164c593960d111e1fb4bb68b010e26178c27fc651267e579a24ccadf30f62ad42448b310fd22bc4130915b094e223c23287ed0d02578c066848d16020d8cb4485e2891b2ad4c3d915b111e459446286eb0fda578c06696ff026e129c232868106c2207c59085b9234e5f545934489b0f6116a238c4650d92621222dc4a7089b1abcc424395a2ba2c821c9c26114610e462958b00846f2bc413a83910b6e45c4587932d03024e841b98237072a2cbcaa68ab5089a116c238839288b74cb413a83910b6e45c458783732742060411b8395165e553455a844d0632116c0ad8b0088e3078c3ce8fba889b0c5ca508b2d03c655ea1cac395065e2b2a1cad3a1089a0e5222dc275159602840d8444d8b6e45c458782750dd6113418c8b012d6a2b2a226d3a10b6e45c413a8adf15962984bd3932708b6590a1cad32d0302) (ReplayFast.packedGroup 6 0x202a3d5c3bf0c5a20c2380caef30c21c0457546b38e2e210a34fc4cd0a6601fc98a4563adfa227cba687f50b2624943da856302ce1cd41eb9235097e14e41959401085d17be2da870f099a5cc49c78591318a225400092bf108e1fc22f3c37f0b6a13343b493a12d2207e431983b726d1178eb7e84cd2e9a1fd43da83d71ef1138e2da84cd06c61da45c4873127420e0cb2185330ca6018cb45933f069a179a248c45b199910de409820d01e9093e2cb824e817f10dc05c85b90bc602fa1c7c5a3086a127c24840bf817e17bc21b84cd017261ec1789555071e223c44c88350602138a05fc5ef0b4602fc21b84cd017261ec17885b90bc6555455c8aad0f560c0437588332e622184b058ab08bdf02e455583590b4602fc21b82f10b72178c58285ef0c27207c57e4437886e0bc405c86130d3e223c44c87ed106a5db4180954116191a7e05c82f130f6456a309d87b05e22acc309845b1575184ec3d84f515722214a61443781722aac17885a330f60e3c446888f23a61fb48aa83ab094e116c21b8b06871f0bc48ad41d7871e075a2f7d7311a725cf22f1c4f506d613349fe883d031617ba21bd3a101fe10da238c57b08e110de0c587312c8614e435583c9092d02fe25380b930f60bc43fd80bf0bc61fd42d185c5111e22643f688352eda455418084368bc71fecc3d85a30b8a223c44c87ed106a455418087ed2eda10dc266955509c72a5458981c92eee317458a44378756074c58640bf836661ec17885a30b8a223444791630fda61c48aa80bf09ea5d5c58340bf826e0334c3d82f10b461714447916515f62c14b6197e30dd6184c34087fd017e13349c785070e3e09ea05fcb050ec600dc2d1890915f661ec1788aff0756138c376818b279e0c0c21a8437017e2c1c06a869f0f9e1acc2f147fd8b6a151457f8a930392062c98a8b07000a3b6a3fdd87b1556168c2e28899106a0c04c5947f5899a164c1b58707124a49642ef91c08fe310f40a287efaf561cd442247d599ea3454bb68c148e731694c1146ad89823f6a305c18b0b6a182a041c26101051a7e2d28c1106ea1e249e2854515662bfcbd28b288b8f171c595467b8092491a321c1410a0918ce398846a8bdf1e9411d8593132505962dc81648b8f2aec58391a7166d0f86398874107c116ee024805303510ee61dc842c866b0dac382833486071cc4181456386d6198c3a687b50f01107641f80e300550eaeadb8a9a81730eac05c41638ff62b020a8c68d2fc502e60b18151017110562f483c68613127c5914169ae42219c21440b98172058c2d9873105e20c240b442cb8b46299a161c27d04f601441cc416f8bd2107205cc1630e62590c0cc8839032a0e0c35385b30ed20da42dc80b90b76158c50e816f0ca648cc20a800b05960b0c3ad416fa2ba05ba2ddc2f102d3619c0b440b9907202e220ec5ed0bd60aac93c41698b7245740b2c4c3140e3f6a0a8cb890e6216cc266853300fe16540b2960306d210740a88168883b0da40e743ab922e058a1c3cfdb1f7e3ce43198fdc861314dc1c3882286070c0c29c416f8e622464b2183830ed205bc3368669083a0c242fd96fd0d3e0eac13d416f886201141cc816f059e0d4c165875a8ac720e44408532861310c4334884f061212a6132827c8607590c90c92b0841719ec064844082c7082c0b183030fea2a8a105d15d02c6082c17887072d2a116c2bb8a988607166c39a882906050f6641988612c190cee18c802684174574c3182f108b5058e0b185631545074ec5293171255058e0b183d922ba613417881d316522c6c2a289690e361fd455041d38b6a0cec1ec836905e20d6c25487392e2645c4aaa819b10922464c33855f00f6082c3e5868110ae09ec02881d289534574c26833b07b20bc425487ad0fde2afa254c35b06ea1694c33802709522c343dd8af889530c64549433b87b24574178816506762cdc5928b2b163a0d6c2a284a90b8e5f7444744bb963e151458b433b87b245740b2886505e216e419d84bb309a619c2dd8b2916462c6c1d084a9218d16eeafe888f22ca5b0cbf186eb0d025794546443f864217ba1ecc3d9087e158e3d68af6887f0f6417895350f5a54ec2ed86ad0fea1fbc1a483710e365f3c3fe864301be239c5738803106a0d5cc1c43d9818a2a8caa083d906ea2a8417885b9087e158c3d2835b0faa20bc8b28d2d0dd61d542dd87588fab0e2c18b875d0cda2a322b1c3750b4a16d4550915d309a0da438d878711be4594bf1868103b6077c41c87ae887f0f642da83690b7210fc48c889b104601dc41c81d50a661fc40e585630faa09841a987a528f6212a21fc3d906ea1694550915d309a0da438d878711be4594bf18681104610fc41c8195039609ec028816e887f16d41b481dd0a6a0d241bf807b04fa5f3c3e543d995424574c2682f10b7221741ec843e90bb053c2da8aa122ba61341b482f10b720f64b778817113607e441c81d50fe2072c2b187a500c60b3c44843d986ea169438d87870b4a239443085c511be459436a97e2870f14e444183d9070e1fc221fc8a7087e0d2426296ef028910fe4538839123216d41b4843f03a6157c2b0853310ba15ba453c9190b6a0da40f085392a5a220c1a483d90f96074c0658244914b16e462a489b8a72220c03d87cb0fe1224616587589107157c8c3467f8cfe)))) (q (q (ReplayFast.packedGroup 6 0x586996847b2742064c15981610e6d0f4e2bc97e287a30f441e980b480171cccb2187750caa0a7c1be876900151c560de883113f519e6ba687150cf20b8449d916a8f83099c01544ff8f6e0e0c3f495ed265a13fcacf83072d011bce1b2975111ba1f94159873703a215743e041bd88f61bcc08181bd0d96049c1a080e5056608e4a4a40d786d2035a1ecc5a307b1189e1c187cd256101360268626891b0e0c3b482612d22042c81d92b1091a0a323bec4bf0f3a3f9a06bc0eb265a4e844b880d703951dee1b187690f3a1c24af3877b0d261df2439c16702a608e439b92b090df207c5f7486783f228fa421c737108521960858a3d08f627ec2ae85670326111c12b4845853e0dec14a826306c65a04422485d869a0d0c1714857911a458c9ee8ad6909712fc7ed48498d7e26e2423d6eb11191f9e11387e7302106fe10084bb037e0b92422c3210e125a74ba88179047250d228cd4c727b90cde446888f22c6474c3b284350d5e468ca48848f0a320cdc3d8484383b6574408d483786f6077c0ec855d106d20fe24f87210f9520f6085972b13f520e69ee8be2906f11ec3798193056645ec08d8045039920c6aa692c92a0920a62bd845a90474794092836b23560e3202ec05d101700b45474809897e449a02ec5b5147a0172402c3132c19200e51a811a846f0de41b4826101d608dc8f247858742529a38bc2690d711b5621684b889d7169427587848bcf0f5c2f342118e2e059c10844c58d1a2dc21ccc13f2ce50b061cc82c0868b16441a243e583460f9220fc32b083d031e31580c685af1b5426242c785ae0b1a234c04d08d11ff61b188728ff714fc4df472d805a07c225ac72d0969177620b85dc8feb098485747f18c5a22ea3bec79d0ef91f2e29f88f28c0b078c302476188061d823d9c373195d1be61ba8af68db715ec1ac802680bb129c02e45958af615dc5f3444984c6099422040c58aee15d45d4405d96f62d84062805d0b2a15dc016981b025a55045c18b7d16ea11245bb45958aee168cb05888f22ca124659e84dd1705017602e84f5018a16545f3857b0921165627a80c50aee168cb058391911a458c15b42bbaeae2fc215bd7571709031629b85b52a8201741f082b7315a2e0c5bd8b8515222ddc2d1812d16ea0c6414d82bb16fa13342ca851d018a305c08381030002201a15dc35b07221bc4a61942b11a62354274881510b2529c44b82bb0d0203340fb827b16c1166e0a281dc8aa3011408d42b78a6e01744e280af27421ecc15b86ab01fe04b45c18b7d16f62dd436d91fb298501762da876700b914de0f18b3c856f16d42668595018a00042b8851d0206041c15b8a57002914762ca85b50a3a039448e412d8b6a053c09680e501b21cdc22ec14503b504b62da814f02c21f1c0a287370f8101762cd91b72a9a01743d980d90aa2051409684d508ba25fc3a0853680bb46dc1b6859b0f961be49fe802d00b915be39b856e82c30d940b081ca8f9716d43b394e30b3646dcaa6845d025a15423e0c1df069220dc48e47b3805a2b4a3d4c7490a6d198e1eb86630cb91c0637288048cbb1cd432e46dd8e3e581c13c46db8b46519a362c55f0aba14d2254d33f095116ce2d996c08d5b098c065469b8092011428144a989521af230dc07100ea52022f7c46304f500ce01989b48bcf157c2ae8f788bc706c49e4842c8adb0124c4f45638bd24f1a2adc04b2fdd138e2f685f50cdd134e52d84c58d921b4c88e44c3a47609ea25dc2012cfa464a21bc7a9258214e21f0c5790aee2eb21edc6dd0d890ebe5be854516f10e1e1ed884f313a14e219ec42d10de594413c42f18ada5f0c1a942c180561f2c065420f84c61312106c40f08063a620ffcb9d176629ac5a640bf86c2237c1d788e481731c2416088ea80c7109c024842e805b00b405f806304c20d8c21b402d8bc6083c03180b930f602fc17885b90f4a1dbc47f8709097e129c7f182ad05e20dfc4099535005a083455180090e72186c36d833d03fd0b2617182c1aea249b2107c0bf2dfa018c9248223041e0bc4398800704c20d8c05c85b9122e179c13c82770d3618a430f964d02d6129c1c341658b72129cbdc406382ca02fc2dc80630582134c40483e08583018c0b280bf11fe16e43d282f11fe61afc800890f2dfa17bcc33884f0d9a3fda031c0bf0e6216cc3b4836327420e0c996964300c65a2c1a6836304ee09f416082c927861d6a11ac37315d105a625386ac82cb0bc427180bf02d20cb417885b9046a1cc42b1816509862afa11ac5b9017e05a42ad82f1046a28e425d455b8ab61f043d987a4846b0bc400380bf02d20cb42dc84bf094e3ed426182351f520bbc56144c3865a19b4056961689770cb40b2c5b90986281c0b28701097518ce1ad881e8ac7158c3d2416982d21cc438d80b930f60bc42538739154505a60b485e385e2138e2dc84bf094e3f9a0b4c0bf0b7205a42da85e309c61e920b4c633017261ec05f836305e216e425f84a71b5a05a422d8aa282d316d49d0932d2c8613d403b97210416167443385710a4e05a45e384268c6716d405f82f10c663fccc3384cd0d3e1c3c299920d0ea918ce2da85b90fe213342f186330f491fc6178986702c91f3e7f48fc127063f3a1f0c32d07c20c34386904b0ebd134e97684d3031614e419688ff0f4a1d643ae870d0c9a) (q (ReplayFast.packedGroup 6 0x2fc1c885e2817f179c8aa81370d7e15441d780bf0b2e61fc34b86912dfa1c2418680d3109e1d6c3318387065608ca05fc5a303c60adc5c180bf16f9179e0f1857b31a9178e0f1857b18b1104e1bd829f2a7a0c7c0c496e508f6104a122c3630656178a0b0c161048911ce259845884d702bc39884b3123218bc9588199051211cc1d98145087a4a5c13584750bce1af2317c4b3020e1cdc144865a8b67488c317869f23ee4d82277c19326d50c561c197130b6613bc39e819b062a0c74468426384c64a5a496c737023e5b740f0492b8e1e244e2688153271d0a9e2bc853f0a862d1c1538b4291d30cb44b796bd22e6029ca034247a2fe53bc07280d9048d21d6489815b1226062c04d81a888230f2c20847c58af215ec5fd466b894e293a31ac72127ba21d48c54395872a078c5488ae715520cb40788ad28beb4cb40c093a1122e16dc3b485990e4623a4064857109b217d42fd87290c690e56548839515a61cb457387c511fe2114335987b15da08d45748af7125312b439095ee8be32f7c9ee8bd4872b2a44573832d15a61cb41b180f115ea2aa41ca8abf111e08043fd96bd15dd069e1b1832d06f60a7c4c4969d2d0205e20abc32d0e1e17c4a30875f0eb20a8cbb340f182ae53bcb0c80f101be157411681db2ec6069a39dcb2b27ba2c32392c4ad28920542335c3830ef5178e10087248aa31c3cb94412fa5ca012c2a8410993f6042c053981910be060414484b90cda178c3ad409d844e0de419287330e766044a8b84792f32088c0828109025e19ac015809d04b124563b483830fd257b49d089152659249e0538189034e05240aa878a89171644245430b861624341444215a5ce085215fd4c30de204f415f4923a67e17a48da492183065e7248fc3b124c210ec2399739068914762ea851c8e33083438c491b868204d248ac26d3019083648a820d112d24561fe840908163a72410ceb5307e0fdc7514719b1523aca382c0530785030e9bd93630e31007641080c311fe03bc34e85df0efe1d3c3828915003a09ec99a82190f2b026c0d8401d9042177c34e877f0e9e029cbd0801d04c61e5248ac82106d6030c077869d23362e02489d53b02ee1cda123c22d0abe15740ee81db068e041c39b8247026924460829544921b0a940a6949488bb16d422e4909987a0a6c62249078966610a482c0a722ed06461938190920322ec06948fd896658a2478d5ed0fd21ca4acf82812dbd20864788c9318ea2dbc08589fb030e0604144882091f7042c11390af30220f5413491b0842b407410a847691f302a4259811c91ef492c3ad48f5894a283a479c79d0df6493a127c697049d23c622180c291df15740f0460b8c1654ea3cdc34d0eef0a8c51f45f9886a2372209c103014e1adc0d34323814e0c8c20940c38186008c649883d1991030e3cd80c300461ddc41e85f91939221619787c7871242ca3bbc79b018617e466c42c1a47a0da42ed80eb0ac2072c0a480eb0e6e1f1c0c382c0839b05540e640c38f36008c061877690471d94263940b02fd1dde6108783104630ba234c7772e2d030e3cd802301861e0c41188848187008c3cd8885014e0cbc234878f06fe042c42f9819097219b43e4978904b6012c8ee80fd085a030c163901c910b31d40538375065e221407f8546910b046c07380db0f2b08b40d74191832206ba234d1b72a0a54242348795088912d63ce84b48f37008c3cd88ee883f0cb4053841e8f371e6c66d883d84c227ec4a1837f021606040c3883d024a217a3cdc9e9185e27a4197888486fb0df43cd4885a7424cb4b439037020e040c0c08884883f107cb0b48ef993e27a463a4091812200aa476c4a1294d208e4fd837f021606040c38822910b2984015488194720cb4054917289ff1e741b584fe90bf029c08d48218236029c61047958122547a3bcc32d11651ade0a5815b005512d6a7487330f2a0c9c2b2855d0d6e1ad425a80d30e0a60543bc47d18a825a9a1b0c36116751806871913d0806451224ec35f06c22cfa14ac3cb2211008e14a8885052a008c300849d06fe2a42300c4a127421e8461f94a129c203fc3f481f10ae62a843558151086a169ca4e449d91de2a8a248c5b1265a0e0c3128c3f1041008e42f8295291e4e4c2d88023170a23b4bab80ff11be4b4c983916506f612442c687a327aa593c3b3858d06d652cc3d187d1239a54948e84023852a523c9c985b107061e843128c3f00461fa498786010ae62cf44408b8316fa10d42d381b30d1a1272477c37509421abc96980ff286123b65c283750a8f10d4357854691bb169ca8c48d786b62572464d7571699217e14a8a8f27262d8224ec4c710d5113e2be8435093a113a2cdc5b50b350a5654f8b6f170209845d5837f021627ec4f4828d177a01f41ba949111be459442f8823025e0a52461c55d147923065bb872116fd22fe5a08721169122ee1bc8227064a05e4be048b78b12141245ac361130122beba89888915b0d0c133965e83a30acc0e848a78f9a0a5244dc3191681225e864910f080a3ad2040c36b0d320202448d86b117a28ea326c4310c9a10a22fcc35b0bf1221654c939316f522065da939316fd217eb1f8bba8c0316dc1c187690c011c962db8383265a5bc4b64424586ca1da41c185b701ae4cb4b7893a12c9e25c43a58725048a09b43f4885f2c85) (ReplayFast.packedGroup 6 0x2f041cb860516bd0186018801702ca2a3c1f38dc7055a002c1bf8261230a5a4401682cd059e0b147d28f3f200a572c3fb87ff0d82485c91c8fcb076607e438e841d00fe14447ec8f351f5d00c600b8dc7055a002c030803106fe09841b182012fb246b4b48965910ce5c32018c031003e3fcc1698b6c8063059401880a583e211a47f940318cda0dfc2da881303ba02940184061802e371c156800b00c22a3408580890a3101861bf826106c64614b488555021a043c0fc806101e915561bf972b03b114661bf81df03b216d4b9583430ef50e6644691630f290b9e085837f07aa0a34324871685a714fc5b5419982160dfc9328199032a1554151c2890db50a761a6834303f9081e1a683432ea107f6c2f89de81734ee43ac4031876610b4298875c802f0ab400585b9002e07bc14f8321299607f401887a50b6e4e843ba828b06f900c6190829f06ce1bd405c9600802f0ab4005803113d2005c1958a8c802f0ab40058031274227a42dc82e7002e1d1c3368451000e188426084a705163ed47d4829d1f99005e01882e7055a002c14193a1021a16dc44381fb265a0dfc44082070cf20bf400b874b05ca0b8c11f8343051e1e3426b8222840f0ab400585b703f64cb4440876913d2221c15193a104b60964103828b1026590c36f81bb05a658ba173c2ad001627a454642a386fe00b42c042838e1a1bfc3a0873c80630ab4005837f0b720b9c19587a506ce165cc3f86970062042c4fd80890f3602e2018c2e70b720ab400587a50b2e61fc34b86910e120d9c19580310e8e199435c80d32cce0a8c1cc81fd115e23aa018c5b9055a002c3d2859730fe1c241b3876706560dfc28c8679102607c446081d9021a043c39380b105060f9c2348f671f6e3fbc7f480311f552306b6e95d1054223aa28cc69706ce1d9c195837f0e0209640ec879b00fa07f405c42e7855a002c2dc8a8d13f628f404486e7003e25c42ae926d11821d3c3a987a506ce61fca7682e705421e44b8c9677072e52e428c48c18f4a1c24c3f94ed05c90b4e2dc967709820b4c56c488186565ae4b12804524d921c6ba8973289db128c276485b96922ee42bd880e908f2e845cf87cb174d2116c358b430c0a2e9a3e7cb6527ba2dca3e0caa315362a5454b8575095e21c23bbc53f0a862e7a33cc2072da911a629f8a9a842f085c234967d0eed19c6b928653069a5d4218ed1ff0ce1065e0cb831c8ca71f04b9245e59f16146c873431d863a5e120cbc227215e065c18e819304ce17940154291a3ba194c14843618f9e0d8433c47cf87c2129c2e2888f22ca19e4a758b688cf30f8422d8bbe85930d9c33c82c88f9b12b454c4627869a0a7c31346cd8f9a1b24366912c8f9b44d4369912e8bcb081cba785e48f2b2b0c9ee8ad0827f0dfc99c813f05c5199e115866704b11dee4b897330e7f0d343e6473d8446590a380c10f021a0dfc12d82590506081c3934653851a46ac8d4865305bd1b9e085837f04c20d8c1cd80ef2cb20e3236fc07f07a51b6e13392968d7b1334ba5414f86fe053ca9781f92e7e155235dc6351529198e2f685e90e7d196e2bc857b1695024604d8090873b0e740d744998db60c5c24c408f8152023a2f3c5430af212bc2df884718d512661b184990dbd178e35b81b08b6715ec2ba8be88b2b15e422d456fa3b659f20abc5b702ad154628a848e8397176c1b4803522e25bc4b9188170e02072c1a9964326f64d72297c6e7055509963b4964904ca14ba28cc7cf1f41104e1e590e687a7071c9d69642875f1adcc2b4395911e1fea1c8c209309d0e1eaf19597019a1aea199c4a30a8616fa18ac86110b645842df42338a7e2eca005c39500160c54119968727424cb46519037020608b4199857b03c60d648ad889918d2309441a8a61062e5da218ac00b072a08cc18a833397c20b046344315801632ac186c57b048f078c22d4245895a1ce2119c00b16e9055e3ce859711e102fe08381032d320504199873680170e540058157017e091c2ca841311020c541198beb17ce2f8c5f48bf10b4214fc28c423383c6220419682470b2a104c1228709061a08cc15b98d3111a223c8b187ed037e309c9ee8c32861b31cc63c841303c622041238595046614fc4b4872118d502fe0ab830d017e058459e40bf967a2dec5bf962b0aee168405f84ad072216fa186c15703c60d645bd8b7f0b420c345c28383103e2d843bd8b82861b2dfc2d0835903c615ec1ba84ad103e57bc5b08b83108a23020abc87500b9002e1ca800b10ea0c341968157070616dc9d0932d2de2040c11686b70f29055e0448beb08262f8c2dc8bf10e42129c3e58be911d2055c47f87a4861b0c3418ac3830b6e4e8499696f1020608b435b809b30ad0c3643a81e30af6091447f845b18f10ade0f1857b08b6335a122c6bf03c616e43d2826b20020b540ab823331a6223c8b286c907a508ce0f1857b08b6334a0abc8e900c70d8c0ab400b872a022459e8063046609140058b60848b2d441228b6084d7078c2bd845b19b908ce0f1857b0722456a05fcb7d0a7e2dfa031c395017e0c543b485b506b2078c2bd84f50e6202bc2d98063046645942d185c3113220d45bb8b832ed20f4c18b8b610d02626a119c1e30af6345a031c0af0e6213d41d78919096609ac491933f278603bc1eb80630a724d842b740bfaa82))) (q (ReplayFast.packedGroup 6 0x7bc063826101fa0cac2aa891303f103f61b1826106fe03d4086810f03f21c9c9b5800d2d8903d6130837f03b2155439f9482818f16441de816723ae14244b896e8817315ec2bb8b448097012c1958b4e8097005c38780f505d2012c547962b00ba0ab4005810b01724ac40cb964f01fa0dfc31380c707c216dc01985a10b72129c2e2888f10aa2da426294a7073e141c0a995d1125a05ac0ce40f580960ab4005837f002e1c3c547962b021602e4958805d0c4e031c1f085b7006616842dc84a70dbe1714447885516d21314a6994a7019a0e7c28393692246054c07a877506fa21cc14280ca81eb042c1bf972b125a5b7414e86d4818f1d9c1b382c906a502e602582ad00162a3c00b962b00661684085870f06fe0d84ba685931366233c35191fd0c5600941ea967d065651dcba1955680972a3c156800b13d2012a049d86b112222f43fc8d368097012c1958321055a002c00b8a8f0412042c1bf82910172024c173864f107619bc0f085650d65024e156800b002e2a3c025832106fe0824085829101720cac04983e513f5024e156800b002e2a3c025832106fe0824085829101720cac04984a316a5024e156800b002e2a3c025832106fe08240858291017216e404987a50656031c07a90ef1d6e447c1fd8b5281eb118c2038b52818f0ab40058a8f0216046a05cc3b10966109c21485e105cd024e025832b06420ab40058017151e0824044810b0e1e0dfc3b38367113e5d340fa871112561d4c148879b112a0d4c063982d026e27ec18b87912cee024c236846709c22d4a049d677023e1184422885b0a862d4a025c2ad0016005c54782090112042c387837f0b7203d4103821100964ac4313964f012602e43f495ed2ce2261c11140b986fe1c3c08580f5017224ac01540b9a366599c1c882230f1a4052049c2ad00165cac1a1967d05c65c5ca03813703e62f042d1835903821fb444785c50936448cb8a404b86fe1c3c08580f50422081c10487a50172012c1a682a10e7e0a340f082290ace00ac14480ca80970dfc387810b01ea0844104804b02a6588c17282e306860a341498f0f03f9012e085804b23660582025c37f26720b8c17082c704ce00ac049804a8423042c14f84ef29960586151802a817302e4012834d06860582103c37f0e1e042c07a876706ce227cba681f50e2224ac3cd821706a6099c01580932cce0b4c8fe40f58b220ef40b38211040e03d428484cf147d082635e819883fb4ee43ab416193be07f4331966c81eb0ef40b397272e91012eb3382d30d7100ce02e8b6c80631c340254017855a002c018801700660dfc13083632cb2042c1cd838d01ce07bc02e848d051a195435c876d2d025a44288871c80670ab4005803102160dfc019828d004a005c02e8b4f0656065c114809501ea05840ec873f0de5058602e85a30b7216741b087690b6e4ac435a964f033a1104bb840f5855a002c02e810b004a02542d1837f051a195438686ff01a6088c3b6836106ca076439f8352812b0dfc14686550ece0d9c1a985110c4e078435c855d136661fa019c2ad001609a41a1834d0062042c00b805d06fe16e4019832b012a081cb3e82e304121a8c07a822b02c249b4958422b855a002c195810b032e129c02e85a306fe16e41b087a503b21bcc7f395d102d708a4bc484b881eb0d34c3f897f0aba0b240f040958656042c0cb870d0e121bfc16f822b0cca05ac1ea87a527721d72019c2ad001600c44f480310506005c07a84a700ba168c156800b04ce042c1bf85b905220a2c35283610f4a28f47f38ffd1e1a3f642ae84b900ce095cb0c83e7012a0b4474080331f490a2e1bf810b05220c84134828b03b225fc36195052ba21a8c30f842d2a390a2e190810b06fe0a2c2f491a907aa4d34a3b800f2eaa0784c16855d29da61fa145c2690d46230cc3f4283802e03d41a1834d055a002c085805d06fe0a744ef82830516058443892b085170ab4005805d0b4616e41b087a510ca198c3ab428386860d34b8b897f2ea621c447740f58dd61c2407a416b85061cbcaf640f58b46129c1f085c5111e45946968b5c8063005c546832b00ba0ab4005837f0b7212fc0188a8f04c208048c9915f2e165b9cb28866d04a608ac9a8404b8506088c3f44031802e16e425f87cd151a0cac02e82ad00160dfc01880f504c2080425d882b05b205ac06f804b021e094207ac2ad0016005c02e8a8d0f9a16e425f832b05a603d416c93a5051619b47a081f10eee431c75990e707de2a5a145c31d0ed20ab40058a8d0656005c02e80f505b216e425f87cd04b21c04145836703e21a942349112863b005c156800b06fe017454687cd0b7212fc018832b01ea0b6416993a5063a19b40f887771fb50c7602e825b0eb651a438d84ed0856211a16cc2ad00160dfc00b805d151a1f342dc84bf00620a4c85793a100ba1aac19593b90eb619b43e040f5855a03d4005403186560b4c38687090dfe07c4069876d0062096c3a6866d0eee4462169c22b0cca0962167c2610aa90b1688c8f910a2a43ba07ac261151d029690093a480c30fd487840318dfe0b6418e4017855a002c01885b7147a005c01895ed055a002c1bf96710fd2088c82585b7265a07ec4408a8c8063005c156800b006207bc21f80a511f62d3a018c2ad001600c418b832b00c20224373801f0b72) (q (ReplayFast.packedGroup 6 0x9a207ac10501ea31c20a5d535068e062ca9d857b101e04dca7d811d0351046e9ee882d0601041607a809f00d61e3c0cb89fb0216250c2d18175020a15ec0a7814b0242046c24d80cd0b8a4724389414b99c233cc6788ced06ee24a2082cbf718262ffc68e8c0e81f30c6495c40f5813e03d407c800b2eda1fb441787eb22c60d74082953506e2062ca9d954100160c041c58c8b062e1694a64871b123206bc08ec09b0e6d0416005976d0fda223c3fd882f06ba15d42d185c30a8a19841c58105062e062448281af01523132082c301196503e65e880f581ea27ec0c081870f1e168c4a1810b032e027c035814b023a041409e80f92ed904f60358c7e823b15d40828d1319de33ec09e8952820b15d43fd888f0fda61cc08d40f593f606040c3878f0b46250c08581970aea027c03580f5051604146008805181903d62d18289023a217c24d80f50b89027e0f18aa703c62f640f1829113d2245c04f8c0b17d60a762d1932d02ea4e8407f8bd7052714fc24f84350b7e22348e9886d092a5abc8c5429183c62f640f18bd1013e1e3c4a18bdb020b14fc2d18c0b094e16fc446916302090a2e5fa800b17fa1e3c4a18bf9107e2fca04fc09f0af615d45ec409f83c6027a142d54103e10a0e25386af09d5027e04f8aa684d3062448281af2dca026c152878a84af126c09141e98a7e07a2128d37b12e907ee2d18bef17d2129c5f581698a7e021204fc1e317a21e3c0cb89e913f6042c0658187030208b4144809f023a217c24d81e30b4603d4c4985be81eb22348b19757179d01ae07a857b0aea15dc0b4806b168a58ac5d4406b82d201ac0fd962b01ed07ee0b4806b01ea07ec044804a83f715d42bd8b4682d303d42b9917f30f603d42b9917f02d223a46054169855a002c0a7c19713f6042c0c38181029503d607a8169151d012eaa5962b055a002c0fd804b029e54bc2db801b021e54cc0f8871d02ea2a6c35d8aa2845322348b1816b83c623220b4c0f5055a002c035816910ca03da0b4c06b055a03d400589fb02d20174b278971147a15744f485b901ee58ac12b807d00fe05ac3d2822900fe01f4038810905ce46a443d42298bfe12e47748b6682d70ab40058a3d0aba27a4c3f88cf23fa0f5204fc0e90966027c08e416980d603d404480f783c62cea07ac2ad01ea002c0cb89fb0216061c0c080f702970a2408d40f78b7203d4156800b01ee0cb44fd8187147a15a44a1810b13d2065c1bf95350f4a06c435b826702d61d649dc954481ef23a419689fb030e28f42ae8943021627a4384987f119e47f407b98192ea64d341d440f78e120d9c19689fb0302061c4a1810b06fe12e407b8670820b17c45ed40f7865a029c0d781b12f1219b4114825b0d6e0b7408288f702d103d619682ad001603d40a58031274209d40ad82e5008e059a07ac70f01ee5ad407a421782b6028c0d8414b855a002c1bf95350296085a127c1e3157508ae446916327ba2d9210bc1f10b42085c47288610cd62b7210bcad729ca2b92035c2ad00d6002a108c3770a8d0826b068c90840f213c3ad41fd815a06ba0f9c5790af62f72043c49b010e10c456241ef916a223a084c0772e6d01ae00b85b906fe01aca9a89e9128627ec0c38197065a07bc16991e103621adc48893b9021107be00b806b032e0cb44fd81870302250c1bf810b0362056c329419793f6061c0c0894302160dfc04d80a70ca501ae1bf801700d60cb433980312742043408786b705ca21740cb8e610eb61d7c397878d146a0a3a0cbc017065a01ac0b393a080631bfc01841778a8660fa0b4c42d085e51a423186da82cf043408785e280d7005c035814b853e062418f97092a7a043435b81aa80d701ac00b85b902ce052c0bb87c902d105de00b837f2a6a07c407b81771fe614fc564414b8296056c0cf871c82ef01acae34167802e0dfc196806b0b72059c0d881af0296056c11681f904ce077c2b4816b0f4a5aa40b2416b85b621020b4c7a502c9059e00b837f065a06c40d7814b02b6061c0fc865282c3077c13392c2827f0e642e240fd99fe4f7468a406b802e1d9c1b3806b053e062418f970927d64b3413382310d6e04fa035c0170b720cb4384816100d603f4b5a80f5097e059c50380172d6a07c419681671fb6150c56c40fd894e07c400b80f715ba14fc2dc884a81eb0dfc063d6a32bd614b2035c0170e1205a41b3806b0d2203f4196816b018e03d20b5c0ad0cda06bc47b967682d30d9c384806b01fa005c196837f0dea0a843cd810d021e07e435b82e5008e06c20b3c0ad0cda470c3ad8663078d031e00b816103e2150c56c96b502c20cb41bf80ad0cda031c333875b029606049e94161865a16d40c581770902056cbb982e482a71c841bb84a72bdd032e1338105087a0374065411fa6e25b6432c853881fb17a42f5824e81eb16e40b440c784b2199c11480d30056099cb2c404b8b321aa412b4017855a002c00b804b018e025602e837f04c216e407a810b091a0e6c14686552c8e07bc1bf836304c25964b5d870f012a1e9a07ac05d03de0d8c130870f06fe03d4086810f01fa0b3413b811f2c06094208fd2b302ce25c402781dd0aca272207ec10f021a03f4b0187e481fb0d8c13098832ad203f207ac1ef01ea0cac16740f580ba07bc38780f4818f0ab4005804b0dce005c016837f0e1e) (ReplayFast.packedGroup 6 0x2022095c13f0af6027c00980bf094e16e425f81e302563f6c0b0854315b20624193826f1eca053428b873915ed04fe05f8aa68027027c391814b0026054c09f81618af6116c645415383c6052e0098bd5027f062405f809f0b720c9c104814d15a504ae095857b0b421f7444c883501f504ae2bd81530515021ebc1812b23c5004e05f8ad3013e02fc1bf808703ba07642b2810f021a050424581a903565cec0098c64810f01ac04f81650e0e0dbc2dc823b029615ec17585a1017e05841de8209065e068c3a88087154a04fa0b2c0bf15a6027c0e682eb0a1a02fc2dc837f03ae07440c38181045a07140fc82670f4a5c94b54832f02ca260cc2541c5813e07341bf814b0af6168405f8181045a07e436d81df019a1594253938f318a04dc236925906aa07143f587ed22c6223c9ee824f0b8908567c791170a2a43b20a5c0bf02962aa20a6c71d029a06aa104c011001e05741de826f049a1304021931c8297027c17580bf00d6052c383836f0412058438e801b029a06ac26881a9065e5cec059416186fe060411681f928f60582104c06b013e1c1c1b7870b06fe164405f85b90022004c007815d077a122ca3d856b26721a8423784c10f922f020a5c09f05d614340e6814b03af075c38e814d09a24e3a0ebc37f030257440fc938f0aca077a0a5c09f039a052c0e8c71d029a06a20a5c09f039a0dfc05f814b05360bac0ba8187030208b40fc82670db65c940ef832f094e1594c62846306324ae41278fb4839b05741de8506829701ac55540dda65a4e84081822d013627a424380dc817f02fc99693a1020608b404d89e9013e121c03580dda65a06041c185b72de25a1c9d08769049a03741b782512df503763ce87e92c9219d4bc540bf81ba02fc0828c6a81eb23348b1883881bb03d44a180bf191603742bc824681eb250c05f814b013d02fe04f813d01ea31cc51e80f501ba1dbc05f809f027a121c2dc87a517b61dbc352855d0aca15e403581e3116a3ff441780fb05e904f6a9d8107020605040c584f703cd037609e80dd061a027c082814b890e2f52082c943020904f605f80f503a207342d2813d03c60c6407d814b1066218410441cd813e121c5ed801f090e2fac0e68bee827b002c00f813c83a303d404f8c9b194207362da95350316133429a92ed03ce17f43b38593067e07442b840f5813e121c06e81cd01ea4f74473883501f62f420e6c0f505364f74470881d0e420ddc04f85a106fe27ec085819702ea061c17c94ab062e08741268267051903d69ee88e510c2168405f806b001603d45e98c7d03c6583206ec0dd039a075c65b8105864e04120ebc9431915073663c80bf01ea32545ef81e307b203ee0f1830081bb01ac64240bf813e02fc06e80fb18e502fe0f384b3017d037604f86c700d603ec0eb81cd00160d7c10a82570b421dbc35f826927ba179c65684a70d5e02a41d884b3086203743a9912884d316842bc88df22ca23143b986eb0d0223f42f38c6c84af1684286857904d2237c472916510c21dcc3b886810dd623f41998be4842b027c07d8c7883af16448b8953d08f60624191856702060c2c48682150056050404d97cc83a3195c0eb40bfaa6a54ec1a380be839b027c0e681d081bb02a4259891f04de06bc06e822c83a31b1c07d826b17dd073604f80fb0d8e07340e881e7044b0adc5f541e7899a182a0e8c09f01f61b1c0e88be3061a32da0e8c09f01f6002c3638bd118f2078c08d41cd8e0e02a447e83b10966193434b844a81f728f44fd80cb0aca061c0c0848a813f027c07d8adc813f027c07a8c7101f7027c07d891703ce07c499681d1039a05d49d080ff0b4215d41498aec83cf03ec48b81d118e6168404f80fb265a06049d0873701360e0c2db96f1056607440058575039a05d407f86a7052614fc2d08ccb04ae02120e8c09f01f6245c4f481f10d4e129c29f85a10522021457141cd8d8e00d42fa414f862a239207dc14f15ba053c56981d1039a053c07d809f0f1e07c41bf84c70a7e0a4411283092986079c466813722c64f7424f8b0b064e5f9a112c53f0b4a15d42df88570f9645c40c4953d064e1c6c2ae978d2cb903ee04f814f03a201ac07d41d1813e053c5698035afda00d40c085bd045900d61bf871d03ba052401a8565123507360a78ae481f70dfc3b395052a9a46dc112836d01f6099c3f0414f813e03d4638809f01ea02ec639814f01ea1b1c63c8c6f107e31aa0a7c0f522e211ec1bd83270aba249cb728341054a074207aca3d13f6042c2ae8567030e06041598447039a00aa04fc29f013e053c9d0806b01ea062c1c184f50e6202bc181836f25da09b406182f1186e530207ac14f013e4e8403584f506de0e0c33992490e6209b417892ec813f027c07a82ff0ff6223c3f682a100165db455342a1813e03d417f87fb113220d444791650fda053c03582a12eda2b52150caab29860c0455c84b51559053e0a7829f81ea2b720a7c14f0aea03d404f8ae50b4a0a44bb6829d8fda0ce2148c06b15a90a2e0358b0684d320e45f5415786ea2fc20a7caa701eb053c07a89e918e1053e07a809f029e27a4005976d0fda223c2ba915a829f03d448b89e917d615d407a93a1265a245c0c0817507065a1c4f48769013e01ac14e87fb111a21b48c5871b2c8609b49bd82ab06a6055c1b7410586f6))))) (q (q (q (ReplayFast.packedGroup 6 0x6f45b1810980ba091a04ac0570212084c04a806a8213015c51e855d0aca27ec08582ad025e264c281870b0dfa03dc15689fb02ea28f42cf810b06fe27a402b826107360a3451f86ab043a01f411281930fea0494bbd405b80b6049c99c810923521a8c92c426d849e09a602b981b16c1099e0f18b48849f015c29b424796e62db468e8b64844b01740f18b4d168222fc14d92b68427078c59f41c584c208bc453418383c6059624f8b44823b060c0b29224810f004c1b592590e0e0d640f181b3111a223c44c87ed106a45541c5813705620abc15a808704ba09c46ec882680af004c41e80568197164406580ef0fda459446d9693116a09cc268838709be46cc912408786d61c1c36e850680af047400993a1265a0e0cb4384ff0206041c0c0822d024a026c091801304260ab404381c500ae078c2bd915b03c6223c11d87ed06e65db465841c58026084c2dc84b9010e078c2bd915b010e0d74447826722ca1ecc1b997ad19690476009824701de021c0db8213055a023c000811d0026084c08298ad010e078c2d1835d0af606dc112824f196e330c18c81c4849f0c34043424784da093c08280a9010e004c109835d315a091c133c08703c6223c44c87ed106a45541c58137062e22ca127c087036e004c2dc80010972129c08e8267010d0476305953b049e135408e42678d7e078c7f0906b05aa150c7ed424f8c1654d4a9d85b5027a07ec2af856b09aa0cfc1a4810700860494bf742478b46021c0f1857b0026171424d81210246040c06680e7045a60aca4d423b83c6223c44c82230fda20d4bb680fb19fd088e1ae888f2c7222620fdc18b035101569d0932d0c42041c0818181045a068c092809300aa09ea043c013058208ec043857917de021c2bb824704d1021e043822306ae08ec133824f27424cb448b83832d0e040c0c0822d0b4607ec4378be683f7026c0838013024a0ab402b81fa84cf099c27f801284cf021c11d824f88b62fc211dc83d0025088e109801282af197c36c408780260b040ab89170b464cb40ba93a101fe5a1c41e8213010e13fc5f7963f056e23348e9881917d62f8c111838e810f004c160883d010e2f9a111c5131111055e009883d0582021c0ab823b2c7e088c466423b80260b04134415780260b0413385770b46129c41e821302ae04f4082823b044a16fc2d18bf117c60aec357843505360c6447192b90f7e15420abc013107a0b040ab824f044a54ec07f854717e1093e2bb80130582168c253883d047616fc29f8be8810f110c009915d04ce03bc109824f055a4e84996891707065a1c081822d0136015c0434153894e05a2043c01322ba084c41e82be80af05741de81cd00ae054c043893a857f1dbc0fd404b8096005a0bbc54302ed0ade2c1872481e357dc07842ab86ba0afa154c3792a210a962d388f48547219438a42a18afe52da06bc2c101ad008600c8020817f15dc05f429f8bda22ea148c7cd00450a2e2538022818b0314011428787c2008a137c00b194d04ce099852e84c7038c131426d855a002a135c45f08fd0086010844684af078c4b2424f802620f4133821306be093c09e810517e2095c112424f802620f411d8267002620f42bc824f096602a4a54426783c6099c134c013107a2f9a133c013048e20f45f74247848e004c077836b0d3a466c92c85b2848f004c34e80ef06d6466c3bf85df24b21d3c123824f015222cc47c81af025218ba127c5a3094e16fc5f4854517c9091e009869d01de0dac8cd877f0f3a08ee4468223a2c60aea109c83d0015082624d85c5111e1fb48b28387116907d625381ef8b4605a20ebc39d0361009e2d2802683a322843fd402786ea009a0e4c7c30ef9071e05397fe838b150c0134183830624320c6cc0329862ffa0bbc4a308250596193818d035905668ad84cd03dd027e4728861013d02fe2d194c4813f168ca6b4043a5ae05c2009c0bf15a6004c04f804302b209d4a8d804f038d010e04f80130392010c05f84a70b7212fc0e2810f013e04340a0806b02ca0dbc009838303e20f4c0bb81d1014602b4187822d2d322434154834d2d6659840b08223076a141a0e8c10f021a05041c18769036254fcb7d83b7076a0a1c01597b5044505de087809f021a0504009817704ea01240e3c50702c30584109964282ef043c04f810d0282010c00980bf00d606c4352836f122a1d4c524817730963f7a0b2c09f017e004c02185b9097e129c0b241c5a742004a0b2c38303921c1c0fa879d03e20d043f495ed2f1623cc11181c70c52261c16281a10a0d010e04f80bf002616dc1c181650392010a0b2d51b006a5a2a0b0c2130fad054eb5291e28087010c009816100d6054c1b780bf265a0e0c3b483072d09010e0098161038e054c035836f017e004c1c185b70ed2027c2dc932d0b22061c0c0830702964ce41a9856b04ce050411683bd0a0e1d0cb9c97c908de010cc014161817e2b4c0099643013e084c0e6827482a7004c140809e829716442b8843d0915004e0a5809f002602fc0f885b503164c5438d84cd0a6a0f240a985a52a7603fca9a878f06e21e1c47187bf071e2bb20a9c0bf15c9052e04f8013017e07c42c885b50316133429a93150fde1db421d8524827f0c64683412baeee1fca009c12b013e16e4a6f87a5002602fc04f94df14921a942dc8adb095a) (q (ReplayFast.packedGroup 6 0x2742bc8357151e168c8ad82610a42477c447822315321a041b9962f2d665a4c5468a95040a240204ec1c3039200843e1809c8393070c08e85b9094e072455041c3823a070c0108037039607848d38b7d0b2215e40ac8b7e83c304740c98b3c8397070c01b811d013a13d45bf41c5823a064c54541c39522047608e8673038a15ec156801300ae054c1ab872d0b4216e40e181d10a42072c0b084a723be1714340888f04461fb41b997050e2619dc58541cb9216607c11d41c38ce615ec02b80130e5a168425385c5113220d41808b12823b07142bd835700ae004c39685a10b72072c0e8852115de129c8ef85c50d022bb44478223038616443f69165046a22d4b498abf0e6606241938311070e13e411f811c83970ab4009805702a62bd20e2c1cb0ce6015c0e2857903262ab4189915a8397015c0c98aa8838b0ab4009805702a6064c55c415387061e74b16836b0f6e57b43948152813b015c0c9809c8387098c06097d28327064c02b802101da240c095915d0b6e28f49968037274205cc094805316da1cc405789230c5e5a9423541938b6e0e0c353819303862a6c1798369151d070e55081f5037b202c0f84193870616dc156876900261eb40e54183a2ba004a0b5c7ed0729017602e802d002505a601b80210a6e2dfc4819541026e0af45bb416580d62d8a0a9c5b704c904eeb4782748273005c549412f8b4216945dc4109841615c2074c3df209201ec0ec40cb845a076a062d537092d02562ac848e810b10d446e88530f0900de0108057010a002c04a803722ba2d8a01bc057010a002c04a8b3f03c603145c8849d0ec615ec0d9894b0216168401084a722b6116c8ef8b63111a223c5c986830d1221b43f691652562578cb7f96c302ea00dc0658b8d0276237444586ed08720f42062c057010a002c04a80210af6078c22d87c31725025601086e700d502160108057012a016c2db80850dc228f448181370425021602d89e9012a16840a9809500ae02145be81e306be15e42d0802100ae129c8ad91df16c2223c449868101de1fb48b288512dfe5b0c09b86eb0da6588cba48b79073e150c208408580ae2cf202dc095010a0084481813703d2457402b805b16d6015c2868085004227ec0ba915d0189016e04a80850042240c09b81e92bc20cfc8ae850d00ae016c0ec817516d603160de8246810b02541af85790ede168402b8085018a03a41bf810b0af2015c22d915b16e6088c1308373051a2e741138b5e81d315e43b781090fb9031622d8b4c810b015c0f1816b025e04e404288de812b008402b80e9018a059404a8057013b196c8ad8899106a015c1808b9b170602745ae409580ae02520b2c5b70a1a00842cb87c305021e74b2487e90bf610ecaa9889d09b103de077869d06d6466a062c02100ae0314074d50722ba2dc2062c0c500ae03a45df865b08b503a6156802100ae165c07b8b4d02ca150c11980e9174d059601080572be6223c3f6976d17665ebc5b940e98e0e03a207bc11b00ae0594085882901ed059602b8829167903de5a0822f167503a61a283b12c4603a497d8500818b1684010805703c602545a6816b094e1abc47187bf01ee03142a98575091e2d1c1e58b43024f12cc28740f780ae00842868139024e5ebc07b4139813e05aa097c1e30b42008402b849b096605ac5a188e50a86511a095d507004102168b2802100ae0a9c5a5405b8baa2df2010c12b025e28f42ae923d0b3e27a40858057010a005c1458021050e00cc5b985c5106e08aa010c10b147a15742b38021247a27ec4f4837f06da5414151805b106104be02b800b0256021409786a70b4604e2097c12b04d2064a095c0570172021400b805d025e0dfc085812b167e2e2c5c78359095a16845b1881f07362e4435581c5310a4ac45c9412b80ae01740958b6d0256015c0b28b6900ae1684290960d11322dc441a83012c5a2d920b2c0570256042c5b485a100ae5834446916316e61f3c3f38b4e8257042c1bf805700ba0984146821d02564ac42d18175038a20940b28b950fea2d520b2c52117361fd45ae412b80ae0e6c355835702560e6c1bf810b04c20a3432a86ab00ae02e402e836b045e07140f0828b23fa1574c4292590f021bac0ff412f810a002c02b8b61025e015c2d184ff02732dec2908b82825f015c05c828b089a2e12095c0b9025604bc24f8baf04ae2eb2097c05d0b461714c42888d111e2ebc5dc8977177e474c3f69165086a0b2c0e181c10ee6231424780bd006e04e4343868f0dde0f42095c0b9169a0594c424109913220d44478357167a2e140958b82818b078c59c409583c62d2a042c09500ae02144f48a3d021627ec2ae8175018a20dc91e806b021201745c68b8f172618d45c340c5947a167c4f48057018a01740938183045216fa042c09500ae0174005824f03264e8499686a701fe041c0ba826716da0a2c2d180c502d20894097808484cf1a9c3cb80d7025209b41334169975205a45d6426d85661e5c1b484a90ac60b0a133c5b706f908961498bb08327002c02b805d16fe015c0c98b6100ae1e5c09b8224810b02145b542259706084e0f48b7c8327015c02e91b7019a2dfc5bd86bf051604bc0c9868129c625fc3a686cc8327168c0628793025f14fc5be412784ce14fc0f18b46812b09b402b89e913f605d404a981b2c56) (ReplayFast.packedGroup 6 0x9e018802703062a8a013c03115461684013803306ba15ec0bb8013010604cc0a985930e0e141409b829d0381009e0188027030655045dc4027804a00c42d0853f0a862a8c01280270af605dc0188013064e0dac1308189094e1714446888f23a61fb43899705019a04dc0d6809d0b2e058c34e83351a1209fc05180ad0431009e09c8031169a04e4018801303060dac29f854318263024193870724b21a6434981792796081a012c177004e03f409d87650b4a05340d9857b06ba170c446802500b7015c018805b003e2e5a012c37705364f1441386ab04ba00920a6c14d004d04ee013805702ee00c402d819881fb009c07e85a5027615ec2e1818d02ee015c018805b148a18e45db418d82ee009c01080f700ae05dc018805b148a2db20a6c057027205dc018805b003e2d2209dc027004205342c8813b01fa05dc1bc8057027200c447d818d03e606ea0c6c10b01de09841cd828d235646a41a7860708761904c60414d827603f40138057027230440dd413b804e046e02b813902ee008407b8b3a81fb03f401380b902ed03f601b80268173015c0188a451771021e09c8b4a804f009c01888a4809b0624358814c804f013407e85a5004e021c05c857b0b86226441a8301152902e607e8027009a021c09c8a8a810f004c1b581830b4a164c09c987b0b86223444791630fda4f74556970506ea18144b48137062e1c6c38397af24b214143ad8693010e133c427404d809a2a3c02680fd004e058c08d8291027202e43028969310a0c5c38d86ab0335046e09c80b90375013607e813902ee61ec1ba8969064e4f1438d86ab009903f601980fd02c2060caf98899106a00c407d8b1481fb058401980270026060caf9888d23a6058c04ec1830b42004c0bb8031164a14ac5684033806204e455d4027827200c40138c11006602742d285c3111a223c44c91630fda20d408d81932eda067407e411b8272009c608809d0b4a170c4479165006606345598139182216942e1888d22c64f740c1811a806704e40138c11013a16942e1888f11321fb441a8033027605940ced77718b904ee09c8027182202742d285c3111e1fb4019976d02ee004c1ba93c504461aacbdf8c60806704e40138c11013a00cc0dd411b911e1fb43dd8164806704e460881770026060c1ba93c50d565efc0ce4027827202742d280330236060c0c98357113661ec013411b8236070c09d8b0c8387046c09c8aac8327060c09c857b0b86223c3f683ab2e0900ce142809d0066064c00981c302762a6a0e1c139002606ec2ba8b4683770dd41ab813902ee25a401393c50e360c5c59c86ab08f1064e09c987b02ee09841ba93c50d565efcbae409d838606ec1ab8139013a16840c983730675070e14281538272054a0ddc18302c300c4551411d827200c45a64033827205dc02e8c0b006607c42d085c3111a223c8b187ed22ca04749ee816100260dd49e286ab03765efc11d818c8377067409d822318c1067609c8bc903a22f320b0c05d03e204e40b281d11535047609c803102c21f52019c139181604742d285c3111a458c1ab837512d2009c9e2871b062e1aac01993dd027200c40cd873b02762ab20cdc17708f22a34026c2a904620de4009892106d6098430e87b504fa013413c403383061cb40194193827200c4602813b1a01047609c811d02a6060a0a3c10d2e7d04e60c983750336169409c8057002e05dc0ce85530af22e441ab84a70fa61abc07f8b71028e08dc40d419d88b6064a0cdc12b0271064e09c805702ee00c40c98199803e2ee20c9c0370273064c0188aa3027216545504139832606f40188193154604e408d8a95151e064c0188aa302ee0e4c54c82910aee621435597bf1519064e0bb87ad002505de0bb818300622e1422d857b0aea2d8459e8b7d30362a420c1c01300ae1cb20bbc037030612240bb4183806e064c0c18a90832705dc01b84a70b7212fc018884882ef00dc0b5c03115ed05965a5976d1761058e01885b90a3d058601880210ede171a0a9c03116562aec09dc16b2ed90476018802115450276018857b0aea304a03ec031164a14845834031813a1da403e811d00d616dc1c1800b265a4e8444389e92d2240ec0fc802d033a0cb4018968e823b027408e89e90015047609d809d023a054c0098a9282a74e8407f932d02ea027400583830b6e457401683690f5a07c42d182f3050e2e2c1498b8c8277027400589e90d4e04760f18aaa80fb047403e806b002e0cb4018813a80fb02740b0805702ca058408e8057013a054c1c0810b25622e441ad826102160a3403e802100ae00dc5c785a3094e06640cd91df0b825c920b0c09d15aa02740c98a93013a054c0b087c5023a129c0bb835b0e5a16848ef86812c5e171444791651a5a1bac2db8899106a0274555867315f25da40b1960f2f425a4c10281bb01a6135c24081f904c608b20c9c09d02a62c120bbc72d0b4202740a98b0506b6184a0b0c11d13d2027456a8153023a027439685a122ba1eb45c886331715054e08e809d0f6e004c5b1411d801602760c985b7013a0474aa58a3d0a6d047604e891700ae07c400985b707065bc49d0932d03260ab42dc8153023a078c36f84a703de2acc554810d04ea05840a081cd0a0e12fc1db8177309504760f18ab8813b02744f481c2813b071408e81c3094e))) (q (ReplayFast.packedGroup 6 0x326a035c06b19325d5c2c388df22ca05446858c9080d74e4c02d8c2c80bb306402e806b272631e2035c05d00c7016c9c98c3280b74e4c1c2810512fa071c197805b030205c453091f32f4d0176014805d1a164e4c08283752922237c8b2806318de137403e8c8880c70dd49c9949111be16a43b2806300d601f668e8175038e30c2035cd0b020a06cc67e8c470b0a10d402d87b1098e33fa031cd0b2726237c8b2963f2986018c68e8175038e30aa031cd0b020a33e402d8c4080bb4e4c6548d0b27265d5c46f91652c7e329202dc5b1070a04144be81c702520574092884280534e4c5f58d0b020a30649c98bf117ce2fbc07a963e800f153c014800680af1a34042404d8322106cc52404b802e07c42d685990ba654ec0c595350f1e5f3c19f804b20f9009e00b81f12a76009ca9a404b81c201eca6e97f2806b118ca3840338e320834019889708024342019c40d30f1005e010858f2c12005c01a802100661d4c2c78017006222b400b850d0b620dfc50a81dd006e1854c0380a5034210b402792288067008430a8021002e00cc05180378b621192019c017004206c40aa814903f22852018c0210c12005a010c00b002e1eb457040178042542c00b402180160084137832d01e231d2016d6ed0ee100860108ad2804f0cfcb2e4021803e0ab4009401f80162bca00bcad300274b3c2c796090b620da408c91ef23da176c06f80130036061c065830f102e01ec0d7832f0ea60cf2009d15d0979002e00b81e30016004c013802d1692007c59e400b805a009c0108013011200c402d800a8063009c010915d005a004c018801f16d900c60188027004245740168013006600dc28e8b6c806f004c5be4033804e004c00b94c30de2234c40a81688063009c010915d0256004c5b8402d806e009e00980172a96009c0f8805d2a8216d40258a9515260c645488813028e221c079954d264a1b2c550813705422a6a013c013151e004c00b8033152600b4550802706fe00c4551954b06d24574130829103de2a6cb01853b05e60764107856902ea08e41a98a95053203e2019c013002e00c455185a52a9658ac02584a730c62a6c54c83370a7e02fa016c013151e005c009802706fe552c1b6802d153614ec0ec82ad2a9a54148db850d0062020c13080df060a08e41a88296805b0ab400b80132a96009c1bf80311546169426d853f1062076407f84a72eae1abc0a740279522004e00b81e30062004c02b802d03e200cc031987b15760dfc0358ab9004e2aac0d38aad27ba237c8b296c30dd60cb4b47804d0a7e031c559404d80c6005c02b81e300622aec009802d03e2009c55581a7155a1c84c3d8282804f018c00b805703c601ac55c8031157661ec0198013005a07c403e8ab3009a2ab49ee829b0632237c95c916502ea5b0c375802680fb018c02b801703c601ac55c8013005a07d40f8406b802e078c031805700660dfc0188abb30f6004c01681f10b421d9cbab806b094e239455588610e120cb4b4796910b7e07e429f81df2bd62aca035c013002e015c031803301060a6401881e3157600b40f8806b156601343838aad027e009a035c01703c6018c02b8031157661ec009802d03e214fc04f975680c7004c3d68033802e015c0f180631552015c01886f9002600b40f885a10b7247b42ed915d0066618c25386bf097e1abc3d28d25236e238c47280df0f7e218411685bf1f1a14fc28a8b1f086a123a031c05702d500ce02b8013006216e48ae84a70d7e12fc92a402786fe07640ee810d021e15942ae8642804b0cfc0ee4017802e16540134017804e20a4013802500d6005c02b81a7030604e4c3d8ab9155a23fc39082451561009e01985b900621dbc3d28027004a01ac00b8057005a069c0c185a100622c541b984990a7e018c5954033804a005c02b8031166e0094384803100d6005c47f832d004e15ec0c185a100ae2c94b06888f0fda06fc5684027804a005c02b8032804b009c02b802502ee00dc02dc01f171d009e0138829004a04e45554027804a00c45834025810e009c2bd807d0042009402d859108e6056402b8031025e027405c84af08e102e602b80371741027601898ae80b7021c01391a700fa015c01888291765009e043807d004e00942bd805702ee00c45df85a5013a2e942a184af176e1714446916329ca291402d409d804215ec02b80b90b22136c0188bbf07ce12cc1d88127006e2edc2a5973d2e62027443c84a7266a09048e786af0012172433a95d3219902e602b813931aa0592043c02700fa021c018813900ae16545a6408780ae021a04ec3d7316101f604e8025004e01f405c80fb1542469c2d281bd0af61434c3280f7153503ee013807d01722a842d28521153102e60b0807d813a20a405c807d013a15ec01281830a86168401381390062171c58e80f78b220ec410484588173009c05c407d804e060c2d0807d017300c459b409d804e00cc2ca813915710136193804c804f009c414811b013a009c07b80b9037903de0c180b99052070a04ec09d0af6116c013409d82ee027401b8a45027200840bb80f717b502761428139151600942a1853f0272004c1938ab306d6164c3839259066a1a4c0bc93cb0eb60e943da4027804e015c04e8037023a15ec0188b9d177203ec41787ed2e0a5db409b8925176502760bb80370171) (q (ReplayFast.packedGroup 6 0x4514787824b210242cc002866522a2034c17797c1024d00be00e87a500520dfc08580bb235246ac0628261051a28fc98b80230052022422180ef318201e478780a71e6644147818ec900ce02f4017934f01a90316014814e817700a41cd814e812312e404840a78da6442436983fb1d9902462529128805300a404889e9014e02d69d081030dee245c0ad815500a9029e4be815281230224014801d014e1e3c0c5953b0c161e9400586bf020e040c26a913d012200ac76785bb080a438a053c089005200743d280a700aa0b0436381510d4a12e42529126814f00a400e87a501120cb405a80a7036245cc0d7812902b6061c824822d0e6e0a2412f92971cba15ba053c197014e054a05ac029003a1e9419680890972129488c80b5014e427482481ae816b022401484a5097200743d280b5223e100c51c9861219d02d60448029094a12e400e87a525ba058c8949127001620f40a8409d8abe4ad2044c029013a022441e811a810b0e142d8858f088a055439b891c80b70dd43e940298052015e6858022805300a402d9393010a015ca9a80bb1a160dc45f88ccd018a02d466140c5896e2a0c2eb855f0bf9015e02d9393010a00a41c28d0b199a128421a8057198612dc54180a92a7e4b3c2c6839f17e211f466e4057999a12842be8cd707ce15041e583df183233747108e2300ad0216685808527260314663953b0176060c5f340c58d5e4e4ca1c8caf005205fc46f88e122ca1ef49fc8cb9096e2a0c967858d17ce332cacb94c30d0205ac652841f185502163b28029070a50e49c9857d010a12842d58435018a32cc26383752922237c63587b1023206cc5f140c5aa760dd407f87d2810b016c9c986bf086a16ac35784a106ee00a42be97570a8e237c47180ff22ca1efca9d963f091e019c0428823036606d46dc812f0fb60402042c029070a4e4c6398cd5023216345f58a83016a32f2014cd0b010a162409e8487150628e401440859a16306402d94392726334c6588cd1198a160c34694e511be4594bf1405b80b602149c985b10f4214f49878cba810b021402d8c192726131ca7089490a7a342c2b98be5198232e42d381b30d1a10d4435408580b6245c9c9853d1979016e48b808500b6633c9c983cb198d016e042932d02ea4e8407f8917272616c43d08a1b261e1fa46638cc50d5612942d380c500b5021660c9393010a033c6258cd0819f02143468917265a1b7c9c985b10f424c3c3f49649199e19d414a40858956110c1f38c19265a06049d08103012205d407f89170dbe4e4c26d83a1019e1a343d087e92c9217ac33a83bf217a021486940cf8fa2335205ac359272612ac1d0843508fa161422181b70366062407f93a1260e05d4011953b00aa06344298863089e529c06880cf0d021a1434581910eca524435785ab11be238c3d881eb0f7e1324265848f079a0f3c05a419199ba335c2c69891098e15042f9418da2c621b4bab805b19ad062622180230a8e4e4c25583a1086a11f460c8cdd122e4cb466a817519c5060e9c981831832332a0c1d75711c61efc46f91650d5e040c08380ff272616c40c18cc7054a32e425b92e3198a530c0118ca501520eba0c1d541272632bc011813d10ea33146418ca48227044c0eb402d8b0e4f7401688df0dd61fb44af82e482f31d1c69141778bd25cba0b5c68d18dd05a602a833082cb071c4be855b031d058e2b1925e82c30b5c26986cf0dae45020aec42300920f12005c00b2f450566005890882a7002c617401d80160072011c00b0045054600597da829f002c5b7414d80162c420a3c00b18e904fe0058b808277002c66c413980161522099c00b0a9904be00581e48257002c581412780162e6208ec00b1775046e0058ba2822b002c57041058016327207ec00b192503ee0058b5a81f3002c61e40f78016308207ac00b18cd03ce0058ab681e3002c62f40df80162f2a06ec00b1599031e0058a9e8187002c59940bf80162fb205cc00b166902960058c9e813f002c58c409d801632fa044c00b191d021e06081132f3d02161fc8e9e81071dac3b680d280fb19a4035866d0a7a2afa035c7a100d60e04910406b8dc65432031c00b16220c64581405d867e1eba02dc5a7098e15044ce405580160154014801d13d2336402a89e9005209bc005932d13d24e84081822d2d0e40dc02d805d065e30ba02ec00b14c230ba02dc00b265a27a49d08103045a026c0c09687206e0e0c3b4801d01ba0dbc12884512df606c412c8137301631141508c5e80ab002c014801d0f4a002c02d805d107a0154640405d80165e8c35f805d20010156005883d13f605d402a8c9e80bb002cbd186bf110a30ba02dc00b064e250cbd186bf0f8e400202ac00b192e3474643402980521da4a7086250f4252842c585890bae12dc02e806327260e0c99693a12bda1fa4b248181022a045c39786e5267e17ac33e835306de016c13d848503ee0f6c02a831719ca340c1558d0480c700a43d085d7096e53842c4858b294218943b4939307064cb49d095ed0fd259240c081170e5e1b94061933f0bd619f41df835306de016c24283db00aa32ec3018cc080bb00a4a5094e10b121e842eb84b70c4a1da49c98383265a4e84af687e92c92060408b872f0dca4cfc2f5867d06a60dbc02d848507b601545f240298052017460c806b00c6) (ReplayFast.packedGroup 6 0x12f41c1832d24421ca42d887990ca2009c1a6836325a65cd499681812a6a005c042821700fa4acc17e933f0ebe47fc13f40a986320a6c44488110c8902163cf858d0ed216c40844083803e50e402f4027ad3a020a012c0eb015216c42c78027010a48a40e780e501b208b40124115814200da002c4b70009032606480c108ed020604090c71d32049c85b408182de020408a90e682df3a8c0858eb282d71734325415d8bd2057400c920282cb05940b5812502523aea0b5cea9020a43ca0b3c5ad26e201b40f641659d8a44b409390fc82c71d1c299415d8bd60eec220415b8aba157ca5d41598dbe13c41e941579dee3f7209fc78300c5040e22992be80c7017c081805f027e018c00f413f827e008c3d08a1b0921040ec67802280bf2a8c0318b84807f0c943fa8103044e017cbd0803f0cca1a5201dc60f007605220aac2150bca145c2898f82802f005c0f8404f809e118c9594153865e004a0a8c80d10fd053e0be8132829b03044098110829716b491140b9817207b209ed2f3118e0482084d735021103161d180c52126146c85540c58a2a031209ac58f002e4f540f841178d82228cb6b4109a65a1fa4af693a10202042207cc5390836024207bc0f71fa23fa40858fc281ef03dc09281471f7903de7e781131f8103d62af8883252607b2078c5ad0bae174c20d96ac813716b4a048417013a14d202ac5892f7900b681e90290216408200ec5ad013a13940484013803a068c0d285b1260e077419f8055005a542c2c7801300965972016c1a50346007402a85b103ba4c1c04d969b09f64acc078832d005903c60d1801d034a01542d880df83ba0dfc569409b834a068c00e80550b6207741bf9721260d01562d881dd068e4c1c04d81170e6e027409a402d86920cfc016401d864e007c196815901f20c5c00e80f501ee037c02a94a5027a03c207bc3a701ed04ce1f3813282930f9c1d64081880a02020a3c403010104ee252808082631004040412f87fe0202096c40b010104ae2a0808082530fec040412787f20202092c3f7010104761fa808082370fcc040411987e2020208ac3ef0101044e1f6808082170fac040410787d20202082c40f0101035e2048080817f02fc06b405186520142042c1490109040e2fd829e820314a409840fd8c460572041c0830f7103ee97998b5006503ce1fe808081df125c2ab849281d7001400f40e7899a1a7c98a818502950376395884c817f02fc7c9851b2261001e003821a81b7162c13d8e7108e9035e7c390f10a2e440a069c5d925dd03463578af6819f06c401140cd83ae048a063cc2b0a8e30ca019c03308620202061c4ab01010036006871f23b6114c91140af8796020204fc9712501018621780610101024e049808080430e84040401f803e008406340898b165822040c08901022a5c3c78aea81032a5c04085b1013e07741bf8aea813f034404081f1002e02bc06780cd018650e404f93dd11be45943d18b1b118a1bacacb868115b2161c3f685b102ea061c0ea81811a3a2bec19683632d1e02f401b88172d2e0b1c95e40d18102285457540cf819a030c0f88081152e50e460c9609013e162c9ee88df1636590458b40cd99be0202061c089163902e62af85ce816b163403291d10df60d0c33f40af81122aba054d48f0061027e0448b088103001404f4063a7260012016d48b00b9007e06380af029a045407980b501720374016832f0256018c14d808103e21c849ee8d1d11c2238c0ba881d0f7e007c17b837f043a076435780ff054a027c056978881031e3c00f402d86b202e406e8363065a007c04080c3040221a4066802d015102061bf836304c2596419687670e125a44b4781f901ba09841b18201010228fcb8640bd86b25b0cacb86eb0d0220aca41813728461ff205ad3a1003e09d406e832f2f4e29849938450815f031c08a8327003e03743fa822714c2017a055c58f2452073cb73806f25a9029625b80a481531e3c0f84061819e034403080d31d49029606a80a902260482047d6e7284100be31b863b0c7a419a002c0a5028e023c0578005005e0154011402f811e029401195352a760cfc1a4815302060592002c0a5016a036c0738005045a04fa002c02f014a00140a980ab027e0cb40d740b586c60074017808f014a00140a98201232602ac09f880108920cb4a2980bc815f0b040478022805f023c00e8769070603bc05a932d01ae0da4075802f032a04b4261816f015d02d604780230052245c05a877900a903be0479687004500be0178796811f03bc07d808f005103ee09f80a5820227a4085800501f60294bab88df22ca58fc07e890701ed03ee4f4837f02160e6c41e8261235246ac69086070caa04143fa80fa820b04140778022820b200c13d4101803a0404082883d0239040600e813a81ab02a425b812281a703441f98eb881a3033c030840907e23a9a030c40d08160182067c821307e103c1fc90e8818b0f8c84d40bf8a2614547cb40bd9166085c0d781290d6e1cdc09286ac81770cb40b840a78ac24c4a048c88325dd01e6054802880cf1e8c9fe4051806e28540508166805f01440b9400b899a4aea002c01d01121e94017800b0d7e051c048815322ba129489480050d02118409d80bf2b2e235445881570c01001648780ef003a1e94014808922920174c6086d3040a)))) (q (q (ReplayFast.packedGroup 6 0x3d4a9a833f029a07141a581d3086e079c19796bf003e00b4129402f805e4252016c1a70eb654b416e8042803f4fbc0c5853903da1d1c2af81c28023070c0bf84bc8013000c05680108007002401c8003005a197c00f402d8072000c008c09d0c15002601c8003014e002402981eb00f2004401690bb2192030c02990db0076408430b81a7032200f42988034807b4344009908b0a1a220c0cf8f4d02660ac401e93f310f100ee03c9835031600d6868850d026621dc3f18f7f0026422c04e81a7032214340ad816720ba0bb40bd402da7de069c01c8003032a02740b14011834e00e40018195013a00440bc801f80265afc0ca8053033e03e400f933d02c1007e0518036802300e400180a70012014c0f5809d011a007c009807903a6004405994f702ce5e7c02381ab005a14c49f780c3214241bc7aa8157006900b60ca809d034e1434299812f0e8e00b407b403980265fcca9d402fa10a051c8494003802600bc001403597862f2417784e9226100be02296be805b42ec878802d1ea23bcc15884e902861f7c43c81388007062c00480790166109420d80130a1a06ac0179335008200d401c9085212642547b9909909ce04e443c8877239e1f8c0a4803b00063b94980814d1e3900d603c80350165010602090bb0c324402020c60f0c1a430201cc50d0072419483490631ee24164273813310f221dc8e787e3029200ec0018edd2602053478a4039807242ec8788f87220201a417684e70266053c43c8003239e052201cc63d02a23e1408b93b2805f01e4059841b084a004c2868039005e43c484a8f87008200d4832404180d20bb4079821e805f03c420d85390012004c01a802f210a424c82980410c7a1d843a09098805f14e40d3850d24d6184401781512172013402084fd0e8243da026c4f31f0900e620d842500261434813902920263dac08c9009006b013408f401f834e01e40d181b7099a186c34d81f3015202ca004c1a700f200240db861b2811002602480090c6207240694009834e01e4024803900f2035c07e801f20521084029902b0011007e03c80d7073e004c01a801f00da108402990910da2425a036c1a700f2012401c4035834e01e4024803900da00d407e81a700f2035c0098099039e026c2b6819f05ca44040b78f5080db00d407e81a700f2035c02480130a1a184403996972b4e06ac2108133013a21f403688a902aa07f2039c1a700f2035c024819f03da0274210803980225a6c065403580f2035c02481371e9e067c0f68f85013a1084a04803522de01cc77890f70072418a09bc07901ae03f48788049002604dcb4b842100a6439c36890f283fb41947a2900924ea4854099416f8562423a0a8c16f026504669d980f382a204ca06bc04900ea105c05940198032035c0fe40198032046407990ba803307fc86440118022006405942099e9e3d2c0898f58840f081c08581471ea1081e7a681251e9108168448125210907fe08590e883fb046c0928147216d01560d180550022201a0fbc17f233107d62508016834b13340f9403980720bea045c19f034a069c03c80451026076c04597cf02e1014e0e381b703ea014c0fb8033013a069c0cf853502b6069403c818302fe158c0f281db01fe005c03c938b03fa2b0c1088ad083ef06543a3809d25d907d60fd81532d7d05f63a9819480a7014c45c40c181aa0304090416b82ca1b3436986c9024f43fc0938ec6825f04bc0b5811902f905ae843810b212104be849909f020e422208dc12f218e42e408d90d0825f04bc8738113221d04be083812f21e103ae0b580ea82cf059c0754115822a03aa078c0f101d5026e04d80ea81eb03d40754135826a03aa05cc0b901d503e607c80ea83db07b4075405580aa03aa0f9d3ab01d5052e0a580ea8113022407540db81b603aa00ec01d01d507be8de80ea83d74e5c07541e9916e03aa046c08d01d502ae05580ea814b029407541e5a48603aa05ac0b501d5024604880ea80cf019c07541e3989603aa0f0c64701d5034e06980ea83bf142c075409d813a03aa053c0a701d5035606a80ea80a30144075407d80fa03aa0eccc1f01d501ae03580ea8097012c07541d79a1603aa01bc03701d5075638180ea83a3306407541cf89f603aa032c06501d50736b0480ea8397285407541c99ce203aa0e3d2ef01d5071683e80ea83874f5407541c1a89603aa0dfd43901d506f698380ea837748a407541b7a5e203aa0dad2e901d506b695a80ea834f16b407541a38b1203aa0d0c5af01d506762d880ea833712c407541998f4603aa0cbc7a101d506562eb80ea8327174c07541918ba203aa0c6c5cb01d506262c780ea83071634075417f8b1603aa0bec0f321090516015859b028a611202bc05701d505cea7080ea82df481cb6b41558c7a5b5a096c0bf0dae0552061c0c3002d024e216809282130104a0f40e58c1203aa06cc07500e25372054c19f2eb502168d48160804f04b408c80f31d2d007e84a80fd2109005e0118017164a009c0f8808515fa007c2d89439161634740ba81dd06fe2bb2042c01f1832007c011950b15622c8c2c38017164a50e4585832d004e07c49ee88df0fda4594acb8a49017a2b1a013c0230f1e2bb200bc01f00461e8400f808515b60e0ca9a8017156250e45858b23265a05d491097350e362c7c92180a915fa) (q (ReplayFast.packedGroup 6 0x2409f86bf001e00140218a8f01ca00a41d58206801f002402488ab03950036006800f0026000c00880630f061abc35f8127024a0414755400d8396002425e80090022000c049846108a6118c0b2801d065e0cac192800d03e2018c547878302d61b4c072831b233646acb5d8035017e075403b921c801b024c23081a7001a007c0b5401d80060044049846308c2137c00180110071004e0048011000600b400e832d01260cbc009802b033a07443c7837f006e077425e81f1077a05fc22991cd015e00bc87b401d8056072c0048003002200b401884bd0126004c0ce801c806300240188003002200b4049804f005600f4049846109be00e60048093002a2af2018c009000600440168093009e004c015832b007a05fc229846100620cfc01c8035031a06641b797a1231e07e201cc343067e1184229832506561d14032836f2f8a036c00a806b029608f49dc828e806b024c01e846108a605fc3aa862d006a07840ce87f0806b40741b787d9003e02d2018c0090126013c0188869003e05ac230841900ce1a92018d5ab23364072016c0090056000c0088153016e0cac0e58009008a043c4559377009208240028043075500ae0048a91001f0cbc007401588c217ba001c003118e41240de400f80122afa001c00900060cbc00780150056177403a80092dce07bc011402b801e0044016800f00550056053800f8012000c195832f097a00d43a4874f00020054007816d006200e401f856b087a115422b952d00fe010410181448083002404786e8807f000c19780350012069c075852713b62a4201cc009097a1184231845301b500c6001832f00122a3a007c00900060cbc19584bd006a1d243a78001002a1aa4018800f00f61172018c009006a000425e81a700060cbc00e915d0332480c0bb80310f52135407096a48063002425e81a702fe126c29380eb0866115c48e80ff00b6018a00ac17f034e1334bd5869f03ee00544c94003807e1d24020803b065a002400083c90006069c25e80e7006200240d381fb031600e448c8170806300240188abc8083069c02a800900220f24001802c807f00241e48003034e00440258009097a00b2008c0090ea600440ca403b80122a3201ac035007900260eb80090045009e0a98249016d007623181c503760d94081826a8027390c69981291c49001607b80930032001400981bf004e2a3c011803f1521004e0498019000a004c0a9801c8027027c0098a90806b05fc0e14027804e02da019c12b0075000e00180b6805705fc0e34029aeaa4dda004c00500f2009c06a8053024206540608035006601844db807b00560024020832f065a0c9c3a48169030a0242004c027000a00d403c80c10242018403d809d032a014c0a0874f03d1001e03c819d13b62b4c0038009033a073c0bf81bd00de07741a4833f13b64bccb9081112d36038c02e919304ee092411081912ace03dc00ec3890039001e0ce81dd067e06f40038029010e015c02c800b00b901660de819d01fe4cb44ed81bf315a02b40634057833a037a014c18900625972003c007002706744ed4007805207340de806f033a077419f8057037e4cb4009805903e204d40c1817f010e06540d594f70836109400386630ebe4cd42618ad2800f001c1c480c480b3000c0e183c90d89015e04480ad038101560bf8190808f011c0d1832d2bd625bc8b984210321011e0af896f065a5af4023820100a2009c5694053814a009a026c19d039d011605580450bee22ac0de402d806600b4030404b82fe064a01ac035000a05f40524041800a062407681c70081011e01381b100925a5a021c1a5004e120c2fb8092808310549d2403b815e54e201cc1db03ba0dfcb90402f95922b3c3788ac080370f7c1ee801b305100a60028194804f001401781d7004e068c0c881a1005219ec02483c3010a00d6017802903ae4d4a014c005024200bc0028123006a00a403081950ea6033402b4035834605fca38402f800a065402b8035000a01e40178753019900d60028039006500be0028120805300140c881a70279007e12a825b064a4c9a002c057000a00a200ec01f005d002e01e800b0332158c9c5803b0016027433d80190e8e4aec01a400b8332158c00e80cf22d200f4019800b0e8e0f74a1e8090807b00ec25e401d80761d4c25e806100660074c1e403b8052008a01cc07900ad00d60f88039013a00d201cc0c3015e439c09580230032002c0ce91710bc241843a98747025e43b41778b0c806b00640d18a74805b009c31f8001099a069c0d1857102ba0f0c382800f00a9009e7a083bf00b20f042f495c900c1006600c811a80170204013808100163a6c0838ea4803b06dc31f80fa8023022425e400b8102047409890b88013000c1e481a702fe073c00884cd0d36120c00580010011004603c818b003a12f40258010803f007c852810b211500460c5800307920044a6e81ab008a07b42b580f50002069c03c80430f1e54d4a9d83492fe65a6c0a6919315a5007e1e481130409004603c8011032900260d3818f0a5207da001c003012e002405680a1034e01e40c595350c1654ec00e833f099a0534006916f038a022c19796be8013000c05680970142069c03c80091026062ca9d80dd01ea044425e80c9003e1cd434a8ad2803f54ec03c80030142204c04b80ad0316) (ReplayFast.packedGroup 4 0x2bdc0e5810d022a0932000c00d0032067400480012eae004c47088e301fe1ef43df81cb03b6003c00d80111521006e0048ae8803306740da800c8027002409d83750032004c0f884330295003600e801b03b2067400481cf0006007c54d8aa12eae237c54787ed22ca4574a618a8b1526003401d401f8316001200ec01b02fe017c0d6818b0336000c002401b801207c4026801d0df2034435f801f0b521e2447088e30f7a1efc0ce800903e216a4000817f027602bc00c848f01fe10cc2b8801b21ea04ac54d81db001e0044586401f80122bda00ec04d06fe03a400e819d001207c4057813b165604ac000817f13b6072c0ba80ff010600cc02f8b15086606042b891cd02021364001875b2126138c18c8051160d00760ce800903e205fc0c881cb093603fc00cc0af2eae1abc47187bf01dd00560bf8172802704ec3e9401180121abc2d58175031607c4390813b015e0254291400f837e0024548400d86560032003c007035100362c380bc800b001c0d74003800a06540048011000600140308153001a07c400c8049016201c43a4812c801b00240088003000a01840a98019009202c403880d90171001600480110006004c0068153004e02dc1958243001e008c0028015151d00160048023000a069cbf0865d15222a3c34a88ca801f))) (q (q (ReplayFast.packedGroup 3 0x1aac0ef400b8012000400b963f119a458c2c1876300460094bab85f903662aea002c19d0012000400b963f119a458c3468023037e064c0028047001a05cc196801f03e21cec0058217006e5d5c57b400b8012000400b800b0f5604ac01090d2801b06740c98197001200140008023002e58fc4669163065a007c0f8800d27ba2b92006c0090002008c0df8ad6800b06740c88173000200f40048001002e58fc46c883511aa21644698815119a458c2c1835b0d1a008c01281bf11ae23b4bab8abb160e2c5418c8301053606e432281090571000e00481bf1625000600a819d0012073c0018001001a017c002818715a2) (ReplayFast.packedGroup 2 0x8c0f18b370006005c10880ff03962bd2002c0090002008c0df80172c7e23348b191d3000a068c00381f100161cec0ef81e527421aac24d80ff086a5952003c009000200943c7953b0316007cbe797210176001a005c00903e2002400080172c7e23340fa800b274203fc00491d30002005c21a85a7092a)) (q (ReplayFast.packedGroup 1 0x240028af5033a00240008017000a10d40fa80230006001c0f88b29039600dc4ed80ff02ea016c0198b3700fa028c0ac83b900d5000e00480050002) (ReplayFast.packedGroup 0 0x19d0002060c0cc81928003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41231 : (runProg 6 (evenMask 217) (s41231,get4 s41231 0) p41231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h32 h39 h56 h64 h79 h80 h96 h103 h108 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u32 (R u24 Z1210 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1216 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1219 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1221 24) 32) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s41231 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R (R Z7485 u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z920,Z4432,Z920,Z920⟩,⟨Z1831,Z5132,Z1831,Z1831⟩,⟨(R u113 Z2518 113),Z6516,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3733,(R Z7629 u64 64),(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),Z4707,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1984 39),(R Z5438 u22 22),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2734,(R (R Z6792 u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z321 u8 8) u15 15) u23 23),(R (R Z3991 u8 8) u22 22),Z7784,(R (R (R Z321 u8 8) u15 15) u23 23)⟩,⟨Z1395,(R Z4832 u8 8),Z1395,Z1395⟩,⟨(R Z2183 u108 108),Z5692,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2978,(R (R Z7021 u64 64) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z539 79),(R Z4128 u20 20),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u93 Z1594 93),(R (R Z4974 u12 12) u23 23),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2336 45),Z6216,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3209,(R Z7361 u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3582,Z7525,(R u65 Z28 65)⟩,⟨(R (R Z958 u20 20) u23 23),Z4486,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1857,(R (R Z5322 u20 20) u22 22),Z1857,Z1857⟩,⟨(R u113 Z2550 113),(R Z6573 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z181,Z3774,Z7706,Z181⟩,⟨(R u93 Z1286 93),(R (R Z4749 u8 8) u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z5508 u22 22),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2782 u120 120),(R Z6847 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4027 u8 8),Z7808,(R (R Z404 u80 80) u88 88)⟩,⟨(R u124 Z1443 124),(R Z4870 u8 8),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2212,Z5968,Z2212,Z2212⟩,⟨Z3018,Z7128,Z3018,Z3018⟩⟩,⟨⟨Z594,Z4188,Z594,Z594⟩,⟨Z1723,(R Z5015 u12 12),Z1723,Z1723⟩,⟨(R u45 Z2383 45),(R Z6292 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u124 Z3296 124),(R (R Z7404 u80 80) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R Z7548 u108 108),(R u1 Z45 1)⟩,⟨Z1019,Z4588,Z1019,Z1019⟩,⟨(R Z1920 u103 103),(R Z5354 u20 20),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2588 49),(R Z6628 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3855,Z7738,(R u65 Z221 65)⟩,⟨Z1335,(R (R Z4786 u8 8) u20 20),Z1335,Z1335⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5549 u23 23),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6867 u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4063 u12 12) u22 22),Z7833,(R Z481 u12 12)⟩,⟨(R u93 Z1485 93),(R Z4909 u12 12),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2244,(R Z6027 u64 64),Z2244,Z2244⟩,⟨(R u124 Z3079 124),Z7207,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z694,(R Z4294 u20 20),Z694,Z694⟩,⟨Z1760,(R (R Z5073 u20 20) u22 22),Z1760,Z1760⟩,⟨Z2457,(R Z6343 u80 80),Z2457,Z2457⟩,⟨Z3337,(R (R Z7446 u80 80) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,Z7597,(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),Z4656,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1962,(R Z5401 u20 20),Z1962,Z1962⟩,⟨(R (R Z2652 u20 20) u60 60),Z6684,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z282,Z3883,(R Z7762 u64 64),Z282⟩,⟨Z1355,(R (R Z4808 u8 8) u22 22),Z1355,Z1355⟩,⟨Z2145,Z5591,Z2145,Z2145⟩,⟨(R u113 Z2928 113),(R Z6970 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z502,(R Z4095 u12 12),Z502,Z502⟩,⟨(R u29 Z1510 29),(R (R (R Z4952 u12 12) u22 22) u23 23),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2315 109),Z6132,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,(R Z7291 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z4363 u22 22),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R Z1814 u103 103),(R Z5102 u23 23),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2494 49),Z6408,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3417,(R Z7464 u80 80),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3503,Z7492,(R u1 Z11 1)⟩,⟨Z924,Z4443,Z924,Z924⟩,⟨Z1835,Z5156,Z1835,Z1835⟩,⟨Z2522,(R Z6532 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3739,(R Z7690 u108 108),(R (R Z164 u8 8) u20 20)⟩,⟨Z1192,Z4732,Z1192,Z1192⟩,⟨(R u39 Z1994 39),(R Z5452 u22 22),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u56 Z2745 56),(R Z6805 u64 64),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z332,(R Z3997 u8 8),(R Z7790 u64 64),Z332⟩,⟨Z1406,(R Z4839 u8 8),Z1406,Z1406⟩,⟨Z2187,Z5773,Z2187,Z2187⟩,⟨(R u124 Z2985 124),(R Z7067 u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u79 Z544 79),Z4140,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u32 (R u24 Z1623 24) 32),(R Z4981 u12 12),(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u109 Z2356 109),(R Z6232 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3235 u64 64),(R Z7369 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7533,(R u65 Z32 65)⟩,⟨Z968,Z4492,Z968,Z968⟩,⟨(R Z1866 u108 108),(R (R Z5330 u20 20) u23 23),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2554 113),Z6584,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z185,Z3799,(R Z7714 u108 108),Z185⟩,⟨(R u93 Z1299 93),(R (R Z4754 u8 8) u23 23),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2041,(R Z5519 u23 23),Z2041,Z2041⟩,⟨(R Z2786 u120 120),Z6851,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4032 u8 8),(R Z7814 u64 64),(R u65 Z434 65)⟩,⟨Z1453,(R Z4887 u8 8),Z1453,Z1453⟩,⟨Z2231,Z5992,Z2231,Z2231⟩,⟨(R u124 Z3026 124),(R Z7138 u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4262 u20 20),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1734,(R Z5022 u12 12),Z1734,Z1734⟩,⟨(R u45 Z2394 45),(R Z6312 u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3318,(R Z7415 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,Z7559,(R u65 Z65 65)⟩,⟨Z1029,Z4600,Z1029,Z1029⟩,⟨Z1940,(R Z5373 u20 20),Z1940,Z1940⟩,⟨(R u113 Z2602 113),(R Z6644 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,Z7742,(R u65 Z233 65)⟩,⟨Z1342,(R (R Z4792 u8 8) u20 20),Z1342,Z1342⟩,⟨(R u45 Z2089 45),(R Z5554 u23 23),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6873 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z486,(R (R Z4068 u12 12) u23 23),(R Z7845 u64 64),Z486⟩,⟨(R u93 Z1490 93),(R Z4915 u12 12),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6060,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u124 Z3085 124),Z7248,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z715,(R Z4312 u20 20),Z715,Z715⟩,⟨Z1765,(R Z5081 u20 20),Z1765,Z1765⟩,⟨(R Z2461 u64 64),Z6352,(R Z2461 u64 64),(R Z2461 u64 64)⟩,⟨Z3355,(R Z7451 u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3712,Z7602,(R u1 Z102 1)⟩,⟨(R u93 Z1083 93),Z4671,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1967,(R (R Z5418 u22 22) u23 23),Z1967,Z1967⟩,⟨(R u124 Z2668 124),(R Z6700 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z286,Z3902,Z7770,Z286⟩,⟨Z1359,(R (R Z4814 u8 8) u23 23),Z1359,Z1359⟩,⟨Z2151,Z5611,Z2151,Z2151⟩,⟨Z2942,(R Z6991 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z506,(R Z4100 u12 12),Z506,Z506⟩,⟨(R u93 Z1534 93),(R (R Z4957 u12 12) u22 22),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2320 109),Z6156,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7305 u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4384 u23 23),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1819,(R Z5108 u23 23),Z1819,Z1819⟩,⟨(R u113 Z2506 113),(R Z6424 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3430,(R (R Z7468 u80 80) u108 108),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7512,(R u65 Z20 65)⟩,⟨Z929,Z4450,Z929,Z929⟩,⟨Z1839,Z5176,Z1839,Z1839⟩,⟨(R u49 Z2526 49),(R Z6544 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z172,Z3760,Z7697,Z172⟩,⟨(R Z1197 u88 88),(R (R (R Z4737 u8 8) u12 12) u23 23),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z1999 39),(R Z5475 u22 22),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2768,Z6830,Z2768,Z2768⟩⟩,⟨⟨(R Z349 u103 103),(R Z4011 u8 8),(R Z7798 u108 108),(R Z349 u103 103)⟩,⟨Z1410,(R Z4844 u8 8),Z1410,Z1410⟩,⟨Z2194,Z5800,Z2194,Z2194⟩,⟨Z2989,(R Z7088 u108 108),Z2989,Z2989⟩⟩,⟨⟨Z548,Z4156,Z548,Z548⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4989 u12 12),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2360 109),Z6256,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3254,(R Z7376 u64 64),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,Z7540,(R u1 Z37 1)⟩,⟨Z980,Z4512,Z980,Z980⟩,⟨(R Z1870 u108 108),(R (R Z5338 u20 20) u23 23),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2558 113),(R Z6600 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z189,Z3829,(R Z7726 u64 64),Z189⟩,⟨Z1321,(R Z4759 u8 8),Z1321,Z1321⟩,⟨Z2067,(R Z5525 u23 23),Z2067,Z2067⟩,⟨(R u39 Z2801 39),(R Z6855 u64 64),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4047 u8 8),(R Z7821 u108 108),(R u65 Z447 65)⟩,⟨(R Z1460 u96 96),(R Z4893 u8 8),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨Z2235,(R Z6003 u108 108),Z2235,Z2235⟩,⟨(R u124 Z3031 124),(R (R Z7157 u64 64) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4274 u20 20),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1749,(R Z5040 u12 12),Z1749,Z1749⟩,⟨(R u109 (R u79 Z2412 79) 109),(R (R Z6323 u80 80) u108 108),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3323,(R Z7434 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,Z7578,(R u65 Z69 65)⟩,⟨(R Z1036 u88 88),Z4615,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1948,(R Z5380 u20 20),Z1948,Z1948⟩,⟨(R u113 Z2612 113),Z6660,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z265,Z3875,(R Z7748 u108 108),Z265⟩,⟨Z1347,(R (R Z4798 u8 8) u20 20),Z1347,Z1347⟩,⟨(R u109 Z2116 109),(R Z5570 u23 23),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 Z2852 56),(R Z6882 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z492,(R Z4074 u12 12),(R Z7851 u64 64),Z492⟩,⟨(R u93 Z1497 93),(R (R (R Z4938 u12 12) u20 20) u23 23),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2297 45),Z6080,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3093 124),Z7259,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R Z4320 u22 22),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u39 Z1782 39),(R (R Z5088 u22 22) u23 23),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6376 u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3373,(R Z7455 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R Z7611 u64 64),(R u65 Z116 65)⟩,⟨Z1128,Z4686,Z1128,Z1128⟩,⟨Z1972,(R (R Z5424 u22 22) u23 23),Z1972,Z1972⟩,⟨(R u49 Z2682 49),(R Z6730 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z290,(R (R Z3975 u8 8) u12 12),(R Z7776 u108 108),Z290⟩,⟨Z1370,(R (R Z4820 u8 8) u23 23),Z1370,Z1370⟩,⟨Z2158,Z5632,Z2158,Z2158⟩,⟨Z2965,(R Z7002 u108 108),Z2965,Z2965⟩⟩,⟨⟨Z510,(R Z4114 u12 12),Z510,Z510⟩,⟨Z1553,(R (R Z4964 u12 12) u22 22),Z1553,Z1553⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6180,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3181 u64 64),Z7323,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4402 u23 23),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1823,(R Z5114 u23 23),Z1823,Z1823⟩,⟨(R u113 Z2510 113),Z6440,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3456,(R (R Z7472 u80 80) u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R Z7521 u64 64),(R u65 Z24 65)⟩,⟨Z933,Z4467,Z933,Z933⟩,⟨Z1850,(R (R Z5314 u20 20) u22 22),Z1850,Z1850⟩,⟨(R u49 Z2530 49),Z6560,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z176,Z3764,Z7702,Z176⟩,⟨Z1254,(R (R Z4742 u8 8) u12 12),Z1254,Z1254⟩,⟨(R u39 Z2003 39),(R Z5497 u22 22),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2778,Z6840,Z2778,Z2778⟩⟩,⟨⟨Z392,(R Z4022 u8 8),(R (R Z7802 u64 64) u108 108),Z392⟩,⟨(R u32 Z1414 32),(R Z4863 u8 8),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2203,(R Z5926 u108 108),Z2203,Z2203⟩,⟨Z2997,(R Z7106 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z556 79),Z4171,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4997 u12 12),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2364 109),Z6276,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3261,Z7390,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z7544,(R u1 Z41 1)⟩,⟨Z986,Z4564,Z986,Z986⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5343 u20 20),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2577 49),Z6613,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z193,Z3848,(R Z7734 u108 108),Z193⟩,⟨Z1328,(R Z4766 u8 8),Z1328,Z1328⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5542 u23 23),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6863 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z465,(R Z4052 u12 12),(R Z7825 u108 108),Z465⟩,⟨(R u29 Z1476 29),(R (R Z4905 u12 12) u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2239 u108 108),Z6016,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3035 124),(R Z7194 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z682,(R Z4285 u20 20),Z682,Z682⟩,⟨Z1754,(R Z5046 u12 12),Z1754,Z1754⟩,⟨Z2435,(R Z6333 u80 80),Z2435,Z2435⟩,⟨Z3328,(R Z7442 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3675,Z7588,Z88⟩,⟨(R Z1040 u88 88),Z4651,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1956,(R Z5388 u20 20),Z1956,Z1956⟩,⟨(R u113 Z2616 113),Z6676,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z275,Z3879,(R (R Z7753 u64 64) u108 108),Z275⟩,⟨Z1351,(R (R Z4803 u8 8) u22 22),Z1351,Z1351⟩,⟨Z2133,(R Z5579 u23 23),Z2133,Z2133⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6944 u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z498,(R Z4086 u12 12),Z498,Z498⟩,⟨(R u32 (R u29 Z1503 29) 32),(R (R Z4946 u12 12) u20 20),(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩,⟨(R u45 Z2306 45),Z6108,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z7272 u108 108),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z4347 u22 22),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨Z1800,(R Z5095 u22 22),Z1800,Z1800⟩,⟨(R (R Z2487 u80 80) u108 108),Z6391,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3385,(R (R Z7460 u64 64) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R Z7616 u108 108),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),Z4692,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1976,(R (R Z5430 u22 22) u23 23),Z1976,Z1976⟩,⟨(R u113 Z2714 113),(R Z6783 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z295,(R Z3980 u8 8),(R Z7780 u108 108),Z295⟩,⟨Z1383,(R Z4826 u8 8),Z1383,Z1383⟩,⟨Z2171,Z5673,Z2171,Z2171⟩,⟨(R Z2972 u60 60),Z7012,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4118 u12 12),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1590 93),(R (R Z4969 u12 12) u23 23),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2332 45),Z6200,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,(R Z7352 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R Z4419 u23 23),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1827,Z5121,Z1827,Z1827⟩,⟨(R u113 Z2514 113),Z6500,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,(R Z7479 u80 80),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R Z7486 u80 80),(R u1 Z5 1)⟩,⟨Z921,Z4434,Z921,Z921⟩,⟨Z1832,Z5136,Z1832,Z1832⟩,⟨(R u113 Z2519 113),Z6520,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z141,Z3735,(R Z7631 u64 64),Z141⟩,⟨Z1186,Z4708,Z1186,Z1186⟩,⟨(R u39 Z1987 39),(R Z5441 u22 22),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2736 56),Z6796,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z3992 u8 8) u22 22),Z7785,(R u79 Z328 79)⟩,⟨Z1396,(R Z4833 u8 8),Z1396,Z1396⟩,⟨(R Z2184 u108 108),Z5754,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2979,(R Z7026 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z541,(R Z4134 u23 23),Z541,Z541⟩,⟨(R u93 (R u79 Z1595 79) 93),(R (R Z4977 u12 12) u23 23),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u45 Z2337 45),Z6220,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,Z7362,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,(R Z7530 u64 64),(R u65 Z29 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z4487,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1860,(R (R Z5326 u20 20) u22 22),Z1860,Z1860⟩,⟨(R u113 Z2551 113),(R Z6575 u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z182,Z3793,(R Z7711 u64 64),Z182⟩,⟨(R u93 Z1287 93),(R (R Z4750 u8 8) u12 12),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2035 39),(R Z5509 u23 23),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z2783 u120 120),Z6848,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4028 u8 8),Z7809,(R (R Z405 u80 80) u88 88)⟩,⟨Z1447,(R Z4874 u8 8),Z1447,Z1447⟩,⟨Z2215,Z5976,Z2215,Z2215⟩,⟨(R Z3020 u60 60),(R Z7130 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z599,(R (R Z4254 u20 20) u22 22),Z599,Z599⟩,⟨Z1729,(R Z5016 u12 12),Z1729,Z1729⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6296 u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨(R u124 Z3302 124),(R Z7409 u80 80),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R Z7549 u108 108),(R u65 Z62 65)⟩,⟨Z1023,Z4595,Z1023,Z1023⟩,⟨Z1924,(R Z5357 u20 20),Z1924,Z1924⟩,⟨(R u49 Z2589 49),(R Z6632 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3856,Z7739,(R u65 Z226 65)⟩,⟨Z1336,(R (R Z4787 u8 8) u20 20),Z1336,Z1336⟩,⟨(R Z2082 u120 120),(R Z5550 u23 23),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2839 u103 103),(R (R Z6868 u64 64) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z482 u12 12),(R (R Z4064 u12 12) u22 22),Z7835,(R Z482 u12 12)⟩,⟨(R u93 Z1486 93),(R Z4911 u12 12),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2247,(R Z6028 u64 64),Z2247,Z2247⟩,⟨(R u124 Z3080 124),(R Z7214 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z695,(R Z4296 u20 20),Z695,Z695⟩,⟨Z1761,(R Z5076 u20 20),Z1761,Z1761⟩,⟨(R Z2458 u64 64),(R Z6344 u80 80),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3339,(R Z7447 u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3707,(R Z7598 u108 108),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),Z4666,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1963,(R Z5402 u20 20),Z1963,Z1963⟩,⟨(R u124 Z2662 124),(R Z6688 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z283,Z3884,(R Z7765 u64 64),Z283⟩,⟨Z1356,(R (R Z4811 u8 8) u22 22),Z1356,Z1356⟩,⟨Z2146,Z5592,Z2146,Z2146⟩,⟨(R u113 Z2933 113),Z6982,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z503,(R Z4096 u12 12),Z503,Z503⟩,⟨(R u93 Z1531 93),(R (R Z4953 u12 12) u22 22),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2316 109),Z6136,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7298 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u32 Z793 32),(R Z4367 u22 22),(R u32 Z793 32),(R u32 Z793 32)⟩,⟨Z1815,(R Z5103 u23 23),Z1815,Z1815⟩,⟨(R u49 Z2496 49),Z6412,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3422,(R Z7465 u80 80),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,Z7493,(R u1 Z12 1)⟩,⟨Z925,Z4446,Z925,Z925⟩,⟨Z1836,Z5158,Z1836,Z1836⟩,⟨(R u49 Z2523 49),Z6536,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3756,Z7691,(R (R Z165 u12 12) u20 20)⟩,⟨Z1193,(R (R Z4733 u8 8) u12 12),Z1193,Z1193⟩,⟨(R u39 Z1995 39),(R Z5453 u22 22),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u56 Z2746 56),Z6809,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3998 u8 8),(R Z7793 u64 64),(R u79 Z334 79)⟩,⟨Z1407,(R Z4840 u8 8),Z1407,Z1407⟩,⟨(R Z2188 u108 108),Z5777,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2986 124),(R Z7080 u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u79 Z545 79),Z4143,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z4982 u12 12),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u109 Z2357 109),Z6240,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3237,(R Z7370 u108 108),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7534,(R u65 Z34 65)⟩,⟨Z969,Z4495,Z969,Z969⟩,⟨Z1867,(R (R Z5331 u20 20) u23 23),Z1867,Z1867⟩,⟨(R u113 Z2555 113),Z6588,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z186,Z3800,(R Z7716 u108 108),Z186⟩,⟨Z1304,(R Z4755 u8 8),Z1304,Z1304⟩,⟨(R u56 Z2042 56),(R Z5520 u23 23),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2787,Z6852,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),(R Z4042 u8 8),(R Z7816 u64 64),(R u65 Z440 65)⟩,⟨(R u124 Z1454 124),(R Z4888 u8 8),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2232,Z5996,Z2232,Z2232⟩,⟨(R u124 Z3028 124),Z7139,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4264 u20 20),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1735,(R Z5024 u12 12),Z1735,Z1735⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6316 u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3319,(R (R Z7416 u80 80) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R Z7560 u64 64),(R u65 Z66 65)⟩,⟨Z1030,Z4602,Z1030,Z1030⟩,⟨Z1943,(R Z5375 u20 20),Z1943,Z1943⟩,⟨(R u113 Z2603 113),(R Z6648 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3868,Z7743,(R Z244 u77 77)⟩,⟨Z1343,(R (R Z4793 u8 8) u20 20),Z1343,Z1343⟩,⟨(R u45 Z2090 45),(R Z5557 u23 23),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u56 Z2846 56),Z6876,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z488,(R Z4069 u12 12),Z7846,Z488⟩,⟨(R u93 Z1492 93),(R Z4919 u12 12),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6064,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z3087 124),(R Z7250 u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z4314 u22 22) u23 23),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u39 Z1770 39),(R Z5083 u20 20),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2469,Z6360,Z2469,Z2469⟩,⟨Z3357,(R (R Z7452 u64 64) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3715,(R Z7604 u64 64),(R u1 Z103 1)⟩,⟨(R u93 Z1088 93),Z4672,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1968,(R (R Z5419 u22 22) u23 23),Z1968,Z1968⟩,⟨(R u124 Z2669 124),Z6704,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z287,Z3950,Z7771,Z287⟩,⟨Z1360,(R (R Z4816 u8 8) u23 23),Z1360,Z1360⟩,⟨Z2152,Z5616,Z2152,Z2152⟩,⟨Z2946,Z6992,Z2946,Z2946⟩⟩,⟨⟨Z507,(R Z4102 u12 12),Z507,Z507⟩,⟨(R u93 Z1535 93),(R (R Z4959 u12 12) u22 22),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2322 109),Z6164,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7311,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4386 u23 23),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1820,(R Z5109 u23 23),Z1820,Z1820⟩,⟨(R u113 Z2507 113),Z6428,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3451,(R (R Z7469 u80 80) u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,Z7513,(R u65 Z21 65)⟩,⟨Z930,Z4451,Z930,Z930⟩,⟨Z1845,Z5177,Z1845,Z1845⟩,⟨(R u49 Z2527 49),Z6548,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z173,Z3761,(R Z7698 u108 108),Z173⟩,⟨(R Z1198 u88 88),(R (R Z4738 u8 8) u12 12),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2000 39),(R Z5476 u22 22),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2769,(R Z6832 u108 108),Z2769,Z2769⟩⟩,⟨⟨Z380,(R Z4012 u8 8),(R Z7799 u108 108),Z380⟩,⟨Z1411,(R Z4847 u8 8),Z1411,Z1411⟩,⟨Z2197,Z5806,Z2197,Z2197⟩,⟨Z2990,(R Z7094 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z550 79),Z4164,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4990 u12 12),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2361 109),Z6260,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3257,(R Z7377 u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,Z7541,(R u1 Z38 1)⟩,⟨Z983,Z4555,Z983,Z983⟩,⟨Z1871,(R (R Z5339 u20 20) u23 23),Z1871,Z1871⟩,⟨Z2574,(R Z6604 u108 108),Z2574,Z2574⟩⟩,⟨⟨Z190,Z3830,(R Z7729 u64 64),Z190⟩,⟨Z1322,(R Z4761 u8 8),Z1322,Z1322⟩,⟨Z2069,(R Z5526 u23 23),Z2069,Z2069⟩,⟨(R u39 Z2804 39),(R Z6856 u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4048 u8 8),(R (R Z7822 u64 64) u108 108),(R u65 Z452 65)⟩,⟨(R u29 Z1471 29),(R Z4896 u8 8),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2236 u108 108),(R Z6004 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3032 124),(R Z7162 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4276 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1751,(R Z5041 u12 12),Z1751,Z1751⟩,⟨(R u109 Z2420 109),(R (R Z6324 u80 80) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3324,(R Z7435 u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,Z7579,(R u65 Z70 65)⟩,⟨(R Z1037 u88 88),Z4616,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1951,(R Z5381 u20 20),Z1951,Z1951⟩,⟨(R u113 Z2613 113),Z6664,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),Z3876,(R Z7749 u108 108),(R (R Z268 u8 8) u22 22)⟩,⟨Z1348,(R (R (R Z4799 u8 8) u22 22) u23 23),Z1348,Z1348⟩,⟨(R u109 Z2121 109),(R Z5571 u23 23),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6894 u108 108),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z495,(R Z4082 u12 12),Z495,Z495⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z4942 u12 12) u20 20),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2299 45),Z6088,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3096 124),(R Z7264 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z722 u77 77),(R Z4336 u22 22),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u39 Z1783 39),(R Z5089 u22 22),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6380,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3375,(R Z7457 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R Z7612 u108 108),(R u65 Z117 65)⟩,⟨Z1139,Z4687,Z1139,Z1139⟩,⟨Z1973,(R (R Z5425 u22 22) u23 23),Z1973,Z1973⟩,⟨(R u49 Z2687 49),(R Z6747 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z291,(R (R Z3976 u8 8) u12 12),(R Z7777 u108 108),Z291⟩,⟨Z1380,(R (R Z4821 u8 8) u23 23),Z1380,Z1380⟩,⟨Z2159,Z5637,Z2159,Z2159⟩,⟨(R Z2968 u60 60),Z7003,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z511,(R Z4115 u12 12),Z511,Z511⟩,⟨(R u32 (R u29 Z1554 29) 32),(R (R Z4965 u12 12) u22 22),(R u32 (R u29 Z1554 29) 32),(R u32 (R u29 Z1554 29) 32)⟩,⟨Z2329,Z6184,Z2329,Z2329⟩,⟨(R Z3182 u64 64),Z7344,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4403 u23 23),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,Z5115,Z1824,Z1824⟩,⟨(R u113 Z2511 113),Z6444,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3458,(R (R (R Z7473 u64 64) u80 80) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3574,Z7522,(R u65 Z25 65)⟩,⟨Z934,Z4468,Z934,Z934⟩,⟨Z1851,(R (R Z5315 u20 20) u22 22),Z1851,Z1851⟩,⟨(R u49 Z2531 49),Z6564,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z178,Z3765,Z7703,Z178⟩,⟨(R u29 Z1255 29),(R (R Z4744 u8 8) u12 12),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2030,(R Z5498 u22 22),Z2030,Z2030⟩,⟨Z2779,(R Z6841 u108 108),Z2779,Z2779⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4023 u8 8),Z7803,(R (R Z400 u80 80) u88 88)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z4866 u8 8),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2209,Z5956,Z2209,Z2209⟩,⟨Z2999,Z7118,Z2999,Z2999⟩⟩,⟨⟨(R u79 Z557 79),Z4183,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5000 u12 12),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2365 109),Z6280,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3263,(R Z7400 u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R Z7545 u64 64),(R u1 Z42 1)⟩,⟨Z988,Z4568,Z988,Z988⟩,⟨(R u109 Z1905 109),(R Z5345 u20 20),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2578 49),Z6616,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,Z3850,Z7735,Z194⟩,⟨Z1329,(R Z4767 u8 8),Z1329,Z1329⟩,⟨(R Z2078 u103 103),(R Z5544 u23 23),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2835 u120 120),(R Z6864 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z466,(R (R Z4057 u12 12) u20 20),(R (R Z7826 u64 64) u108 108),Z466⟩,⟨(R u29 Z1478 29),(R (R Z4906 u12 12) u22 22),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R Z2240 u108 108),Z6020,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3038,(R Z7199 u80 80),Z3038,Z3038⟩⟩,⟨⟨Z688,(R Z4287 u20 20),Z688,Z688⟩,⟨Z1755,(R Z5049 u12 12),Z1755,Z1755⟩,⟨Z2442,(R Z6336 u80 80),Z2442,Z2442⟩,⟨Z3331,(R (R Z7443 u64 64) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R Z7590 u108 108),(R u1 Z89 1)⟩,⟨(R Z1041 u88 88),Z4652,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1957,(R Z5389 u20 20),Z1957,Z1957⟩,⟨(R u113 Z2617 113),Z6680,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z276,Z3880,Z7754,Z276⟩,⟨Z1352,(R (R Z4804 u8 8) u22 22),Z1352,Z1352⟩,⟨Z2136,(R Z5580 u23 23),Z2136,Z2136⟩,⟨(R u49 Z2895 49),(R Z6958 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z499,(R Z4087 u12 12),Z499,Z499⟩,⟨(R u32 (R u29 Z1504 29) 32),(R (R Z4947 u12 12) u20 20),(R u32 (R u29 Z1504 29) 32),(R u32 (R u29 Z1504 29) 32)⟩,⟨(R u45 Z2312 45),Z6116,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7277 u64 64) u108 108),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R Z4350 u22 22),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨Z1811,(R Z5096 u22 22),Z1811,Z1811⟩,⟨(R u49 Z2490 49),Z6392,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3386,(R (R Z7461 u80 80) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R (R Z7617 u64 64) u108 108),(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),Z4702,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1978 39),(R Z5433 u22 22),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2719 113),(R Z6784 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z296,(R (R Z3986 u8 8) u20 20),(R (R Z7781 u64 64) u108 108),Z296⟩,⟨Z1386,(R Z4828 u8 8),Z1386,Z1386⟩,⟨Z2179,Z5674,Z2179,Z2179⟩,⟨(R u124 Z2973 124),(R Z7016 u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z535 u12 12) u15 15),(R Z4119 u12 12),(R (R Z535 u12 12) u15 15),(R (R Z535 u12 12) u15 15)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R (R Z4970 u12 12) u23 23),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u45 Z2333 45),Z6204,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3206,Z7353,Z3206,Z3206⟩⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R Z4420 u23 23),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1828,Z5125,Z1828,Z1828⟩,⟨(R u113 Z2515 113),Z6504,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,(R Z7481 u80 80),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R (R Z7487 u64 64) u80 80),(R u1 Z8 1)⟩,⟨Z922,Z4435,Z922,Z922⟩,⟨Z1833,Z5137,Z1833,Z1833⟩,⟨(R u113 Z2520 113),Z6524,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3737,Z7688,(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1187,Z4730,Z1187,Z1187⟩,⟨(R u39 Z1989 39),(R Z5442 u22 22),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2737 56),Z6797,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z329,(R (R Z3994 u8 8) u23 23),(R Z7786 u64 64),Z329⟩,⟨Z1400,(R Z4836 u8 8),Z1400,Z1400⟩,⟨(R Z2185 u108 108),Z5759,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2983 124),Z7029,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z542,(R Z4135 u23 23),Z542,Z542⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z4978 u12 12) u23 23),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u45 Z2338 45),Z6224,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3232 u64 64),(R Z7363 u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3586,Z7531,(R u65 Z30 65)⟩,⟨(R Z960 u20 20),Z4488,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1863,(R (R Z5327 u20 20) u23 23),Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R Z6576 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z183,Z3794,(R Z7712 u108 108),Z183⟩,⟨(R u93 Z1292 93),(R (R Z4752 u8 8) u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z5512 u23 23),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z2784 u120 120),(R Z6849 u108 108),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z406,(R Z4030 u8 8),Z7810,Z406⟩,⟨(R u124 Z1448 124),(R Z4875 u8 8),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2229,Z5980,Z2229,Z2229⟩,⟨(R Z3021 u60 60),Z7131,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z605,(R (R Z4258 u20 20) u23 23),Z605,Z605⟩,⟨Z1730,(R Z5019 u12 12),Z1730,Z1730⟩,⟨(R u45 Z2385 45),(R Z6300 u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3314 u96 96) u120 120),(R (R Z7410 u64 64) u80 80),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R Z7550 u108 108),(R u65 Z63 65)⟩,⟨Z1024,Z4596,Z1024,Z1024⟩,⟨Z1936,(R Z5358 u20 20),Z1936,Z1936⟩,⟨(R u49 Z2590 49),(R Z6636 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3857,(R Z7740 u64 64),(R u65 Z227 65)⟩,⟨Z1337,(R (R Z4789 u8 8) u20 20),Z1337,Z1337⟩,⟨Z2083,(R Z5552 u23 23),Z2083,Z2083⟩,⟨(R u56 Z2841 56),Z6869,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4066 u12 12) u23 23),(R Z7839 u64 64),(R Z483 u12 12)⟩,⟨(R u93 Z1488 93),(R Z4912 u12 12),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2253,Z6036,Z2253,Z2253⟩,⟨(R u124 Z3082 124),Z7218,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z696,(R Z4308 u20 20),Z696,Z696⟩,⟨Z1762,(R Z5078 u20 20),Z1762,Z1762⟩,⟨(R Z2459 u64 64),(R (R Z6345 u64 64) u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3351,(R Z7448 u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,Z7599,(R u1 Z100 1)⟩,⟨(R u93 Z1077 93),Z4667,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1964,(R Z5407 u20 20),Z1964,Z1964⟩,⟨(R u124 Z2663 124),Z6692,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z284,Z3885,(R Z7767 u64 64),Z284⟩,⟨Z1357,(R (R Z4812 u8 8) u22 22),Z1357,Z1357⟩,⟨Z2147,Z5608,Z2147,Z2147⟩,⟨(R u113 Z2934 113),Z6983,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z504,(R Z4098 u12 12),Z504,Z504⟩,⟨(R u93 Z1532 93),(R (R Z4954 u12 12) u22 22),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2318 109),(R Z6144 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7299 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R Z799 u8 8) u12 12) u15 15),(R Z4371 u23 23),(R (R (R Z799 u8 8) u12 12) u15 15),(R (R (R Z799 u8 8) u12 12) u15 15)⟩,⟨(R Z1817 u103 103),(R Z5105 u23 23),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2499 49),Z6416,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3424,(R Z7466 u80 80),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3506,(R Z7494 u108 108),(R u1 Z18 1)⟩,⟨Z926,Z4447,Z926,Z926⟩,⟨Z1837,Z5159,Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z6540,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3758,Z7694,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z1195 u88 88),(R (R (R Z4735 u8 8) u12 12) u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1996 39),(R Z5464 u22 22),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2748 56),(R Z6817 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3999 u8 8),(R Z7795 u64 64),(R u79 Z340 79)⟩,⟨Z1408,(R Z4842 u8 8),Z1408,Z1408⟩,⟨Z2189,Z5778,Z2189,Z2189⟩,⟨(R u124 Z2987 124),(R (R Z7081 u64 64) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z546,Z4152,Z546,Z546⟩,⟨Z1659,(R Z4984 u12 12),Z1659,Z1659⟩,⟨(R u109 Z2358 109),Z6244,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3242,Z7373,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z7538 u64 64),Z35⟩,⟨Z971,Z4506,Z971,Z971⟩,⟨(R Z1868 u108 108),(R (R Z5334 u20 20) u23 23),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2556 113),Z6592,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z187,Z3823,(R (R Z7717 u64 64) u108 108),Z187⟩,⟨Z1307,(R Z4756 u8 8),Z1307,Z1307⟩,⟨(R u56 Z2044 56),(R Z5522 u23 23),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6853,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4043 u8 8),(R Z7818 u108 108),(R u65 Z441 65)⟩,⟨(R u124 Z1455 124),(R Z4889 u8 8),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2233,Z6000,Z2233,Z2233⟩,⟨(R u124 Z3029 124),(R Z7144 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4266 u20 20),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1736,(R Z5027 u12 12),Z1736,Z1736⟩,⟨(R u109 Z2409 109),(R Z6320 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3320,(R Z7421 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3649,(R Z7563 u64 64),(R u65 Z67 65)⟩,⟨Z1031,Z4603,Z1031,Z1031⟩,⟨Z1945,(R Z5376 u20 20),Z1945,Z1945⟩,⟨(R u113 Z2604 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z3873,Z7744,Z247⟩,⟨Z1344,(R (R Z4794 u8 8) u20 20),Z1344,Z1344⟩,⟨(R u109 Z2110 109),(R Z5558 u23 23),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6877 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z489,(R Z4070 u12 12),(R Z7847 u64 64),Z489⟩,⟨(R u93 Z1493 93),(R Z4920 u12 12),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6068,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 Z3089 124),Z7251,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R (R Z4315 u22 22) u23 23),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u39 Z1771 39),(R Z5086 u20 20),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2475,Z6364,Z2475,Z2475⟩,⟨Z3359,(R Z7453 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R Z7605 u108 108),(R u1 Z104 1)⟩,⟨Z1091,Z4675,Z1091,Z1091⟩,⟨Z1969,(R (R Z5421 u22 22) u23 23),Z1969,Z1969⟩,⟨(R u124 Z2674 124),(R Z6708 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z288,Z3970,Z7774,Z288⟩,⟨Z1368,(R (R Z4817 u8 8) u23 23),Z1368,Z1368⟩,⟨Z2156,Z5618,Z2156,Z2156⟩,⟨Z2952,(R Z6994 u108 108),Z2952,Z2952⟩⟩,⟨⟨Z508,(R Z4103 u12 12),Z508,Z508⟩,⟨(R u93 Z1536 93),(R (R Z4960 u12 12) u22 22),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2323 109),(R Z6168 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7312,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4387 u23 23),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,(R Z5110 u23 23),Z1821,Z1821⟩,⟨(R u113 Z2508 113),Z6432,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3452,(R (R Z7470 u80 80) u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,Z7514,(R u65 Z22 65)⟩,⟨Z931,Z4452,Z931,Z931⟩,⟨Z1847,Z5192,Z1847,Z1847⟩,⟨(R u49 Z2528 49),Z6552,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z174,Z3762,Z7699,Z174⟩,⟨(R Z1199 u88 88),(R (R Z4739 u8 8) u12 12),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2001 39),(R Z5480 u22 22),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2770,(R Z6838 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z383,(R Z4015 u8 8),(R Z7800 u108 108),Z383⟩,⟨Z1412,(R Z4848 u8 8),Z1412,Z1412⟩,⟨Z2198,Z5852,Z2198,Z2198⟩,⟨Z2991,Z7098,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z551 79),Z4167,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4993 u12 12),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2362 109),(R Z6268 u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3259,(R (R Z7382 u64 64) u108 108),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z7542,(R u1 Z39 1)⟩,⟨Z984,Z4556,Z984,Z984⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5340 u20 20),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2575,Z6608,Z2575,Z2575⟩⟩,⟨⟨Z191,Z3843,(R Z7731 u64 64),Z191⟩,⟨Z1323,(R Z4762 u8 8),Z1323,Z1323⟩,⟨Z2071,(R Z5530 u23 23),Z2071,Z2071⟩,⟨Z2828,Z6857,Z2828,Z2828⟩⟩,⟨⟨(R Z455 u77 77),(R Z4050 u12 12),(R Z7823 u108 108),(R Z455 u77 77)⟩,⟨(R u29 Z1472 29),(R Z4897 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2237 u108 108),Z6008,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3033 124),Z7165,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4277 u20 20),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1752,(R Z5042 u12 12),Z1752,Z1752⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z6328 u80 80),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3325,(R Z7436 u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R Z7581 u108 108),(R u65 Z71 65)⟩,⟨(R Z1038 u88 88),Z4619,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1953,(R Z5383 u20 20),Z1953,Z1953⟩,⟨(R u113 Z2614 113),Z6668,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3877,(R Z7750 u108 108),(R (R Z270 u8 8) u22 22)⟩,⟨Z1349,(R (R Z4800 u8 8) u22 22),Z1349,Z1349⟩,⟨(R u109 Z2122 109),(R Z5575 u23 23),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6925 u108 108),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z496,(R Z4083 u12 12),Z496,Z496⟩,⟨Z1500,(R (R Z4943 u12 12) u20 20),Z1500,Z1500⟩,⟨(R u45 Z2301 45),Z6092,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7266,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u79 Z767 79),(R Z4342 u22 22),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨Z1789,(R Z5090 u22 22),Z1789,Z1789⟩,⟨(R Z2485 u80 80),Z6384,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3378,(R Z7458 u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R Z7613 u108 108),(R u65 Z118 65)⟩,⟨Z1140,Z4688,Z1140,Z1140⟩,⟨Z1974,(R (R Z5426 u22 22) u23 23),Z1974,Z1974⟩,⟨(R u113 Z2708 113),(R Z6763 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,(R Z3978 u8 8),(R Z7778 u108 108),Z292⟩,⟨Z1381,(R (R Z4824 u8 8) u23 23),Z1381,Z1381⟩,⟨Z2161,Z5652,Z2161,Z2161⟩,⟨(R Z2969 u60 60),(R Z7008 u64 64),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z512,(R Z4116 u12 12),Z512,Z512⟩,⟨(R u32 (R u29 Z1557 29) 32),(R (R Z4966 u12 12) u23 23),(R u32 (R u29 Z1557 29) 32),(R u32 (R u29 Z1557 29) 32)⟩,⟨(R u45 Z2330 45),Z6192,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3183,(R Z7346 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4414 u23 23),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,Z5118,Z1825,Z1825⟩,⟨(R u113 Z2512 113),(R Z6448 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3472,(R Z7477 u80 80),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,Z7523,(R u65 Z26 65)⟩,⟨Z936,Z4476,Z936,Z936⟩,⟨Z1854,(R (R Z5317 u20 20) u22 22),Z1854,Z1854⟩,⟨(R u49 Z2532 49),(R Z6568 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z179,Z3767,(R Z7704 u64 64),Z179⟩,⟨(R u29 Z1266 29),(R (R Z4745 u8 8) u12 12),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2031 39),(R Z5501 u22 22),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2780,Z6842,Z2780,Z2780⟩⟩,⟨⟨(R Z401 u80 80),(R Z4024 u8 8),Z7804,(R Z401 u80 80)⟩,⟨Z1441,(R Z4867 u8 8),Z1441,Z1441⟩,⟨Z2210,Z5960,Z2210,Z2210⟩,⟨Z3012,Z7119,Z3012,Z3012⟩⟩,⟨⟨Z562,Z4184,Z562,Z562⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5001 u12 12),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2381,Z6284,Z2381,Z2381⟩,⟨(R u124 Z3291 124),(R Z7402 u80 80),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R Z7546 u108 108),(R u1 Z43 1)⟩,⟨Z1017,Z4572,Z1017,Z1017⟩,⟨(R u109 Z1906 109),(R Z5347 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2579 49),Z6620,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3852,Z7736,(R u1 Z195 1)⟩,⟨Z1330,(R (R (R Z4784 u8 8) u20 20) u22 22),Z1330,Z1330⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5545 u23 23),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6865 u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z478,(R (R Z4058 u12 12) u20 20),(R (R Z7829 u64 64) u108 108),Z478⟩,⟨(R u29 Z1483 29),(R (R Z4907 u12 12) u23 23),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2241,Z6024,Z2241,Z2241⟩,⟨Z3044,(R Z7200 u80 80),Z3044,Z3044⟩⟩,⟨⟨Z689,(R Z4288 u20 20),Z689,Z689⟩,⟨Z1756,(R Z5050 u12 12),Z1756,Z1756⟩,⟨Z2453,(R Z6340 u80 80),Z2453,Z2453⟩,⟨Z3333,(R Z7444 u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,Z7591,(R u1 Z90 1)⟩,⟨Z1042,Z4654,Z1042,Z1042⟩,⟨Z1960,(R Z5397 u20 20),Z1960,Z1960⟩,⟨Z2626,Z6681,Z2626,Z2626⟩⟩,⟨⟨Z277,Z3881,(R Z7758 u64 64),Z277⟩,⟨Z1353,(R (R Z4806 u8 8) u22 22),Z1353,Z1353⟩,⟨Z2138,(R Z5586 u23 23),Z2138,Z2138⟩,⟨(R u113 Z2921 113),Z6962,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z500,(R Z4088 u12 12),Z500,Z500⟩,⟨(R u29 Z1506 29),(R (R Z4950 u12 12) u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2313 109),Z6120,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7285,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z4351 u22 22),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R Z1812 u103 103),(R Z5100 u22 22),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2492 49),Z6396,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3412,(R Z7462 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3730,Z7625,(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),Z4703,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1982 39),(R Z5434 u22 22),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u113 Z2720 113),(R (R Z6786 u80 80) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z298,(R (R Z3988 u8 8) u20 20),Z7782,Z298⟩,⟨Z1391,(R Z4829 u8 8),Z1391,Z1391⟩,⟨Z2180,Z5678,Z2180,Z2180⟩,⟨(R u124 Z2975 124),(R Z7018 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4120 u12 12),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1592 93),(R (R Z4972 u12 12) u23 23),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2334 45),(R Z6208 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,(R Z7355 u108 108),Z3207,Z3207⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4422,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1829,Z5126,Z1829,Z1829⟩,⟨(R u113 Z2516 113),(R Z6508 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3493,(R (R Z7482 u64 64) u80 80),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R (R Z7488 u64 64) u80 80),(R u1 Z9 1)⟩,⟨Z923,Z4436,Z923,Z923⟩,⟨Z1834,Z5151,Z1834,Z1834⟩,⟨(R u113 Z2521 113),Z6528,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3738,Z7689,(R (R Z163 u8 8) u12 12)⟩,⟨Z1190,Z4731,Z1190,Z1190⟩,⟨(R u39 Z1990 39),(R Z5449 u22 22),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2742,Z6798,Z2742,Z2742⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3995 u8 8) u23 23),Z7789,(R u79 Z331 79)⟩,⟨Z1402,(R Z4837 u8 8),Z1402,Z1402⟩,⟨(R Z2186 u108 108),Z5768,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2984 124),(R Z7035 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u79 Z543 79),Z4138,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u32 (R u24 Z1620 24) 32),(R Z4979 u12 12),(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨(R u45 Z2339 45),Z6228,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3234 u64 64),Z7364,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R Z7532 u108 108),(R u65 Z31 65)⟩,⟨Z967,Z4491,Z967,Z967⟩,⟨(R Z1865 u108 108),(R (R Z5328 u20 20) u23 23),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2553 113),Z6580,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z184,Z3797,(R Z7713 u108 108),Z184⟩,⟨(R u93 Z1293 93),(R (R Z4753 u8 8) u22 22),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z5516 u23 23),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2785,Z6850,Z2785,Z2785⟩⟩,⟨⟨(R u1 Z408 1),(R Z4031 u8 8),(R Z7811 u64 64),(R u1 Z408 1)⟩,⟨(R u124 Z1449 124),(R Z4883 u8 8),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2230,Z5988,Z2230,Z2230⟩,⟨(R Z3023 u60 60),(R Z7136 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4259 u20 20) u23 23),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1733,(R Z5020 u12 12),Z1733,Z1733⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6309 u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3317,(R Z7413 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R (R Z7551 u64 64) u108 108),(R u65 Z64 65)⟩,⟨Z1025,Z4599,Z1025,Z1025⟩,⟨Z1937,(R Z5361 u20 20),Z1937,Z1937⟩,⟨(R u49 Z2591 49),(R Z6640 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R Z7741 u108 108),(R u65 Z232 65)⟩,⟨Z1341,(R (R Z4790 u8 8) u20 20),Z1341,Z1341⟩,⟨(R u45 Z2084 45),(R Z5553 u23 23),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2843 56),Z6870,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4067 u12 12) u23 23),Z7844,(R Z485 u12 12)⟩,⟨(R u93 Z1489 93),(R Z4914 u12 12),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2264 u12 12),Z6052,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u124 Z3083 124),(R Z7247 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z714,(R Z4311 u20 20),Z714,Z714⟩,⟨Z1763,(R Z5079 u20 20),Z1763,Z1763⟩,⟨(R Z2460 u64 64),(R (R Z6348 u64 64) u80 80),(R Z2460 u64 64),(R Z2460 u64 64)⟩,⟨Z3352,(R Z7450 u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3710,Z7601,(R u1 Z101 1)⟩,⟨(R u93 Z1082 93),Z4668,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1966,(R Z5410 u20 20),Z1966,Z1966⟩,⟨Z2664,Z6696,Z2664,Z2664⟩⟩,⟨⟨Z285,Z3886,(R Z7769 u108 108),Z285⟩,⟨Z1358,(R (R Z4813 u8 8) u23 23),Z1358,Z1358⟩,⟨Z2150,Z5610,Z2150,Z2150⟩,⟨(R u113 Z2939 113),(R Z6985 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z505,(R Z4099 u12 12),Z505,Z505⟩,⟨(R u93 Z1533 93),(R (R Z4956 u12 12) u22 22),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2319 109),Z6148,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7300 u80 80) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4374 u23 23),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,(R Z5106 u23 23),Z1818,Z1818⟩,⟨(R u49 Z2505 49),Z6420,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3427,(R (R Z7467 u64 64) u80 80),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R Z7500 u64 64),(R u65 Z19 65)⟩,⟨Z927,Z4448,Z927,Z927⟩,⟨Z1838,Z5172,Z1838,Z1838⟩,⟨(R u49 Z2525 49),(R Z6541 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3759,(R Z7696 u64 64),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R Z1196 u88 88),(R (R (R Z4736 u8 8) u12 12) u22 22),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z1998 39),(R Z5468 u22 22),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2751,Z6829,Z2751,Z2751⟩⟩,⟨⟨(R u79 Z343 79),(R Z4002 u8 8),(R Z7797 u108 108),(R u79 Z343 79)⟩,⟨Z1409,(R Z4843 u8 8),Z1409,Z1409⟩,⟨Z2191,Z5797,Z2191,Z2191⟩,⟨(R u124 Z2988 124),Z7087,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z547,Z4155,Z547,Z547⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4985 u12 12),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2359 109),Z6252,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3245,Z7375,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3615,(R Z7539 u108 108),(R u1 Z36 1)⟩,⟨Z979,Z4507,Z979,Z979⟩,⟨(R Z1869 u108 108),(R (R Z5335 u20 20) u23 23),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2557 113),Z6596,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z188,Z3826,Z7725,Z188⟩,⟨Z1310,(R Z4758 u8 8),Z1310,Z1310⟩,⟨(R u56 Z2047 56),(R Z5523 u23 23),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6854,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4044 u8 8),(R Z7819 u108 108),(R u65 Z446 65)⟩,⟨(R u124 Z1459 124),(R Z4892 u8 8),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2234,(R Z6001 u108 108),Z2234,Z2234⟩,⟨(R u124 Z3030 124),(R Z7152 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4268 u20 20),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1737,(R Z5028 u12 12),Z1737,Z1737⟩,⟨(R u109 Z2411 109),(R (R Z6321 u80 80) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3321,(R (R Z7422 u64 64) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R Z7565 u64 64),(R u65 Z68 65)⟩,⟨Z1035,Z4604,Z1035,Z1035⟩,⟨Z1946,(R Z5377 u20 20),Z1946,Z1946⟩,⟨(R u113 Z2605 113),Z6656,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z256,Z3874,(R Z7747 u64 64),Z256⟩,⟨Z1345,(R (R Z4797 u8 8) u20 20),Z1345,Z1345⟩,⟨(R u109 Z2115 109),(R Z5566 u23 23),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6880 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z491,(R Z4071 u12 12),(R Z7848 u64 64),Z491⟩,⟨(R u93 Z1495 93),(R (R (R Z4937 u12 12) u20 20) u22 22),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z6076 u108 108),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 Z3091 124),(R Z7258 u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4319 u22 22),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u39 Z1772 39),(R Z5087 u20 20),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R Z2482 u108 108),Z6368,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3372,(R (R Z7454 u80 80) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,Z7606,(R u65 Z115 65)⟩,⟨Z1127,Z4676,Z1127,Z1127⟩,⟨Z1971,(R (R Z5422 u22 22) u23 23),Z1971,Z1971⟩,⟨(R Z2677 u120 120),(R Z6712 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z289,(R (R Z3974 u8 8) u12 12),(R Z7775 u64 64),Z289⟩,⟨Z1369,(R (R Z4819 u8 8) u23 23),Z1369,Z1369⟩,⟨Z2157,Z5619,Z2157,Z2157⟩,⟨Z2953,Z6995,Z2953,Z2953⟩⟩,⟨⟨Z509,(R Z4104 u12 12),Z509,Z509⟩,⟨(R Z1552 u96 96),(R (R Z4961 u12 12) u22 22),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2325 109),Z6172,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,(R Z7319 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4395 u23 23),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,(R Z5113 u23 23),Z1822,Z1822⟩,⟨(R u113 Z2509 113),Z6436,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3454,(R (R Z7471 u80 80) u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R Z7515 u108 108),(R u65 Z23 65)⟩,⟨Z932,Z4462,Z932,Z932⟩,⟨Z1848,(R (R (R Z5313 u20 20) u22 22) u23 23),Z1848,Z1848⟩,⟨(R u49 Z2529 49),Z6556,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z175,Z3763,Z7700,Z175⟩,⟨Z1200,(R (R Z4741 u8 8) u12 12),Z1200,Z1200⟩,⟨(R u39 Z2002 39),(R Z5494 u22 22),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2777,Z6839,Z2777,Z2777⟩⟩,⟨⟨Z386,(R Z4016 u8 8),(R Z7801 u108 108),Z386⟩,⟨Z1413,(R Z4859 u8 8),Z1413,Z1413⟩,⟨Z2199,Z5890,Z2199,Z2199⟩,⟨Z2992,(R Z7100 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z555 79),Z4168,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4996 u12 12),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2363 109),Z6272,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3260,Z7386,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,Z7543,(R u1 Z40 1)⟩,⟨Z985,Z4563,Z985,Z985⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5342 u20 20),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2576 49),Z6612,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z192,Z3847,Z7733,Z192⟩,⟨Z1327,(R Z4763 u8 8),Z1327,Z1327⟩,⟨Z2074,(R Z5531 u23 23),Z2074,Z2074⟩,⟨Z2831,(R Z6862 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z459,(R Z4051 u12 12),(R Z7824 u108 108),Z459⟩,⟨(R u29 Z1475 29),(R Z4903 u8 8),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2238 u108 108),Z6012,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3034 124),(R Z7192 u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z671,(R Z4280 u20 20),Z671,Z671⟩,⟨Z1753,(R Z5045 u12 12),Z1753,Z1753⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z6332 u80 80),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3326,(R (R Z7437 u80 80) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z87,Z3674,(R Z7587 u64 64),Z87⟩,⟨Z1039,Z4620,Z1039,Z1039⟩,⟨Z1954,(R Z5384 u20 20),Z1954,Z1954⟩,⟨(R u113 Z2615 113),(R Z6672 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),Z3878,(R Z7751 u108 108),(R (R Z273 u8 8) u22 22)⟩,⟨Z1350,(R (R Z4801 u8 8) u22 22),Z1350,Z1350⟩,⟨(R u109 Z2128 109),(R Z5576 u23 23),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z6936 u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z497,(R Z4084 u12 12),Z497,Z497⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R Z4945 u12 12) u20 20),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩,⟨(R u45 Z2303 45),(R Z6100 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3100 124),(R Z7271 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z768 79),(R Z4343 u22 22),(R u79 Z768 79),(R u79 Z768 79)⟩,⟨Z1799,(R Z5093 u22 22),Z1799,Z1799⟩,⟨(R (R Z2486 u80 80) u108 108),Z6388,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3382,(R Z7459 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3725,(R Z7615 u108 108),(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),Z4691,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,(R (R Z5429 u22 22) u23 23),Z1975,Z1975⟩,⟨(R u113 Z2713 113),(R Z6778 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z293,(R Z3979 u8 8),(R Z7779 u108 108),Z293⟩,⟨Z1382,(R (R Z4825 u8 8) u23 23),Z1382,Z1382⟩,⟨Z2170,Z5666,Z2170,Z2170⟩,⟨(R Z2970 u60 60),Z7010,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R Z4117 u12 12),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u29 Z1566 29),(R (R Z4967 u12 12) u23 23),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2331 45),Z6196,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3195,Z7351,Z3195,Z3195⟩⟩,⟨⟨Z883,(R Z4415 u23 23),Z883,Z883⟩,⟨Z1826,Z5120,Z1826,Z1826⟩,⟨(R u113 Z2513 113),Z6496,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,(R (R Z7478 u64 64) u80 80),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,(R Z7524 u108 108),(R u65 Z27 65)⟩,⟨(R (R Z957 u20 20) u23 23),Z4479,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1856,(R (R Z5321 u20 20) u22 22),Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z6572,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z180,Z3773,(R Z7705 u108 108),Z180⟩,⟨(R u93 Z1281 93),(R (R Z4746 u8 8) u12 12),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2032 39),(R Z5502 u22 22),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2781 u120 120),Z6843,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4025 u8 8),(R Z7807 u64 64),(R Z402 u88 88)⟩,⟨Z1442,(R Z4869 u8 8),Z1442,Z1442⟩,⟨Z2211,Z5964,Z2211,Z2211⟩,⟨Z3015,(R Z7127 u64 64),Z3015,Z3015⟩⟩,⟨⟨Z593,Z4187,Z593,Z593⟩,⟨Z1712,(R Z5014 u12 12),Z1712,Z1712⟩,⟨Z2382,Z6288,Z2382,Z2382⟩,⟨Z3293,(R Z7403 u80 80),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R Z7547 u108 108),(R u1 Z44 1)⟩,⟨Z1018,Z4584,Z1018,Z1018⟩,⟨(R u109 Z1917 109),(R Z5353 u20 20),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2587 49),Z6624,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3854,Z7737,(R u1 Z201 1)⟩,⟨Z1333,(R (R (R Z4785 u8 8) u20 20) u23 23),Z1333,Z1333⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5546 u23 23),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6866 u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4062 u12 12) u22 22),(R (R Z7831 u64 64) u108 108),(R Z480 u12 12)⟩,⟨(R u93 Z1484 93),(R Z4908 u12 12),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2243,(R Z6025 u64 64),Z2243,Z2243⟩,⟨Z3051,(R (R Z7201 u64 64) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z693,(R Z4292 u20 20),Z693,Z693⟩,⟨Z1759,(R Z5056 u12 12),Z1759,Z1759⟩,⟨(R Z2456 u64 64),(R Z6341 u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3335,(R Z7445 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R Z7596 u64 64),(R u1 Z91 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4655,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1961,(R Z5398 u20 20),Z1961,Z1961⟩,⟨Z2628,Z6683,Z2628,Z2628⟩⟩,⟨⟨Z281,Z3882,Z7761,Z281⟩,⟨Z1354,(R (R Z4807 u8 8) u22 22),Z1354,Z1354⟩,⟨Z2144,Z5588,Z2144,Z2144⟩,⟨(R u113 Z2927 113),(R Z6964 u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z501,(R Z4094 u12 12),Z501,Z501⟩,⟨(R u29 Z1507 29),(R (R Z4951 u12 12) u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2314 109),Z6128,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7286 u64 64),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z4352 u22 22),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R Z1813 u103 103),(R Z5101 u22 22),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2493 49),(R Z6400 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3413,(R Z7463 u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3732,(R Z7626 u64 64),(R u65 Z129 65)⟩,⟨Z1146,Z4704,Z1146,Z1146⟩,⟨(R u39 Z1983 39),(R Z5437 u22 22),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2731,(R Z6791 u80 80),Z2731,Z2731⟩⟩,⟨⟨Z300,(R (R Z3990 u8 8) u22 22),Z7783,Z300⟩,⟨Z1394,(R Z4831 u8 8),Z1394,Z1394⟩,⟨Z2182,Z5691,Z2182,Z2182⟩,⟨(R u124 Z2976 124),(R Z7020 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z537 u12 12) u15 15),(R Z4126 u20 20),(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R (R Z4973 u12 12) u23 23),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u45 Z2335 45),Z6212,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3208,Z7356,Z3208,Z3208⟩⟩,⟨⟨(R Z907 u20 20),Z4430,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1830,Z5131,Z1830,Z1830⟩,⟨(R u113 Z2517 113),Z6512,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3495,(R Z7484 u80 80),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41231 ok41231)
