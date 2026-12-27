import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s37796 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577781975) (lf 7674584201973245181964) (lf 57349)) (node (lf 101715094462601) (lf 963877532842246168) (lf 9002902928456405270596) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 7084333434206809341976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990909030104334484) (lf 7896125297933001785398) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 13355901063) (lf 3375377) (lf 9002902898769591320590) (lf 13355901063)) (node (lf 53330676293649) (lf 15033172035) (lf 53330676293649) (lf 53330676293649)) (node (lf 4228309023) (lf 7084333436405832597532) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 1098963530625744908) (lf 8389369933) (lf 8389369933))) (node (node (lf 3154239499) (lf 3506491) (lf 747687700647411744) (lf 3154239499)) (node (lf 97318390243469) (lf 1135024762163740739) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453701) (lf 9297978755151535980574) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 882796796832153638) (lf 7047258149) (lf 7047258149))) (node (node (lf 117108525703317) (lf 3449251) (lf 9002893903664964468772) (lf 117108525703317)) (node (lf 3691421747) (lf 918833285130780688) (lf 3691421747) (lf 3691421747)) (node (lf 8707800064226900869260) (lf 138553498501216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298226494919463764140) (lf 8559955857719852957704) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1335431) (lf 1024123) (lf 8560181039900245147660) (lf 1335431)) (node (lf 18143888187405) (lf 900809546141335580) (lf 9076870070726705397868) (lf 18143888187405)) (node (lf 12416639129) (lf 7822284261949826400280) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164759) (lf 9298122889031309770816) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 109960357789828) (lf 3375389) (lf 7305649324896429572116) (lf 109960357789828)) (node (lf 10773348923200854310916) (lf 864786790463569966) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362543137) (lf 7379562406379015110684) (lf 4362543137) (lf 4362543137)) (node (lf 6510338079) (lf 1107970730014720014) (lf 6510338079) (lf 6510338079))) (node (node (lf 26939175854089) (lf 3227975) (lf 1071947978161569824) (lf 26939175854089)) (node (lf 61026184060967) (lf 10469212176) (lf 61026184060967) (lf 61026184060967)) (node (lf 7047094345) (lf 9298167906335885885470) (lf 7047094345) (lf 7047094345)) (node (lf 15369543845) (lf 891813891691561016) (lf 15369543845) (lf 15369543845))) (node (node (lf 47832447000599) (lf 107212584452112) (lf 7305703377987562766374) (lf 47832447000599)) (node (lf 93091568025198314593337364) (lf 1008916274136809488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322848423588385046542) (lf 8265006130714777223212) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 893033) (lf 8707601867903835865096) (lf 893033) (lf 893033)))) (node (node (node (lf 2483200005) (lf 16510599358) (lf 747675606019473422) (lf 2483200005)) (node (lf 1302559) (lf 864780749256523806) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 86871887822876) (lf 1564851) (lf 1564851)) (node (lf 5704851481) (lf 698134917183275016) (lf 5704851481) (lf 5704851481))) (node (node (lf 15944059559947) (lf 3260709) (lf 9002893894868871446548) (lf 15944059559947)) (node (lf 88859811120685952352403462) (lf 954868685058244672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630403) (lf 9298113862040845713436) (lf 1630403) (lf 1630403)) (node (lf 123709958095056) (lf 792718756635082774) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 82209907429036952849072140) (lf 3178841) (lf 891820483057057824) (lf 82209907429036952849072140)) (node (lf 96218744414351) (lf 918821190502694928) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560226109437932765320) (lf 105565196386356) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 1107994370387132486) (lf 16577847527) (lf 16577847527))) (node (node (lf 118207768879239) (lf 105564055535632) (lf 8707691961886615994416) (lf 118207768879239)) (node (lf 6936804533563976614036) (lf 7379400274593406222360) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448785) (lf 7527091332868290822190) (lf 5436448785) (lf 5436448785)) (node (lf 16309182643) (lf 8560172030501967134728) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 8560027918612425900046) (lf 2617319431)) (node (lf 53328528793629) (lf 11677319203) (lf 53328528793629) (lf 53328528793629)) (node (lf 8389107741) (lf 109961632350236) (lf 8389107741) (lf 8389107741)) (node (lf 1810587) (lf 1107970729612066824) (lf 1810587) (lf 1810587))) (node (node (lf 112710479093893) (lf 3506479) (lf 8560027923010472411158) (lf 112710479093893)) (node (lf 26941055082509) (lf 1135017070347386952) (lf 26941055082509) (lf 26941055082509)) (node (lf 7822338331541218279556) (lf 8264916051025648255006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 114359611818016) (lf 1876163) (lf 1876163))) (node (node (lf 46732801122323) (lf 3211625) (lf 7231916400593078714404) (lf 46732801122323)) (node (lf 3288719405) (lf 783720896249823248) (lf 3288719405) (lf 3288719405)) (node (lf 100344827885064449117683724) (lf 123158187999296) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 7231754255613330292744) (lf 1941613) (lf 1941613))) (node (node (lf 2214797335) (lf 734172511369134104) (lf 9003056039848619868208) (lf 2214797335)) (node (lf 93696104730989123407855654) (lf 95667712540696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 7822284277342989189172) (lf 1744981) (lf 1744981)) (node (lf 139104664461493) (lf 7674485122781442850828) (lf 139104664461493) (lf 139104664461493))))) (node (node (node (node (lf 155655) (lf 16577781975) (lf 7231916387398939181068) (lf 155655)) (node (lf 828746454143238280) (lf 1134990677303123992) (lf 9076861041537218084932) (lf 828746454143238280)) (node (lf 9076653869361651826838) (lf 7084360455804573614104) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 7527172407557188288576) (lf 1761367) (lf 1761367))) (node (node (lf 13745036271623) (lf 3358995) (lf 675621310113693716) (lf 13745036271623)) (node (lf 87046201075363972785569808) (lf 16913031292) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12953575583) (lf 9297942725255005323292) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 85221680873486) (lf 15101305037) (lf 15101305037))) (node (node (lf 96217938911367) (lf 3408193) (lf 891802890870751264) (lf 96217938911367)) (node (lf 103915460010125) (lf 10200743952) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416071) (lf 8265006123018195828766) (lf 5436416071) (lf 5436416071)) (node (lf 7852564549) (lf 1062940781927301158) (lf 7852564549) (lf 7852564549))) (node (node (lf 117110136348821) (lf 3391869) (lf 8781541981979301953572) (lf 117110136348821)) (node (lf 12282388627) (lf 918834384642424848) (lf 12282388627) (lf 12282388627)) (node (lf 5436432455) (lf 9297942734051098345516) (lf 5436432455) (lf 5436432455)) (node (lf 909359) (lf 8707538817509052563464) (lf 909359) (lf 909359)))) (node (node (node (lf 1597579) (lf 8389566573) (lf 9002947933666353479692) (lf 1597579)) (node (lf 33537050976269) (lf 954848888547205148) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526425) (lf 7822320290746845429784) (lf 12953526425) (lf 12953526425)) (node (lf 1108007568553951430) (lf 8265105225299742343240) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 1138699) (lf 3490077) (lf 7305658332095684329492) (lf 1138699)) (node (lf 125906229502117) (lf 918829992434565166) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557171377) (lf 8265006121918684200988) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321431) (lf 792718756500865044) (lf 15101321431) (lf 15101321431))) (node (node (lf 44533509398543) (lf 3375437) (lf 891809487940616224) (lf 44533509398543)) (node (lf 61026049777679) (lf 864776894657298448) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455614661) (lf 112161729380396) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 1071957876786708536) (lf 7986815079) (lf 7986815079))) (node (node (lf 47832447049751) (lf 89620801110032) (lf 9002803832771928522790) (lf 47832447049751)) (node (lf 99517816152213) (lf 1135019264605519888) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879004368910) (lf 7896125292435443646508) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 860241) (lf 7231916385199915925512) (lf 860241) (lf 860241)))) (node (node (node (lf 10000343173) (lf 1024065) (lf 891790796242812942) (lf 10000343173)) (node (lf 86441664369572614550798350) (lf 918821190502998046) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1466523) (lf 6715326497336932417564) (lf 1466523) (lf 1466523)) (node (lf 1549285556453179416) (lf 85221278220296) (lf 1549285556453179416) (lf 1549285556453179416))) (node (node (lf 42334217674763) (lf 3211559) (lf 9076861015148939018260) (lf 42334217674763)) (node (lf 1035923583015338118) (lf 963875879145463872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 46734412161093) (lf 95668115193886) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101296848) (lf 1044920335768289302) (lf 15101296848) (lf 15101296848))) (node (node (lf 1543675923) (lf 3293529) (lf 1098986069003108384) (lf 1543675923)) (node (lf 131404458746023) (lf 1134993975837704208) (lf 131404458746023) (lf 131404458746023)) (node (lf 630859) (lf 117659824472116) (lf 630859) (lf 630859)) (node (lf 16577781927) (lf 1062977065811017832) (lf 16577781927) (lf 16577781927))) (node (node (lf 6715326495144419672198) (lf 112163272884240) (lf 8707746005082144538672) (lf 6715326495144419672198)) (node (lf 9002857884217955877012) (lf 8264843990133075312664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 9297978763947629002798) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724936101522781798484) (lf 8560181037701221892104) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 6494001589552452780046) (lf 4764852231)) (node (lf 35736342749201) (lf 12214255651) (lf 35736342749201) (lf 35736342749201)) (node (lf 16980123837) (lf 123155772080156) (lf 16980123837) (lf 16980123837)) (node (lf 1728715) (lf 85221546655756) (lf 1728715) (lf 1728715))) (node (node (lf 918820095354028164) (lf 3359031) (lf 7305703369191469744150) (lf 918820095354028164)) (node (lf 59926403915789) (lf 1008918479804039244) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630279) (lf 7822203200455068467230) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 747687708499165220) (lf 1892547) (lf 1892547))) (node (node (lf 46732801187861) (lf 3285391) (lf 8707655926492527198244) (lf 46732801187861)) (node (lf 35737416605713) (lf 900814488306286608) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082829) (lf 117661166649416) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 639585916024897544) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 18143619751945) (lf 10939990040) (lf 7674728341350577111096) (lf 18143619751945)) (node (lf 101717107957911) (lf 109961363914776) (lf 101717107957911) (lf 101717107957911)) (node (lf 7852433477) (lf 8265042163909842763828) (lf 7852433477) (lf 7852433477)) (node (lf 65428660084791) (lf 8707529812508821061644) (lf 65428660084791) (lf 65428660084791))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16577798329) (lf 8707655913298387664908) (lf 77978150488493595035746308)) (node (lf 237595) (lf 878288799225069596) (lf 8707908146763358076998) (lf 237595)) (node (lf 35737953558553) (lf 7896017195049270280216) (lf 35737953558553) (lf 35737953558553)) (node (lf 6376054807) (lf 7822338327135587500096) (lf 6376054807) (lf 6376054807))) (node (node (lf 9740205138888510980100) (lf 3277077) (lf 9002686729286012026900) (lf 9740205138888510980100)) (node (lf 1368227) (lf 878307491996762156) (lf 1368227) (lf 1368227)) (node (lf 1564855) (lf 7822230220953321111580) (lf 1564855) (lf 1564855)) (node (lf 16980353237) (lf 828747553117241358) (lf 16980353237) (lf 16980353237))) (node (node (lf 95668115988618) (lf 3178821) (lf 1071946878649925664) (lf 95668115988618)) (node (lf 6936768500368374268044) (lf 864774695634010128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 4899528713) (lf 7822338308443889827870) (lf 4899528713) (lf 4899528713)) (node (lf 16443580645) (lf 891809493645049904) (lf 16443580645) (lf 16443580645))) (node (node (lf 7822230218758660702340) (lf 3506557) (lf 8707800041680603316260) (lf 7822230218758660702340)) (node (lf 31339638579237) (lf 1135007169977434128) (lf 31339638579237) (lf 31339638579237)) (node (lf 6376005647) (lf 8264952087519248678956) (lf 6376005647) (lf 6376005647)) (node (lf 7449976937) (lf 891787497707929608) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 1089541) (lf 139104597409980) (lf 666610812324053006) (lf 1089541)) (node (lf 85837127663780156267462668) (lf 1008895937198424092) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516139) (lf 7896125281440327368728) (lf 516139) (lf 516139)) (node (lf 1108007568553853078) (lf 8265105227498765598796) (lf 1108007568553853078) (lf 1108007568553853078))) (node (node (lf 5033517067) (lf 3440927) (lf 7674638249566820237332) (lf 5033517067)) (node (lf 1026919682161262724) (lf 918833290969448500) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115624304816) (lf 8265042150715703230492) (lf 106115624304816) (lf 106115624304816)) (node (lf 14967038111) (lf 891797948303196180) (lf 14967038111) (lf 14967038111))) (node (node (lf 26940249612301) (lf 3539277) (lf 1071953475719790624) (lf 26940249612301)) (node (lf 97318524510375) (lf 1008892084880637968) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614601) (lf 138550008840236) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 1062957274601717828) (lf 7449927719) (lf 7449927719))) (node (node (lf 84023517546408279848181766) (lf 1597456) (lf 8560181054193896308774) (lf 84023517546408279848181766)) (node (lf 103916265447573) (lf 1135030259721961488) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436448785) (lf 9298113870836938735660) (lf 5436448785) (lf 5436448785)) (node (lf 13577299093589848621104) (lf 8707655911099364409352) (lf 13577299093589848621104) (lf 13577299093589848621104)))) (node (node (node (lf 11074117765) (lf 3162371) (lf 1071934784021987342) (lf 11074117765)) (node (lf 855771350710796430) (lf 963877533244899358) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575925) (lf 7895918118056491204636) (lf 4362575925) (lf 4362575925)) (node (lf 761931) (lf 828747552714588168) (lf 761931) (lf 761931))) (node (node (lf 42334217805837) (lf 3326247) (lf 828744798566613014) (lf 42334217805837)) (node (lf 3154468875) (lf 1135012670153392192) (lf 3154468875) (lf 3154468875)) (node (lf 97926681115943859833552900) (lf 109961766567966) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827427) (lf 90170355646496) (lf 827427) (lf 827427))) (node (node (lf 12013707411) (lf 3473755) (lf 1107994367903711264) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 12214255632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679437) (lf 109963377180726) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 1071986464089030764) (lf 15638257865) (lf 15638257865))) (node (node (lf 7896026205551489900678) (lf 117658683621392) (lf 7674737344151785357360) (lf 7896026205551489900678)) (node (lf 34638441930791) (lf 6715326495137909162008) (lf 34638441930791) (lf 34638441930791)) (node (lf 123159329734856) (lf 8265006131814288850990) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662549) (lf 9003056017858387312648) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 9597689991) (lf 3260681) (lf 8781442890692871716878) (lf 9597689991)) (node (lf 35736342732825) (lf 13087801408) (lf 35736342732825) (lf 35736342732825)) (node (lf 12684992669) (lf 6715389547731715719196) (lf 12684992669) (lf 12684992669)) (node (lf 1810525) (lf 828747552983023628) (lf 1810525) (lf 1810525))) (node (node (lf 918828892453707908) (lf 3211577) (lf 9076590800270807924758) (lf 918828892453707908)) (node (lf 90673421238059478307602444) (lf 963886874261880899) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 118210990497927) (lf 7084360459103108497438) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925283) (lf 891802896575283236) (lf 1925283) (lf 1925283))) (node (node (lf 83418980840616371656237074) (lf 3195253) (lf 7305739405685070168100) (lf 83418980840616371656237074)) (node (lf 11215908654132681342992) (lf 1135001672419213328) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130306155323589) (lf 117661435084876) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 7305550239107557474312) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1677893641) (lf 864780748853870616) (lf 8560181064089500958776) (lf 1677893641)) (node (lf 135802505339063) (lf 123155503644696) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726246480931749908) (lf 9298077846437966217268) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1684411688424226870) (lf 792710503452639244) (lf 1684411688424226870) (lf 1684411688424226870))))) (node (node (node (node (lf 1335429) (lf 16510779576) (lf 7305793435686459179020) (lf 1335429)) (node (lf 1302683) (lf 783715955829489692) (lf 9076861042636729712710) (lf 1302683)) (node (lf 1405158271937314840) (lf 7527091320773662916632) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 65426780905495) (lf 7896161332227578953792) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 110511187370119) (lf 3227927) (lf 882786895388737556) (lf 110511187370119)) (node (lf 29140078338053) (lf 954857689941966892) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581121) (lf 7084369465202851627036) (lf 1581121) (lf 1581121)) (node (lf 16980353181) (lf 936826796073680910) (lf 16980353181) (lf 16980353181))) (node (node (lf 18143082831885) (lf 3293509) (lf 891803990382395424) (lf 18143082831885)) (node (lf 8707709974640019669132) (lf 963853888912556048) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120437257) (lf 7896161313535881281566) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 1071953478740197424) (lf 15906676933) (lf 15906676933))) (node (node (lf 17044108140563) (lf 109962102112323) (lf 8781695104366632828964) (lf 17044108140563)) (node (lf 31339638464533) (lf 963875879145439248) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449862215) (lf 9297978762848117375020) (lf 7449862215) (lf 7449862215)) (node (lf 7449944113) (lf 6493992579054663139336) (lf 7449944113) (lf 7449944113)))) (node (node (node (lf 4630585349) (lf 16577847519) (lf 6493929531958414721038) (lf 4630585349)) (node (lf 990878240020267148) (lf 1135014318951071772) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1564861) (lf 9298113859841822457880) (lf 1564861) (lf 1564861)) (node (lf 6510272585) (lf 90170356359204) (lf 6510272585) (lf 6510272585))) (node (node (lf 11476787339) (lf 3244321) (lf 9076590799171296296980) (lf 11476787339)) (node (lf 10846928735012479320070) (lf 900827140743299136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 581699) (lf 8265060165114212745244) (lf 581699) (lf 581699)) (node (lf 794705) (lf 1071941933398343700) (lf 794705) (lf 794705))) (node (node (lf 44532435656713) (lf 3539279) (lf 891813885987192864) (lf 44532435656713)) (node (lf 131403519221927) (lf 783713199668314128) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595131529) (lf 117659421818926) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 936857584546742342) (lf 16040927463) (lf 16040927463))) (node (node (lf 87421443301511) (lf 95668450738192) (lf 7231952435987167510576) (lf 87421443301511)) (node (lf 103915996881045) (lf 6420169582758764707864) (lf 103915996881045) (lf 103915996881045)) (node (lf 663569) (lf 7822230230848925761582) (lf 663569) (lf 663569)) (node (lf 16443662547) (lf 7305739390291907379208) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 13221798021) (lf 3227907) (lf 6789140487533087719438) (lf 13221798021)) (node (lf 8191210140077751713934) (lf 1134993975838007326) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 95667980976156) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608356753915930) (lf 1044920334828765192) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 95118293049483) (lf 3506477) (lf 1107967979624333334) (lf 95118293049483)) (node (lf 15772016811) (lf 918844288233209928) (lf 15772016811) (lf 15772016811)) (node (lf 125907571875973) (lf 123155906297886) (lf 125907571875973) (lf 125907571875973)) (node (lf 106994141370981130044981282) (lf 96765278027808) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1220629) (lf 3514795) (lf 7305658340891777351716) (lf 1220629)) (node (lf 8781505959233624260750) (lf 14227767312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132727140365) (lf 109964048269376) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726059) (lf 1108015258960576620) (lf 15906726059) (lf 15906726059))) (node (node (lf 13745439023113) (lf 123158389325840) (lf 9002902917461288992816) (lf 13745439023113)) (node (lf 30239992635415) (lf 7895918115857467949080) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916691) (lf 8265060175009817395246) (lf 14295916691) (lf 14295916691)) (node (lf 16980549813) (lf 6051171644292049518604) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 10134610055) (lf 3195149) (lf 8560172033800502018062) (lf 10134610055)) (node (lf 53330676293661) (lf 14228414548) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592311) (lf 7895981168451274506268) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 936825696562053132) (lf 6510321693) (lf 6510321693))) (node (node (lf 25840603766799) (lf 3359035) (lf 9002893895968383074326) (lf 25840603766799)) (node (lf 95119232770189) (lf 1135023665269669972) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035937878814244998) (lf 9297969747952281223198) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1876069) (lf 1044925283906158628) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190675) (lf 3252619) (lf 7674728330355460833316) (lf 99516071190675)) (node (lf 105564995961004) (lf 1008901980485435408) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306960629957) (lf 123159530176596) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 5534689829625983565832) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 3825475609) (lf 954852741401444376) (lf 9002947957855609290808) (lf 3825475609)) (node (lf 100617327796375) (lf 7527046284777389129752) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206597) (lf 7527136373262611120182) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 1062926485121400844) (lf 16577880247) (lf 16577880247)))))) (node (node (node (node (node (lf 90117) (lf 16577781943) (lf 8781388846397831544844) (lf 90117)) (node (lf 101715094446217) (lf 1008895936929988632) (lf 9076689904751377694788) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 7895990173451506008088) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364884) (lf 7896161326730020814902) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 13356032135) (lf 3408145) (lf 8560226076996030562318) (lf 13356032135)) (node (lf 87045020344130017658339344) (lf 15033983072) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4228243487) (lf 7822203199355556839452) (lf 4228243487) (lf 4228243487)) (node (lf 6241755165) (lf 1107970729880502284) (lf 6241755165) (lf 6241755165))) (node (node (lf 3154370575) (lf 3522875) (lf 792723697592205344) (lf 3154370575)) (node (lf 130304007577765) (lf 1135024766928781398) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899528773) (lf 7527136360068471586846) (lf 4899528773) (lf 4899528773)) (node (lf 7852630117) (lf 891803996086911014) (lf 7852630117) (lf 7852630117))) (node (node (lf 99516071190661) (lf 3187075) (lf 7674737337554715590692) (lf 99516071190661)) (node (lf 12282405043) (lf 954862082686615568) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 7527055302971760164908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413527748780) (lf 675614713043927048) (lf 1135037413527748780) (lf 1135037413527748780)))) (node (node (node (lf 1597575) (lf 1007731) (lf 8707754992490189996044) (lf 1597575)) (node (lf 33537319477269) (lf 918820090991370268) (lf 9076897092324469669996) (lf 33537319477269)) (node (lf 106115288703129) (lf 7896071238244798824472) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804653068487) (lf 9298167925027583557696) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 900803497552822404) (lf 3391773) (lf 7674584206371291693076) (lf 900803497552822404)) (node (lf 10773348927598900822020) (lf 900815587817930787) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362477601) (lf 7527136358968959959068) (lf 4362477601) (lf 4362477601)) (node (lf 778327) (lf 738675560972320788) (lf 778327) (lf 778327))) (node (node (lf 44531361898505) (lf 3260743) (lf 1107976775717404704) (lf 44531361898505)) (node (lf 61026184060943) (lf 774704900767711248) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436416009) (lf 95669054717996) (lf 5436416009) (lf 5436416009)) (node (lf 9003074085041038983332) (lf 936849887965347896) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 30238650327059) (lf 89620666875920) (lf 7674638259462424887334) (lf 30238650327059)) (node (lf 93091568025196665124454420) (lf 1135017065582231568) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12322920481182422974478) (lf 9298023798844391161900) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 7315726417) (lf 6494001586253917896712) (lf 7315726417) (lf 7315726417)))) (node (node (node (lf 4630683653) (lf 15973728446) (lf 792711602964267022) (lf 4630683653)) (node (lf 18144022421519) (lf 864777994370547742) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564843) (lf 6346391615862070296604) (lf 1564843) (lf 1564843)) (node (lf 1549291054145634376) (lf 698136016694919176) (lf 1549291054145634376) (lf 1549291054145634376))) (node (node (lf 24740152582155) (lf 3309861) (lf 8560181044298291658772) (lf 24740152582155)) (node (lf 100617059360903) (lf 954868679756505152) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 9298122869240100470812) (lf 1663171) (lf 1663171)) (node (lf 15101313244) (lf 882790749182656534) (lf 15101313244) (lf 15101313244))) (node (node (lf 82209907429036952849072136) (lf 3211609) (lf 936856480001851424) (lf 82209907429036952849072136)) (node (lf 131403384971431) (lf 954849988058529808) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044945627757707400) (lf 109963242962996) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911047) (lf 1044949473161969744) (lf 16040911047) (lf 16040911047))) (node (node (lf 118209782161559) (lf 105557613084688) (lf 7305793455477668479024) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 7526974227183351070744) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436416017) (lf 7822239238048180518958) (lf 5436416017) (lf 5436416017)) (node (lf 1108019665060905138) (lf 8707745983091911983112) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 8781388847497343172622) (lf 4764803079)) (node (lf 18144022437905) (lf 11678277678) (lf 18144022437905) (lf 18144022437905)) (node (lf 12953559221) (lf 112160655638556) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 698136016963354636) (lf 1827027) (lf 1827027))) (node (node (lf 112711552835717) (lf 3522863) (lf 8781388851895389683734) (lf 112711552835717)) (node (lf 59926672416805) (lf 954875282128011340) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412634141899923931268) (lf 9297933719155262193694) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 127553751547936) (lf 1876131) (lf 1876131))) (node (node (lf 29139004497941) (lf 3260777) (lf 7305703376888051138596) (lf 29139004497941)) (node (lf 35737416622097) (lf 810742494416699408) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344827939109294114947084) (lf 138551351017536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8389501005) (lf 7305541231908302716936) (lf 8389501005) (lf 8389501005))) (node (node (lf 31337759301641) (lf 734173610880778264) (lf 9076843016143592292400) (lf 31337759301641)) (node (lf 93696104730989123407855638) (lf 98966247473176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704933445) (lf 7896071253637961613364) (lf 5704933445) (lf 5704933445)) (node (lf 139104664330421) (lf 8707502790911056789516) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 286727) (lf 16577650871) (lf 7305703363693911605260) (lf 286727)) (node (lf 101165338640520) (lf 1135014318682636312) (lf 9003083072441500418116) (lf 101165338640520)) (node (lf 1515577) (lf 7379508360984463310872) (lf 1515577) (lf 1515577)) (node (lf 5839151175) (lf 7896107289032050409536) (lf 5839151175) (lf 5839151175))) (node (node (lf 40133315338247) (lf 3424531) (lf 6493929535256949604372) (lf 40133315338247)) (node (lf 303139) (lf 783720904101576748) (lf 303139) (lf 303139)) (node (lf 1581247) (lf 6715425576528734748700) (lf 1581247) (lf 1581247)) (node (lf 16980386013) (lf 738675560569667598) (lf 16980386013) (lf 16980386013))) (node (node (lf 783713206178758790) (lf 3440961) (lf 936838887815544864) (lf 783713206178758790)) (node (lf 130304812884133) (lf 774702701744422928) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874311) (lf 9298023791147809767454) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852564517) (lf 1071947981182058534) (lf 7852564517) (lf 7852564517))) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 9002902910864219226148) (lf 6641530511650192507012)) (node (lf 16308953267) (lf 954863182198259728) (lf 16308953267) (lf 16308953267)) (node (lf 6376005703) (lf 6715425585324827770924) (lf 6376005703) (lf 6376005703)) (node (lf 16040943791) (lf 792708304429383688) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1335443) (lf 114852565098911132447113276) (lf 8707908114877520871436) (lf 1335443)) (node (lf 85835946946058649289785356) (lf 963859940924637212) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 864792845495992472) (lf 7896107267041817853976) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 999917328870719638) (lf 7896161338824648720460) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 1006739467) (lf 3522845) (lf 6789194534027151147028) (lf 1006739467)) (node (lf 810742502000967812) (lf 918841538044854318) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 869299194305118384) (lf 9298023790048298139676) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843423) (lf 792714906532446228) (lf 1843423) (lf 1843423))) (node (node (lf 18143082815497) (lf 3391821) (lf 936845484885409824) (lf 18143082815497)) (node (lf 91276186993368266130636814) (lf 900805692213133328) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147973) (lf 116559775957036) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 891820488761327684) (lf 7047274567) (lf 7047274567))) (node (node (lf 84022336846697872777953286) (lf 86865915133968) (lf 7305793449980110340134) (lf 84022336846697872777953286)) (node (lf 134702322573477) (lf 1008922871206674448) (lf 134702322573477) (lf 134702322573477)) (node (lf 1712209) (lf 8265060173910305767468) (lf 1712209) (lf 1712209)) (node (lf 860209) (lf 7305703361494888349704) (lf 860209) (lf 860209)))) (node (node (node (lf 11074084997) (lf 8389402689) (lf 936826793187606542) (lf 11074084997)) (node (lf 86441664369572064459407374) (lf 918841536971112478) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1400987) (lf 7084261378811794538524) (lf 1400987) (lf 1400987)) (node (lf 1549291054145536024) (lf 738675560167014408) (lf 1549291054145536024) (lf 1549291054145536024))) (node (node (lf 24740957921293) (lf 3227943) (lf 738672804677025814) (lf 24740957921293)) (node (lf 1035927981061849222) (lf 963877535526600768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926090784102505085681668) (lf 98966650126366) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 1062934734277804054) (lf 843877) (lf 843877))) (node (node (lf 5570207763) (lf 3342681) (lf 1044943972181000224) (lf 5570207763)) (node (lf 131403384938639) (lf 11543085072) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772262603) (lf 123157382692916) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1071984265065775208) (lf 15503777959) (lf 15503777959))) (node (node (lf 7895918115861830975622) (lf 116559171977232) (lf 8781532981377116962864) (lf 7895918115861830975622)) (node (lf 9002857885867424645268) (lf 9297861658262689251352) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027423944) (lf 7527136368864564609070) (lf 14027423944) (lf 14027423944)) (node (lf 13724936101522781667380) (lf 8707754990291166740488) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 2617434119) (lf 3178761) (lf 7305703364793423233038) (lf 2617434119)) (node (lf 53328528793617) (lf 12215148598) (lf 53328528793617) (lf 53328528793617)) (node (lf 12685058221) (lf 138548935098396) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 738675560435449868) (lf 1728667) (lf 1728667))) (node (node (lf 918828891447050372) (lf 3408183) (lf 7674638250666331865110) (lf 918828891447050372)) (node (lf 90671650296583557193433100) (lf 1135019267223158860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839069255) (lf 7895990176750040891422) (lf 5839069255) (lf 5839069255)) (node (lf 1892515) (lf 792723704772952100) (lf 1892515) (lf 1892515))) (node (node (lf 46732801122309) (lf 3375473) (lf 8781442902787499622436) (lf 46732801122309)) (node (lf 4362477613) (lf 918828887084204048) (lf 4362477613) (lf 4362477613)) (node (lf 130305886871749) (lf 123158724870216) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 6493893499862860808200) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 31338296188949) (lf 13087473688) (lf 8707746009480191049784) (lf 31338296188949)) (node (lf 135802102669491) (lf 112160387203096) (lf 135802102669491) (lf 135802102669491)) (node (lf 5704818709) (lf 7822338320538517733428) (lf 5704818709) (lf 5704818709)) (node (lf 1684411689229664342) (lf 675616912067182604) (lf 1684411689229664342) (lf 1684411689229664342))))) (node (node (node (node (lf 1106053) (lf 16443580601) (lf 7305739392490930634764) (lf 1106053)) (node (lf 253979) (lf 10940022812) (lf 8781695123058330501190) (lf 253979)) (node (lf 35737953542169) (lf 9297969744653746339864) (lf 35737953542169) (lf 35737953542169)) (node (lf 7986667591) (lf 7896125303430559924288) (lf 7986667591) (lf 7986667591))) (node (node (lf 9740205143286557491204) (lf 3293461) (lf 738671705165398036) (lf 9740205143286557491204)) (node (lf 1400995) (lf 900814494413422636) (lf 1400995) (lf 1400995)) (node (lf 12819226783) (lf 7896017197248293535772) (lf 12819226783) (lf 12819226783)) (node (lf 14832803997) (lf 882790748645785614) (lf 14832803997) (lf 14832803997))) (node (node (lf 95668115988614) (lf 3195205) (lf 792724797103849504) (lf 95668115988614)) (node (lf 8707709976289488486564) (lf 900803493189845008) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259986953) (lf 7896125284738862252062) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 936845489918836784) (lf 15638241477) (lf 15638241477))) (node (node (lf 7822230220957683957892) (lf 3539325) (lf 8781587017975575740452) (lf 7822230220957683957892)) (node (lf 31339638579221) (lf 900825483422728208) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449747471) (lf 9297969755648862617644) (lf 7449747471) (lf 7449747471)) (node (lf 909421) (lf 936823494652723208) (lf 909421) (lf 909421)))) (node (node (node (lf 872488965) (lf 139104597278908) (lf 6051198666989325418510) (lf 872488965)) (node (lf 103914386137229) (lf 1008913529384468508) (lf 103914386137229) (lf 103914386137229)) (node (lf 1007679) (lf 8265060162915189489688) (lf 1007679) (lf 1007679)) (node (lf 6510272597) (lf 9298122900026426048596) (lf 6510272597) (lf 6510272597))) (node (node (lf 9597722763) (lf 3473695) (lf 8560081965106489327636) (lf 9597722763)) (node (lf 8412526040113556504708) (lf 954862087988478004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624272048) (lf 9298059818845317169180) (lf 106115624272048) (lf 106115624272048)) (node (lf 1826975) (lf 936833944576983060) (lf 1826975) (lf 1826975))) (node (node (lf 44532435656717) (lf 3359055) (lf 1098975073886666784) (lf 44532435656717)) (node (lf 97318524510351) (lf 1134992876326060048) (lf 97318524510351) (lf 97318524510351)) (node (lf 128106595147913) (lf 105564793733166) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 1071964473856475204) (lf 7986798663) (lf 7986798663))) (node (node (lf 87421443301523) (lf 94568939094032) (lf 8707755006783841157158) (lf 87421443301523)) (node (lf 101716973625493) (lf 5829873772398985314328) (lf 101716973625493) (lf 101716973625493)) (node (lf 663625) (lf 9298167914032467279916) (lf 663625) (lf 663625)) (node (lf 1990771) (lf 8781442887394336833544) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 1107963581577822222) (lf 13221601413)) (node (lf 999886538786652302) (lf 1008895937332641822) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 8264852999531353325596) (lf 4362575917) (lf 4362575917)) (node (lf 1007709) (lf 882790748243132424) (lf 1007709) (lf 1007709))) (node (node (lf 80999653353768227677749252) (lf 3375405) (lf 891795194289324054) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 1135012667535679552) (lf 11745468587) (lf 11745468587)) (node (lf 117111747322053) (lf 112160789856286) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 91269867290656) (lf 942183) (lf 942183))) (node (node (lf 12013723795) (lf 3490139) (lf 1071984262045827104) (lf 12013723795)) (node (lf 8781442908838841073806) (lf 12885426192) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535388921869) (lf 112162400469046) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638241481) (lf 1099008061853302892) (lf 15638241481) (lf 15638241481))) (node (node (lf 7896026205551422750854) (lf 117660831105040) (lf 8560181059691454447664) (lf 7896026205551422750854)) (node (lf 31339772698647) (lf 7084261376612771282968) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 9298023799943902789678) (lf 5839167571) (lf 5839167571)) (node (lf 16443662517) (lf 9003074032256896827400) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 10134560903) (lf 3293449) (lf 9076590795872761413646) (lf 10134560903)) (node (lf 53328528777241) (lf 13423108168) (lf 53328528777241) (lf 53328528777241)) (node (lf 16980091053) (lf 7084324429206577840156) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 882790748511567884) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171471) (lf 3277113) (lf 7305739397988488773654) (lf 1171471)) (node (lf 97318390292645) (lf 963886881576763476) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023044231) (lf 7822230222052832739358) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990851) (lf 936838887815544859) (lf 1990851) (lf 1990851))) (node (node (lf 83418980840614172431630340) (lf 3277173) (lf 7674674287159932289060) (lf 83418980840614172431630340)) (node (lf 106114751783085) (lf 819750793317302288) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 123158993305676) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127590573) (lf 8559928836122088685576) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3825410069) (lf 900809545872900120) (lf 8707755016679445807160) (lf 3825410069)) (node (lf 101717107859607) (lf 138548666662936) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704470319301) (lf 7896161325630509187124) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798700558169410289718) (lf 828739301008474124) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1597573) (lf 135256306679992) (lf 8560172032700990390284) (lf 1597573)) (node (lf 1269907) (lf 864780749122306076) (lf 9003083073541012045894) (lf 1269907)) (node (lf 106115288719541) (lf 8264961083723387158552) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038389123694614) (lf 8265096213702441074752) (lf 103367511432038389123694614) (lf 103367511432038389123694614))) (node (node (lf 110511187370117) (lf 3277079) (lf 1062930883167911956) (lf 110511187370117)) (node (lf 55528894341157) (lf 1135001672419213347) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222010401) (lf 7896026204447548293148) (lf 35738222010401) (lf 35738222010401)) (node (lf 1826911) (lf 1044920335231418382) (lf 1826911) (lf 1826911))) (node (node (lf 26939175854093) (lf 3342661) (lf 936839987327189024) (lf 26939175854093)) (node (lf 8707709976289488437388) (lf 1008889885857349648) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047028805) (lf 9298113863140357341214) (lf 7047028805) (lf 7047028805)) (node (lf 15906676901) (lf 1098975076504469552) (lf 15906676901) (lf 15906676901))) (node (node (lf 47830433718291) (lf 83565232717840) (lf 9076861023945032040484) (lf 47830433718291)) (node (lf 64325255864357) (lf 1008911876090232848) (lf 64325255864357) (lf 64325255864357)) (node (lf 6375923727) (lf 7527136367765052981292) (lf 6375923727) (lf 6375923727)) (node (lf 909393) (lf 7231862342004387381256) (lf 909393) (lf 909393)))) (node (node (node (lf 1409392645) (lf 16577847487) (lf 8707538820807587446798) (lf 1409392645)) (node (lf 990895282651873428) (lf 10940039198) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548467) (lf 8265105198911463276568) (lf 1548467) (lf 1548467)) (node (lf 6510272537) (lf 96767426125872) (lf 6510272537) (lf 6510272537))) (node (node (lf 13624270987) (lf 3178789) (lf 7305739396888977145876) (lf 13624270987)) (node (lf 10847144912193109418018) (lf 918839888039215168) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 614467) (lf 9298077833243826683932) (lf 614467) (lf 614467)) (node (lf 6510223393) (lf 85222217744406) (lf 6510223393) (lf 6510223393))) (node (node (lf 44533509398537) (lf 3375445) (lf 936849882931986464) (lf 44533509398537)) (node (lf 105015240155279) (lf 819741997224149008) (lf 105015240155279) (lf 105015240155279)) (node (lf 128107132035209) (lf 123156980039726) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 1044943975603830854) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985504407) (lf 107214061027344) (lf 7305739412282139934768) (lf 100615985504407)) (node (lf 134702859460773) (lf 6641530511643681980440) (lf 134702859460773) (lf 134702859460773)) (node (lf 5436448841) (lf 8264952088618760306734) (lf 5436448841) (lf 5436448841)) (node (lf 16443662515) (lf 8707691939896383438856) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1105927) (lf 3260675) (lf 7231862345302922264590) (lf 1105927)) (node (lf 18144022470681) (lf 1135014319085289502) (lf 18144022470681) (lf 18144022470681)) (node (lf 8389107765) (lf 98966515908636) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 1062934733338279944) (lf 1827037) (lf 1827037))) (node (node (lf 112710479093899) (lf 3359023) (lf 6493992586751244533782) (lf 112710479093899)) (node (lf 8633859947400709554314) (lf 963880282359513160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125908377247941) (lf 138549069316126) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 107762541953056) (lf 1892581) (lf 1892581))) (node (node (lf 15944596496403) (lf 3162467) (lf 7674593222366639472676) (lf 15944596496403)) (node (lf 1450033) (lf 14362001424) (lf 1450033) (lf 1450033)) (node (lf 59928551661581) (lf 112163071557696) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 630578716770140168) (lf 16040943819) (lf 16040943819))) (node (node (lf 31337759301653) (lf 138549404860432) (lf 9076689893756261417008) (lf 31337759301653)) (node (lf 34638307581975) (lf 8264852997332330070040) (lf 34638307581975) (lf 34638307581975)) (node (lf 16309215443) (lf 8265096203806836424750) (lf 16309215443) (lf 16309215443)) (node (lf 16443547861) (lf 6493893502061884063756) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 9002893891570336563214) (lf 11208351879)) (node (lf 35736342700049) (lf 14362632278) (lf 35736342700049) (lf 35736342700049)) (node (lf 4362592303) (lf 8264916049926136627228) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 1044920335097200652) (lf 6241820749) (lf 6241820749))) (node (node (lf 2080514063) (lf 3391803) (lf 8560181045397803286550) (lf 2080514063)) (node (lf 130303739125925) (lf 1135023662652096579) (lf 130303739125925) (lf 130303739125925)) (node (lf 8486466154191170060422) (lf 7084369466302363254814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315726437) (lf 1062939682415673380) (lf 7315726437) (lf 7315726437))) (node (node (lf 99516339626131) (lf 3277175) (lf 8560172045895129923620) (lf 99516339626131)) (node (lf 12886352046) (lf 1135002771930857488) (lf 12886352046) (lf 12886352046)) (node (lf 130305886822541) (lf 138552693194836) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135037413930598572) (lf 666607513789169672) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3825410057) (lf 954846689523949592) (lf 9076861034940148318264) (lf 3825410057)) (node (lf 135801968418967) (lf 9297933715856727310360) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 7896071254737473241142) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023655) (lf 1071933684510359564) (lf 2023655) (lf 2023655)))))) (node (node (node (node (node (lf 155653) (lf 16577650871) (lf 6494001588452941152268) (lf 155653)) (node (lf 84122707067016) (lf 1008913529116033048) (lf 8560226106682844512324) (lf 84122707067016)) (node (lf 9076653869361651925142) (lf 8264925054926368129048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 8265105215404137693238) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 7305658333200028598407) (lf 3457297) (lf 8781587005880947834894) (lf 7305658333200028598407)) (node (lf 87046200935750735069642768) (lf 16912449571) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953575607) (lf 7895990175650529263644) (lf 12953575607) (lf 12953575607)) (node (lf 8389369885) (lf 698139315632504846) (lf 8389369885) (lf 8389369885))) (node (node (lf 81604190059559036492267526) (lf 3350935) (lf 828752495148040224) (lf 81604190059559036492267526)) (node (lf 103915728511117) (lf 702645106632753168) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259987013) (lf 7822284265248361283614) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 936839992360697894) (lf 7315693637) (lf 7315693637))) (node (node (lf 117110136316053) (lf 3219847) (lf 8560181053094384680996) (lf 117110136316053)) (node (lf 12148170899) (lf 1008905279020367888) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 7895990184446622285868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 6493929528659879837704) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1204363) (lf 1007723) (lf 9002902897670079692812) (lf 1204363)) (node (lf 51129505521685) (lf 918841536836894748) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953526453) (lf 8265006119719660945432) (lf 12953526453) (lf 12953526453)) (node (lf 122609976533143) (lf 7822338331533634011208) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 109961364447366) (lf 3440925) (lf 8781388850795878055956) (lf 109961364447366)) (node (lf 88255274414894044026257412) (lf 900815593925050414) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 96716463925156082222497824) (lf 7822284264148849655836) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6376054815) (lf 747682760227078164) (lf 6376054815) (lf 6376054815))) (node (node (lf 26940249612303) (lf 3293511) (lf 828759092217905184) (lf 26940249612303)) (node (lf 25841409253391) (lf 783712100156669968) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729796874249) (lf 105564659515436) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 1044936279022436408) (lf 1892455) (lf 1892455))) (node (node (lf 47830836371475) (lf 85766403489808) (lf 8707655927592038826022) (lf 47830836371475)) (node (lf 101716973740197) (lf 954875276826345488) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920488879407054862) (lf 7822320301741961707564) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 893009) (lf 8707610875103090622472) (lf 893009) (lf 893009)))) (node (node (node (lf 4630814725) (lf 135255903944894) (lf 828740400520101902) (lf 4630814725)) (node (lf 86440483642843358226989070) (lf 878307491057238046) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1564827) (lf 6420178592157042720796) (lf 1564827) (lf 1564827)) (node (lf 12691792315561036808216) (lf 698139315229851656) (lf 12691792315561036808216) (lf 12691792315561036808216))) (node (node (lf 24740957888523) (lf 3326245) (lf 9002902902068126203924) (lf 24740957888523)) (node (lf 819750800901554310) (lf 954870336271843392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1728707) (lf 9298167905236374257692) (lf 1728707) (lf 1728707)) (node (lf 123709958095056) (lf 891797948437413910) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 82209907429036952849055752) (lf 3227993) (lf 1044942872669356064) (lf 82209907429036952849055752)) (node (lf 131403384971407) (lf 963857187447488528) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044949476249747592) (lf 112162266251316) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911015) (lf 1062963871671484496) (lf 16040911015) (lf 16040911015))) (node (node (lf 118208171532435) (lf 107215269134352) (lf 7674728336952530599984) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 7822122132363240767512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223377) (lf 7896026214343152943150) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 9002893888271801679880) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1543626759) (lf 3482023) (lf 9002749776382260445198) (lf 1543626759)) (node (lf 35736342749209) (lf 13087653934) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559213) (lf 116558702215196) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 698139315498287116) (lf 1827019) (lf 1827019))) (node (node (lf 112711552966797) (lf 3244337) (lf 6789194535126662774806) (lf 112711552966797)) (node (lf 59926672416781) (lf 954875276826345539) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670170696942895236) (lf 6715398556030482104350) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 129752774836256) (lf 1925351) (lf 1925351))) (node (node (lf 46731190542357) (lf 3309929) (lf 7674638258362913259556) (lf 46731190542357)) (node (lf 4362477615) (lf 819749693805658128) (lf 4362477615) (lf 4362477615)) (node (lf 100344827939109294114897932) (lf 112163608428616) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8389500973) (lf 7674476113383164837896) (lf 8389500973) (lf 8389500973))) (node (node (lf 1677910025) (lf 878288798956634136) (lf 9076861030542101807152) (lf 1677910025)) (node (lf 93696104730988573316399126) (lf 100065759117336) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327135158293) (lf 8265006135112823734324) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298262528114529304756) (lf 666609712812425228) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 548871) (lf 16577896681) (lf 7674638245168773726220) (lf 548871)) (node (lf 101165338624136) (lf 734173611149213724) (lf 8560226107782356140102) (lf 101165338624136)) (node (lf 35737953558581) (lf 7527082313574408159256) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839151127) (lf 8265042170506912530496) (lf 5839151127) (lf 5839151127))) (node (node (lf 9739988966106397196292) (lf 3178773) (lf 6789077440436839301140) (lf 9739988966106397196292)) (node (lf 319523) (lf 864785697394393132) (lf 319523) (lf 319523)) (node (lf 12819292335) (lf 7084360458003596869660) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 747682759824424974) (lf 15101304989) (lf 15101304989))) (node (node (lf 86871016292486) (lf 3473729) (lf 1044925280483049504) (lf 86871016292486)) (node (lf 130303739076749) (lf 810731499300257808) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453641) (lf 7896107270340352737310) (lf 44535120453641) (lf 44535120453641)) (node (lf 6778560549) (lf 828759098861748272) (lf 6778560549) (lf 6778560549))) (node (node (lf 7822122132367603810436) (lf 3441021) (lf 9076689887159191650340) (lf 7822122132367603810436)) (node (lf 8929043885775664726162) (lf 963870381587218448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449747527) (lf 7084360466799689891884) (lf 7449747527) (lf 7449747527)) (node (lf 16040911023) (lf 828737101985218568) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1597587) (lf 139104664527069) (lf 9076861010750892507148) (lf 1597587)) (node (lf 85837127663781805736280084) (lf 963856087936163868) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516157) (lf 8265042148516679974936) (lf 516157) (lf 516157)) (node (lf 1108007568553951382) (lf 8265096220299510841420) (lf 1108007568553951382) (lf 1108007568553951382))) (node (node (lf 2885804043) (lf 3359007) (lf 7231916391796985692180) (lf 2885804043)) (node (lf 1026919682631049378) (lf 819754099167117364) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 869299194305118384) (lf 7527172387765978988572) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321375) (lf 828747553519894548) (lf 15101321375) (lf 15101321375))) (node (node (lf 26939175837705) (lf 3457357) (lf 1044931877552914464) (lf 26939175837705)) (node (lf 91277957943850287122169894) (lf 918820090991050768) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 110514274869385) (lf 117659287601196) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 936856485035114564) (lf 7047274535) (lf 7047274535))) (node (node (lf 84023517438318590189256710) (lf 107212987154448) (lf 8707745999584586399782) (lf 84023517438318590189256710)) (node (lf 134702322573461) (lf 1135023662652096528) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 9298077842039919706156) (lf 6510223437) (lf 6510223437)) (node (lf 7047094321) (lf 7674638242969750470664) (lf 7047094321) (lf 7047094321)))) (node (node (node (lf 13221568645) (lf 794689) (lf 1044913185855111182) (lf 13221568645)) (node (lf 105014031999119) (lf 954849988058832926) (lf 105014031999119) (lf 105014031999119)) (node (lf 855787295240175770) (lf 7526983236581629083676) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1549291054011318296) (lf 747682759421771784) (lf 1549291054011318296) (lf 1549291054011318296))) (node (node (lf 42333143965709) (lf 3260711) (lf 747680004065984534) (lf 42333143965709)) (node (lf 8486322024707295297670) (lf 1008911880586788928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681079912863791333380) (lf 100066161770526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942181) (lf 1071941933532561430) (lf 942181) (lf 942181))) (node (node (lf 82814444134824463330082835) (lf 3359067) (lf 1062958370958917664) (lf 82814444134824463330082835)) (node (lf 131404458745999) (lf 11677319184) (lf 131404458745999) (lf 131404458745999)) (node (lf 13758980235) (lf 138550545711156) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 1099005862830047336) (lf 1908841) (lf 1908841))) (node (node (lf 7896026205551489900690) (lf 116561319460880) (lf 9002893910262034235440) (lf 7896026205551489900690)) (node (lf 1499191) (lf 86871619387416) (lf 1499191) (lf 1499191)) (node (lf 15034097868) (lf 7822284274044454305838) (lf 15034097868) (lf 15034097868)) (node (lf 13724936101521842143284) (lf 9002902895471056437256) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 4764917767) (lf 3211529) (lf 7674638246268285353998) (lf 4764917767)) (node (lf 53330676293663) (lf 12886237248) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685058205) (lf 6420241642551826022428) (lf 12685058205) (lf 12685058205)) (node (lf 1663131) (lf 747682759690207244) (lf 1663131) (lf 1663131))) (node (node (lf 918828892453707914) (lf 3424567) (lf 8560081966206000955414) (lf 918828892453707914)) (node (lf 90673421184014633310388236) (lf 1135019264605519939) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98531217821732469624815622) (lf 8264925058224903012382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990891) (lf 828752501791981604) (lf 1990891) (lf 1990891))) (node (node (lf 83417800140907063963435012) (lf 3408241) (lf 9002803831672416895012) (lf 83417800140907063963435012)) (node (lf 3288702993) (lf 954857684640038928) (lf 3288702993) (lf 3288702993)) (node (lf 112713566560397) (lf 138551887888456) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 6789041405042750504968) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 2214797333) (lf 774708756306296856) (lf 9002893914660080746552) (lf 2214797333)) (node (lf 105015777091751) (lf 116558433779736) (lf 105015777091751) (lf 105015777091751)) (node (lf 7852433429) (lf 7896125296833490157620) (lf 7852433429) (lf 7852433429)) (node (lf 1684411689229533238) (lf 6493929530858903093260) (lf 1684411689229533238) (lf 1684411689229533238))))) (node (node (node (node (lf 1138821) (lf 16510779624) (lf 7674674273965792755724) (lf 1138821)) (node (lf 221203) (lf 13087506460) (lf 9003056051943247773766) (lf 221203)) (node (lf 1405154423445291032) (lf 7084369463003828371480) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 5839052823) (lf 8265060184905422045248) (lf 5839052823) (lf 5839052823))) (node (node (lf 9740205143287027277830) (lf 3326229) (lf 792714901499150356) (lf 9740205143287027277830)) (node (lf 1466531) (lf 918828892922937388) (lf 1466531) (lf 1466531)) (node (lf 1564847) (lf 8264952078723155656732) (lf 1564847) (lf 1564847)) (node (lf 16980353229) (lf 891797947900542990) (lf 16980353229) (lf 16980353229))) (node (node (lf 783713206178758790) (lf 3227973) (lf 828753594659684384) (lf 783713206178758790)) (node (lf 8707655931444491223180) (lf 918817891967762448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416069) (lf 8265060166213724373022) (lf 5436416069) (lf 5436416069)) (node (lf 15638241445) (lf 1044931880975925296) (lf 15638241445) (lf 15638241445))) (node (node (lf 7822230220957885309060) (lf 3383707) (lf 9002947946860493013028) (lf 7822230220957885309060)) (node (lf 29140480991253) (lf 918839882200645648) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449698375) (lf 7527091331768779194412) (lf 7449698375) (lf 7449698375)) (node (lf 909417) (lf 1044909887320227848) (lf 909417) (lf 909417)))) (node (node (node (lf 1409359877) (lf 139104060407996) (lf 675618011578810382) (lf 1409359877)) (node (lf 121506572181645) (lf 1134996726765027356) (lf 121506572181645) (lf 121506572181645)) (node (lf 417835) (lf 9298077831044803428376) (lf 417835) (lf 417835)) (node (lf 5839167561) (lf 9298167937122211463254) (lf 5839167561) (lf 5839167561))) (node (node (lf 11476770955) (lf 3490079) (lf 8707655917696434176020) (lf 11476770955)) (node (lf 1368103) (lf 864791194952532022) (lf 1368103) (lf 1368103)) (node (lf 106115490054320) (lf 7822338307344378200092) (lf 106115490054320) (lf 106115490054320)) (node (lf 1843297) (lf 1044920335634071572) (lf 1843297) (lf 1843297))) (node (node (lf 44533509398541) (lf 3408207) (lf 1107982273275625504) (lf 44533509398541)) (node (lf 105015240155303) (lf 10603446288) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107132035269) (lf 109962840309806) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 1098986071620747332) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615582834835) (lf 94562496643088) (lf 9002902911963730853926) (lf 100615582834835)) (node (lf 134702591025317) (lf 85772107743256) (lf 134702591025317) (lf 134702591025317)) (node (lf 794705) (lf 7084360467899201519662) (lf 794705) (lf 794705)) (node (lf 7986913395) (lf 9002803816279254106120) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074183301) (lf 3195139) (lf 6125057700878335901710) (lf 11074183301)) (node (lf 999903581552459926) (lf 1008913529518686238) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575901) (lf 9297870667660967264284) (lf 4362575901) (lf 4362575901)) (node (lf 1007711) (lf 891797947497889800) (lf 1007711) (lf 1007711))) (node (node (lf 81000833945388945089052676) (lf 3391789) (lf 936831191234117654) (lf 81000833945388945089052676)) (node (lf 11611234443) (lf 1135014321366990912) (lf 11611234443) (lf 11611234443)) (node (lf 112713432342661) (lf 116558836432926) (lf 112713432342661) (lf 112713432342661)) (node (lf 843843) (lf 96760244731931) (lf 843843) (lf 843843))) (node (node (lf 14161207443) (lf 3539291) (lf 1108015258624950304) (lf 14161207443)) (node (lf 8781505959783715651726) (lf 13422362640) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 117659958689846) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 1108015258624950299) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1253401) (lf 123156241842192) (lf 8707755012281399296048) (lf 1253401)) (node (lf 65424767508519) (lf 7526983234382605828120) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 7896107279136445759534) (lf 14430150867) (lf 14430150867)) (node (lf 16980549861) (lf 9076861008551869251592) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11208302727) (lf 3326217) (lf 7305739393590442262542) (lf 11208302727)) (node (lf 35736342732817) (lf 13691543628) (lf 35736342732817) (lf 35736342732817)) (node (lf 16980091037) (lf 7527046286976412385308) (lf 16980091037) (lf 16980091037)) (node (lf 6510321741) (lf 891797947766325260) (lf 6510321741) (lf 6510321741))) (node (node (lf 25839664226315) (lf 3309881) (lf 9076626829067826954262) (lf 25839664226315)) (node (lf 97318390292621) (lf 1008922875703066708) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035945575462789314) (lf 7896017198347805163550) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1990819) (lf 936838892849070116) (lf 1990819) (lf 1990819))) (node (node (lf 83418980840616371656237060) (lf 3309941) (lf 8781478931584518651940) (lf 83418980840616371656237060)) (node (lf 105564995961004) (lf 864786790262095888) (lf 105564995961004) (lf 105564995961004)) (node (lf 121510062301325) (lf 138552156323916) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307497500845) (lf 8707502788712033533960) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31338296188937) (lf 918817891968114712) (lf 9002902921859335503928) (lf 31338296188937)) (node (lf 135802102669479) (lf 6641602569237720039448) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 8265096207105371308084) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023667) (lf 936825693675978764) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 1138823) (lf 16510681272) (lf 8707745985290935238668) (lf 1138823)) (node (lf 1269899) (lf 864776894858919964) (lf 9076861048134287851600) (lf 1269899)) (node (lf 12416639157) (lf 9297978751853001097240) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 9298113881832055013440) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 83572078723204) (lf 3293463) (lf 1098959680723746836) (lf 83572078723204)) (node (lf 10773132750418740527108) (lf 1135001675037114412) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35737953509409) (lf 8264961085922410414108) (lf 35737953509409) (lf 35737953509409)) (node (lf 6510338135) (lf 1062934733740933134) (lf 6510338135) (lf 6510338135))) (node (node (lf 44531361898509) (lf 3162439) (lf 1044926379994693664) (lf 44531361898509)) (node (lf 1433647) (lf 1134990677302771728) (lf 1433647) (lf 1433647)) (node (lf 4899512329) (lf 8265105202209998159902) (lf 4899512329) (lf 4899512329)) (node (lf 16443547845) (lf 1107982275759226928) (lf 16443547845) (lf 16443547845))) (node (node (lf 30238650343447) (lf 89620398407696) (lf 9076870031144286797860) (lf 30238650343447)) (node (lf 64325255864341) (lf 1135012667535654928) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449665551) (lf 7822284272944942678060) (lf 7449665551) (lf 7449665551)) (node (lf 909361) (lf 7305649318299359805448) (lf 909361) (lf 909361)))) (node (node (node (lf 2483134469) (lf 16510730462) (lf 9002686725987477143566) (lf 2483134469)) (node (lf 990895282651873420) (lf 13087522846) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548459) (lf 9298122867041077215256) (lf 1548459) (lf 1548459)) (node (lf 5839069209) (lf 129752774959212) (lf 5839069209) (lf 5839069209))) (node (node (lf 7453250302387237781643) (lf 3195173) (lf 7305793440084505690132) (lf 7453250302387237781643)) (node (lf 10847144907794593103878) (lf 918839882200670272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 680003) (lf 7896161312436369653788) (lf 680003) (lf 680003)) (node (lf 794657) (lf 738675561106538518) (lf 794657) (lf 794657))) (node (node (lf 44533509529617) (lf 3359063) (lf 1044936275599491104) (lf 44533509529617)) (node (lf 131404458762415) (lf 864777994168942608) (lf 131404458762415) (lf 131404458762415)) (node (lf 1044949476249747652) (lf 138550143057966) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257863) (lf 1062958374113345606) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171548823) (lf 98966985670672) (lf 7674674293757002055728) (lf 118208171548823)) (node (lf 134702859460757) (lf 6715317487938654404632) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510223437) (lf 9297969756748374245422) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 7305793433487435923464) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 7305649321597894688782) (lf 1006706695)) (node (lf 18144022470673) (lf 11544059948) (lf 18144022470673) (lf 18144022470673)) (node (lf 4094009373) (lf 100066027552796) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 1071941932593037320) (lf 1810643) (lf 1810643))) (node (node (lf 112711552835723) (lf 3408175) (lf 7305649325995941199894) (lf 112711552835723)) (node (lf 1417261) (lf 963880284506996808) (lf 1417261) (lf 1417261)) (node (lf 117111747289221) (lf 7527046288075924013086) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 107760394469408) (lf 1925349) (lf 1925349))) (node (node (lf 29139004465171) (lf 3309923) (lf 8781397866791225835556) (lf 29139004465171)) (node (lf 35737416622125) (lf 15033171984) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 116561118134336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 6493884492663606050824) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677910037) (lf 138546787147792) (lf 8560226095687728234544) (lf 1677910037)) (node (lf 65424633159703) (lf 9297870665461944008728) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 9298167915131978907694) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 6789041407241773760524) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 13355835527) (lf 3162383) (lf 7674737325460087685134) (lf 13355835527)) (node (lf 53328528744465) (lf 15033172003) (lf 53328528744465) (lf 53328528744465)) (node (lf 4362592287) (lf 9297933718055750565916) (lf 4362592287) (lf 4362592287)) (node (lf 8389369941) (lf 1062934733606715404) (lf 8389369941) (lf 8389369941))) (node (node (lf 3154255887) (lf 3440955) (lf 9002902903167637831702) (lf 3154255887)) (node (lf 130303739125901) (lf 1008923977362178134) (lf 130303739125901) (lf 130303739125901)) (node (lf 1035945575395639430) (lf 7896026205547059920926) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852597349) (lf 1071946881670430756) (lf 7852597349) (lf 7852597349))) (node (node (lf 86321931657349) (lf 3309943) (lf 8707745998485074772004) (lf 86321931657349)) (node (lf 12886352044) (lf 819754091852234768) (lf 12886352044) (lf 12886352044)) (node (lf 8707854109071898132676) (lf 123159664394326) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 6493920521460625080328) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 84122774184073) (lf 954870333587488792) (lf 8560181070686570725444) (lf 84122774184073)) (node (lf 105015642742935) (lf 6641611576436974796824) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 8265006136212335362102) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023639) (lf 6493992581253686394892) (lf 2023639) (lf 2023639)))))) (node (node (node (node (node (lf 548869) (lf 16577880279) (lf 8707610877302113878028) (lf 548869)) (node (lf 101165338640532) (lf 1134996726496591896) (lf 9003074065242245660740) (lf 101165338640532)) (node (lf 9076626847213796245654) (lf 9297942723055982067736) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653250196) (lf 9298167919530025418806) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 1122313) (lf 3490065) (lf 9076861011850404134926) (lf 1122313)) (node (lf 87046201075363972919787536) (lf 16912769148) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953575599) (lf 8264925057125391384604) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 698140415144149006) (lf 15101305045) (lf 15101305045))) (node (node (lf 96217938911371) (lf 3375425) (lf 882795691481792544) (lf 96217938911371)) (node (lf 130304007577741) (lf 711652306021711888) (lf 130304007577741) (lf 130304007577741)) (node (lf 40136939708425) (lf 7896071241543333707806) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693605) (lf 1044926383417786406) (lf 7315693605) (lf 7315693605))) (node (node (lf 99516339626117) (lf 3375485) (lf 8707755005684329529380) (lf 99516339626117)) (node (lf 16308936883) (lf 1135006070465789968) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 8264925065921484406828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909419) (lf 6789077433839769534472) (lf 909419) (lf 909419)))) (node (node (node (lf 1335435) (lf 2072701) (lf 8560226075896518934540) (lf 1335435)) (node (lf 51129505521677) (lf 954852741669879836) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622745) (lf 9298023787849274884120) (lf 12416622745) (lf 12416622745)) (node (lf 135804116066455) (lf 7896161336625625464904) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 109961364447364) (lf 3473693) (lf 6494001592850987663380) (lf 109961364447364)) (node (lf 99517413499013) (lf 900815587818102830) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691389105) (lf 7896071240443822080028) (lf 106115691389105) (lf 106115691389105)) (node (lf 778271) (lf 792714901499109396) (lf 778271) (lf 778271))) (node (node (lf 44532435656719) (lf 3342663) (lf 882802288551657504) (lf 44532435656719)) (node (lf 34637770711055) (lf 810733698323546128) (lf 34637770711055) (lf 34637770711055)) (node (lf 7047028745) (lf 109962706092076) (lf 7047028745) (lf 7047028745)) (node (lf 7449944167) (lf 1062950677531951160) (lf 7449944167) (lf 7449944167))) (node (node (lf 47832446984211) (lf 107212852920336) (lf 8781442903887011250214) (lf 47832446984211)) (node (lf 101716973740181) (lf 1008918473160097808) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322920488879407022094) (lf 7822338316140471222316) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 892977) (lf 6789194527430081380360) (lf 892977) (lf 892977)))) (node (node (node (lf 9463472261) (lf 1024097) (lf 882783596853854222) (lf 9463472261)) (node (lf 86441664369572614550798358) (lf 900809546275553310) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1466539) (lf 6641539521041959993372) (lf 1466539) (lf 1466539)) (node (lf 1549291054145634328) (lf 698140414741495816) (lf 1549291054145634328) (lf 1549291054145634328))) (node (node (lf 42333143932939) (lf 3162407) (lf 9003074038853966594068) (lf 42333143932939)) (node (lf 1035927981531652258) (lf 963875884313002048) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1613893) (lf 94568603549726) (lf 1613893) (lf 1613893)) (node (lf 15101313232) (lf 936833944711200790) (lf 15101313232) (lf 15101313232))) (node (node (lf 1204243) (lf 3277145) (lf 1062957271447273504) (lf 1204243)) (node (lf 105015105872015) (lf 1008893184392282128) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044949476249731208) (lf 116560312827956) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16577781959) (lf 1071971070926241872) (lf 16577781959) (lf 16577781959))) (node (node (lf 118209782210711) (lf 112155286855696) (lf 8560172052492199690288) (lf 118209782210711)) (node (lf 9002839869819446395028) (lf 7895909108658213191704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 8264961095818015064110) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 7674737322161552801800) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 9076536752677232869390) (lf 2617368583)) (node (lf 53328528793625) (lf 12080930868) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953559197) (lf 117658213859356) (lf 12953559197) (lf 12953559197)) (node (lf 1826971) (lf 698140415009931276) (lf 1826971) (lf 1826971))) (node (node (lf 774704907278172292) (lf 3424565) (lf 7231916392896497319958) (lf 774704907278172292)) (node (lf 33538124849165) (lf 963882476215304259) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670172895966150788) (lf 7084333437505344225310) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 130852286480416) (lf 1990887) (lf 1990887))) (node (node (lf 46732801155093) (lf 3342697) (lf 8560081973902582349860) (lf 46732801155093)) (node (lf 3288719377) (lf 864785690750451728) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082885) (lf 116561655005256) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315497005) (lf 8707493781512778776584) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410071) (lf 10200834072) (lf 7305793459875714990136) (lf 3825410071)) (node (lf 101717107957927) (lf 105563317338136) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820741) (lf 9298023803242437673012) (lf 6241820741) (lf 6241820741)) (node (lf 2023543) (lf 7674512144379207122956) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 155659) (lf 16577896633) (lf 8560081960708442816524) (lf 155659)) (node (lf 1269787) (lf 711654507528044572) (lf 8707800060372300988486) (lf 1269787)) (node (lf 31339772813337) (lf 7822230218754297856024) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376054855) (lf 9298059838636526469184) (lf 6376054855) (lf 6376054855))) (node (node (lf 79791760533807327459983364) (lf 3195157) (lf 8707538824106122330132) (lf 79791760533807327459983364)) (node (lf 1351843) (lf 864785690951942188) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 7527082315773431414812) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 792718756098211854) (lf 14832804045) (lf 14832804045))) (node (node (lf 95667109314694) (lf 3547567) (lf 1062939679260966944) (lf 95667109314694)) (node (lf 130304812884109) (lf 819738698689216528) (lf 130304812884109) (lf 130304812884109)) (node (lf 7047028807) (lf 9298059819944828796958) (lf 7047028807) (lf 7047028807)) (node (lf 15906709733) (lf 882802294390292528) (lf 15906709733) (lf 15906709733))) (node (node (lf 7822230220957885309074) (lf 3473789) (lf 8560226089090658467876) (lf 7822230220957885309074)) (node (lf 1482805) (lf 1008906378532012048) (lf 1482805) (lf 1482805)) (node (lf 5436399631) (lf 7527082324569524437036) (lf 5436399631) (lf 5436399631)) (node (lf 131407344877742) (lf 882780298318970888) (lf 131407344877742) (lf 131407344877742)))) (node (node (node (lf 7158066364012550996100) (lf 139104597410012) (lf 5534689832924518449166) (lf 7158066364012550996100)) (node (lf 85837127663781805736280076) (lf 963877533110681628) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499755) (lf 7822338305145354944536) (lf 499755) (lf 499755)) (node (lf 1108003719927611542) (lf 9298113888429124780108) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 5033287691) (lf 3408159) (lf 7305703368091958116372) (lf 5033287691)) (node (lf 1026915284114751620) (lf 864790095440904244) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115624304824) (lf 7822320292945868685340) (lf 106115624304824) (lf 106115624304824)) (node (lf 1827031) (lf 882790749048438804) (lf 1827031) (lf 1827031))) (node (node (lf 44531361882121) (lf 3490125) (lf 1062946276330831904) (lf 44531361882121)) (node (lf 91277957943850287122169870) (lf 954848888546885648) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107132035271) (lf 123156845821996) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 1044942876092203076) (lf 7449927751) (lf 7449927751))) (node (node (lf 84023517546404981246148614) (lf 1335312) (lf 9002893904764476096550) (lf 84023517546404981246148614)) (node (lf 103916265447589) (lf 1008923970718318608) (lf 103916265447589) (lf 103916265447589)) (node (lf 663629) (lf 8265096202707324796972) (lf 663629) (lf 663629)) (node (lf 663601) (lf 8560081958509419560968) (lf 663601) (lf 663601)))) (node (node (node (lf 10000375941) (lf 211114554818624) (lf 1062927584633028622) (lf 10000375941)) (node (lf 122606218043535) (lf 963857187447791646) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548349) (lf 7822131141761518780444) (lf 1548349) (lf 1548349)) (node (lf 778333) (lf 792718755695558664) (lf 778333) (lf 778333))) (node (node (lf 42334217707533) (lf 3309863) (lf 792716001010778134) (lf 42334217707533)) (node (lf 3154485291) (lf 1008913531800387648) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115941660810297348) (lf 105563719991326) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827459) (lf 1107970730551590934) (lf 827459) (lf 827459))) (node (node (lf 10134659219) (lf 3391835) (lf 1098987168514752544) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 12080021520) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1053954476615417994) (lf 105565330604086) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1621353597059760200) (lf 1108013062084804712) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7896026202252887867526) (lf 117653515821072) (lf 9076680886557006659632) (lf 7896026202252887867526)) (node (lf 31339772796967) (lf 6641539518842936737816) (lf 31339772796967) (lf 31339772796967)) (node (lf 15034097864) (lf 7896071250339426730030) (lf 15034097864) (lf 15034097864)) (node (lf 16980549875) (lf 8560226073697495678984) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 4765048839) (lf 3227913) (lf 8560081961807954444302) (lf 4765048839)) (node (lf 18143888220177) (lf 12885450816) (lf 18143888220177) (lf 18143888220177)) (node (lf 16980091061) (lf 6641602571436743295004) (lf 16980091061) (lf 16980091061)) (node (lf 999920077649821850) (lf 792718755963994124) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 7527046286980775231620) (lf 3178809) (lf 8707655918795945803798) (lf 7527046286980775231620)) (node (lf 90673421238059478307651596) (lf 1135019269370642508) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 9297942726354516951070) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 882795697320525860) (lf 1925315) (lf 1925315))) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 9076590807967389319204) (lf 83418980732527781374738436)) (node (lf 4362477585) (lf 1008900880973791248) (lf 4362477585) (lf 4362477585)) (node (lf 121510062301381) (lf 116561923440716) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307900154029) (lf 7231763262812585050120) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 31337759285257) (lf 810737553325326360) (lf 7674737348549831868472) (lf 31337759285257)) (node (lf 105015777091735) (lf 117657945423896) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 8265060178308352278580) (lf 64327135043605) (lf 64327135043605)) (node (lf 13798700558169410289718) (lf 738667307118886924) (lf 13798700558169410289718) (lf 13798700558169410289718))))) (node (node (node (node (lf 1204357) (lf 135256306679992) (lf 8707691942095406694412) (lf 1204357)) (node (lf 1286299) (lf 878296495806578716) (lf 9003074066341757288518) (lf 1286299)) (node (lf 1405158271937331224) (lf 7379517368183718068248) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 7986667543) (lf 9298077853035035983936) (lf 7986667543) (lf 7986667543))) (node (node (lf 9740205143287027277828) (lf 3162391) (lf 828743699054985236) (lf 9740205143287027277828)) (node (lf 1351717) (lf 918841537910636588) (lf 1351717) (lf 1351717)) (node (lf 1564831) (lf 9297969746852769595420) (lf 1564831) (lf 1564831)) (node (lf 14832738461) (lf 936833944174329870) (lf 14832738461) (lf 14832738461))) (node (node (lf 9346855575561) (lf 3260741) (lf 882796790993436704) (lf 9346855575561)) (node (lf 8707709976289488486540) (lf 954846689523597328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729796874309) (lf 9298077834343338311710) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 1062946279485440048) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237015) (lf 3342721) (lf 9076734923155465437220) (lf 1237015)) (node (lf 33538930286629) (lf 954868679756480528) (lf 33538930286629) (lf 33538930286629)) (node (lf 5033746447) (lf 7822239236948668891180) (lf 5033746447) (lf 5033746447)) (node (lf 7449944145) (lf 1062924286098145288) (lf 7449944145) (lf 7449944145)))) (node (node (node (lf 2483101701) (lf 1139544861982818492) (lf 6051207674188580175886) (lf 2483101701)) (node (lf 846763051944411276) (lf 1134992876326379548) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 94905178124558540946620442) (lf 8265096191712208519192) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5839167513) (lf 85221547401228) (lf 5839167513) (lf 5839167513))) (node (node (lf 13624254603) (lf 3522847) (lf 9002803822876323872788) (lf 13624254603)) (node (lf 56628540203047) (lf 1135007172595253302) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 7896125283639350624284) (lf 565315) (lf 565315)) (node (lf 794717) (lf 1062934734143586324) (lf 794717) (lf 794717))) (node (node (lf 26940249612297) (lf 3457359) (lf 882806686598234144) (lf 26940249612297)) (node (lf 97318524477583) (lf 774706000279355408) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912455598217) (lf 112161863598126) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 1107993270875504708) (lf 6912794663) (lf 6912794663))) (node (node (lf 118207768879251) (lf 107213926793232) (lf 9076861025044543668262) (lf 118207768879251)) (node (lf 134702591025301) (lf 6346382606463792283672) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223377) (lf 7527082325669036064814) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 7231952413996934955016) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 6493992582353198022670) (lf 13221666949)) (node (lf 999903581552459918) (lf 1134996726899245086) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 94568469331996) (lf 4094074925) (lf 4094074925)) (node (lf 1007699) (lf 936833943771676680) (lf 1007699) (lf 1007699))) (node (node (lf 81000834017446539126980612) (lf 3457325) (lf 1044917583901622294) (lf 81000834017446539126980612)) (node (lf 15772000427) (lf 918844280247222307) (lf 15772000427) (lf 15772000427)) (node (lf 125908377215173) (lf 117658348077086) (lf 125908377215173) (lf 125908377215173)) (node (lf 843811) (lf 96767425511456) (lf 843811) (lf 843811))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 6494001601647080685604) (lf 7748434236364146507923)) (node (lf 8781505959783715618958) (lf 13690830864) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 123157516910646) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1108015261108060268) (lf 16040960235) (lf 16040960235))) (node (node (lf 18143619768341) (lf 123151745310736) (lf 8781541988576371720240) (lf 18143619768341)) (node (lf 65424767508503) (lf 7822131139562495524888) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309199059) (lf 7822338317239982850094) (lf 16309199059) (lf 16309199059)) (node (lf 16980549845) (lf 639588115048153100) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 7674728318260832927758) (lf 13355786375)) (node (lf 53328528777233) (lf 13691805772) (lf 53328528777233) (lf 53328528777233)) (node (lf 1564735) (lf 7822194192156302082076) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 936833944040112140) (lf 8389402717) (lf 8389402717))) (node (node (lf 25839664226311) (lf 3326265) (lf 8707745990788493377558) (lf 25839664226311)) (node (lf 130304007577771) (lf 1008922877850550356) (lf 130304007577771) (lf 130304007577771)) (node (lf 963880284776317062) (lf 8264952079822667284510) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8929278100447367282850) (lf 936838890701586468) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321931657363) (lf 3162487) (lf 7305793448880598712356) (lf 86321931657363)) (node (lf 11879694508) (lf 918829986595848208) (lf 11879694508) (lf 11879694508)) (node (lf 130306155323533) (lf 117661971955796) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 8781289765007005958152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2214797321) (lf 918841536568459288) (lf 9076689898154307928120) (lf 2214797321)) (node (lf 135802102669463) (lf 7084324427007554584600) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319253) (lf 9298113875234985246772) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 1044912086343483404) (lf 16577880279) (lf 16577880279))))) (node (node (node (node (lf 1204359) (lf 16376463544) (lf 9002893890470824935436) (lf 1204359)) (node (lf 1286173) (lf 878307490923020316) (lf 9076861061328427384936) (lf 1286173)) (node (lf 12953526455) (lf 7527136356769936703512) (lf 12953526455) (lf 12953526455)) (node (lf 118211661586583) (lf 8265105220901695832128) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 900803497552822404) (lf 3326231) (lf 6493992585651732906004) (lf 900803497552822404)) (node (lf 10773348927599370608674) (lf 864786796906020910) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4362543153) (lf 9297978754052024352796) (lf 4362543153) (lf 4362543153)) (node (lf 794719) (lf 1071941932995690510) (lf 794719) (lf 794719))) (node (node (lf 18143082831881) (lf 3211591) (lf 1062940778772611104) (lf 18143082831881)) (node (lf 26941189316623) (lf 711654505045000208) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729259970569) (lf 9298122870339612098590) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547813) (lf 882806692436803640) (lf 16443547813) (lf 16443547813))) (node (node (lf 47830836387863) (lf 83567380201488) (lf 7231916401692590342182) (lf 47830836387863)) (node (lf 64324987297813) (lf 963880277192015888) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407054918) (lf 7896071249239915102252) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7449747505) (lf 7674584199774221926408) (lf 7449747505) (lf 7449747505)))) (node (node (node (lf 4630618117) (lf 16510730430) (lf 738668406630514702) (lf 4630618117)) (node (lf 8117414155484147122316) (lf 783713201077731358) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1548443) (lf 9298167903037351002136) (lf 1548443) (lf 1548443)) (node (lf 6510256153) (lf 130852286586990) (lf 6510256153) (lf 6510256153))) (node (node (lf 1155085) (lf 3227941) (lf 8560172037099036901396) (lf 1155085)) (node (lf 10847144912192639614982) (lf 918841539252813888) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1614019) (lf 8265096193911231774748) (lf 1614019) (lf 1614019)) (node (lf 123709958095056) (lf 747682760361295894) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 82209907356971112272592904) (lf 3473751) (lf 1062950674377408544) (lf 82209907356971112272592904)) (node (lf 131403519221903) (lf 900806791724777488) (lf 131403519221903) (lf 131403519221903)) (node (lf 936859236700815496) (lf 100067638165556) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257831) (lf 1071965573368102982) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615582834823) (lf 100066497314832) (lf 8560118009296671146032) (lf 100615582834823)) (node (lf 134702322458773) (lf 7084252369413516525592) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395921) (lf 7084369475098456277038) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 7674728314962298044424) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1543577607) (lf 3293443) (lf 7674584203072756809742) (lf 1543577607)) (node (lf 35736342749213) (lf 13087637548) (lf 35736342749213) (lf 35736342749213)) (node (lf 8389107757) (lf 105563585773596) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 1098963530357309448) (lf 1810635) (lf 1810635))) (node (node (lf 95118293049477) (lf 3457327) (lf 7674584207470803320854) (lf 95118293049477)) (node (lf 24741897609229) (lf 1135017068199903304) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172896167502018) (lf 7895981169550786134046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 108862053597216) (lf 1990885) (lf 1990885))) (node (node (lf 46731190509587) (lf 3178857) (lf 6789194542823244169252) (lf 46731190509587)) (node (lf 26941189365777) (lf 16912449552) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344237589254090412032012) (lf 117660629778496) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1071986469458493610) (lf 6789032397843495747592) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 18143619768329) (lf 138551552344080) (lf 8707908134668730171440) (lf 18143619768329)) (node (lf 93694038668630720082395158) (lf 94568200896536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8929188018558074372242) (lf 7527136372163099492404) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443416757) (lf 7305550241306580729868) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11208417415) (lf 3244303) (lf 8560181040999756775438) (lf 11208417415)) (node (lf 53330676293657) (lf 15033720928) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228309039) (lf 6715398554930970476572) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 1071941932861472780) (lf 6241820701) (lf 6241820701))) (node (node (lf 25840603750411) (lf 3473723) (lf 9076861016248450646038) (lf 25840603750411)) (node (lf 103915728511141) (lf 1135024764781297750) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646665) (lf 8264961087021922041886) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 792724804284579878) (lf 7047258181) (lf 7047258181))) (node (node (lf 99516339658901) (lf 3342711) (lf 8781532974780047196196) (lf 99516339658901)) (node (lf 1466419) (lf 864790088797028368) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 138552827412566) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930401964) (lf 6789068426640514777096) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 101715094462613) (lf 963853888912908312) (lf 8707755023276515573828) (lf 101715094462613)) (node (lf 135801968320663) (lf 6715398552731947221016) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364932) (lf 9298023804341949300790) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023607) (lf 7305649320498383061004) (lf 2023607) (lf 2023607)))))))
set_option maxRecDepth 524288 in
private def p37796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x215e008885710a944063ad854ea19f02dc2b480eaa09b020482650cd8fea210433187c2a0a70dcc937504d8982189c820c74709f940c624a884489bf1c4c26f456f8e2a1d52127c649257e21c2005c05f00c2018c02e812b025a002c82490d32252446402d8337052215bc3a48745058a0ff41274c178e020a82127c113049e21122b7c05b01170a44164400b825a04ac02f806100ba016c260800b1d7640d486690cf066e1d2c08984fd252e1ac4247825481130a44943400b898204b4095812f00c2017402d800b011244ac825911b182e1d2c89a92968113002c096812b0112022c030805d00b615bc60b903122421d0c88092b90a52445a818c05b0e964bdc94b929307fe413482890530e524ae43c785290eae411c93f904e982f305c820833f2241305e19c833720a115be821911322620d2c949400b825a04ac097806100ba016c005912b2096446c19b800d85221d2c164400b82560224045806100ba016c006800b182e15bc97b92932099305e963911c8adf0a443a58337209a14bc81892f480170034260856f02560224045806100ba016c88f800b2082440408991170a5213dc0e381bd182d002e02d874b00164a4e94b874b098244d608981c709f9447e006812d02560224045806100ba44d488f528787e60b2a89ac3370e96016c005c00b257140c695782ca80170a44294904700164a4c961903f0ab640c4827805506061c6c157400d898204b4095808901160184031805b22261d2c96384fd257244b430485290e4e449c005800d250e440c2f085e9212a44cc0a78055077e064489a81c32541224e210881c90c3124441f45f990c2224a2f9c5f30bf219ba97cc73f05954bde148873f059121762f084e490a723bc479885310ba25dc4b192c58fde1b343a7400d801a000496252f5898214bc39e84faa5e7015c2fe8190a5e34b3c47852e59306257a96ec85d128e1922964c00900024b9420a52b1829e073a957c1c317d1448e4b488f28adf04b4095805f00c2017402d83cd224615bc81a90cd219e0cdc94b5123879a04b4095806100c6017402d90492252446419b8ed385220b122b7c12d025604bc044808b00c2017402d84c125e2446c769904122264abc089810f049e005405d9101222e14a495c84f70db6187c271856f0cdd440602d92c7223a130488091210e8613f431392c90e52448a957d2f100c204ac02d812f2236017482092c7223a04b4889808901160cfc890911fa2024abc29492dd0f22447a880c05b258e447439384c1259213f436d86e50e8e448c95885510ab6002c88f910106061df2964c05b258e447437f86090c4e4b2489152f1879a016c977c291127944d63a584c1025a04ac044808b00ba016c821834b258e13f4898912d0c12189c37f8727226a4b26958855125921d3a976c64b0d6a1732975c4bf051e016401752e98baa19ba973c3ab07761132972c173111e23c2971c5e10c914b8629588c4a5bf1c642bc84e6a5bb15c42e552dba5ae1d3a447c985111d25d64308974a5b33a7c33752d7a59e258296ac72100b2138a969c95712314a1e2f5800900024a1a968c943259f261445e52cd8c121922965c40d17c54b264b1885d0b9a251c35a864aa58f14bc462c73d2571002e39386ff00160004949874f019e259c150886390c6231244ac94b02de218c44a40bd843a02f2961c5eb25850cc619a833108994b0e00680010dfe1c9c96152c58dfe4b0e3a7927d099d4a1e324928712862614066888f02dd49fe2ad927ea583258c95fc969128d4af605d810ca577130427b52b9898213e295bc7430e960d42955c4c125554ad62d092b390ca22ca958c72924fd4abe8239127066e445a956c933130d4aae3a584f8a5531d2416552a785220b32952c14f03914a8e2e386c0a45b1a3491652a1a2524a5c88941818d26060294fc68f0c014a763a3929b898213f294cc4c10e9613f294bc2910e960b3294ac91510f725e443d52938e4e49fa945c217251524ce4ca8932a523245c947c96911214a364c28912927b1d2c1654937932a24f2432c865126d23564c588d4a4f3085c93c528b88ce08f2944c91912ae230a943c00d0002132c942c6492507244c4c28942a45f1a5c917528191ce260445252798d3249e293fc00d00021bfc266874f24fb244c4c28960a4f7086410e810ca4f311d411e52778eae1dea93ac8e713022632939c2d306a149c69158990a4df1194255526d81c208f2935c293052a1132934c2d3062d499e4638983122149962398777106d498e03880a1002a0432924c4792491228e43288850281221e4c588a290cf219c443526188d60c4292fc10904ad49760aa8254a4b7130c262866ea4b30e949285257810213e292ac76505dd494e1c1925185a611ac226523584221a14116464f8c9e48d2927c46d249b05fc912524b847a08e42368190a4930e041f15247843206ec12a52458e3a1392921c8bb11c7260c463411182220074089486990d2238a4adc85312b61b6246fc96f11bd236e4ca88daa483053c017523f8432095a91ec5d50c0526264c58988a47701c40865239920e22b64ca88ac916b256445a52378876100a91ac6510b4948ce23184aaa46311ac189522f842e0394916c471047948ae43388a8a4530844065822f244f050411dc8a31316220a0c0c217030208ea912c2170475) (ReplayFast.packedGroup 6 0x17ec2b686250cdd1b4e030873d098207ec04a886d10e626144ab891312e2233c47a86d307a60f5486f91970c4e505a369c28d09820afc20a86d30e6a465c406919510520e743e490a30bc217a48bc931b8a561c4c98d54238c4e437a05ac73d052202d48b9808921be0b2c02f81e5079a0fd404a919710ea185c3f6c90512fe1fb205ac291232202d449e54218bd217b48bc931b2145506e44388ae816b0a4439e84c1079a506c86f83f907fa02d4a0fd1790a5613e205ac1fb007202d404b9333a666244a05ac1fb1dea12dc01c84cf099a17ac04b85e10ab6428c4399001029e255c02788f5005e105405a838f089a50761198192a8370f340fd805f012a21b443a8985120a244c4bf9419232e1fc630b87ed8fe21b4c3f654198e7a13044029417901a13ec8ca852b22f2505601c93cca827417ca08c2432215213e427918ea81f4fe419b940da326167482f540b851a1cdc15f54098e7e0222a03c49d22154ce614681e307a64ce404a540583ea442aa01c31f0579213e4278811132d4f6e18e8114932f460c031919727f624744c1886b27b5213e8c1919100c645cc0fd809510ea2414493899727f6213c8cb54018d7a442a427d10b22e620348ca86bd094220a442753ff88422fba9fec6bd0c954fee25c87330c2613b29fcc33925ed4fde24b86b304a94dce1469372a7eb25943a753f38e5a0f4c9d4933127c54fc618293ef85ea11329f6c957119d4fae3d09190a7d30c1c07585510af645e401c84cca7cb004c00e86fb27c94f9e9f1874f27cb464437f830722f215ec07553e38df61d3a12bcef50d66095a9f0d31712bd4f7e2ce9192a7bb0fdc8cb53db812a4f660fb910aa7af442c9eac0352146053c01c9179097e4efc0188ef5026e047c8b2905f016600bc14a829327a61134126833b26d54f4e182823326f94f4619082bca79f0a3439686d8a79b12dc38493cb8bd2133a991c24110e2024c04a80fb277e4d5482f4631898214b4991462f8c5e198c31853c981064aaa9e3c7b70e3a1bda9e2c5eb099d4eee9db93bb035d491625f9244a787017c0d7800501254f061ee93a8a77f00dc0199000a77b12e427681ad27774e6c49153b983ca185461553b78e66186427653b5a706018c9d9c9652763024c9d7c95710e510263a3807709f5101e203844108114eb60239368a757019412181aca60b0a2c98253a9851a4e829d3c97910fd4e9600b801303914e8e14682bd266e024a9d0c72d00d60afa9cfc4c109e94e76146814903b60f4c15f81af119a4e6e4b4889aa73301f427c43cb8ffa1ffc0e643c7879610ec1e353978d0e4e5635486c0927b020c49e5393837a1ac431653918cb64e3e248884083a307ec0f89096839b074400f81cca71b1ffc430538b851e01441555389a712425c0f39088a71307cc0ee90d0a70f053c0c553858d0e1b023c1c02501b6492a3bfc7830dba1dfa46bc96f11ad4e0e395874ea7030b3c197537f8bea19ba9bec0b301cd4dee247849305994de69bc89f104d2278a9bcc26304f629029bbc14f03954dd6935802ea6e7231c07e82bca6e324ac4c58934a6df1224257535b819e32e29a9c90512cd0a86145803d05d20a827f0d35326b63f84098906ca6db02cc087536b8166042a9b4c0b301d54d9e935844d0f7e0e3292ec21924ba19ba9b2c74905994d8e08782d501660c6289ac4bf0d0e1a242734bc9908e309a364d13517911b1e364865b0d8d240e21b890f120523b64c088ec97934d8c5e4825d17b54d8e131826f18a54d869b09363050209ac5e95363a6c22f6c1348c24a6c3098c13e827b1a1108f610b823ca23f447c140827d04ee2efa9afc6ad0d814d769ae827b04d209d45d9535da6ba2efc12e8bd2a6bb098c1378c4aa6b7049408c900ca6b302cc0745357843a085c0745355816604329a9c127026604f47ed5351874e062a9a7c29305aa00ba9a6c3d5057d4d2e18f8b74a693121c2555347863a1e3a990c37326414d16054810ea68723044b9c96912e54d061c1844ca67f10fc2258310a67b0a443a286f6a677018403191b0a6730afc99bc8e310d54cd604888bd917a4cce4c2886c91cb25e4472533191c6257a997c091265b24744c1886aa6572c841308b34a653007c993c02502194c96169834ea6470134272532196424c7e5a9931d84be2cd298dc05709c94c6625b84cca62f260c48e53158cc219b42bf531385160a82988c22116414c3e0958139026e40320f4c1e903be07d4846530d84862cd2985c34f0f1d2c6658c8b0f03522c1a984c4b70dfe145c26653078f1e0b4c22647b98f7219ba982c3990e02010415153038dfe146c3a75301882a231c4c188eea5ff4bfc09a811b20954bfe7eb81291fe91f8e3f18832a5fb053c0c652fb892e0952078c6b3092e210a076c0ed002a03c2923c48f248d4bd6357880b10814b0e1098481033a091a957c2130906040c12452a1891619463fa884084ab086412a45658d564a1a2b0c5610ca21592949c6910fae20da943c48b108549fe13e827724df211c5e5513584fa09dc1358bb2a24330fc4248c24a23f447c5e482751849447e137827b1951447634a8834832b20cc41a87b70e2e1bda0c7c18f002e065288dc00f000a155c06a44b5851e012c38f83b5056112ce25a84390965029e05380130149446603980a4a22f015c270511390da)) (q (ReplayFast.packedGroup 6 0x519c8cb880d0d8e46541e386bd073a2e12a33c06f28cb184c9fe93fa9bd3442c8519173101a1b1c8ca83c70d7a0e746f4546385221cfc16583ff0386465c3098b5aa7fb24744c1894127f95186a2d945fa1465176024809c9c17460c86f861522e6079c03684b91c16456c39b87f18fe213b2705ce0b2306437c30a875105220b2ca298b5aa8b705242f581af0c92516644f9457920a252a705d0df22e6079c86f91831c16456ca2ad17307a61cdc03684b90c2a13b44918969113606bc0a490a300920282605d0a322e646541e3839d1815382e39f82910596460ca2990df0c2a1cfc14882cb059212348b9910b28aa510c8b2849d0966382aa2ad10b21be3bd482f825104863432a29c8050c5d5146851944f83da442a490c1e1221521fe43f8920a7bb182430993dd039d512e01f81490bd608840b7487f92f221fc0825449897e1392a23c1f9221550fe9f684eca83f1a4c11c54058dba1e3a9e5d36b20bd265e21e834e8e07010c2f58149099e06bc368c9110adb260c44b40b5a31e02d42b6870309821cf4368940522e6204c8ca8709283d1b46381873d0ada1be43688813232a1c24a1791788da345cc885870328921cf4260856d0da21b2c08f813720be45944cb944322b6024c4398957119e025c15f91972846203427d91950a561c248bc484f87a60afa381d3d92306018c9ba91830e0640049df943e8e0745cc8c180630ada1c0c86f910b026e4f5442747038df21b3c3658615279613b48cb891d101a260c8ca89410e061c24324919122f2178425f8053288b15ec273543f825a213e4279164a63712fc029931aa7971b3c36686cb0c324edc1eb87f287630ec41d3844c909f15b436593cb109e456aa1cd3fb27da025a9e5c063012621ac4c1937320be50fc059944aa6eb20448cb92cda7f6184c3f8c91d13062504a00456d8ada265c3f891731022204c8cb91950f6a4dd48c193d92892024c4368875130a2414489894b25994dd69fd86130e6650824cbc06100ba51148ad47f1932e460ca249405012621cc4ab88cf26ea465c04b915b288e1fc48004097851a025a3f8c99723065014a24809326ea465c439895711ea21d4482897f0e7a15b477a829105964bdc1e6848d082e12643f890df07f24fc41be537590ea24144a5886d130a244ca24880d232a4b3696693cd2795265e2b6884f22b6512ca1c873703f6018c77a80b326da50fc19d80930062001401c8035132e45e485190df097e053c9e99374a8470f541e99423232d0fc648985eb130a250c32643eb87d60fc49f8544d863a09049b5544ba00204ac88554498e7a130401c941ea88f04b408b9165288b417ca21c33725ed510637486eb005d50fe146887312ae233c15e943d863a043aa1dc4b907ba4edca0593eda7da2492a1cd05f2833047c885532389821c3c029852b263715ec271499783f61cdc03083d30c2a06bc9de889b12d24c8a2b6d165026e442a05ad18f0ada02d24b8c1f727f90bde19982f701720b6a2b6c6d10d9a1b2c4b891972636456c030941922e6204c4cb919509821cf42b6870910ea45e4482852b12fe13ec30487eaa83301841ea82bf118e260c435940500014c6e4b89419263645caa0cc1fb000221cc4ab88f5283150a60e1820aa8331cfc14894290595503e24f8416a69b15ac3374971902245cc0fd800110e6255c46786cb269a46444b8915b00c21b4415e873b281d25c6408917303f60004439895711ea1cec148941912e2460aa1bc757286b1fd437b534d8da21b3436587030e0a46548bc880d102612fc8cb917303f6000443a8873120a255c493897f119e50c48c1852b286a456c030934ca86b0a4439f84fb0c121fbca19c3cd059550c603193faa85f14ac3aa5421924a255c4be87eaa637204c8ca919705221cfc1658089079a437c98d91830982507c0f2805f28414c6e0f28733263550b630484fc8fe724943f9895712f925d614882ca8f9300e42f493cd0f9225d448c4977930625daa15c80509f9508601c93cd2666023a9e5c71322f14c6e03184b90c2a13b448e8923130625a4435889b011e00140d740b5a31e02d4387931b279645cc40991952842456c030856d10da21d44c289051226252c9ec92cca84320448cb873d0522022486f82cb03ca185c1f6842125ea2fba9e5c70f03f60004436887510e6261448289571226252c467942b22b60a3403092cd232a203404b9196a59b1cf4966852b22f212dc01c93caa59b130427d9421259950ae39e829128560b2aa00d4010c9550862f09420a85707ec000887312ae23d4a14c3cd284f105c250910aa8330a440fd800110da2614489873d28320b2aa12c28d00c2025e39a934c812b1d5c3be4001812a000404b541787ea0b2a98dc0b5231e460c031931b22b60a3439b89970e7620448b981fb012a21cc4ab88cf057a503e18e94070f12464aa03c7570f1d4ac60ff92b0a637460c8c782910e7e4c6c8b980891022437c16591970c5e079430c93fea6371cfc148918300c607ec04a887312ae23d44b8c2cb079a105c24f9165109f503c97b46d3a80e105a05ad18f2322213c26080b522b6018436991730ada21b44c289711022204c8cb91950f6a20a43e485e10bd217b48bc931b214515b639e84c11dea025404881e503e200c401c93bf21be428c8bc852b0e26139427184fb0baa) (q (ReplayFast.packedGroup 6 0x4faaa41c745281b1e548c953eb80fe0a441ff9364a7d30cdc19c940ca7cb495c8b28f9f014a00749f293e927d5511625f80a50e564e0c9f186f9288a4642a40c72d051a0afc4688905258b259c4bf92c4a8ff02942938291127a51d41e6947f21be24140f293c390ea227c9e1547f92fe259c05283cd07ea465c39492c48fe7017ca3e87f328e54bce981874f22f21bf48ca83b725e551d61489474a7ff0a4449e83f5232e185c9ff547d806a51ee0f88092a7af00049eb8092a8f3185427653d1851a4f42a3bc799232551d61f9893ca8af1cb49ba541780fa4a6a9a9c6fd27054ce63a49416a4af1eac052518fa4fa4e0a6fad35310e913d69998092814b4ce405284ff231e1cf4260925709ea463c40991951022465c3da94570e6a4ce405284ff00d6185c1ee87ef12fe241444f9473214637d47cf80770c0d37d68c793390e7a029427f851d1be951ce0a481dd035d181e1018606a8e34cdc046546f8e7a51b627f92b8a4af495c86f546b8982020431384faa8af463c99c873d0982029427f945722b5509e39e861d8982187227ad339231e1cf405284ff098213d430ec07709f113d6a35915b22e64ce47cf946d0102437c1e981e309ea18748cb44e58bfa139230ec061012e231c4c188ef284d13d6a36802100263e7c8c793390e7a130405284ff1dea14748bc871309ca138c34784f50c3a188c3fb866f0a961bda27ad3390982463c05284ff09e951b699c80a509fe23148c7546ba31e4ce439e84c1014a13fca2b54678982515e04184f891eb255c47a53df8e721d5299cd18328ae519c7cf807120be463c9ef9339230537d66fa9178a8cf460c28880a4a8af460c05284ff0a22140c7cf9179288f013405053df8e724f7aa0cc49d082d4ce68c780a50a0645e427f8df58e261d5243ec98310f925ee012811491f31aac3624839932a23e421b47f3913625a443840a5a31e029402d87f30106020403b807d22b6437c7cf905f051a20e44088813232e46540f283dd0e6a185c3da87ef12f625fc4b48905119a21c444f82c1035e06c400280f9011d20e6041915b051a01f482f80771f3e020486f805b22e6078c1e988390572231c4c1886b2832000241cc08100ee020c8ad8f9f22e6016c03e905f21be37d439a919707a61cc48c98ef50ffe20e441d82590206333227ac73d09e937d6a0c933892e30a34090831f00024cdc15c47f3814a016c8c791831bea25c4039807521be456c39b88111026465c8ca861527f61ed41ee87f2a82305240ee94038bd6010c0b94971a31e02946fa91831f3e20448cb94310c2624744c1894112e2442aa00c1f10bda19229ddc75d0f1d4dd61469402a52306842764df5a30612e402d91731bea01cc03a807121be456c82f83d30e6e079c30a84ed124625a444d9411036137d68b9918300b63e7c6fa81fb2522456c60590df00f2417ca0c807923061cdc7cf84b900b6000443a8873120a255c49388cf09da502c30483cd039a095e24b8256981718546055291a2e63e7c02d807f00f6437c82f9419230618547cf81fb2522001488593ab0d7a227ca2b864aa52318540fd808f10ea24144a594009c171c3c04a4df59f3e45cc8c1805b03aa082c03f807922b6417c14687372216047c35e84a1000221cc437895712f2233c45c82bd02060a1a6f4c6ed0f1d302e25c8c0a8c3318641eb93ba98171cdca1f80b587a6502a052d18f016a3e7ca3480a48e674a44a2546078092027a052cc0b016a3e7c8c7918309720294303809d002e1ccca0493dd22b601bc39b84ed123e2614489944710264652399c0b51f3e463c60580a50c0e027402490a32306437c03681dd26e9181e8c180b51f3e463c60580a50402437c03681d526e902968c191731bd237d486f80a5013a14e40249179214607cc399860722b537d603680a5013a382c29c804922f2428c0f3861528b537a68b9918303aa37a429c917928d607f4851910b0bd61ccc8ad9467232e20343639195078e181435e839d1be91cce25c82910e7e0b2c1e683ff232e1ccc3098c2aa8d7460c6f481d521be01b430a875122165154397919328d61cdc8ad546ba2161af4363918321be18548b982910596514c9fc84b322ca127c70f545589724ff69fe84ec9c170f341e98e0a9bd30754a2a90df03fa442c0508047200204c408c916520be510c8ad8de928d551560ea806d01420064026804922f2428ca2a915b0c2a1cfc16583cd28b5302e05a8f9f231e302ca34c4c10e7a14cc27c5463852224f2a10c805080d4be60fe80a2981702d47cf918f2306302c4088813232e465439986130f6a4be486f940922b601bca1093faa88f00c402693cd22f14be639984b900da4edc492895712fa1fbc1e683dd1c17456c14892f89817460c8b98e0b18161d4429c917928d2456ca23946328ba181aa35d467232d181e8bc9173214617aca359197101a46541e3839d181e1816302865d0c0d51ae39b84b90c260f546155469a2e6511c14882cb07fe465c3098733079a518c25c945f185717ac0218649128625244c28957122625f426786cd0fdd302e8c18e0b28c645cc615915b0146012485181f3181620348cb9467221550e603794389857460c148873f0596028c1ff804d0092465c8bc90a30c2617ac0f98c2918561754300865b0c51518e8b981d503fa428c885946322b6) (ReplayFast.packedGroup 6 0x95c851925722f2013425f8ef50bc218cca2292df200208e411086c718d10586052850f12c625a44a38257221601cc8519331014a1cac25c895f13060a3446382bd063a258c4b488f312c2261442a910b0c661b1c2508b5d08324dcc0b0816b20be4d1400852a992d2251c9984619a30602948b9850f21461cac25c8257052201d49a690df0292185430c84ed232e248c3a492a8a69b460c12b910b00ea029428783ff28ca465a99cd0df0c2a4e72998c6bd0c994bce3a092c98eae1bda954c969113650cca39525780864c0c93e87f29f3f01d404e4d51812e25fe998874e913f0274439c015021d0ffe14883ff2551186625c861890bb0a449bd82509017495c8b247eba216090c0d887ed113d1e0ea2c81ae87eb0a441fa8749058d0f9e14882cb05920f9c19844e58d2e1e0a166c2912671095e7cf80a50a4e001e7cf880b22b60184052880b22b61cb427284c104ae3e7c3f590a3000e437c30f8625059a45e46a8896512ae21cc9ec93d4859b02949ec92c8800f3e7c166880b22b60294396925722ca07949649179000e1d3c9f186f90dfa46448ca93e7277e217404940078fd6428c0528f9f04ae202c8ad872d03ca4b248bc8057051a18244b0895f12ca26144c189571226225c4638873057a024c000831d000e00149df93cb03591fae7cf825709ca202c8ad80a50e5a1824a3e8875120a259c4bf874f0d9a4bcc86f86270fd6465a979cf9f04ae0b34405915b014a51f443a89050c12252ca00919510bb21cc4ab88cf2782203c8cb480b89ca0b3412b860928fe3e7a3f9c4b70dfe4f12272c2570c123e7c052874d2306151425c872b00c613b4492891d12ae260c4b2886b26a651f48ca90a327064c0c37c9179097e015c27242cd84ae182492b91651f3e02948b981fb10ba1fcc02d806100be01748ad90df20be0a443a58627066e465c16683cd038e4b1448288750002002c9b590008fe745cc42e84c11f3e07ec05282570fe6202c30f86270c4a465c39492c922f235444b2895710e64f526a8c057014a3bd43a793e30df21bf48c891950bfa139c96f934c901745cc42e80a504ae3e7c86f93c3232e202c278808322b6508c4028d509017095c052917310ba3e7c86f93c3232e4bcc3a384c103f6495c8b2936527ae1c9c396919322b60ce440582cca7af029496493eb22f14d960528f9f21be07ec4af89651306255c46388730eb2024c000948b22b54bce8b9829122b6508c4028a6a8fe745cc42e8f9f014a095c30490a328fa21d4482896712fe1fcc31391970e521d3c36687ea8fe7095c3048f9f22e607ec05290a328fa21ac4c1889710e6255c467885d24ae459486f93c30eb21fcc0a4919722b60f340d6829101064d9419b941290bb3e7c0fd80a504ae18243a691830a8a12e4395806309da4b24492891d22f2255c4c1896510d61d3c9f180930df2464498d93be84af3e7c052885d27ae095c8cb872927ca07fc0a793f3010251d4958915b079a0a3403082bf11a224144b392f2a7e7029412b91970e9a460c2a286131ad14f969eb8f9f04ae465c85193e52306020426093e9814a523c27e53e7814a0c1c2bd93e90ef94f9603193fb265a51f212bd3d710ba0fdc9f290a303fe4ac40e6807904ad4f9642e93d71f3e02949f291830e8e02044078089232a456c37e872d00c21d3c6fa947ca7cb07c401a80a5276a1bf49ff53d79f3e029486f805f27e6456c9eb91970c2e0f74a4053d7a1be4f5c7cf81e510ba017c9f9915b28f2024c9df8031000e029439692c922f2495c8b2874727ce25844c2891327ca029486f93d70e8e4fcc8ad872d1f3e017c0f292c922f212fc27e53e7897e02949f3802727d54f5e052874d27ad51e6052872d10ea21cc482895712ce233c3a793c10dfa50368cb93ff901e46529f9cf9f03ca2174052874d27fe4f5e8c185450c2a35a2477c4b928f121767cf80a522e607ec42e84c127e60204a06915b0e5a018447791970e8e4f5a477cf9f00c2029439681fb24ae459404b83d511a2231c482898312ce21ac47793e30126105ca469190a7af02949649179292625944ab887327ad524e9f586c722164ece35e8a7ea59300e49d993028be73bd42f092c9073a17cc8ca47b98f7219bc0aa85dea7e73e7c8b981fb014a495c8b290df00be50348ad83d30eb24fcc4639191130621ac4778093082e52369df8499060e0df29e1c6172785522e9df925722ca3e7c885811f20be0cdc9b6540d90ba4dfe04192988bf717ec9bf53eb814a1d3c9f186fd232246549e393e98eae503242ecf9f22e607ec052874d2306151403193e921be21748cb93eb22b6522c9eac0930002442c9ea811f00f2417aa44c31d2911217603180a50e5607ec9fd8613124a247456e89571306259443589410e9e4c0c04986490df245e4018885ca7d7460c92b93eb22c94fa67cf918300c602943a6854503f6495c8b28c0b0c2a456ca4693e91ba94f0e1eb81e3258a24149e152c58e524b12a48c5ef099f12dc267548f8e865032427c28d057d1d66146872d109d0bde3ac82f6a91b0c74052872b09723e7c03184ed123a260c435891f130a244c0008093006200149df93bd27974f9412080f9279551160299444a9170a34052872b10ea21cc482895712ce233c15e831d27c64644a44c7892326521e3a09406a90b045c04853eba7d2)))) (q (q (ReplayFast.packedGroup 6 0xa3c15542538432094a12cc21904b1094610c825089c712fc27143ff80fe0ffa1ecc74728d50bde03f9408858b0a4c17b425780f6510a0ddc49125e905860419296822712fc96a40ad8d2a4992034c06900de4152052c57309c5025e0b0809704ae02b40398113014a1d3404e804d0a7905860898257223202b2089c09723060584037915b015a095c052806920be01cc1ec8291022606ec16243db836600ba112c38f270d025e0568257012e0754039944f28bd025e1ed8257015a01cc95583db012e181c8b94097815a0f6c12b8073014a456c3968787012e456c1ed84c104ae02b403984f72846029411280ad04ae07f485183db098201cc27b81b709f21b6c3758625009a18c4271802f0a9a17ca04bd15b07b6130412b80ad00e613dca118609209a465c04b87ed11a1181e12b80ad040201cc77a80a50146181c0268047214645e480085eb2216146c1108c29283e2f023c3c09f009a01248bc90a30c23146c92b4225a2f2146c11244fd840244621edc257015a18448ad947522e61e1c0fe814f00921d2c1ed80a50a5a45e437f84ff098201cc82684fd232e1824394874f10a6258c20a8969071e251c97181908f0f095c308915b0e960294296917909fe13040568073214617ac9548913130a250c966461184ae14b48bc84ff0c22095c02480ad044a1cce039809c8c2302b48269197014a1cb41ed82570a5a45e425b84ff098201cc8518c2b0c124fa215fc72d051a25fc15f43db879a0f6ca31915a8c1b0eb422643db89fe095c2969179044a0f6c8518257015a01cca2e43db815a41348cb84ff04ae14b48bc80a50dfe12dc26080730bd64aa448c891312ae26144ae89430c9218243f484fd279e1d0c3c39192844b029439680ad04ae07f492b90a2815b029412b80ad21be089403283db20bd0b2603a8291066e0b22112c22504ae02b403a81610fd61d2ca36431b848612740d8841711ea227218ac315087a0c6a204c159040d089605290df044a019482f80ad04ae0f6e148807500da460c3a583d90591089686f892121be095c05687f1232e185c1488161127a0f3403a8225081213fc296946122f10f6619b834b28ee4592112c0ad04ae0a440b0893d079a01d43a587f1232e437c30b80a50406428c4b39179044714b495c40ada1be248486f915b101601ac0b0825700ee02b4a2f806b02c2095c056807704ae0274399910a815b0294035816104ae4c342969179096e13fc03b84c10e5a0a3477b8ef30406428c88581490bd64aa402189191222245c4ab898312d2233c428889711220044a25816f015240041128223015a417c1ec83db07ba41048cb43db80d60a34160944d03550f6630481ad04820432057c077253502b60358243275602bc05681ab0c2218341ec83db1137196421b889b12a54c3612b930d0406428c885873300d6058498dc07701411cce12b804d008e4c6c8bc873320014c6e12b80a5006201348bc87f38a361fca986c25700d6058403b930d07ba465c3a392b8a61b01ac204c1610812095c03b80a50c0e028c851804d22f2259e25b86ff0a361c0a204c4c10812095a405d0df22b601ac3f584ff22b6095c035816100ee4c6c92991928fd7437c0b084c104ae02948b981e70fd6456c146872d07a64e8446889051296259c981874f22f21be429686310bc21924204c6090c2e10248cb47eb90160a440b0874b04ae01dc164833720be24f41e690df22e6079c98691970c2e1faa986c29102c21d2c12b8077261a24f298dc79501490c3e187844ca61b1304a1552e5824a4c32966d42d0c914aa602187f2a52301dc929c7432571465603b92aaa3231ca44bf93c0923b1d5c3bc416182c2514448e90df04ae0124039816103aa027242ac72b10aa4b949c1491d92420582480c7192635231e146872b09724e0c4af8983118e247494882be91e7123492948a9915210dc44dc95912011fc603a82cc8da7090c5e642cb920a23420b0c25702c20b2c885918303fa437c30a80a50a1e1caca2a42cb814a460c287872b09720b2c86f86150fe10b2e16580a52306143c12b81610e5612e4039814f27ba1fc2165c6d3014a460c287872b097245cc16590df0c2a50fc3ac42cba306029428786d304ae0584024872b1dea01cc0a782cb22ca21544c1895f26064e0c9a993e322f21be48ca9191097e4f9c2fe92df24964bf242ac28d0972231c48e8855057d0b2e0b0814f04ae01cc8b99183014a143c3699439232e012439584b90e9a1e648c980a313d227ac3a0853d05964faa42ac4ed079a18240e746d3a2b6095c03a945d02c1133601f80cf09990b2e4af8963130625a448e88f309da18240e783cd0da50586165915b02c2428c8c182571136437c100885491370294287872b09721854276891d1246260c4b4894111361924a3985ed07ba503242ac0a52306143c0b090a304ae1d340398855232e203c8ca85ed2552013404e52a98a7a18146144855814a143c9664619839e009408742cb82c2428c052918304ae01d416691970a1e184c9fd892312d2226c16583cd07e651cc86f42cb84ae01d414880a529060b2a0b5c6af2061058685180a523061cac8b9861922b64ce4052850f0e5612e488593fd22e6442c052872b0a1e50e48cb816127c646440b592a9051a029439588cd29120af20b5c0a50a1e1cac9f191912216) (ReplayFast.packedGroup 6 0x45dc27f80971ffe155c055811d2212465c06a922d0092027494ac07321ba07841219060a45b3ffc08e80ab0aae0354884803f00ce080c0fe917121ba090c1e98b8d233a244448a887d10f6041406b831d05ba0dda8ced3cd101a462a5c6c40724aa2e3206acfff007e428491685eb01aa4a5426551758922113288dc30706ed056e0ad92dea2234afc491505fa7f6184c82f415b82b64b32871c68b105d418e18e837aa0c32c6c91b8b06a007185482f415b812e01dc0ad915d20a9056e03b809702b641843cb92a920c50fa61f481ce8da301ac3ac415ba2ea142c296807709fe025c998897f129e056c8cc80670b264a6c3a3874321c644448ce900303c2090c1ee861722021b440d8415b80ee253c260815b00924ac40a7937707de48fc94d86630cb61994375802f017a10f411e938725fa42961db85fe82b701dc4a784b700ce0a342c9919925361d0c85290030086241408e80ab12222454428887b2236056c2da83f092ff142c03b84ff012e080410180670b264a6c3a38743214a438c8ce83dd0c2e25fa44ac8950c994cc6285852d00ee4cc404b517f912e22828b2c487095d0fc61f88904a1c343848b2917f22194aa63a1929aa2ff078435d92a8a2eb142c296807709fe025c4acc0670b26466494d87470e8646748bf895922e926164c2903ea73b1a1c300539980ca1cb43d691610dfe4c0c8c882bf12c645bc95f880f22da17a435c864d0342190a9bdc7ad22c21cb403386ff2606184415f895f079a238c8ad90db2562427a9b9c49726cb1acc91f53538dfe1d3a9a8d2bf0c9945762c9929b0e8645729a6c95f270546662c9929b0e8646629a2c6ff057d4ce6946896126054cc62c9929b0e8645fa986c6fd0e9d440601f9100a5eb163c04b52e38e12133a96fd06125ab1ea404b52cd812e163c3d49184a55f185c8b752ab809a1c4c27152a9979a48dc5f85297824e04a4881524b89260942914c24317a138a6128848f09263b4a59fc467244916ce24482508a17460c59f905d0a1640dc30a85b3012e40fc35d86c71c51417e49192bf0c952cfe8c185b30a16025c925905f024e090c9149237167e343409390cba1964422936c075014149963659318a4bf01d4658525780ca45dc7ff91092142456425b803f015605244ab828d1815495630a86172319492e2c790dc92b31bfc4ac5249916e196291bc6ad04a548b67ff910904424282865c615219548a65d0858f232f1aec88451898b26163c8c451938bfa49128c1c0772575260e03b89828a9b153405e51799de219ba8b9d39b0021459687082432219428e4278ef790a6233a614c5572631145e38787548a17145c039850b1306414c02480471dee025a28bc0730a16260c829804d1852025a285c517012e414c02680470a16012477bcef72145142e039850a8a2f01cc95d450ba576142c8c2851722ed456e0339456a2331cb415e51178f5a1e7c8cc510ba46e12b2880c5572611437e40f87b71039428e81f905f8b1e4422285c50b0a0245ea829c073014116ce2d98096a083053c9bb81cf091e4006356923e9def3bdc820858f206640047ec50419ffe4284800c6bb04422e8459582398d1a08e277bc12702663f6277ac58f0b1a418a779c6630c05354649382cb057932c619c8c2b8e8a022a614c5150a1245da60bd1630f5a4612605d28f0021265612e8cb093171d2c27c4985824e04f482b49838e7a13e24c0c0ff10ad0c6e032831a8e07077438147b9a4b61ee24bfc1dd28b525e603693bc8f9314743e4496f80c24e8a4b4c5132769259e10b924a92bb117491444cd896e13324acc72d1aa1217610c885c92af07b4a2549558a224ee24a9c06f1815254622f9254814b12fc052494f808e02724a6c071013925262879352928f0174a2b493d80c24dd2497c4bf278d24b6037943a925712e49db40b580de02d2492c15126a124861458c16845b0844116424584260912124c2130491246634b926c90572084415429f85160a7a152c28b05490a76145829c85470a2c151422f842208ba118c211046108ae108822a899712dc26544d1896e1342489c40d2491092e109824a848f084c12342c1851a0b0215cc28d057113b625c84ec857b0a3415e42bb851a0aea487c49324bd241628d92a8916f243c45b48ab921e22aa448c959112123fe4ac892e91ef241447b4875920a21d2429c95710a523f64ab894891f7255c49248f592de24b2442c96f1109216e4c0885a91cf2604473488b9316222a42fc98b10bd23a64c5892a912f265444b414d932a0532468c99511d122e64bc88b890f3261443c48519306214236cc95d0db119664aa8658913b254432c4897929a1962448c9530cb1222e4a78658886f23f421b488991fe10da42fc8fb086d0536444814c90b7222c0a6401190b6004242cc85900212146428801090a7217c008480b842e507a3f6c68d26bd1fae037940a8fd31444a18470789824e62150c7070541130e26191008f0f1a9c9574631897e445a303c48720a517ce25f92de89bf12fc26f408980fe02222efc73f0add153e10b922c82af086c0ab42db85260b6a163c291058d13ee261854e846f085c11b4239842e08e211fc217047d0ace14782b285630a3c15842ad851e0ab2157c28f055d138625f84e089cf12fc27344f9898213ea1c6c295071913de26285de8557)) (q (ReplayFast.packedGroup 6 0x1dc502c5330141255e06490870b1e245e90c888d80ee51a20d8d1b724be164c91041278a421aec0649087024e16ac12181e1032e0124830820323f6163c90c81b10c1201dc06480a10a5a2f642fcd299236d06c603b85210192421c12181e100ca2e344a088e30ada1d640d891b7079a4bba268c51b243e1454281921d258e4862164d28f118103260388baf21920b2490f8257236e32c490480430bd6281400a804b008e466c816870d1dea029c0ea80c923f60e6415188c1251e40fc0ba40c98e1a17ac02184b7051a13f487f9155029201ac4ab888d0bf24a3c42888c3122e4c4c06484d09deb01c427f8533099e40dc90c4a0580e2028427f8a049963013429c80a085933bd481682c9175e43240388611241201340508537243a455409982210d762c8411c8b5c975f01c402480a1013a455427f81d503fa281487f92090a6e14b429c921d2432487c35d872b200623ba502c071129a2ebc90f8257236e0284299853b2432455450280b3112a244465890c903fa43fc31786151fb2102c20383d31aa932c602185eb0996133c2a8870d275a0c048cd4a05a43a131c50242c98e4a1cb416491b6975f3bd46588baf243932c6658921900e23ffe29880a0996325343958fff262e23bc65890fea07f08848aa5037912a2442819c17f08da1a5c9124fff8dfe4d327ecc20323f53bd603880b318561e549104cb183fa18448644c2b867e043a612c7010e9d301660291e4982f2ebc3d691e50f2e4884602c33f26d92ebe2d584c7175d2f6690e9209210e019c37f872d17b247ec9a286110e9e0f4c864896121fe07f49469101129e40b25ecd087243a2f648aa82010d76049c87f8b5d048648dc59a4bd9a41248744a78bafa2aa281681685810d76155c3638d72930b21b443592cf11c60a8c98982bd109e115c1ca82cf08fe217c47583e28b0f0184a3e45818b02197c2c3497f8086467244ac73700de238ca1e82bc81ab0d2c6154003800601d406a88952532417244ac89501aa000c04b8ef524be2612477c06d11dd25663e786f6912b03544ac9037112a417430a8b5a92b3035481f889520ba000c04b83ff20ce1aec30986c7175d251646b888891971eb43cb916a90bb4a3498c455585b21bda285c7df0fba139a06ad2f501a90c3e2fe84e685831b943bc40d58006232c44a9185061e0b0406a917085831cfc884807505ee1fc450240d5861e000c03a88cb012e142c4bf8895230a1cfc045831d221207e416080d521b90b0616088cb012e142c4bf8895221212740fc830f0006461439f807512ea022c246853922ee3bc427f83f923120d0c4ac844d214201248208c2508ce118c9c3430f8006232c16080970a1625fc44a91850e7e01d44ba808b091a14e48bb8129061e128c884430fa21201d427f8097061e437442e824317b10c3e0ea8ef103fa0fe485085eb0086193491689450aa2155c2aa88b91ffe461c144821f01da0bf41874bd98d8e2d1a502d0dd10ba090c0f0925517b1232e04b87ad0583000c03a88cb058125fe8cb86bb0a664432465c097000601d46589189112b000c03a929885834a648b1400f891212c2001c0970006003c3d7905680074bd4001415b8e72501a001c0970006456403b915c8153198c30040038a16003c05488950a66458c18f9109012e465c00190dd03c2035612186c717b6492c60240038a16003c05488950a66056c8b1831f0a7245dc884809700ce4a5c27f807312fe07b48509377256209041e683f7231a1cd416088c911964a349d3810500064f3406a497f80e6142c299853922ee025c8cb84ff12b2517485049598bd6010c2d7922c82b7442404b919722e207e40ad4895912a02a4007850b09fe025c60b80770a5a2564870939926f52566039800f0a1613fc2968197012e4dec8cc4895801e142c27f8097182e01dc296895882b71b1c5f840a9812e163c2858097015202648ae91588153142c04d81d5001e13fc04b828d00ce056c100820312fe14cc29c919721ba42848bb9257029217ac02184b7112a48b4326821f0aa2250c07480a910ad25fe0078097182e25fc998415b812e4a5c0ad8533232e3f620adc097182e14b40ad8097252e13fc502910d0d763f663638b5c940b019c39687ad0c221bfc8af909f057e07f41e990da82b745843d6917a80d305249d5400f8a16056c299800f20aa417403487370a1614cc82e84ff012e40fc50290370c2a2e3488884ec940b025c285903f0d7614e482d853320ba13fc0399065129e3f6401f8557140a07e40f6905920664ac41f7937720820fdc91f90670cb61994309857f1c6128160398e8b245a17842f59033009241040a7818d1406281461984e5005d48b63269283099541960ea81fd2066010c2f5864d128625049469317279a4fec832880d20cd003e285815b0a66003c97a9158801f4bd4007519d8bd6132a5c6c6bb03c2192a44cc31d06ed0356409918a801f142c0ad85330a7245dc27f809701aa44248cb8127001e4a544a7400fa212049c03381d5245a080c0fe917121ba0f4c5c68899233a090c488891510fa15b445c81ab050e003c24c9063020922661218003000a06ac44c93a711720414143831d259b12641bd522da142010c2f5864d12864a349e684cf0996462c3828551230e0c1c1be80ed0efe119c416922481ab142c0ad85330a72) (q (ReplayFast.packedGroup 6 0x3248f2803b24320c6c8cd80110062013402480472412432481685030bd60b8442c4011802200ec90c831b024e487c8cd8073019247941a084ff0a12140c04f921d241207f4389944921924554052902d062a202c170813109fb08845914341802200ec90c831b024e487c8cd83410e1a1c0a1a0c127243e466c039895709fa17e4904814f008a43241a0887e92af466c06491e5071e1ccc0ea81fd040243248fd915500821274034c069054521fe2f584ce8bf301cc27e9209008a17e41a0c91b10c60a8c04e81fd04020d02381c4fd241117e602284cf0bc217ac86481fd032113f60398cb0868347ec1cc90c8824f466c395812701924794018804d0092011c90490c9205a17ac17082aa863700ec90c80110636487c395804b024f01cc06491e5014202740fe90c90c22482429b81268637012c00880730192479465887150142027490482b10a7607f48aa921d219204f42f58b590fbe1812155c51b10b100ee00880c923ca266c03980c923ca00ec43f921e835b0e649828069a5e2106201dc07311890046008902d008e255c90c80770076281490f403b92ae486403b803b0e4a4ae44ab9219019206b48f2406586120aaa01dc957243201dc1a0803b0c1217e430484fd230500ee4ab921900ee43fc1a0908700ca004481680470192479401d91b7063e0af4466939b09fa027c0ea806903aa03248f2820323f645541e9831a89fb01dc27f8bd88077255c90c807721fe0d048438065019247944cf84ff0a5a14c4904921d096e1bfc0949463079a1c0c864803b09f9267e4ab91952431255e87f8341210e0044816804712ae267c93691b6933f185403280470192479418f8737133e487c5b48923124e4e6c16580b523f6029c0ea820300d3455403490c896d3185427684d10a06273e90e92090e2602924cfc7370a1e35442764957a1fe185484380650192479427f8957243e1cac27689270596267c9ba91b6933f43fc84380751c5213f24abd0870a76255a1a0c011205a011c87f80710142027427f81d5068246dc035899f2432185439b84ed124e0b2c05a91fb040643240a4897904824dac18e82bc933f01c429685330a62482490f8c1724390d060388011205a011c05080c923ca03549108341243214cc3cc921e868301c406a9221002240b402380a109fe02cc87f80c91eae01b430a872f09da247c946899f243e14e448b873f2412466c045870d008a4c641a0855101d64d642388312933f4884064879923c921fe3cc8d0c89a3185428484ec80230044843887f09a1216638693132512133a268c071017e03248f280a1009a012c904919b062a0b84268885916d121fe06491e510fe48644cdc5330a62049c90f487fa1fe21fc27486150c5e2d6a43fc0c923ca21660989154835b14c4093c7ad2439004687f80c923ca02ac08d812709fe273c1208011035a00ee024803b013906b603280c923ca01dc03a9219236e185439b831f10fe13b201dc0f30192479404c820322aa38a412891fb093a46dc24984892695004612080c923ca046c05590ff219205240ee803b173201944cd899f002221649cd93a7035606b408283cd0c2a0c7418f921902c246da5ccd0c90192479408d80f3017e02648aa8e2904a208848db843909260c7c11b8b24939f13f487f49178e7e1c544ba808b056223cc15744fd819247949729154896b07848aa44098e420ac2093c0a70192479408d80f321fe049c864820322aa47ec24e8243081212cc59e440984a2094c91b84890d622e4c5cd86391731049e0ea80c923ca046c05590ff00ca02fc0a4803b08124554110812723360c5414582e1136a034c0b7c87b10b1049e87f8149009612d4050922300ee17b490c862f02de12e430a89cf1815032627e91b724be48840649087024e33f244cc04d0a6e02820d8c721055d049e27e91b724be488403a8127205a011c05085330a62487c3cb921c824f13f48db9463079a01d409390c90192421c055803b036214c44c580a1014e1824026804b03aa070c904919b21fe12dc1458065029245cc0d741b18192421c90e81b109fb03248438899243e13f429d85331de913f648b807309fa032484380a1008e4554816811916a9245e44c921f21fe245c09390c903ba052427e80c9210e1cdc30a8979048645527ffd2dd12452f66296853117b1226639684fd0192421c09390c91132466c025861124121c84157830105fe3f6681690c922aa08dc08c931091331cb403380410e023f6449082dd0e9e257c471889905793f6639692da9deb255c90c4dd580960aaa27ec4ff09fa487c287851b2432482403b94469a1b494c91044fd89fe03248438067051a049c8648d0d2412140c2f5921900ee1cf405087550096011c388919b205a488c302839f0156375487f84fd22aa0f1c08c8b829bab010c25b814918165042686c4ff0192421c3898cb127be01dc9108cfd8b3a4862093c049024e43fc5d7c07303fa02724abc58f2439049e8aa8197009203248438243024e48744ab92190c5e18545d7921f0a7649b405391b7040647ec20383d319fa48dc2e74baf92ae486430a81970c5e049c90e80c9210e090c0f0850f0e5623bc4bc891f1246001494692bf175e14dc90486ff263215449764baf973e3434128849301fa37524abc127243a012403b8ffe824f049c4ab921e971b) (ReplayFast.packedGroup 6 0x4c6433d918d8ba645ce2b188f51139443688688ef21fd443639f807b12ea0f347ab891700aa43240088fd505ee47ec0f790e1a8324552830c0110a463f52820cc29241132c639893d090ef05cc8f2922104660c143cf921c846705cc8f2922100223f54843823311c6255c8db85930b3a487490c8083258d08ce11991fb200600447ea817323ca048402e886b10ee02440468cb1205a02ac82090599c524322820ccb1205a13fc0088fd50592400c38980571816138c8cd855105c2035a658c4ff00223f5471490c9009e416490485230e2632c2801c0111faa00c401b803523364324605c7150e0f0ecc158423380223f540b991e502424884383902d046600c401b80392336482438a81fb181621ac00084ff0a4632c6052921c981700447ea88e312ae16748db9219140b020c9704233846648824abc73112790cee1cd833a8e0f00447ea9221006608ce2c9859d0e0e08cc90e492580223f540fd808c8e0f00447ea817323ca048402e92210b3a1c1c90c90ff118a078c041808d236e21ac39888e312791c1e2ce92190ba30204462454b8aa213363869318860b1cf480142f58e6200cc08b906082e705cc17a921d0a960c1438992210b1a302a19dc70b05450c1690e902d00223f5490485810a32281217ac0111faa0bd40088fd502e640b418292090e2624941f6430580223f540b9902d00660cec182891b10ea462404943059962466c386854b00223f540b9902d00660cec38393cd060a488c4368711259e1d54989873d099a174490c454b9962466c2a589572439152e27f80111faa05cc816803306764884097809110da4a34614854b241130a63868c2892af13fc4ab4cb180223f540b9902d19624104492c73d12491c1e00887071fa9410638a875521c24874658895780223f540b9902d0a5e249690c903f0ba11c1e9e681fb244618c640991fa8ba3488439780111faa05cc816803306760244435859d11c6421c12b91b70f120af22a5c52b0b1a48621f6c5350ea90cc62a5875e860b00447ea80330126023427f8507022e4864843873d0e0d05ce0088fd502e600c401b8331233505ce8c6833b244200447ea85d1236e1cc40b9886b012613fc1f692190e7a1c1c3aa90870e2a0ca48cd9173057905ce910873102e647ec19d88e312ae0af487f831d06520ddc8438301060a01e49b145d182e647ec886918d067648840088fd50e7e095c84385d1012621c4891859d243214bca3185df0eaa0f348cd8711082a0e6c91145d18e7e13fc1f685df0eaa48648cd86f90e22518c91183cd07360a8c2bad2f108290cee0088fd500c201748db8257210d05ce886918d00223f5419a81730062014c028804f2412466c86485eb0e1a216443f82dd12360df443a842901262fa403182338a5e48620b9d10d066a463411990c902e62fa429a92090bd62fb44098604866b00447ea82f5982e1474833417380223f5411990c9006a4634214837b06fa0b74180817323360cd419d91b7210e45540309041023e02320b9c42906fa0c14318910d0aea00447ea8233219200d48c6837b06fa0b7418082f502e6466c87f82f7236e0d64030904126b2024c34684ff0ba118c60088fd50466432401a910d231a10a41bd837d05ba0c0417a919b02e643fc17b91b706b24894030904126b2024c2b982c98a3a48220b9c30123360b740088fd5006a46340a4881324461c2c2f6839f26260b240b944a78bd62162119c233094e20fa119c92522aa46340088fd506f60df406c823313d627a45848be7023e09a41409087179a2fc4084833b0d5a00bc0a78254846700447ea8301233600dc91782dd046646340c081ff21fe017c40992230e164c4c46193af012613fc28e8631241124968869155231a48840088fd5124a07fc87f805f232a465c16e8301233600dc409842924460dec385831d26424c4c08f88bb210e238c12b91b70e620af28cbc42906f946568c69155124a07fc8ca837d26fa129c1285195a31a3d5c8aa892503fe00447ea82dd0602466c01b842906f6124c9f8825104aa0e9c0a893590d5a064c2b985cf0bc2482427f8858924b00447ea8f5716122ed4492811f04ea421c5f393d326fa129c9f7518d80223f548c4c1f722a945ce0088fd5006e233c9d78093011a13fc1f6917324310fb60088fd507da141c0299208a2e700447ea873d0e0e273c843515d802207ec7ea510da43a43863cd9220a08300447ea803710da4b3c989870b2081428609c9154a0cf1c4c90450658e62018409190618652024482dd33705794166008851d1fa941569e690419026488a81fc12b22a9400e29787069c5300440f88fd49aa3155c4bf4d0d83f647ea67ed491244532c638a8c1789fe00447ea85111817486439e875497b301fc48b4b99876607c48644b6980223f540f181d923f60ecc86442f385e611324e7c11f22a90fb60088fd509fe143428389ce87cf077c8aa433186020c6a032c06506020abc9c586db0dba0e941f38331003a0b1c16d83ed089901961d78064940b155c6b2499f807a0b84989499b80860e64151495780d60f4c427480b8f564792381c71f0561049e0228505024e0a8a2fcc65b0c590d06235926882af06dc0ab40a380e60804051431b8e2a0aba093d2cf12c24e0a064c6bb22a9027e33186c080770114386887f0732246c43182a28023))))) (q (q (q (ReplayFast.packedGroup 6 0xa0e86480111faa04048fd81ef00ca46dc01a908700ba048418f8283011a487c43588e326ea2f6615c873707a6486487f852f0ba1202e0088fd50a4604048fd80111faa432401a908700ba07bc091808d10da202c90f81730e724a342c7921910fe48244c0c713285d202e0088fd5219200d403291b7020247ec843805d03de048c04693af12ca1cb4292874e820300447ea90c90202487c14191e500ca46dc2938587210e017443588e322320c748aa837b00223f5401a8101243e01948db85270b0e21b4843805d10d6238c88c86d3275e259443892bf10de22e40f8872d051a126435e874f0c9a0a2414386cf02be2602369c343210d0fb63a783358df21c0437e919b2446016492a419b8e42066a141c065236e00447ea8035210e0174090915b119e4ebc0f8808c820300447ea81f100223f5401a908700ba040419a809282030cd40b9886b11c621b49468065236e00447ea86d323361ce42058035051a421c02e8f551eb20a0c90c84b90e6e163c15e921d063a04043c788570dba05241f689850e1a4822141c0111faa00d440586f90e260a0a405c1730e721d54409852b24464f3490446d382e61ce40088fd5006a421c02e8715182e204c91181f10bda0d0c047886d10e24a3495f93cd0c9a482435c83ed24390d0e00889cf1fa90a0e43f920880cb00447ea908700ba01948f281211016487c14191fb20060bdc40990ff24460d0c86481d90692466c2ef84ff011e21b443885ed251a4afc32493cd0c2a4a5a1a4c70b073e023445e82a28687202c90f828323f60bdc1a181730e8a279c8cd83490da648224f3c05518151b4e87f80111faa1c4c3aa852b03ca4b721a4c80b243e0a0c8fd900300223f54843806523ca048402e834911864ebc28e80908693202c90f828323f6204c911870b05ee43fc80180111faa4c4c1f3834300ca47940b9836117c20d24405921f050647ec17b90ff0686421c8aa82510da50a0e1a1880b243e00447ea908700ca4794090805d13ce466c01b892510da21bc94688b917b243fc0f192df259a48241c783990e1a432496d8283031d2f660088fd503f6279c8cd908702e61d1403291e5259a0e64864814f00fe00447ea803700ba0484492887122460d0ca0783cd254e4a940e783490d6248fa4f3c0111faa01948f283431016487c843812102e61d1402e8f570bbe467490484b700722494436887110f2448c972807f17b225d40288055079a40b486480ab03de279c20b841510ae0dac0ae80d2a5cb00447ea806523ca0d0c843812121fe078c58452dda43243fc31792dca33b1c547ab919d00b214ac03f82b1243218bc87f8b6925bb18545f743439016487c843834325ba482296fc713259a0e641cd90c9244617f402b8ef528914b7638981730e8a1d5477ac52b0a6a3bd21a1c1d500223f54843806523ca048402e80390686488c046886d251a14749e643439016487c1a192dc8507087c8aa8243093a0a0a96ec0111026082a96dc0111faa00e42f0851d099d0d0e0b9874500fe0d0c4ba47bb8f760e32966c0111faa00dc090805d011a21c489190e1893e10621a1c0111faa01948f2880b243e0bdc8fd807f03aa421c090805d1eae0f341a192cd2336245c01890e0a59b00447ea805d006e43860468871224610521a1c3f907fa05cc3a28f5721c211341a193baa52f48242959218a1c306d41e680111faa01948f2880b243e0754843812100ba4a5c9048039011a21c489182f723f607548705297887a0e3c405921f05ee47ec03f82911eae12fc389919d23360e6c1cc92232192015c2fe9295005e15342735295809e507267ec6f90e421c7c67e9208a51f015438f83bf056149b602984e09017019440552218c4a4a6a8bac701133d419e390805909cd02de05b84c285b71d7416d4161870645d2032c17306721d1484380111faa058490f93f9010601fc163921921fe419c0328871224648848fd84210c5e18540f28beea4430f3487f80111faa078c9668416a0cf00447ea84ff0a0e419c3aa416182e61d1484380111faa058403284ff0a26519c90c406580223f5402e9257205a01948cd8037244101960b983390e8a00447ea8f570602014404582af00ca01fc39091fb21fe48240f182ff8072024a0b0c17306721d147ab81612336022c16380130f1e124436e875d055e0ac417f934082c305cc19c87450e0249b490c8161010606ec94d526da75e25940088fd50a264e0a916d22d24af00cc02e9484a4ab0ed4158419b80b25122061c4b90516017c019896112be25949679317275e248427680930122066c0618856a497154498c522da75e4fd2910c9cf0121029629480a484671bfc8ca4173a44205cc3ca921e82e700447ea817323ca08cc09b9154a3331c3443f510d8e1a4c64989855105ba4da243bc7130a6a0292119c0111faa21dc90c8511244221dc90c872f00223f54031817323ca44349048713046646dc190858d057a48744678535275e02940488033205908ce8869209244221dc90c823302e63d5c03d919d2332163490e519d80b2245a8ccc7130a6a029481691e523360c541708d26a32f015c8c940a580a60292886d22110ee486439780111faa018c119817323ca3d547ac8039012216542cc858d10da21ac438928d259e238c98b9123196213b48db910d23361c344cf9195899e) (ReplayFast.packedGroup 6 0x46dc03e921900f243fc009871505620e3c5b480ff23f602d41e9930081ff004c38a806500f243fc1588b6900ca01e403e842725b9035603d80d481a74ebc4b2872d0e9d019616480111faa421c02e814b241200e43698091275e259403280d326a6487a069c0111faa421c02e82c90296482401c86d30122034c436928d01fd019606982c900223f54843805d0296482401c86d3012221b49468065236e1cb490f80ff80223f5401c905481a70b240088fd5210e01740a5920900721b4c048886b11c601948db833501a60f3415c831d063e1642069c1f50ab2034c20b923f0d66105a069c0d30ab2053c0cb91fb059200447ea908700ba052c90480390da60244436928d00ca46dc0ea9155279a488c2a9834325b610dc32483d1079e03fc36982c900223f54843805d0296482401c809110de22e4436928d279a488c2a980d3029e4b6c1a1843700ca46dc9d789650d9e487c43892bf10d6238c39b82b724322f64040921d0d760a1432582410c12074a07fc065236e052c90482c900223f54843805d00721b4c048886d251a4f349118553099e178c43788b910d6238c25b80d302b20a347aa8f59057a0c9435e8285051203fc24d83ec8d9f1cb49814649859200447ea908700ba052c90480390da602440ea833510d6238c03291b7057225c418e859186f647922acc011041647ec03291b721fe0f4c0088fd503c607d4843915504a248a20fad1fb00223f548438065236e15648aa81f50922164487f83d30486125c5e845918922156424b84168ab3004410581d523f60b240088fd5210e01740a5920900721b4c048886f117221b494680d3029e45549e692230aa60d0c96d86bd086e1284144443781a6087c21b8192866b122c19a441781a6053c16480111faa421c02e814b241200e4369809110d64c5c03291b703920734040860924321cdc27643438aa60b240088fd5210e01740a5920900721b4c048886d259e0d0c069433580223f548fd915503ea1264164908700ba052c90480390da6024443788b910da4b3c94680d3066a105c0a786b50512087c9e692230aa64b6c21b819306870e3c1a1443780223f540a5920900720b24843805d0da60244436928d26324b3c0698055009e466c81680d12625105e06986d3066a053c0cb80111faa47ec8aa81f509320b24843805d0296482401c809110e2448c43788b910da4a349e692230aa6133c98c84170aa210dc10f82890d76173490e455382964824069870d251e466a21bc065236e0f3c1e8814b2412178c2f082c900223f54843805d00721b4c0488871224621b496784b701a605641468f551eb210641c7819300aa013c8cd902d26260b7c17380ab07db10dc42d885686870a8c1df919a866b45548fd8065236e421c87f840704a20f4c1218b3a859300447ea814b05910c9e05582b9020a068c42b42298e0200dc396805d10da21ac96788e312420a8c4a39119109e0e0422b8325064e20e446982ee8297052c816908700223f5419a921f10ee4874091906104510cd60088fd5210e149c4e78229845200447ea9189000108a603291b700223f54843805d10d64ebc471896507da487c39685270452213c19a834323f50fb643892bf029640b40698057210e05cc0088fd50e721c4c43b921d20c2163c90c852b28921784462939f0102182487f81e50c9108a69d7896500ca46dc0088fd50e5a149c3a7414b81a6015c03291b7210e00447ea814b243e1cb4114919324461bf4293922c873b4d1c15e422980ca46dc0088fd50296487c396908709fe495c43588e300ba213c9d78965068608a48fd43718dce37a21a1c065236e1cb4069805707a643fc3a7814f0df21c0437e919b24460efc2fe82b320ce48bc0c9422980ca46dc0088fd5210e052c90f872d24ae4ebc4b283ec8297421c77a871327be05ca080c0350a3a21fa069c0111faa421c4e790c90296034c24c80111faa04048fd81ef006a421c02e808d10e2448c114919b08320e3c1ce922305071c7c156422990e2448c0088fd503de0e6420c414b81a643240088fd5020247ec0f78035210e017416e84650452487414191e50686023443692cf053a052c8cd422985ba034c24c90c900223f5408091fb03de01948db8035210e0174091808d10de239411491e5063e0dc2114d0c900223f5401a810123f60b74843805d03de048c046886d259e0a748cd80d308ca052e1808fd881a743240088fd5020247ec0f78065236e00d4843805d0eb21b2c367880b243a048c046886d10d64b3c4719375057a213c8f2831d064a0c9c1e7837905ba034c14e919a81a700447ea90c9006a01948db810123f6421c02e81ef024602344368879051a3d547ac82dd060240b405580d701a6215c2a985590452052c48185910cb1202e3ac86cb219200447ea810123f607bc03291b7006a0a0c8f2880b20c625ba14ec3990539202e3ac86f902e613fc40593df243d202e00885271fa91d6686480111faa04048fd81ef006a421c02e8759139e02323acc065236e202c90f872d219200447ea810123f607bc01a908700ba21ac9d788e312ca1d6487f892512d24862492c1730e860204a36874e9017202c90e828323ca43240088fd5020247ec01a9087124a21ac471837b063a2f62492c0111faa01744e7892497b301948db80111faa421c02e8bd90579)) (q (ReplayFast.packedGroup 6 0x40b44cf91750e1a487c295920887730d0c032822700fa4db21a1c24d00223f540b9806501aa46dc03080c9233600dc19a809110d6238c43692cf251a089c07f831d067e446415e91e5243e1b2c4cf852b262640b490482dd0166040498c90c90aa2013c075433582e6019411380ff049a00447ea80c9233600dc06a91b700c20cd490e83050a52487c904816d21920d0c18e833f22324794464812d251a4b3c816804f22190d0e032822700fa00447ea810f016640fc816433580ca01f40b980111faa04bc09d8c052059089e90c822700223f54064919b006e0ee445d931305ba0d0c0b9833500c90ee690c817300ca03548db873700223f5403088e3057a0c7408883af892e1acc4204343a432089c0b9806501aa46dc39b824d00223f54064919b006e018407987851eaa3d64048886d10d64b3c471931305461fac15e845707020a1e23f82cf10be23741b0832e849f1cdc01b8061012221b4435928d259e238c98b9319099e4c4c15187eb057a13b42a485d30bce115c1c0847f059e1a8c44d4227849e00447ea80c923361c343809209243e14d490e90a1049e03248cd8701243e1c349048535243a05cc385922300ca03548db8737049a00447ea803700c202442c5858910d6238c98b87eb057a13b4268831d08fe182c12680111faa05cc03280d5236e0184064919b006e024443788b9243a1ae411386c71ac245542508630844f019487f807901e600447ea8f551eb212641a1902d22aa07dc14382890496089c924434380ca00447ea80b3022a455412081f7050d093e127921f068648740b9873900ca03548db824d00223f54064919b006e01843aa86f90e2648242dc80910b5e2174436434382e61ce403287550dba1e3c1a685cf05931aac420424f849a0194064919b0e02093c03c90ff0f5248742e593830aa203248cd870102e6019406a91b70e6e09340088fd5006e2584061928d205a4c642b99208849f03248cd870100223f5401b806502e60b2412788bb26260b7419ac36d23ca0cfc1bb424f80223f540b9806501aa46dc03088e3112a446405c824e859309345aa424f863a03240b9806501aa46dc1b3889523ca02cc1bb837b08ca0c62126c06502e600447ea84ff01fe144490c40ff80fa494a064c17300223f5407f80c909fe494c90c8513243e052e39c856e81930324864928f244600447ea817300ca03548db80610296486407f9253049a487c37e872d00aa1d3c4b0928d282a482439082b10766206a126c05500223f542958c0b241247ec01c81fb09ea4f32064c0ff029648640b9874300ca4a6c30480111faa03548db8061006a03249048e29012617ac127416d806a51f499987f2819303fc0a5921902e61d0c032929b0c12494c0088fd501aa46dc0308529243a07c4a3e8871257e0324325414b81fe05cc03280d5236e00447ea8f57066a487c38a8343219200d40a5816d059243fc1dd83a5076a0ebc91183b9055e0f9c1d49209097e4d3c226824d07de109c0e443e780223f5401a8061123621d4a3d43b980223f5401a8065002a01641dc92088777052c0088fd50686432401a8335243e1c5407f817300ca03548db82b1002a0164904881324460ee681b83a8859300447ea8343219200d40b9806501aa46dc39b8061059105b60a580111faa0d0c8648035066a487c38a81730e72019406a91b70e6e03fc14780611eae005c15883a5076a0ebc0b690ff05930764164416d805a00940aa87c30dee1d74226834d049a04520a5c0111faa0d0c8648035066a487c38a817300ca03548db873701fe01847ab91fb029607bc049896f10da0c7444783b9004a005c0a38153022a0ac4157824d071e11ac0b643b982e6019406a91b70e6e00447ea80610686432401a91fb03de024c435931709da182447187eb079a052c07f820d039d0ea62f792e286870cd490f871502e61ce407f80111faa019406a91b700c2015460582b123f6052c1d483b9029e0d0c435915d07ce024a1a1c14f02e6019406a91b70e6e00447ea80611eae238c98b87eb057a13b41e6831d0c12074c12693bb08990cd60088fd506860eec1f690c900aa4a3c1d9922305621bf419a43ed87760d0c0b9806501aa46dc39b80111faa018401a809310da21ac47182bd063a0fb41da92230dfa25a21f6c0111faa00d49468cfd01fe019443982b087770d0c0b9806501aa46dc39b80ff00223f540308f5702960fb48648035012625bc436886b275e0c74946888f11c64c5c4b28cfd0fd613b41e68609261a488c21b86ff2412016415882af071e0eac1dd849b004a105c12681d2893700447ea803500ca3d5c08a92eb049a051c0b6d155089a05b417c8221205910de0088fd50686052c1f690c9006a25a220bc01501724b9c15843ed81fe01940088fd5251e053c91186fd12d20f9e01c8033241240b405992ea868700447ea8d0d00223f545cc81d5096a43fc82c80ff00223f540b9806501aa46dc0308055029e0ac437c885481ff00447ea806500f243fc1f380fe866b1c84904803912d107d6432889c81ff05cc03280d5236e01f490c873700223f54030807921fe03fc90f851303ea233c15e831d0222090419a80050c2a25e219ac0111faa144c39b80610593024c142c86b262e23ba0fac8fb11dd052e0b9806501aa46dc87f895323f503fe0b9806501aa) (q (ReplayFast.packedGroup 6 0x23428885230a4e3a7479e8f45060a3d229dace7d10da4b3c9899175053a1c2c7a48f2710263d4a9d6c0ab0236035a9d5c8c3275e03529d3c5110a463ce29d1c21d04324e861a58114a7330884771538b87e64e929bdc11525b14d069bd93411cf94dee17082e51df54dde9bb8323063e3c2a9bbc66d0cce19843358e8d06424b629b6c21d0432045254ac1151d1d285e21f844b062e19b410d8661043a285c78b8e6f26da3bac1748a9526ee161254aceeb05d2086c10e8a950ab63c3c9bbc4bf14ba00ba9b6ce6f1e2e10fc22583170cda086c10b8661043a0a3c975802f0b0a3c3c2ad8a97144a032c4e453539e020c7c749534b843608749a5530b88961114985534da66e02429a5c2af051e1b840174a958436087454a8a97005d285e3d3843f08960c5c10d821d1cfa285c017828f1df60b8452e4a17887e112c18b8a171e1239f410e8219097e13047988f3d007e1cdc037934d1df60b843869313269622ea9a6c6e1055d4d2e4719375268f0af49ed8e9c942f19b410d8661043a0a4401784bf0dc216143d38e7d142e0abc77d4a17842e0b8454b8a17019a26da9a0c2e31cd51f8e348846f0fc53ffe3098fff27f54b7e14092dea6670ed4156533181a208ba97ac4c5098218aa2c4c5ad0cea0344117858925e9242e476890aa65b1d6c33753218cf221ca988d279009e4902986c27904fe2c12980c5d50c010ace1df82b2a5eb19d42b152f18cf209dc97352ef8d6206f4129493f90ca24fa976c6b1037a0952178c6690cca18b2176c2f1085e0bb2973c45d019608ba972cb2904c22cf296fc27704d6312a7eaca1b04ee270267ed1b90a3a3e9a668c6930fae4b7a5c9c68d0d8515be340856f206d0fae1f58cd117263f5467e502d8d3240b2920c69924814b8e34c92df88ea20ca96ec17f078d1bb638b877b0dda1f92159c71f05654a5e34c9296a32712541abc7fd0d5e21021a9c35708860d4a659c46d23252e4e1f58cd117260fac7aa8cb2a5b71a3437345e38bc6225a659cf5919663282966c6ab254b1254421524f8d1a493a94bc17f2481492634588f8a48311d4912523388ea49e42bb911c9727097412f8b92a45b122c21152238d1620d28aac749058d26563e383a087d7455466883eb243a26542339222a4531d848fd522388522f4490fc4b3090e0dda90ecde90d8e486634485ca980b11a43458c05106548262348bd0a3f711a441a51e586b6254a8dbc487233b119c5e8519b8d521b0c32e862c8847118c21184aea32705fc11b51898e360aba2c5c103065e162c2d2463188ba18c43e388ab132640da8aec35b096145566688be904c62d52886c8b5065d43fe24390c9884a12ba850c07f1da5421e2129063891612ba830c71b055923863ff8840916b22d4470505988ce225282ac6870dcd41063488469101540fe167836105dd40de3b48681105540b623a8834a00711d40c045638a92158a714c71701290fae1f58cd09657081c023905287d70fac5958cfd1eaa38a27ecc38307893bd63eb8ef499672124659489191222642595c25f04d22cac7eac26904da2e827acc68b1bd12cae5958f558d1a37a277ac4730d1620ca714cca104ba2e4a707c8471c1d38360c286029bd31aac3614d0d8ec6157267ece0d04d62e4a616c8ed1161305e3a282c6981701ec1aa497b8d4e25ea602c48b0d5612bc407884087d70fac5f0c48b17b311945e8c429095d2f062458465173212c24cac99504d609845954995932a2e825ccd2790d320c1c41a47f388ca0dcc3f94b698baa18aa589c68b0dcd273e2a485a4933f01ec0174953885212ca2a9c5cb0d8d0fae232895313062c4c12e826b178230b410b85530d1a4894232848b0d564fc442084af0f7e05441d383eb0719260e232885c92f7040c125497981024a924a9c26304b62cac1338ba10d1a48bc35585cb0d89249695985a49207121420f84aa91cb1ab49234895890a225246fc48508d2225620f84ae91131d1c9cf487382c608b2437c447062521a62ea85fe90bb122c258485b8d5616420c4c189244921563ec88328da70344369480b8fae20ca3f9c48709611d661c088388dcf1aa436146d3899218c42c485608c9316242af463188ae19ec06885ef82d208c22c8c6870d85162e43489388b1323d445345758e8e18722b7c98f11ea158a20dc485083648ca2acc8650b41154e346928a89eb1a3411e44b581024aea24dc885116510de03085110e6e024c20bd32d09d90fbe386899e87db07f49bb43e780960aba1ddc53313050ee619d839b0ae9023602e812101190d0e0f7899b117a000211ac04f0326085c11a866e866b01e492042e78e6e0af216fc99f025a4cd2126c1510719089e03c897b03a50326380803710da21ac96788e312420a8c88c8457059e03220b9c037025a4cd48ba40d58126002c00040c98e5a018488c83e7109d019646e832e8023019407981730f0a00447ea8f551eb203548db80610192466c01b824d044e01f419a809110da21ac96788e306860ee49b6902d0776487c39687011242446442782a305ce0b7c1f3c38108fe0cbc46f8888877705cc0328227068601f49b6902d049a00447ea80d5236e0184064919b006e0cd4048886d251a03fc297852b208248721dcc24d00223f540b9806501aa46dc03080c9233600dc19a809110da4b3c11380ff0772) (ReplayFast.packedGroup 6 0xaec9e582bf1e3a0b2c76088c51dae105c1018ea90442249c01784c1145e18547884927842e284a20bc009055a3c5415d93cb04323b5c1f5821b043a249c20b802e924f12fc2608542918b39bc1568f1500d6002415d93cb057e3c74165821b0cce19ac10e92f50c5600bc76b828f087e112c18886f10dc6002410c83eb082e14b429888c4882f39bc727812b135d0b2e0ea821b043208041fb8e4f1dae074c019812b0c12189c788872b00c6105c04742bf8436085c333866b043a08643f382bf03fe3aa476b82210842074c31484c1142600ba15fc7e71e2a086c333866b043a3b043168617057e0b2c017828f05223bac77f870123210b2e0ea84bf09823c3c788854300da3ffc10185eb1d510afe10d821d15b62b7401742bb80d60ab478a8e6f0cce19ac15d8eff059a3c7415f8ec10c5a0b2c27f850f13163c42165d3b7178e4ed215fc21b0cce19ac10c83f303a651d431442bba76e00c40ea840b1c7639bc107872d277a3b0410081ff1c9e3aa4293806101aa05b49d78f0f12ca01649da89851dd501ae1568f150012086c10c806b039607241e683f307ee3bfc78e82bb27864edc15f93b500c22584727928d27750aee33586670c52130478e872d0c12086c10e8219279600bc1478eeb0e020afc962806705963a3c9ed82ba80d7086c10e8ec1124e266425f806b005e0a4477f499984361984335821d1e1e231c75486010bd607744fe89f9005d231e10d82170cc219ac0c690a5031501ae760806b055a3c543968009124e4f2c737844b043610fc10b821d097e4bac01783111dd600f4380899913e60794727852d118e3c424f9c9ed13c2032c4ce499980d60a3410b821913e626645108a93148e03140cc819d21454f2e27f851b0a424f1e7878f13278b1c6455649279d820ab478a8e6f124e3bfc9ded3bd2787149c28d8e4f277f013478753bd8e5a4edc737874f178f00c44b08965251a4ebc9dd8e4f03ca0352493c9271e221d2c333866b059a18b494d49558eae210a493c0311d823c5410b86670cd613a4395850f0c2a23bc036862b123e249c94688752776393c0f28955178e023c2a184d5019a30c29ddc04d00923c3c4828ea8a7731b943be53b78dfe1c0478780591dd54ed6394874ea757016402b8eeb260a3aa2556c57109c52316336866126650ab6737866d0436198410e82ad155a00bc25f8f0f118a3c4c2bf85571e26199c33086bf0d722ba2462ce6f043a086c1568aad005e1ecc004870f0eaa1304788853b1c9e018c25f8f0f0a0600fc3e493471e1a07ec462534789823c4425f8f0f0cce1984335881310223c6c2ff8f1d0c5217a43098af2a68307ec04953338afe1df2556c2ad00120a4477f828f1dd610fc22583110de21c3c10d8217088a1984224877b1066204c40687d70fb23c342018f1d03260f5475483991559389e529825f1599285e1488eff00de1cdc10d821911c64c5c47784ed1d8218240e983cd0fd51ece10d821d28810ab6004801b00321ecc15648c5a666023a3e4c51d10da21ac9469317282a1fa478d880d1e391ece3878667088a23143aa852f1e2249ec3cd87570ca21bda3cdce8f0b3a3c6226fc59d1d1d0ab626f8f0f055a393c00c801b00121c3c98a8a170f361d5c37b87790f66209c3e78f1b0e121f223cdcf190f363c4a50bc73d1c4e285c7884e278896111410e82190e721cfc1a88114855b137c0048f0f00960124754843f08960c4473782170cc219ac2f586011c4e3c4c98a8557055a32d40658ba49c4f1c3c333866b0a761d5439e873b1e223c7431485030c26389a712c53b0ea9369630085eb1add2a56788858d1e25137e004844b087e016418884de942f3c4c2c78e8e918b112c222821d04321ce439f873d1e320d44788859d1529137e26f870f09aa14d42958f131e22163404a8f1889bf013472780570cc219ac462857109be1dfc3eb8602918b3c4c29184ef84320fac76b4009942e002478b8e6f09de3c3c0268e4f1b4a13fc2888527118936960268e4f00ae3aa40f880591dd600c49d582a089df00247378f17142e00c433682170cc219ac26387050ab616146d282e91dd6012c02a8e4f1d52180428e81f1020217ac617891b196a389443a80cb011e018c030805f1e223bfc760929909de070c4ba48c5918a3c52999c12b1dad3696330866d098e16140048e6f1e2e10fc22583170ab634a2462c8c51e210ab610b8c7500923aa41108ed68013285c21f844b062e1e9c73e80091cb6012c9a082ac995f04d42ab8b6a855b0ab427ed27b1d390ab60248eb7042e046c27e8ee4811b0fac77240098f4e10fc2258317142e4ed479880311cfa4edc77d805500121eac7a440099e62002427f8507118a3cf2004cf31276e3bec38a8eb7011a21b44358871251a223c471912307523d4c0048caf1e7a3694784873f055a4ccc4ba838f1e4e0f340f784149b4b087410c8737127a4d1a657ceb71e62085c330866b0c0225fc2f585571e8a14bc6d280d1195d002638a800900c6018402f8f3d1e123b2c39e8089055a3c9c1c781ef28054ede09683ef11864ebc9dc8f49276e3cf4031850701214ee61f788c3275e04b428f925701221e6474e80611ea24db41a58f08a76f0fbc46192d3275e51bc92b8c291d3a0c147a253b59cfa00c402c804d00ae4d0477d8e5b1d6e4ed4046c1f101aa)))) (q (q (ReplayFast.packedGroup 6 0x27dc555940726ed2aae555855714bf163c74949f78b1e398a265c4c1018a10fc10b8445043239d47958557144a292c76f822104b6097c75889f7157e080c25540ff9cee01ac07f81311dc10ace10d821d14ba297c01740ffa4f63c1473b80c500d6112c10d843f088a08741a78e97063e26ec4dc802f00960c4404b82e116c103162258445043a086415980ff16da3ce42658f47018a0d4408a859d1d2d031603582b3077e03fc062873f0996112c2228cada5ee022a265c0090eae01ac1df82b301fe031439c878f0896111426585dfa4f60d3a265c00900d60efc15980ff018a112c21f84cb0bbe0c42265c7570e1e382c3bd84cb2629177e10e821b0bbd2b6656c8e7496db1ebc0354ad98b1a39fa56bc66d0896199c22286610cd6087410c835126f5177e97585de9317163479945df8a7e177a265c4bf087e19846a8933c82bf3bf479489e71d710316336821b042e198410e8e7b1cb23d0c79d80331316143425c80630b5e2db41708ef9051e4bac2bf85411e5e32b456b8ad9018a00bc02a8eb502be21b4048415fa51a215c0af84ca96db39ec72c8f431e76262c2d780630a1a00cc048886d10f24eb44bfd27b1d3503fe15983bf00d642947a180ff0f3e3d2a07fc06b05660efc8528e5913163d0c73d821d043613044bf8291005e00c433682170cc203fc2bf8f2f0aae05bc77c80551d6a4e64596416f8a324eea07fc0090eae0efc8528e7b043a086c260897f052200bc159806b089610fc38c92eb06223be414582e10efa015c75a8e59131639ec01882170aa2135426e80ff1d362db459189b500ba02ac9d6815f02dd42964bf82b300124f3c85253d18f9e1f0a9e7c70f09821d5c99e874b0cda1984224866b28c626043fc857f0f861f3c3bc53c385223a02970c51d0a463cb2852c06b05661ebc3ce8f469b4b07ec78f498587d63b6a4bfc2b312fe395c72084c10cda086c330866b043a261414792eb005e15fc72980550aae3694722498580122614852875705661c3c336844b087e198418889f3266542964bf90a49d031c3c224866b0eae1bdc40988110f8525fe03582b31316261439e80090e1e1304336844b087e19844bf8e6d00c24f0c970857f232239cc048886d10d64a344718cb11cfe1d5c3be877906220a3c9e686f70f9e3a029e5c091266e32c29e1c97f0566148c73b497f930a51bc4bf53bf8f3e3cb29d5c06128e232c24bfc06b0566262c4c2873d00121c3c260866d089610fc33092e10afe25fc3ab877d0ef20c4414786f71aa31f3c419497f8066130410d821d27560a3c017805512fe0184048886d10d64a344718cb11e8e3ccc6a88eb892ff4eac10e821b09820a3c01780551e0a3c047528557277a21b4946897ea77b07c400053ab80664eac7828f011dd24eee1f7928918514eae0198061012221b443592cf11c632c477e83ef1e654b86970898493e71cf44c0498585660efc035844b043610fc10e8e7b1cb23d0c783812d130a3cbc97583111df20b845a5498580c204b401985570a320244436886b251a238c98c86cb127a0af44f98e9a85670efc4c2806b05661e747a548458e76211299dcf0b1e064cbe2ce8e8ca5930d449b65191806600e4739498580d646444c282b30896111496492f7a4f60d52964c2b300d64db45a692f726ed4b1633386610d86173a921c59d258e39528c8c2b3214b39743ce806a95b71e7472e4a93a4860af2159c0090eae2a4c56d82b29e9b00dc0198e6a95b71c3c3bd843f0cce11143308a739066203442042b380122a4c39383bf00d639ec72c8f2f006604b41598ef907de1c3446193af14e60b7c92b80611d364e8c7834a7389fe141c9298f3a8567396453982b30e4a1d0c3a2933b1e0e0244435927b1e350ace3ab8adb056601749d18e9a85671c6c04a85510e4e3cbc048886d251a4c643848f4d056625fc75a42b380aa0aca78dc8e3127a3a6a549c009077e112c21f831115261d5c38d8a73043a086c975828f04322b7478d854321470fac7714f1b8e82130494d88070ded2f1e031932f0fd12a4e5498add8cce11144204adb8896111410e82190f1e04341a74a9380121d5c21f844b06221c6c10e821b25d61984224866b0432204440685ff15260ac41e282bb04161ff43ff81d295271ce4147801b286929ce10e821b25d613fc9298a711caa140c7294a718a3a14447954a4781a22d82517c7991e6528863cc8f3e942f39cc393c7190e4d27ce18e936c93331eb43cc8f46931704ec0968e76930b04dc0968e68924f1e6472e48c580ae4e1a393c57101290efe3d5806a8597018c27642bb8436085c02a818c855b0efc0c940d58eae4cf2035c0091cde0ab478a806b1e1a0aec72780330a4e07ec06a886d275e4a349678965059612fc2608f0f1e22105e395930285970b2c78786ff279a1b3c98193b51e363bfc39287271e3a1c5c3db829125923c62165c21b043a4bac9d58eeb005e1c04148874f0e5a3bfa15dc2ad1e2a39bc004844b087e0b2c15d828f05220c447758eff007a1c04396892714e61d3c52e896112be03449468a1726323c442968f0e857701ac20b8f0d087e111476b84ab0575105e1568f15001213bc165c51b277e4f2a15dc1f9042e086415d82bfa6ba2c2215dc21b042e087404d802f142a26c413a8a7080d70ab478a8e6f0012086c10b821d00d6) (q (ReplayFast.packedGroup 6 0x20c268cc251d390ce6028866d042e198410e80ef036215f212bc58f1d3905be01f8e7d043a01442d586610cda086c08ad2eb019315f49ab40c78b1a3d4201fc0bf007e3a7448a80c7022a3c22063c0c9051e0ce472d812f007e3a742d5866d0cc202fc2c1821b042e087406392eb1e62155c53b8c63005e015436a8ee4818f00cc030809110d64c5c471886d051a19b433080bf0b06085c10c807d00f23cf476584b90e6e1fac27681a9034e334c62080c710ad032619c8e5b006604bc01f8e3d041e3bec0b78f490a4a095c78480610f2e02440b980c884af00fc74e80bf022b01ec0048337022905be01f8e9d017e05bc784825700f601aa0b7cefb02de3cc42688915867221ee2918e5a89a30ce472d8061006604bc01f8e9d0432024443588e3262e0234113c2190a563cf439b87eb09a213b415e83cd1d96182418e822682df0ce472d8033025e00fc74e851902de30a478b891b04ae21d4784884f80c2024219cc03f1d3a087410c923a807f16ac3368661017e160c055811d0672396c2c9858f1ea23cf43a18077109e4ae47988533007e155c7a49101122a21ec06b82dd042e3ca2427c077009a4b2429686e309c51b561108eb6867302fc36a833900d6020c61243398daa213c19c8a8b184b163c79e484f8b263d4236ac52324ae4cdc055811d00ba3c242c98f510daa3b2c01985ab0cda198405f8583088a112492b886d10d64ebc94681a312ca163c79e8743184a213c9d487351e92004440884011302354c2ab8f30984b16ac3368661017e160c1e982b707ba3c9c00888111e9244047988caf184a3bea657c6610cd60164390906724aa0ac41d986028dab3c2436a811d0b56199c330821902063b9436086bb168d1b5602e85931ea2163c79e8081209a1d0c95c801109fe1cd482d925683470a3443e88e3057a0ae408286d5034621425b6c7b32571045610e821900f604525b0c21704323584634825f19b12d165a3825b16612ce67898f4719623c1256dcf3f08373b3420d8f0a95b3077c9d54aad9e2a144c7884aab947a27aa545c083001928f62c98a158b1e3cfa4f5c66d0cce19843358e9725b2163474a48459d1a3c2c2c98f048aff040c66340b580d6004c2bf8e4300f6211421f844b13d60c5c72d8e4100fa395472680791c8e0c6c72582a11176238c05a87eb1ca20f744088e6093d7393c56d884500d615fc72183bf13d601e4723807b1c9a11142248e5108020f4c5a849eb8042008c39c8e80908b393c3d58e588aff01ac2bf8e550102391c72780831c9a0c7c22280f308960d3c422498b8e86501a422c3bf043239241218b388aff0efc0358e49108a01fc2bf8e4c908b13a4333866b0432391c31582430c2a2d122bfc0f300d60ad4222844b069e393c18f873700b64dd4467859d11f639742bf93fb1cc21d04a0387a71cb515fe2748e411c9e112c21f86670cd6143c2758e590e72501c18b8e5b05ca361421bc7fd0c51106e0f28615086d0efe1df806b083639bc09581191c9e01c4747441b826e04c40928e4100e2398a1dfc06b1dae39a408d812d1d1201c47244321877e146c19043bf9e56143c79743218a063cea159cefd0b3a3a2a07fc719009a14dc55640c58c2a2bca035c3bf018a03fc73d806b089610fc147801906223be417082b2818b0c8407f8e7b018a49ec74d80090896086c222821d04323b8c20d82211d6a01243d9802f280e28f41a7824304b625d476489eb03860fb220dc0ff1cf60314035844b043610fc10b821d142a00bc02583111df20b8462b432181fe39ec062806b064249ec225844506aa03fc7a5936d001a3a6c2ce8f3a86433d2c22584451e0e0d44190821b042e087462c8a65005e012477182211d6903fe07f80c50012199c222870f0a761d5439c884481ff03fc20d87450cce1114470897489971e6473f441b951601ac20d8f470f323d0a20dc0c501fe0a44964800904360874555871b00960ac43d9802f12ea130420d84cb0afe155c56c457f8982262a265c4c10cda19842bf8217043228945258abf04be132a555c06b018a03fc5458aab0cda198414892c90afe112c21f831116da32bc9df8f329317262c7954aab85ba39cc5b08aaa9ce7012c9a54cad9cf60b8477c4b6196da0b8488b4aab9cee0b8404b4aa9955639ca545c44b088a03fc39f8cac89973b8476f858d1dcd03fe93d80fe844719b433386610cd639d4170917881ff10fc22584cb062203fc062806b001211141a78b6104464ddc0ad89f705c228648ba88c325a62a2c8809352951704d44d992c894333a6c18f8f0693ef3ba418f8e8a844701ac5b0844508960d3c4fb843f09960c440628217214a1bac5458a1905c203447788aa904464c52852c0c5214a4b2610d821d097e013401750a581fe01ac5b08135089610fc26583110cda085c330857f1e512d86222844b069e03fc0358e6d1cc604a418f8b4c93ef03fc93d89f7089649ec3368b61087e132c18880ff018a01ac33092c90afe297c85282e1195d4b26222844b069e04d410d821d009a1ecc01786f113721e3c9bb50a58b1e3a2a794cb2116ae03445a54eb1889611149644b6d8f5a39ea5b0c43f0896132c18880090cda198425f86e10dde4cca555c2e11ddd132e07f80c500d60024336844b04361114330821d051e4bac025857f0f6600bc265927b069e) (ReplayFast.packedGroup 6 0x2ac18f81a283bf000492b81de92233c543d48f1290f715c408947eb8e861e3a3f4cf05063e3a5a3cbc41d084e073228cc44b088a01ec1aa82c687eb014428c42cd889611141fa8c0b05991b56222866710861cfc14893471d01166e2c78e4283bf39a40ef8e668b2f1d14a0345838386081a2bec2b322f1155e39d94368a331c6c18682ae8a0327ac51e859d1e8d13f675485eb1e1d0ea612e8269143d0ce62bb9356866f10844ba42ad842e08644ea8a3104ba294a12bc80f0c59093e4088840818b10fc330877f0efa1c5c41940c38436087437786f1005d00fe3a0878e801b0c0c8c440098a3200fc7a2800d1cb614c479e853b1e92030c79880091df61c3427f918f0a3200fc7a2800d1cb614c479e853b1e92030c79880091df61c3402284ff0436085c267887f0bc23adc0248193071e049a006c00d1e7a018c0618f3100123bec022851909fe031476581e501261464043800d0186150c79e8f3109fe21b4435928d262e50543f48256818b146400680c31e7a3cc40048efb0e1a011427f8e3d041e03141278bc71e120ffc7ab40c5818a3a7403c927a818b047c772400d81863cc40048efb008a146427f800d018a024c0fb8ee4818b031475b80091df600fc7a285190a5e3d2404380c31e621c3402284ff042e21b49d7928d259e2594a0a84cf05464ed47a985e1071e3d5c0c7904d018f203c10540c5807e3d1428c852f1e92030c79884ff02da003602d805d09f900260618f310a3213fc01f8f45018a004c0188051009601540048e5b1d6e031c79e852f1e9207c448282ad123621d42c3808f1e12017400683371d390ab6062804b1cb6004c0288e7d022e13f2063c0c50096396c03180551d6e014473e80310a3213fc0f882ad018e023a156c0c50a32012c27480c30a863cc402a8eb70bd6396c0f88063006213fc436928d07520ce47a940c5855a4a3c28c84ff018a3d2401f8f450a5e3cf429d8e5b00c60ab475b81f101863cc42f58339901a3ffc00842ad807e3d1428c80c51e9214ec72d852f1e7a030c798871509fe10fc2248f53282a244498b87e91eae0ab4158881107890ab628c803f1e8a14bc79e853b1cb613fc0618f311ea6505448d887500c600e44f393411e4d031614780c31e62146401f8f450436199c330866b043a0ab472d85311e7a0ce47a985ff0bd2140415d809903fa00bc76592f50189140601f8f450a320ab472d833901863cc42988f3d0e561bfc14784ff043610fc224821d04323adc021887f12224c5c4778ecb00e600bc37082b1078a080420e81c88673146401f8f45055a396c2988f3d0e56030c798928f0c223ada156c0c31e621bfc147851909fe086c10b821d00720ce479e84c1005e016c040816d1d963adc0f2809310da4a3426794150bc20ab47a943398186021c3a6851909d2150a165c31d0a0108960318039012221b4435859b0b2e4a3498b91950595030e01f8f4501860ce473e40c3807e3d1428c85371cb6089475b81f101863bec3908059043a086c97580330a523cf403185351e921cac27f8219012621ac9d788e3262e259416588ef129218247658f5300fe3c243f583cd24aa08340e6422581863bec02c803f1e8a146429b8e5b006614a479e80630a6a3d2427f821b042e089404993af12ca25247a985fd0559089602c803f1e8a146429b8e5b0436085c0ea81fb03160ecc79340c3807e3d1428c85371cb600cc2ab8eb700ae00fc7a285190a6e396c01985571d6e14d47a487010a523cf439584ff042e15f47a9894912c2030c4b492cf1d96075411282a28afb155c75b803f1e8a146429b8e5b0a6a3d2438085291e7a086c10b85fd031a07544b44557807e3d1428c85371cb614d47a487010a523cf40f889688a3300fc9628f448a03238c15e44d18066495c05581a3834621aa19cc0530ae64d5a064c44b087e085c10e80e901da014418940c782563b92046c047014100fe0638e9d184a032401f8e7d00a60234296807716d9095e7a9880d1ead023672d8523019212fc01f8e7d00a6095c0b78f091cb6031c74e805d0246023477d80371c7a083c048906504523d447a487431301095e06384d082df086c10e8291010600ba064c5ab0cc219b42be8f31018e3a740468efb007e39f4064935705ba011c72d81230a32017408ac70d008a4cd498940c7811a3bec01f8e7d0b5619b4330821d0432045478b80c905ba031c03e816f02163cc42be831d067e0cdc022870d26ae3d4478480470e62396c0308a932625031e08a8f170432031c113c33f0221031e0638f3c82df00fc73e8053022a3c5c10e821900fa042c3d9833f1ea226043cb8f48822b023401f8e7d0b56112c21f835b0626032633682170cc2087407680e700a615f2046c03f1cfa16ac336821b0cc20874028811506723cf404685571d95023619c8f3d04ae00fc73e8051042e08740468f170602039a046c0711cb6140410c813b02de0324046416f8002077c77240c982de3c2428080c900b621ac4719317044e1eb47a440c9807e39f402885ab0cda1984064455780f2095a19cc0811d9601f474e80771cb6016c280816f1e1200fc73e85ab0896111410c833906023c5c1a7831f199234d42788d3903ca06a44b8450190f6140403b85091e79140601f8e7d00a20a3c10d821d25d600bc2608f310a023cf20b7c16f00f6))) (q (ReplayFast.packedGroup 6 0x154406b8328851715044c2420f8012004c027820f05161544268928d01ae1eb4194420f80a2013c0298013017e19b433386610cd60b74268928d259e24848bc8eef041e04dc76844d189a2086c10c886d123e02440498121026e075476f872b09da182493d81cb1d0a076474344d1843a0864031806100ba3c0c9d08e948517085c076420f8dfe12dc10780630e560244435931709da134441188251c720a2c4ad42258012085c10e8f1100c60894142809110da4ebc94692cf12ca0b2c2be80ef276e4e0a2bec5510aee15ec78993091e1d0b2e00482dd061a24847754285842e0874165422580c6002410b821d0596002410b821d044a03a419c80e70aa215ec78982dd061a3c3c9848eeb123608ce4318920844b1cac71d80bf041e085c0298051276e3c3c775822501da0b7449088bb11864c5c96984ed2632152435185b10465089600485770b723c4a0b9c085001205cc1128f111e32018c2be8031050915f678c833915290a163958e3b017e0024107821700a601447878eeb0b1a3c4c2bb80ed05ba248445d88c3262e4b4c27685990b2a08ca112c0090cda199c330866b024204ec3cc92d91e8e077c19c4173810a05cc1428a21017e00241078217043a018c395809110da21ac94692cf262e13b43cc8e3f0afa134479982250af624842bfc2dd01dd134635186ff0f5a134498c457d9c7e1a8c05f820f00a601447998efd0dfe13343d684d18a924652265d357065315dc2bd8f2c850b00240188039006e1e64112c217043a3ccc1428efc82e705cc112879a859700c4165422580f649ea0b9c44b088a0d440b98f111e3216741128e8e859700e401b8f0f1dd60a162bd8229861a03ba112c2190221077e009927a82e705cc0308085017e083c3cc8e3f03be004c018805101223bf41148ad683bf002419c899882e729dc77f408580d6021403d81df02e62a2c77f417380d6021403d81df00120ca40b98225050a00cc2658e6e850b01ac02d83bf012221ac47191190f1201ac03d807915b50896035805b077e3c5473d8f071e9600cc9e541df865200240ef81738afa14440b98f3a83bf0214004875700d601e403d832900b60efc11281df1cea3c0c7628033012221ac471911927820c7401f8f4083bf0efc035805b0652021403d807900121d5c11281df0f5639ba0efc0090eae00cc048886b11c64c5c0ef8ebf22320c7401f8bc71d9d089679d8e7b1e0e3b240198737125a02447a7886b059600fa0d2c7ad1dfd02161948085034a3cea111c19515b906963d58f1082e7149479c84ff0a3e21ec7954085865201ac02d83bf010a144c0b9807f034a00cc048886b262e01ac03f81df0f563b020efc72b11dd069639585131cc6399c14281de82e71cac289806b00b600242258445069e05cc0198e6f1cc639b44a3859d119e39fc47d875709da00fc3098e8282e71114225834f00d6144c02d83bf001219b433386610cd6024443588e302e63a3c7468cb125b21d5c5e3803f1d4105ce289806b00b60efc048886b11c61114225834f001216740b98f190eae00fc5e38f1c82e70024333844522b64cec3ab803f1081035e37f9318810b01ac02d83bf1e2a39ec74d80330a22024443588e3010a3b2403f8f070e6e24f2042ce9b1cf601ac1df81730652021c0cb80850012004c288859d1e961d1402d871b0042008c06b82dd055d035e0048757015600cc21f8661012221b44358879262e035c49585511e9e06543bc4173865201ac02d83bf0012112c2228219267e3d342be809110da21ac9679317044612e4268831d069e0b0c1aa807f02e63c5477c8e7b1d363b2414582df05c202ac42b86cb198e0694276417389720efc035805b1e9a0244435887d262e4cfc39584ed02e63a2c7358ebd015604140d281a914d221420b9c3bf00d6016c048886b262e1cac27684b910fa21b414581731d1e39bc76080ab10ae069408241738e021cac004820f02e61eb471b8e63044a285c73b42239e763c4411189211de115f699f8aad0a223cec292851f1e723cac3938a2089a34cfc194821909a21e6c2be851104463a542bf8d228afb0efc19484d10cda199c330866b169a15f41df806b00b63d34048886d259e1e6c3c4836112423d2a3cdc79b1e21134619484d11e9a4cfc035805b077e00243ab872712222ab478a8f0f01221bfc436928d26321e3c2a886db012924461df8b4d267e0efc48a44d1877e086459a8b4d02063a3c74d87ad1d2d0ca61df806b08961114041807d069e134499f832912222d3448ac36116950ca6035808309a2111403e844b069e016c00980091316255c1948f071dd23bfc73689151e01255e29493c4865301ac02d83291e323d2c77e8e7f1e66245628f817286533d3499f806b00b60efc39888cf275e024448a83291a46255c554851f1959255e78a851f1e1d1cc63988cb1057a0ca474744d1888a01ac03e844b01060d3c040805b077e0024268898b147a255c78c8f0f1dfe3a3c78a8e6f0a3e0bd24abc98112ae3a7c3cc8e9a92af077c43588e31516251c4ab8f4a95173c1c53bc7991e1528f6294887a9303002427f887b0a4e25c628e8f2e922b3a6c28f8e9289a301ac1df891109a2149c2918f4289a301f4040808300b6245473d8ec91d363c1c50c84d0922b016c041808100fa1eb40d1ce971d8e39dc78281df0066) (q (ReplayFast.packedGroup 6 0x4a3496784cd262615442bf41739e2610fc33384450cc205cc2558ed70d821aec5b041739e26199c330866b02e607fc30084fd1dae1b0435d8af482e7086c33082190396231c9808ea909fa07c44fc40a5802601ac02980a51e1e1474009806b009e029475480511dd6014c7878085001205cc36a803b1e1905ce05281731e22004c01880850012035c77f8f13034a3c64832927b1d1d069639e8013034a01aa0b9c01300d6013c0528ea900a23bac0298f0f00620024042870f00c608cc78686d502e63c6475884de814b004c042844b088a029439f822309a20d540454233846607bc9d888c289a3004c035834984324d52166c27904da2eca145c261177d088e04280a50e7e004c03581a50011029611180a5002601ac00480850e1e05cc0098f031e163ac49974223814a004c0358053010a002415a806114e2088c7589377051621ac4718cb1057a1cdc79f428b802601ac02780310122024c0f8828a8597199c22288428447004c035870f02e71d5c39c81730eae006400d816d887e1984111410180c20ad4090809110d6238c6588a1516710296009806b010a002405280d700c21cf4028804f00a600c400c80130036002438792e102da04047518eb30276024408a886d10d60b7494688e3099a32c42a88e0b1d71040602992e100c251f4436886b251a238c658810100a200243868efd034b006400d870f087e19843ab822302e71de4071877a82db4b8403080091d5e3bbc79681f1027651f49d5834910d63ccc79a88e30eae1bdc3db8f370e6a24f493d8e92814b021400992c702da0294042873d002601ac028804f00a6006c0048667088a069409d81732786210a0d2c085002601ac02880a502da014c01881a503be07c4000886d10e24a3489182cb1e3e466477642cb802601ac029804f00a205cc33586610c020b2c77785eb087e199c2228661095a1afc24f86b91c350b2e1cc90e084671c344cd4225844a2c340b28b26844b05a40b38b0483bf19ac009873d0036002433381de834b0214009806b014a05b4004804f0e7a006c333866b034a3ab40efc2f727860b343169298834b004c0358051009e3a8c0298eaf0e1a3acc0188085001207ec000886d251a4b3c26693130aa20b74705801300d6013c3cf8eb882e73cb4759809700763c8a0b6c0a5010a004c0358051009e014c01880091e023a94774870d01ae3c1409d81a52779035e39e852f0a2d0296009946f010b029429380a5010a002427f890112e1029604280a51e2a035c7978039044a3c1c0b68f3b02e60b2c39b80610122077c78d886a82e702941128f0700c2021478a800902e60fd477c416d814a08947838061010a3c5406b8f2f0072002410b821d0466004c03e816d02e63a6c0488ef910da21ac186928d11c603bc9ba83438aa24992119c4c1014a021410d821d04663be41478051005d08ce0428225014a3c1c78a806101ae3cbc01c84d1012221b4946870d02e6013c43f8eb4844b02940428f1501ae3cbc10c8233098205bc041804f00a23ad477c870d09a20d0c1128f2500be3b249c581d5000221b4946810089a304844bf4225814a021478a80d71e5e08cc260816f00a23be4386804f044a3ad2119c0d7010e002410b821d04323cec1198ef9061a014407785770a82428a119c06301ae3cbc0b9804f1d6a08cc165c1371dc508ce3868063044b00e404881a590da4a3443f417381ae3cbc38680390012085c10e816d0122045443682dd251a492c077416d82760ce47a140d78012014c062c57b26ad029604280870012085c10e80d7034a03140188039006e0ca40b980ef014a0c3400340c5834a035c04280c502da0894268816d00120ca4260816f2746014c02780511d263c3c7578eef00ba048404881f110da0d2496782331e69089604280d7018a1304112816f00a628bc7874225810a035c0d280c502da002411280a51e8e1e6478942259e1e3c0411280611e1e3a4c09082cb0121029638c80a485973c3c9bb82ca82db0024194801326ad03160d280d7010a0024062816d0026016c03e83391e2615f4782416d818a035c268816c8afb3a5c090934d128d1346004820f889611142ef898a82db03140d28085041e3bfc78980610996013c0b68ea889970ce4004420f844a4ddc107805d0596048404842cb90d6238c88c8a8a844b03cc107c799041d03160d280d7010a0314112808324f63a3c08f8ed6844b0b2c041812104490b2e260816f00a2013c04193a305160b2c78984a782423a5a165c009042e15dc07682dd059601740b642cb894e3a2a145cea902423a12062c08501ae13040b78051009e020c0d2800905163aa47518eb30f3215dc75c875727463a1402e811505ba0312145d3bd10da4a34482423392421c5c16e8094844b49ec10787991d1d083e33686670cc219ac93d92d8834b1eb40d2808500a616ac04382191dae151c1f541a5810a083c112828b01ae13040b7823303490a2e0048217043a04ec07382cb251215f20d2c1a5012108ce004886d251a1eb42be41a580c20692112d3570109083e04280090f5a0a120b9c3f51ddd035e0428087001208640b9822501ae00c401c8037041e16ac119857b051508ce10b821d01de0c3477785451201083e265800881af021c0048217043a083c3d680e90672039c06b82dd061a246c119800681af) (ReplayFast.packedGroup 6 0x4160358071088a01d4225834f26ee0412061c2230012199c335833903c6240411487b300ee01d403880730c56000c0d283210e72030a0d2c21d042e039c16e93570aa205cc0d24229844608a405041738e1a05ca114c22326ae002410e821701ce1dbc19c807700ea01c498580c28447004c023806a83c7085c10e830d01cd069616f8f2a83331eb47964173808a05ca0b6ceeb1e1e01140d2415f9cb2001c3d58e4e82531fa478941158e6e01bc471839c820b0efc5a640c3818619b433386610cd63d1c79f858f25b1030e225844506a2030a080cf2d02523a4a062c09702523a2a052c0450e1a4c4a048cf111e3201c426f4085843608745318a65005d001e00480a5000e02440428a7104464e9a061c21902222aac4f5859d1e7102ae19c83be8123001c27f80c5014a0214004844b0cce111433584c10e7a05bc048806b010201f41a781a326ee02ac9cf88450c5a030c2918f4681871114225834f077e1124408840116e6030c2c98ec707a63c8a061ce8707a63a42055c4c1014a05bc0048085000e088c055851d1e0102ae04280c5000e1304052816f01220efc035808100fa0024222844b069e068c11181010e7a13fc333866b01562044316939e815714747998da52755024605280c50012024409d812106723a5c03e927a8123001c27f800912020214048830525c1024600484c1014a05bc042844b088a0d3c0d180a5000e13fc0048901010a02ac2e880908157002401c81011e5a3a4c2c98f328123001c27f800912021304052816f018a14747808edb1e662b647614007818a029400480850896086c222821d0186040400384c102de14bc182834f13164ddc552802f00b6020419c844508960d3c9bb8aa3154e0efc048886d10d6238c43e879d0cda199c330866b1cfe3c2c96c83271d99001e0048085014a030c0808223000e03143878f2b099601ac1df80230042016c048886d10d64a3447180ab00f63c0c6588f3f0eae1ce43c7816d063a1de41a182bc8157199c00386610cda19ac0048085014a030c1118f2b099639d40628101077e01ac02d809110da4b3c1f7917910e2448c435887d11c612dc387844b088a3a540f180ab1e7e0d5439883231e06041439f82b100fe1464530838f1d8a0f3420e88571e42066420a40c3818a001c06187af1e71030e114927b098202940b780c300c2017474640c3888a1304052816f08960d3c062821d043608a4017828f0186057c042800926461cf43c781148453057c042800926461304052816f018a112c222805b00fa0d3c0d183f50229068e39e9406822b0b1c08a879f1e5a2ce401c934c822b085c10e8efd1e6600dc08a809105ba21b4077928d0a95057e05280c5000e01ac1df815f00b6008c79c816f010201f40d1415f8f5e0312003c0c5014a021410d8217000e00cc01a815f077e3d3473289e71ce207ec0008871224608a40c9838f21c108a6042815f000e00cc01a8e65077e3d344f38e7103f6000443892bf001202940808e770bc21ae4326415f801202140528007020200dc01c80c50e1e057c04b8eef027615ec27385e11da207dc35d800126a221c20afc009010a02940038101007213a40438217043a086418680ef0af60a1476d4101806e00e410b821d0446464477785770451001e052800902be0ce4003815f09d203140808501043201ec9aa42858a7e0faa080c44b088a08641a8811109d227ac55581011e09001e0af80c50012021438787570e720a143bc877b0aee0b741868007001215ec2bb87390eae018c3c7831d05660d2c163811505bf297c79642c78276129a159c0090af615dc2a88063056604ec782832905ce499c26642b380c6024408a886b1e02238c173400780c6021c003813b012221ac471858f0f1e3a2c18e834b05ce3ba2142c00902be029410b821d01d21ddc073416d8eae05b20afc009010a02940af81e380d60084387873900461d5c37b84490cd6078c3e187d30f9e0ac499f877a83c700843878739004650da0afc063077e0244438912310d6238c436806b097203140528009010a1c3c336844b0cce1114330866b05ea0d54142873f00fe106c36586d70e5e39fc96c8ecd05be02ac159885705620524163838f02be0f340f184148837018c048886b262e13b420d86151d99106e2ce86151d0d0bd603183bf012221ac98b88e300d601ec03c82f509da106c65886151d7d106e035807b00f2106a17ac72f0e6e3c2a142c4e926764ddc17342338042008c38787570e721bdc33384450ca1031600480c5046506960048217043a03a4073855105ba0c34775870d02e74c649449312818b0a147898009014a05cc78881a5010a1c3c043853f097e031403583bf1cde0084019858d178e3c642ab8f1c818b002405280c4850b002405281731e22069404282231e1e0ce401c8f1100c60efc3e48090846702940b98f11034a13ba111c5352789069627f85070a1a4f1a0b9c0a5001205cc291851d1e26255c787417382e601f47478445098202940b7844b069e3bfc03080850e7a00241118e6f05ea0692111c17301023b040f28445098202940b7844b00fa0d3c77f8061010a1cf40048285012621ac4718731034b501c78c4173898202940b78eff00c20214004821b042e0874035802f050a4c8c1478f0f1dd61c3428e84cb02e63b040f2809310da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x243e223843d07852406083802e91ff15142b8854291f7095492e81ce91df306c702819f19fd0e1e1c387c2919f0e1c3e990cc889311ac24a887f02be112414783c282d71ff40b548c7870a00ba44dc0fb19b121fe235925124d60e1c37b487d8f0e120c886454186be0b3c22f86810ed2033c2a088d911fe166a43cc8f50b35139634b823e87d706142ab41898d2e11b40c483eb244a0eb4272817b005d21de1b48d2e80f70d4403d835490e7014c2a34555a4d61554226486f88fa11e467f486386c60da46c3485988f62162428c42710a1164e23e859280f701ec4ba411da5fe3fc4895811d2085216623c8dc690af04bc7f848518c321fa2422ccbf02e638b2401cd3b0f0e33623f4c1110fd1194623586508fd3410c3e4c0fd01f633b23dbcd7302e631a23d9c255247e01e408747af9a7635cc6be854901fa16c43d6c6a30b491e7e91c84a485e711ac1d282f28f37014c27346198d66125c1d78255247e1ff403c86188f3300940e7473186c634ea397c8491ac11c9e3de86f68daf15dc2e646d582be1e3441f46cb8b7238542e680cd22560c1c7fa40af8a8e02bc29e46bb85a611ac001925906211a4e07d86a7049119b61d7803f01e1194618983a50899177e3b2912e8b3b1e3437b459b8b62158a2a0c7690a81166616b83308b2f1a94124459581e648fa2c9c0fb0491163e3c280f08b1b03f4197458988da06222c3c1a90d4a091a2bfc1850c0915f634292e68aaf134c302454b8ff2200c37b4541819e0bba299c8db120d146623692248a1b11742c442ab808a0aaa093c70d024d0fc628d83f08a03146c9a244e5802a139201dc263007513f6139932089df0a0498644df88e62e62268c45910e50fa62938586853b010414e421582a60fa20a6c2150299133622e8326846b11bc11a41e388c2078a05ac0770169132e02284cc85cf01bc17344a788d2418a24dc51d2829114e3a1922087db01cc1f6441b88be40da0c4c69303110fbe244900087d7085c48c43ad8432243a1cec4670301030e1d680c281571c7405541b180b206c21a4c46924450d0e29c92aa8673122c94392f310810ca624492ec864f1a0c99843238d5a1b0a190c11312020c4218fc67d02ca1184116430f8d564e3a182c45306d2129217ac67f25cd05ce341817285bf092424d8142858f1a940cf8246857b0db44ae42b38cb6198c142c7df1c1908d63ec8830846711a4114c48917a1088e1a883550166267a107c46b10de0f0a0f1c685045d077e65080cd1c1106962e0814083471ff440c41998eee44720b9c0cd045d05be3e986f682db1a9c420883d08ee1e14492824882bf1feca1a4129892e0942082c549059e226a080c56b0af219ba06bc4950221031601b870112d1030e0a887ba816b14c404640ab80ae0c3a048c539284d01ae039814f03fa073a01dc25b04ce2cc2003c7fd1111000e004844b088a001c001806b1c86024472b80ab0186395439e803b069e164ca038e5c8077001c00180911cae02ac05a8009018639549918e530a2a13040b783f5009e392c722803b03be3942061c003000e024472b806b0b3502ae003800302bd0246003800302be0024035844b088a02ac1aa87570122001c00180b50aee19b410d86670cd61c3c1fa8877258e382c3bc8e4b1ca6395416e80450a0621642f085e90bd6397c72287d9046902ae048806b000e000c00480ab01861cfca038e4324863972061c0070006393c72c89270156165c00440ab8122001c001806b1c86393c0048e4d063e019c0558e5505ce233c47d80c31cb2143c2ce93fb1cba521c73040c3800e000c004809100d6390c0558e550b3a056c72e40ab9c9e083c72e879901ae3962048c007000602d4004857700d6393c2258217088a0874011801300b603bc16e830d1c96024427f89011ca6140c28d80a51caa396445d816f11c639341a78cb103463972048c003000e00240098e49004601ac7218e4f0896111410c8091015639540b78081069e391c1218cc88157001c001806b1c86112c33384450cd6086427480ab069e01fc723862b0c2a090c66b40ab8012001c0018e4f00d6390c048805b015601fc726859d05ce3974467875711f600fc9fd8e60815713a4333866b0432391c3158615048633aa048c31d06460c7c72e85971c9901ae0038003016a002403580130672001c001806b00fa395403c8e470c2a199c335862b0cc2395c35f86b91af901ae0038003069202d2001c2230012086c10b821d012213fc001806b06724d5c07381e30aa215ec16e816d01860a44017927b015626c2061c00300d608649aa800300d6088c00481e3012213fc9ab857b02da087410b80e705ba154419c844b043611141a780ab018627dc4dc89bb005d030e04884ff0012088c001806b0672078c9ab85510af6087410b80e705ba05b40d281730a66066479740ab820205cc0624003812213fc11180090cce19ac03b8075013201c4039862b01860efc055935703c615ec0d2800281871114225834f04322d345848b3516b6067c0948ec0812300242258667088a19ac061806b077e01dc03a807100e60d3c3158091169a08a478a8f111d82041430a8b9e8453030c03583bf088a01d42258071069e2d340488077001228640828b5482533afc18f8e86820b0c8407f852102510246061806b001208cc08280770121) (ReplayFast.packedGroup 6 0x24664248d2091e74dac009937c91530c6c3978e22906f032c1678367106d071e35881c704b121fe2dc895c90fb1e2443e486f890622b446d8249065e1a6c5b6484588ba0bd4422432b8f92298a15acb73056a0caa428d113012520de2be88a711ae2542385c95705d51b566ee8c871b0e266434284610eca1b2e4558c0a8d7702b41bb84b2870736cc0658cc48607084445442fd914e235c17642bb9a760d7c69742a58b6203f40a040ad99422f1c05682a507060aec3bb830706f62a4c17e83a7092a494217ecbc719420a94056838305760dec3bb830715260c0c3ec876d0ee611ac1e4829508820bf451986d510fd0bf65e380ad19420a941c182bb0eee0c0c21387d908d60f241c28d6108aa1aec48488870fc60bf235dcbc719420a94056838305760dec3bb8307152623cc1ad840b084e35842528aab10dd0e0e2359241076e0e0a255c23b02890bf622a86cb0cfe2112152c2fd015a32845e384ab061a1f6489987770ee61d84413846b071e125435d87e3054912ae17e82d3015a2f1c2358313076a20c2186c36f1ac10bf66508731015a107442842a585ba0bf41868cad2206449c3858045054a23044b985e90f99123e4a782f9808e2bf215dc235178d02b65e38ca105f2123c25582bb178e1f640568a708d971154422822d02e6059461943838d3249e4183883685770aec56b8d6085771f64169846b070612341e182bb06064a4a255c2f9178e1f640568ca1252e0c6c654835b08d61b2c418448f85f232841bd43db86020f0217ccbc708d60be41ed88f30cc2000c3b087d9106d0f6e2478ca107b63582247cca1063635821edcad712310be66508bc708d61cc424784ab224a3b5c18d8a83195e49ac1c187d9089a279c1ed83c3078a29dc2a582a705f24a4c202927925f929de235844d05f60f0a48bc3af01e21acc3a08a76891f32843988bc7088211148928caf091e1f843f1846b0fb208d497183c3078a1db414782a7031a4bf4016801f0a96205c48b8406891f32843989125195e123c18d8dd11a1203e44c24caf9ac20c6c56b47318e623582650c425194132b6273906700a60c4256ec46b054e2b725aac46b054e2d523f0c46b0fc21dcc4184ca189662f1c23584af088211ac3ec823506060f0a61dc66501b202f2614c46102e52f1e5528bc709163582612c4612469245624089150d252f1e5e38c1b954a358248ac8b3110a03ec48a4bc7884a181c5528bc71ac1302e4c9882a978f10945e34bdb84aa01e491f4bc7954a2f1c255c46b095635825e3cbc7154a10946b04733a74a1cca5e3c37b08d612ba5cfc8d111412e66a039362913f01c444f4b7387061ffc2014b6d8f0a210a5b0c073039d2d56023831096730d541a78745166301d44ba4afd803a03a23a7c4ff0e9d2a9e24a8aa695ef1ffc1d74af5832e04a2574c49324a12b7606f831095b706741f14ad9832e095256bcbf10822355a555c4950d660eb412a923f039e0cfc0b54aa98822381a4cdc0f126ca1e14079832e92b711bc42a4955837a081a43cc7df030a0f1a0b7c99b02de0f1a224c879114d0c6e18d8aa508de1f6421382351066196c34a92a512aa1f6423788330d2a196c95285cd092a21043fe878b0f1a19c432e823525c61f8c213895b0ee62aa42248aab15ee2bf4574821108aa16e42e980cd02e615243518e7922fd267e2dc899e955b1e348184aa78f1a1e2c43f4a698ffe4e44419431b863605fc9208aa48b1b1d84177431b954a11bc3ec8427046a20cc34a858d06f20c6c4aace0b103d0c6e43184270fb211bc11a88330cb61a544aa8183108644c422083c30f2a0c6c8964955878e0f1438d844112aa1df22c6caa50fb211bc41986950ce2198432d865d046a109c4ad87730eda0dbc553815914d22aa42c68aab946628c40af883d102e0e1c39c86f68b1b115411688a1115a1632554c30d01d20f0c01380290882057c4204a6982b203c41d7849726ca1d043fa926b01e61bdc5198ae908aa29a41164aa7846a1db43b987d908de20cc32d83c7078a0a3c22088411506057a552c8491b012a562dc8a94954717047184a958d2603ec4514a939cd231a40668d729517506c0b945978b2e34ea53bd25b03291d263a4835094e317342dc913a94d31704532c0cd244d267e4cf814094c716e40a0459381f63f5a2c6c1110f92164c0668fd68a6736cc2c685330609298622a81728b1b37742c68db294bf19743154a3d892e1acc4a34a2fa8c618ba278c1c109e218ba0bac907115a1a4a0b8c175000a05c2510c47d0d25286632e86690b09285e14b83c6942b0a5446349f78b7244aa4f5c4410781279e16b844c87b711ac15487dd078506e60dc83da937701c405044e581ca13924dccc5301f2321a4d8c497133f03cc9b2499b85521f741e348a3914622ca4cccd870afa321a4c2c1112085165e66c85971af926061069053040d25fe241824892e3086c1c2925092030424480495b854e060c1e3459781f2120c2cb495791ae229a4a3ccb3127b48fc05987b2811701fc04541878d66491a0bdc17b030e00ba2c9cd150d4e164a496c8a7019a21e22c9c5931a2924ae4ba8358924f11ec23e8cec923f1e24676491b8db650122c6c2cf0b190aee1e283c30576113248cc36f224918661d787ff0c31112e223843d0896155248ac5b90285244661d81a917b5)) (q (ReplayFast.packedGroup 6 0xe4217ec5cd1fe90bd607d8d0885df03c419f9372838f31a40e382fd19b2032c22e835505de10c407d85b9057a0504338888323f623542c642ef838e0d543278cd8838f0bf403281c7019611746b987b70d061d9c224422b82ba05320e3c48708d245740568d4b08d21a5441980cb08ba071c17a822b02c608cc3eb8c36838f11a434a8833223a1d84065845d114e229444288d711ce0bbc21a87c5090e08cc3eb8bf11af216e40b1863702820e846be80f3081e071c6ab406585fa01946c3832f19c203e41b3839318f60e0c1bc8984872702b46c88c7b08b214cc6d581730b82489a1c1c469015a364434a88330f0e22bc4438cc50fae36ba181c469106501961818065065e33b46e8847d190e032c1c18a9487231dc43ea882e86070194197838306f20c0c4dc898486571a5488e88330ed61dc44ac430387063b6476a82cf015a032c7f888f3208603e467b8d09124e0e54484830506060e4a032c32f06da0e44065845d05fa11a419780ad00ca33dc6dd80f9059e122c437885f11a640fa032c065065e032c22e82fd08d2194c218891305de2364433832a8ca733b4327c0cb1529019619787c901960194241891f0b72193a032c7c9059e194c03288af0f0a247c943869b04910cbe1978d2e8b1f10ec20244578fae20ba032c2cf0ca60192197c951070602b422b8c95190e32a4167847b11ba0c14483937311b603cc2c7832e91bb103457b8c9c88af02b46a584571a75194e0658887072a194c973445792a20e0c22b43938196117410892e70456194c1c9445788ae11ec23f8af71bf9115e0788785059e032c22b92e70ca60e5446e89b1065d115e16784971142236c4cd439387320e4c4a282ea8607115c181495185fa11a42448a32864f40fc4ab832692271d843b3911d1bb1217e3b08767223a37ba1cac45d0422221c46a885f04560e54175487f80de3bdc173439198a6321c4dc837e868b12143ff910a81730d1405c43039142229c41c88d7086a0e4417542fd815a31a46c08d2f1a961a1422c92e7110e242417e840b0606336443f88771ac211f4252487f86060bf46c08d2f19b231a434292e7114222b41ba841f1aad0c0e6978d8118d21a149b980f306aa21fa17ecd8118d21a1469792e7114222b417e8cd9060628846b0430385fa33646c08d2f09660d6c634868525ce229c46b88a1115a032c68a42fd815a352c17e88771ac20df4892840d0826355c0c38bf085fb360463486851a5e4b9c4558993114e235c45088d1019602b46a5845909660d6c1818af712a21d946ab8431086a20ac17e839b12250c0e57b83029a2b25442188692900722b44014af58e2a0c52489c3af01e21f9c19f8af507c5242e4858912932b05a44ca4cff8fb61f442ce490b92161292663c7db103d331622c867f02d208b265fc0490315161e240858699731fec3aa42fd81960bf42be440980b21022616c1a90d4a0f8c61682469963239c4584303815a352c6978d3b1b02355c6348381059e117c2be847f10420c0a657d281074132b600b801f013932863ed86f68d971a1423086cb03c507be013801901d102b60f78ca124f202b44ad86950a6617342dc8ff4994307bc38581ef015a29dc0764c3f890e1f3623790c88f971f3436687ca8b3b1e2c2ce4c339f5a1ea47d74c0b802606325e3c01d002603aa327c64f028105d60ba84a483df07bc6c044cb89fe132a0f7cc1b084a07ba5b6c8491bf907be39781ef08c6459257ec479094921de43b8d6095af06840ce8d1c8c9f22044ae89330c9d2aae269929e95531c5c3bd435185260a441a84a9381f616e44518374942f0aec03f834e86eb12043494051809e01441e3435586da34ba15dc355069e1d144ba41ef815a0aec50b81ef06f20dd493c8ff10a6629de34a895a94e3122c519c3770961285e0f78c1a93331a3c974437583de02b41ba80ad05761fa4359849712792386009810e8a6714cc63d80cd1b550b6e00a809c817302e416d41ef884a07ba431c699042e40b448b875701e11aee34a911d0ed6245a299c0cb26b50c6e2ee866e83df07bc38580ad0d760e0c1bc87e915ee218c47086bb063602b41c183790fd203c43c2853291c32124431485989222382299c859187e2aa429943c587821c7c1e248638d7635821c1c86307063742385c7d925c50dfe167887c852f1a043b1882a83df02b40f7829708de0dfc3858c8718f60d7c419869501da32e4067884487070d8c1af8da086ff0e0c385829708de07bc05687e3106220cc3b0869501da0dfc6d08dab10c60334422c3791fe11c2e056829708de122c1bb84ac8dab03b47fc4383815a361c065829708de07bc3f188311066376c3b086710d2a0bd42248dd886ff1174065835f059e211415ac95705dd0a5e14b8cc5106e2124654429783de02b410886d509320c6c22a8863142e11ec5198db3070630fc167870b11b60de476c9125107210441bf8e07052e10e44cc82b49467212436a4a179092377236ac0ad106e1b52454c07903911c2e22e88a111a608ac45482ea852f11741e183c5052e0564385822a9153056450b483788c6418a36ace231ba220dc6d041ef8fb21aec0f78ca9109233120f7c7d90d761f1405688a906f21b541b391251332410c51980cb1fe24df40278047212a3e2c0f79120946736844248db2933303cc07c93731a12) (q (ReplayFast.packedGroup 6 0x55a3f4c6770cf219d465d47d19482098450d42cd84da09e4506428b859a0a2c1668bd304e6312a166c27f05990a2e133828a8f371c643cd47af8242046c7ad4799819e032c626477d809626ea277c6b509de447c5948273162104d609a8ff5025a3e4a09ac13502763d6a398d12b10ae3e2a35dd2df25ca09e41368b1e86d30334639436386c60da22cbc8ad258515be236821724d6231c22643699a6615bc692436386c60da22b7c35f16a50f7e35a936107be099c13f8b3c87bf2c1c1368b1086d30f7c5a6436386d20d8c691454b9f4e07c48554457803a1e62203c76908be15ba1efc35d16950f6e662941b0b0d0c9e00f80130325035e241821301ad0c9635281a904950c363e88ca0860b125c35d43018d22115a17ac0d10ece0c9a179c21912220962161d2e31c5240b2122c7170ef905be452800e81af22b44688839048a0c941ef406585e60ccc16180ad26c2109c20382c305e60ccc056936100ca40cc2e685b9252e0c340b791bd09420c1417a835701ae41b20b7c2c305e60ccc056936100ca11b4926865b02fe32cc485837b06fa0f6c18092a5052a1e2c3c6816e880f0b0c032846d05e60ccc056936107f7493432d885885870bcc161849506660fec1bd830d0fd10fee179833310ed0b0e19982f310ee0b0a182c80312320fec68482f5035241b44ab90ea82eb11f40ba42c385860ccc18682f300ca358466c8d4b08a211f418287311aad0c166b08a83042e11c493581bb060a165c42488b31b02219481684050a9621843c287ae860b3584541926b05a61134424938d07163604489859c8587019416184750666306a161c333060a0bcc43b41bf837e0b0c20348779ac209a466c430580ca0ccc1be830d10ee1a5c11e80bf06660bcc182433380ca119c24590c90916019423384b100ca085c179846709162614199896f08520d5c0e688ed1162226c81a43338222089c199932926ce20fa4c2c41f12dd23be3878717102d23b647688ee833312040cc4115822a21aa4b7c06508ce418a48cc269123124460a9844c921729541348ace91db2b5c48842f380ca218c179800f1835218e24b821708ea49ac43142f385e6245a11bc0df02fa08da42fc49715ee0d5c0e747bf8eb21efa1fdce1f109238d20a9c3fb02a511e623c885e85e70ebc0788741092e1acc032821708ce4dbc9b98bdb05de229447682f3173122961d7846726de125c359825507ee2f6c9b980f1042e054c22680b927e208dc1ab92b080cb0194452890a92b34c3c7b281311f59234e51882751599229603288d30916119425784291149255e03c932703a50b6e03882db021925467f88f8b022e410a470c01511c1251600a80130219249e6568b60923f012c04e410b804a007c0854727a4b61c9c337491785de0dea489c7730faa20c2486c46520c5234e469890b00c91aee10c926b0d750e0e3b5838282a7054c3df490b9ac209d463447bf8f7e0e32475c2ef12a5234e03288d311d623b44a948f38702120461648ed85de0dda475c8a500c919fe1ca81408bdf116433f85ee91bb0ddc00748d98d2217fa1edc17f07b632ca469cc6904ba3362458cbf104c63362452cbf104de31a2272c47109c912ae06684ab02e521fe26f800e8fef03e416f47b7a5660e4a141c28320c220c2327c8050395176e1c083908b4f11441d044c9860e0de21f0c7f70bb618a20d3c4c923d1066645888ed0331003e233800e83330e042078ada8287116c4154141a4824c440c840658c9e35840a08cd908fa31a422a80650d2622bc44387b7080a2a920a0c1990b72193c1868d6118d2115453e80ad1a962a0424a831d01e20ebc57b83570f0a1f9c6ab8d7d08f20e0420686a310be12940cb81a7120e2434094893311a2221407985a707c2050c0a08033018221fa43bc5cd13ed219e54586928f3f11cc6a847318d261cbe206879e88f711cc226419990ce193c6b08d3b08f631a40568d4b08b21cc4032872f1b0211cc0cc87b71142221c45689090b2e12940dd840d1aad1cbe327872e90cf0ebc3f386b3092e193c6b08d3b08f631a40568d4b08b21cc457b8d5715b2217e206890a90171e54896480396da381a3e4c3110eae1c6c3bc439188b20e4466247c181f23a223ddc0270042042a2a5c76d0ee6152a329c497043249ac32988348ee31eec3acc025003e043a327c0650fe6019423280ad0c9e06643ac8c691a9635cc22c8683019a08bc40188a08eb3193c03280ad0eb21a446bc8c691a9634ec66288a111a22bdc6ab847f07020ebc3f3848b06ae08cc6be8bf103420f8e20783e28eb31194245821924d647ec329c76d122d193e3298c691b021a140328465015a352c2458357095e165c21488af0c9e2fc234dc4651129194e69d8af71aae11fc0568d4b1aae31a46c0868500ca119424586b304aa065c1c083af0fce12bc205842907c62fc4475864f910e13422d2c47f0eb1163622c8cc525022652299c7c10bba0e3221ac6010c061f6c27142ab8bd60aaa218c025002e03a20d2c367034910162398198872b1a4440543938a9216c42d2439182d232ba1c4c389080901960328d2e838f12e443f4065838e31a40658065060b33646b0847d10ee2a52032cc690196071c6b08877015a352c032849315ee355c23c840d060a2434442899e87070cbc0af43558a221cdc4b7432f8d2a) (ReplayFast.packedGroup 6 0x1d4c36f86f9101a1e4c033808d105206ac1be89131ac6128488341ab901a1be436f87530e2a1c4c075800700d20be41ec8a550f26019c046839b06fa0be440688110df21d4c38a871301d62954003806907b21b7c3c98067011a20a44898d631a9a213448783b8811b46049008f352416497c053837b06fa46bc0ea831d067e0cf416e806f05ce41ec46488cd259e4e6c14f82a126260a741c7901f000a43049f881fd049a452487c83cd048606aa033c7930a060cec8c5921b24be029c1bd837d236a075418e833f05ba42040528067117622fc47188b905720f4c87e807303fa02348a790c5204a1af4250811904420a2219dc5e910520df44898d7b1ac62d7c4ca884d00c90be6034800714aa03ac389870f0e2a1d4c37c8811101a1cec17c91eb22fa481c1cd85c323fe029c1bd837d03aa0c7416e829f11762304471912305ce105446a83cd16610be6034800714aa03ac38787151022203428183d923e6461c90b839b12da211c424837b06fa35846a082d305f101a6003880d10221be43a987150e1e1c4c0758a550f9623c496785c300d21e9c54585c9239a4584414839b067501a6463850323e6461c0349216918f47ac8e4917d240e127c1cd829f06da2d4a3e5ca5501d61c4c3878715102220341ec87cb118e47ac8e4917d240e127c1cd841903f2451a463c50323e6461c90b91d5093e0e6c20c863d0ffa357a3e5c3d9000e2954389870f0e2a1d4c37c8811101a1e9c54585c922c24734414839b0f960cee8b082a1053e402416e833a8b93140c8b191d9105225b21ecc73b000e1d4c30e43b985f2360219dc39f014e40b496e8d4c80d3011419d400794aa03ac389870f0e2a1d4c37c8811101a1cec03483d90772140c4b985c912da001c46345c9800e17224b9c0071f9925b602285e90736267c19d43b98e76203440886f90ea61c5438980eb14aa1c3c03483b907b23edc7cd8fc50f4e0e6c7d4896d0f9723044b987cb0c6a1ff46a482351afd25b653e829e87b3144428e896d15020f6400391e687b307ec1ec4a81800e48024b6c00722ed0f6601b839b054623048918419000e12848a043b992da144428e91ff23d645f490383d903f600dc87b83b9079a0f4ca3191ac92db3eec7e98fa11f8617a41cd80450f964d0c1514069950201a47dd8fc31092140c7e587ff07b2353ca318f8907a63e92034c51d131245f490381fb109200dc4b6806895032a04288851d105248043fe939e950320a47e287fd0a0622247e645c38ffa0eea2ddc82923f22a048fa41a794aa03ac389870f1022069c70b85bb0b022e7402385c3171a47a428191ee8b7703ac52a87130ea620342dd8e1d132a173a2ddc6350ffa38820d3ca5501d61c4c3a98811101a15442e585bb034e47a470e85030c0a47bc0248b8c952b0e6c7da4a8b99fa46e45458503150246ea545d1c10f4a46f20d3c5bb034d0be63a980a70e1e1c54408880d078e11ac96e8183063202844cd82f8950701945d84a8180ee4b1a53ec2dd06f9295607587531ab229543878753101a35b4417868b109a35aa52ac0eb0ea621246ac4a338d121b9a510c6890d8525b64b6839b105245f24c4d1ed12db20a48f548d5a35a140c8d948c79f6e140c7dc46d3a43237a22e4cf9b0a063e72227d36f096611941bb439f918e0232176c68f0bfd03ae389870f0e2a1d4c408880d0e9a2884075899b05d90cce00f8c0a85db2884423833316b903ae07582ed0ec6211c6b585bb0ffa35f42e4888909d6483a176c8471ae503ae519899514aa03ac6b786350ffa35c2075c0eb0d8e16ac4ca895306b61a0424585651eaa1ff42578785089e11943698d4718ca34ac3b180d10f6225b444388d5131208c4176839f052d1b4e31a8d4918ce34b43b186d294ab35946b3848b245a3d542578d4318c211943188d26946728cc4ca8d6714aa1ff46b44a558c6e2fa2519c99514662fb431e87fd1aed28ce32086350ffa2fba510c80d0e1e25fc38987531ada28cc51040eb81d6108a519c97f13ef26546bd863513ed21a63438868932b1a1c4ca4a2192fe35b46c0863913ef1ff46bf49b98ece34c24cfd3430f95266e3448de8932b17fc4c2c6630d8525fe234883092df1a3411f49598d0e48f2123cc252836091a163c4d128360b1a4abc4930d664dcc12a81b312010e0e1808383075d226e33c8673165e226c820884d1651254624a883e8ed71cf49cf43318ed60cc243ec10310f908b622c822c883b10745b9411d9fc20472485c2651215244e2398912864b120419244fd8d0e0c8a229c45909f90d46040845284470d441114919996e18cc65a487988ba08ba3e8c1c328a50b3616687d082f3109c43c415782f2055a488c71d09cd242e23e82c691db03e44bf48c7803a004c07347af9a3e18cc68d479b92a21ebc7b4812d1fad15ee2bd879a91630ffc31440eb888210e41e14025804a005c0754877851e21da452c4632691226e33b8679166500ee35a803a90ef0a4c189405180a24da2430c7610005055e2ee8156826b04d4995485790ae308431d8e1890af18fc3198c228e631cc461c863b1c651cc631f8633187919d633c86750ce632d201dc6c900761ad43648b0704e62c7a01dc03b04c22c1209ac27704d63102099c13512b24c3c099813d1eb904d609a87309007033462143858dc61bc43c04157870a)))) (q (q (ReplayFast.packedGroup 6 0x24480497380122a9a2aac0090aa9112e004844a84470024111415f8012057a06ac00901a90ce6004833892bb00249a741958012065237bc0090ded00be004802e8aff118c2bf49178d5e1ff441e490f921e1d943b18d8e921f37c43b38d92888f1cfc59841e980c6144482f41d9888e10f41e040078e76001c3aa41d783ae43447c681d9212d075e0f48f7f03ae3e1a3d2c7b30f49240e3d99093213a0e6c84b43a98752240c6bc863b1aed240e31f86371af90ea65f68bf10c662fba004c009075122ee355883c90ab1acc943483f842a113233fc48b107d14369048429243d0bd607d86e8805b117417a40298ece1432011c37312e500260148009092e1acc016802310a910de0ce80f9206900a64268009005226844e2848b06ae18ec4e940298d6a00a42e685b5109a22ec004802d01f610dc4238ad5080a19fc5488a1f06da1ba221bc00909160d5c4818847086e282c820863313f9240e50084378c7e18ec21b904115e500a645d80290046043448780fb0b6a0024481904a921f16d442688bb0012240c01680231342271424583570396274c0cf90d49177243c45d467f8e1611d433f490f8012279424583570c762942481c90313ca09f44d6490384d6099c4d043d9885212cc177844e80130f64004848b24110f661ec8a888013213400448c18916467245dc84d1489215642f8254909f217c97d47f7892e0d5a377c8ad0b0d1ba633c827712b90e4e07e83928b1f124420f87ff0b1e240a2d6c7870a92040c2d689248dc3120c3fb457f93d612b22b1c7df0afd14f63e3909c898b16bc2b144c1a836331208ac463022912fe23a823e883b125c9764401890a100208ac489219100261ec8ad5098a2b140048115159d0f6642383a9801201944ec4355872624cc450424f8922107208ac6331181006e0868592801300241d4868b00361114333843f14e5006e345885480131b1c4cd891707521bbc370802d003612fc014877901d2172c29d835500122154343853d13be273408a9147109217ac4e2909b09160cea08ac9170dde1b843bc801b005203a41d485cb0a760d54004853d134e215434386ab005a04541ec9373135a243c12d89c51342122c19d88411022083208ac6ef0dc21de41aa801b122e00a407483a90b9614ec29e89c9134e1aac08a9373121e2714245824f0965045645d80230052043408780f1069613044db80d1022a3d9a260c9df0fe621244e241158dde1ba426084bf204640748038039022a213a29ec53d023e156c1ec812b933e04ac09b9010933f3ec40988f66823f046408f8f668ab73dd40958fe287b3008c01483d88a7b008c0148ff91f2e045c096904f225e0f6608682ef021d0d561d485cb0a76006c48b802901d2008c1ec83550ab6043408782ef0de614f43b18a4a8de71e9c7f8455b922e4dcc3cd855b14722bbc52d80cd0b25156e3c986ef0dd21d8c3798a110f1e41421aac3d9003600a4074855b06aa4dcc4cf8a3904ba296a1aac4c1004612fc014810d021e03c418e82ef06961e9c7ae90092016401401c81f706a9156e1ec8023097e00a4095813102322954086810f05de3ea42ad853d95de14f43f989f694ab1bbc37484bf1ede3dac3c9855b1eee2bbc379878e9497033451c46f393ee1d8c1b9853d90922afa1d4cf5911760ea43798a4a87531bcc7ac83a9138a21244ef43a98de6130425f853d0b8e3d641d48917842e1a3442a43a98dde1b843bc801b005203a452a8abf15aa287c3b180cd1ff240ac1d487ab148a245c8084a5590922bbc51c8275019a3fe43d08ff694972ae44248ae0944b1f9440f499f8ec6292c12e8a248de737a4343868b133e1b84379848b103e12bc23187e4942303ec52549f78ec61d9454b499f8d8e1b4c21484c10046006c25f809d0a85265607d903493131aa43154973890e4c9224fc49f094244a24b6c96d0942128c8dc496da26e127c893490f921e09d412f89ac921f269c1348a1091e31ab45c948d989264bb246ac65b244922ee00d802309fe028445d48cd8a22149c28e91fc91931abc33748c78a06143c7e044c58fae131221bc847086e2c0a262c4bf098a2362460cacb086f1abc21b48bb9176140c28884bf0a1e3f0427f86e10dd21d5245fc51b1f9122ee45d84c109fe1b8437484bf1f7a146c3aa8fc8917712fc26084ff0dd21b84293851d0eaa47f245cc49304a910de26084c5086d1926066864890e7118c25848558d56496a0f5c04710e505c611081eb02e11f2e36d93b88f67059c0b18c648f4b351c62d816517c51c1e1008b608d931b24869861722a11b2630a861321b1188e2e490990bd242722e4c5ed0bd64522181c68b0605170e99c93cc8b77128420c4417995a064220ac8e312be105a02ac0550e0d0f664ef876313910ee6364803b168a2c6a0e3c28d038d0bfe28f82fe8337066c2e3906686ff1c744ac433d88ae1eca19dc18d0846064a17cc7670eca2ea206bc47d08a20e0425280d7120d0ae613a81728543040c1bf429d88de1a2c42a4289892e108a126c48b108106ae356848904a9069e039804925f103ae3118888811b17b46a3406994d629b42068a6680cf019c17c8069000e295407587130e1e204440687a506fa244c04685bb0a062622046c067000e2954389880d034e21344fb8d8080cf0f6417c8069000e295407587130e2a) (ReplayFast.packedGroup 6 0x17242e3880d232e233456f40ef953a0dac57f86ab14aa00640108027061e2adc5108aeb01de133406888a1115a161c52b80f126e630ac7f846f58d124d7a365c6a1258514f610c853c8d8b11b44b7453d892e49aa25fc699097d0b96172838586de0dac4d942e593820db4546418b8916062a171d06920e60f7481c42e18d4209ac47642c784c233120c5c293052a062c234844d0cc248a4001418b858e12c4233846312a601a452e802b0032062c1478a1314ce27a453f816305ca42541719092858f000c935895308c601a4163846705c10b96509827313d10b8653f82e104e6211c51a42e1908e281a163c46708c629745438a6714260064015828f00d229fc172818b13d20b1c0b190952126426c17083850c761b2c3478a7b0f8a48f2172c6f10dc60a3c214877b227e443c172839b0d950e46149829508ca21dc430844c85d31ddc2398876821b04341068a6700d20ba40b483911ef607444f443918952280c13b899c859b1224362410d821a299c3e28069059a29fc31f89e885d3278431f8a30859b284c210840b059a0e441c08a6a821b01a408682e90a7a0b3435e8a028d8b11a493542cd88521b141668e2714611b1621486c50c6608140de8ac704f228aa362c42914622b3413a89d48a7b14f41068a028a7b14f413b820d133914f610689e085d304341748a6702d2284a174c069051e424c84e89e914fe299c1cd9097109a2742086c0690c7e29fa034c06913d201a4481810d10b6006401581910032008404e878f05d112a60f681f703f23dfa174c1e1004200ac174841f03910ba6010802b05d207240f0c1ed03ee07847bc42c78dc61bd43f28a8714f2299c3d9853c821b00ac03480191206278c233818b0d8a3d6437886e30dea043435689e50b221b0c34491350f0226fc16389ef13c227e40b48768858f188c5598a2702c61da2086c90300d2043420f82e8821b1b1400c80271206278c23380e7005601a40c58021051e072408684a9271227bc4ce89ed1fde3f941cc8ff2821b008403489030d8a006401389e308ce039c04e8a15058e04343cd4a15805601a400c818b1eb21b8c37a86a90dce41544f291350c4629e24f1c90313b30a4c6f48661137b0a5450f46c58d8a240c2328f5903df266c37886e305260a3c0f789678ef20c62163c0691eb226f44ce82c71351240e0348f5912ce276442d89f115a22abc371801900561bd43f2819112062b023b4d09b213a1f1c50a8769153127664248f59109e276a4dfcf590dc6006437a87e509ce188c57c49679eaa259c0348f59137e27644248a1a93b309c412d878f148126fe56882711469259e03489f11eaa01a44f0825f0f1e278a481c1670a79213e42786c58d561a34373821700d2006401586f50b221b140c8896709ee489423890cf0cdd213e42780690f1d213e034935d109d172637886eb0b91213e034830f0d56164437186f51eb21f94015801903160a3c4f48a670856240a3c7c02100561ab442745c990821e3c41e44019496296c520406980d23d54509406994ce3d6454389bf00d22744536840104ba28ec9b7832309fa11943448a7914ba18c453a440180d229b44e8821f12a626fc7ac86e300321bd414a802709161aac6f484af13ca164489a840108ca276453c8a110b923f92034ca671eb22a1c4df849904ea1aac187859114d601a42c68a7894c71bc4371922f08e21de443b491594ae09a448a4a5b84ea28322adca8d0032009c50d80e71496032c7fc411f823e156a4e8c42914d926fe7ac89bf0dd61b8c37a89c108521b1c4e88e25103e1aac4f249d1937e2704214820d1bd2100600c802b080126fe7ac84859092276a200c6870d1a064a12bc6870baa095c91e42e9852200840158295090a0ba420049a381f6298a163c9db13a2268c34282c709020c3c4df440185220a54200458d870216323c7c4950f1d29564248a3494a3006401380e7080a07ba525ca4b04be09a44d14a4b943609744e04a458386508251cc68b0645287e245844c8c9f171c3634403842e11d493542e98c9e100a172c2e5221e0b8489742e585d20b948814a1595621f1c5714a1194ba032c50949ed93c2032c4f643e387020f8a505c8091085176e20685da939f16bc4e742f985f22dac3b18b70940327dc15d49fd918e3ef24fbc01d002603a24f5c18512b127962c887e486ab124c800433186aa05ca16cc2d90661277e3fd878d12a100262498008918b065442044f588ce1a3427a88c5244907162ee81c50c59201e40488070ded23160d589cd07dd0ad606582b525e1180e355824c8bff180c46285fe875b1ab41d648438d5e20f2004c6ad2002002412a42458d3240b4971883504890c2e355868b1082065442142fb85f60c2c22649d9887e4fc41be846701cd274e03289d49067026c04c802e85ff20cc32d8661108249ac0af40d38dfe018406982fe939b02cc02780089393306c4e2c84d108e358a4dbc68b0d5a11d491284f52622400412a80b3001120d6239879f122620d43b686f6832b1d0441a875703290c3e3ff830e8a2f1ce428b49ad80fa4aea4d3c7570e861bda449c7ff11250cd677985908013002419a438380120e0a4abc00912ad26860048a148adf00242b7417b801205ea186c009061906e600481b886570024195459d801216724cfc00919fd062600481889203)) (q (ReplayFast.packedGroup 6 0x1bc44e3455f86520c7c2af8595863e194c4d5455f870a2692194c9c3063f1b1c2e385ab0ca6165433885650f0a171c2d58653097212ec2af8a4915da0e141f78821144603cc10886850b4624d444385df0d462b9c194905513ea2b94137831e8abf15943c2848b0b56194c25b84b909761bdc34180cd0abe24a449985a30b3e03cc35183ef06ae293a37bc5650f0a16ac32986f71eaa283a37bc4b7097212ec1c283ef146e03cc34086f18ec6168c9b8855c8ce3165425b84b909762b4c55e8a430d021d8c2ae892912664dcc07985a10d461fdc56445958d5612dc25c84bb0d16301455e8a4310c6125c07882e5143a1e1454786830ece157449489330b2a168a324c4b709760ae43418648849312e425d86a7256a0922329cf590ce21bc4363864f0b561a9c37b8abd1eaa194a37bc821042612dc25e84bb0d02225c4948d0c8de3212433846e38d124a8a338c6ab0ce21b1c3538213097a12e425d85ab0dc6277407d85a1126a24e444588b708661a4a338c6710d851b8e361868d13ba097451b46538ca61a143408a228ca7208410984bd0976227443284b90976167c3c285648ab3156444e40ad815a2ec2268c0cd11da03e41b388a287c713445cf83e28bbf12ec25e888a8033122c23486950031028e0e780a28b93185c30990f28b3b11c411e456f91fa25f2292d0f30c2643d2148c73b00ce389209cc5250271006600c8290852b006414a42ad80320ab22adc019139914f600c883289eb00644d344858032201a0cac0190329100600c8834848b0064122400980320022185c01906150e1600c84f4870700641c143398032255a195c0190e4d05ee00c817a861b006418641b9803206e217dc01906550abe00c859c852700644cf418980320622147c0191201057e00c815e83df006419c418b803224ba077c0190ded00be00c802e81cf0bec1574085972a2cb412f8b4080d3204c8b6402b83ba07cc872402183ba07c47c2401b8d1a4e5200cc01b150e0064149828f004229fc4258a6d0316119418987610006039a010ca870042006437886e3005629b4077865314ba0e143bd85de805700644c1818a80434ecc0108a6d005628ec13280688057008453693b300561e3a034c02b13d100869d98021003228ec4d7826312a627a2015c5c900d2493c077402788a20212010c11500d1006600c801b150d00662ad87c1090a006c00c82930042009c424884713a601a4235853d080207bc927856f26f200aa0f7c06908d607ba200c53d148200641498021004e12542b7926b24f6100407d88368ab71f0424280190526008401383790ab621dc24a856f109d21de43084848ab71f041bc801b090a156c07788608ab71b8c378877b151a1d942ad82ef1481218642380648f831f04231884700d2274a41bce8924d51f06242884713b20192242c01b13b61f0424289c1108e27542128068890b006c24247c18036276c3e0884913811f0641b801b13b601a442389d48f77518c4584781982e455441e43fd854e26821fcc3fd07f211323b4c52b232d1cbe46a82548dd70134296931a8cb3019c66341db8d02152432c4139827200020e7c0170026073a0a4c14907ae076c0d746b18b6e1baa329c01b14c5166610c8ae88923144446342a186c20a8223cc4211489112e0248bae838b1ac40e24403880626da15cc455057110de221844a87871dbc2cc43918a624a421a2cbdb11f5062681981888677114423c42e588e6194a166c41f06890ab6357880710810a56234848b05232314943413589160d5a086c35f049d039e14989bc805727044f88a9f004200ac248853d156a07243dd84371481027624a844c810b11f439785868037006c04280e700360064010802b2082129c24589cb084a10a419d809d0219039e09a801b010b27042e4884d13a9006e00d8403092e172400d927913a602fc2018085052212542e287808037021416683910032009c14987690036124c14a8219089a11cc07382cd010a172415682e505de3fc442683c280370b3442680851482286c2e482ad0042009c52883c300351da616685c9010a0ab43e08861143617141e1876890c3213416647c18042009c08793728723213450d42cd8b92274a156c8d305023f52042c085026b122c2014085859a11a42e48085090e49ac1c8813505590e4604283910032009c0738469090e49ac5088e688723121c1b98390810b17244e9848b010904d613b826b14190216234926b059a1eec00c8021010a04d43e08a3a8f6703341274781909a1da654f8a4106ce093a375c35f01fa1ba21e1c0cb019a2a342028aba85d317045328a6085cb0064013835b07860b9417480e88b930a7403443c385260a3c1ad83c305ca11cc18843c385260a3c234831103150b3610c82cc85230a4452089a90502294a148c29104da09ac4e04291959a09a44ea424f85c203e445141cb82061e242d7908482c31a2c9af40ef81de1aa43fe85c881df212452a80ef04ea276a077c49912062bfc52a829101de11ac29e8a5702c2072c45088ad0b0e093c55b41cb95d61a0c22a86f10dc60a4c147822f017e259a0b0c0ef08d614f452b847d15fe295422a8293004200ac4ed836f0786281c0e5890b033e22b475d890702c212942088ab687870dbc344853d0d561bac0108295051e0c3c2138ab70d7e0f0c1e089152536) (q (ReplayFast.packedGroup 6 0x13da2c2c7730eda03ba1d0cdcf194e341c1d084051c2511263c489ce854b0db4224421f843e0d6c1528953043e2d6c1b78d5e89bb19640af41b386ce34e20a8c49305a611c411b81b302a20a3c0dc8c3b247d06ce0d981770e5d11261b78d9e88470d9c1b78dce84531194114422f88b208ba1d0c26b0b7e1eca10fcd7f0ce619c42cf83a10bbe112435b8689090e1184342821f054a1b1c21486c30b8e108c33186650d721f1426e80bf073e08340ac82311156264c41587651a5913763e284610d0a0a945ad86ed09ba18042c281590ec220ac4c8922b184a08c412e864889bb13742fe89808ddb1bb42c29245232e1b66026820c8d73206440f8291000d1ade338859f090e2f64152456184ba1582348c9f726a9112633986710b3e121c1d085df054a2d6c36384290b56108c10f86070be21aac2c8869104ba1122339c2a50bbe19cc2cfc59f1336177a324c0cb19bd167e33885df07421924152821f16b6122c355922d17a2164423280ed0be21dfc348825d0b3e3fe2348cd131a3233d43188cde8c93192415243a18ce20e8424382a5233a319a1d0c5df1336177c152867116b6122c7aa8c85196e2f4423283a08cfb09744334673892a0b24966878b02be019c19c82e5243a136404d854283d707ac9ac46719092357a11bc471046d112607d81e287c70f8c224465381f603f467546498852113a2f8c5f1019e033463c45f19b52032c65b45df90c22d6a2d4c5c51545167e3b187651b5115669b8859a854b0a946bf442f9102220c4378887085e05ca152c84905490026346800881c30384428444981c21b621f1c0e110a50e862a08c788707229c44289a2854b2fbc2ac8d5f054a266c25d42a5854a2d6c1d0826f0d0a12ec2cf84491a261aac30188590fce3804240819d0b7203ec1f182bd070511262248b5a8b3f12ec5ad86ad07de06ac08a85910fe6167c06680cb1b510a961d084bb0b5235c4355885916b609bc61480cd1142229c45688850bbe33ac1b382a48bbf1a9c2ef42a5854a33aa2efc8ed258637122d4c4bb0d5a12240d588590679167e0c7826f0b3e1dfc0768ff91fca058c487459f88ca22540e79359031e1e947f243839b520e0c6f645618d4e03ec19844778cfa1f1c0a143a189762d6c1d0899b196d0e863558859193615943c283a118a2098c35380fb08ee0dd21d0c1150b22324c65e845b081e059c1c087c7074249d414b455f82ca091a0f1d22703c511261378685185203343b184488ab33d5425d44bd93ce0bcc3ac838c897712ec0328b5a8977211c6bf4453a836114a25cc49306aa09540d9828e896f1a9c242430b88e60c2a242c78902061e1c23bd2b3139d06660cc92c288071f844b9839d8e82501c11a438386e610944524329855e03c2172c7470971092621c835681c3167c35e848501c204d41ab84bd08ee12542ac832915410386242859f108e29bc24582e50d720384820920907390386070859f0cf2084452c824913b90b96070859f0cf212dc25d840315a61564324869106020e0c1728761157a2a3c2af855c8ab316d42cf44038ab21acc24b923f04aa03cc0cb84028ab3167c2ef823320821bd225ec1350fee290a25cd29b209a01f4094438b87164f42242c84d0b3d100e35184bd097212ec1d780f10fce1e14201861a82c31f2ca0340e182c203842ac42c5855e2542070c0e10ac228b43198a29090a0b122b0c0e1026a16a2242c0e1208216a21f5c7df07d50e761ce863f0de10e764fd863b15e10386423839d0ac203842428245922e40b43a18244890b1a7c43186530426121413686710c91121693c902d0af61d8497187c5017e49040ac84b7097a12ec76e86b70d72225c8b99143127648cc2f88ae4848b11d448b82fb0eae0912156c485055a210c24a87ea8be312dc25e86730be119c633886f481c340b425b84b924f215ec35e914081b7070493c80db01c200ba2b0cafb0c661bda1cec84719a21c9c504839d0ac11c9e31d86f7909a177a37ac6f50c7e18ec09a8af08deb27ec09a86f18c6627fa338c8c10c91194e52786331499192656486331585177e580813515a50b164238a3682a3124c1478250801f003c2448467042e40b443f82c506ee11340a8828e8b53213450e42958d220a522d1c6b30031167e0b0855882df04540b74561909a2b4a2acc06513ad10ce90c86c2849312f425c84bb049203ec35384330ab1157e49888ab0999153e3d0914c898748cc9244403927e16a20b0c16124390026238854f01b2489406f8008849303ec1244345a7ee0d1422b84c28653040c124431f892a0c2a0b0c32902c2171c2d5831f0abe271c201884913b9100e24b84b7097212ec34582e501e2100c4da8785134a03443b38561125224cc4d885a28abf0ca4356855f0b2b1a2c361455f863e05842e3855f10922bb22afc31f02c216ac32488491eaa28da2adc68d08e2153c2ad9224865305842e385ab063e194c4d58a490652212452c43298ca60c7c3248a0f096e12e425d8475205a0c2c3b08495147e03f43c485a3126a23a42ae867b072a29320b0c653065205849248a590fda28da0b0c3290ca605849248a5882c30ca4329859502c20c7c194855f0dea2bb22cac9ab02c227722afc5c10c910ca6424831f8d8e0ca418f85650f0a157c2ca8a3913ba1a141f780f3096e12e425d85ab0b8e) (ReplayFast.packedGroup 6 0x11cc25f849701e20ebc9fb839d007e054c4f34771908e32aa3adc4bb016e1cea25dc0b70e4e025405c845381e20ebc3a086b308d2122410c8af705fe0a9425f940705ae279c4bf877105e50e8631d84ba812b0254145c0b70c76003a04ac0b70e4e025414583a107730ee431d80291b3d0e863938095016e0e821dcc63b194d0e861d08856812b1ad41dc80b70d960254229863b18a1114e31d802919bd025631d80b70d96122c82080950f9a114c31f8cbc812b11a442c8a69271a196c3ea809523f51b2e31d810a88a718fc7018df308a61b2a39dc63b0e5f211c7104727816e18ec10f470f88c62252216c1a1033e33ea0b9c42d02e51bde4238da28deb06840cf8b3a81731acc24b8bdb27ee4dcc10c846910aa129c05c883e85ff11ac3ec823512261db417f46f184e609f459640b7a32602da23ac0ed05f9064623a869924f24c4492083950321162e58f80d1166d02de09a80b686c30d8416784830a921e242c546a1977609dc58645ad8d4216b2376cc5519c61ac45a446758fd2410433a46df819e200a36ec46108b6311a35cc7630ece2fea2e1c7630ece338a254c4a9019a033c63644a9948e2c92222c47108890f0e4ae83c285d309d417440a38402028a0edc82103b5039e38d80e684af1aa412b41d18952074206dc1b701b5042e06e810a87171fe41c5445d88c6421a038c071129d035e20680d6849f09ac127410d84d6043219ac68706690ad622e82b4849307543d241898a36170a0b6c217031102de2da884d016e300435b863f1b9a09241ca40b7909a1ae405b87f70d5e1ff427b816d04fd1ae636e80b70fee1ae41ab8439072a1b7c31f8e108dbf1ff4357816c8dbb1fdc05b86b906ae10e41ca863f1a091ae660f86af17a61ff40b646b7908e374a13fc8471c2d099e0b28de0816f099c136827f0fee02dc4248bdc8323256c012819084cf1fdc05b8bc904ce13de4238d0a86374ab44e740b78d5e245c3fb828b0d3249e49209311016e0c6c27b44e586da366a20ec12d1f19034e28f80d28643107446440dd826a0372089c11306420c4a222c4e501ca1112339c5730e4519c67ee812d1ed917f623285fd062119ae8378faf022e403a064c003077e1d84064465f8e1e2bd2329c65d0cb618aa16aca1905d902f616a80bc8c03013402486008c9301cc03b8b688bfb110c25845f9841a02ac2a145e39002019c3aa45df809a24420e8c1d11ef607cc7c6454b8a9607ec0f98f7c85831b6c16045b38cd61072044c089145d14ce86f8a24898319742ae89790c5111161888055062f0c5c38d8310883b14cc22643c3805e037c05e41c585aa0712156c5270a363efa06ec0dd0376101435e884d172a1fdc8c98b3d096e2dd20b6c549020605b20ddc84d05c503762ef86af23261ff41ab84390886111406e85d50d1e0f0c31485e3055903763fe86bd0d6a1fdc2ef922f232610140dd884d0b6e10742e784c101ba211c70e863f184d13064238e1d1a16379c65584c10b65178e3ed88150e1e1c541bd83128bbf213435a85cd0b6e107635e87f72326055e08885de81bb10740ab84f1022203722efd04b0b0303ec07e8ce681bb109c23580dd054e038c0c181d906f60c420e0c62d0c520704929450d864e082218dc21b0635037628680dd005d08961128b2f162e058c5c1409d85a6027227dc0e50eee16020dec1bd169d0e3636d86df0dba0e3498340bb8eb602ec27d45b385c20dd46df45a98d322004200459d8fa24f2423c455d8cba17e2286c50d005d153640a83b710390f0e99683c28a1b25742a644238382108a06fc0d901bd137e2a485e30ab9108e0db802e860f2c741338b4885c7211c5ce42458ffa091431741c581b202f432f859c837b10345a841b3846e4bbc0de862f038a4e4c03e865d005e02cc2ce4141819a2a4a085c21f16b61ad420285a90b9a050457b810a82830a045ad87f30ca60444825410b8502122c10f8469043212fc35983af01e24a84152839d0eba12f2007c00f043e0a044a984df0a19003e10f869905024a2c820870b23f6050400780250aee1b1c1d4400f801e0a0410f8469112a073434c928b23f61c2c9209041084605049718b5b0fe60c1c08584b3101e06cc7698cd71a72355407c82e28847007c0098190882f012420b42c58d320b12007c281043e08cc10f828126221a6459f90410e16003c0a0814f0b650a0614083e39eb2087a1d0c47307290a96489815e8537057c4a8428196b60a0403240df81be00ba140c21f16b60a94135828104ee341c4318ca685330a6414d83e2854b21345ad821f054a0e842db8ca70cf2108c6cf82bd005203ec70985df1a0d108e653821f16b612fc2028d071c26173407d80cd1fea1a4482543a1909a329c6e783a10d62367a1d0cdcf194e108c1d0840501e20ebc7098785073a378c34f80fd08b20cc22efc0f1075e0cbc2cf44bf922603c42cf83ae81c3002c07042a5909a0a92162c5bf092a11d410b870b058a4b8c81687cf0faa1f2c1578555271a030c1c68025097d0b1623a92e3065e0bec3e782c48b7f244c200879f058b0abc3fd8950854b087c431847516b6341c35092e3205a1f3c3ea82c51b3e0a846e782af271a25446fd87fb05f6384c1528485819e2a4a162c4050eda384c0af8485058a373a2cfc7f5055d13de23a870b072a06420aac7bd02aa))))) (q (q (q (ReplayFast.packedGroup 6 0x1174426846f080d04561b58c6c8033213400c8115051236d411984bc85130a2422f84030d6d117e5ba8a3d190209dc22f8dcb019a03b41b1884488bf0a2423741158032213408a8bfd08be213400c8115096612f64238dbc8967006442681150b4636d208ac4b3022a101a259c11508df29dc35b445f812a36da203cc01012a372a1d0c8471a990b5e4268160856b211c6094161908e379a00cc161109a006415a82d704522dfa16bc2b50032058411483af109a1ad457b87f510c2379c23982d6856b00640b0884d056a2dfc11983a0856b00640b0884d080e0ad49b9823301e60d9c35a85b710c2117c3748d92887719e413b843a880f213435a88dd10c2218c6f3427d991a19e413b85c513620af200cc161109a0064203827d161a12ec20283a084fb00640b0884d0d6a09f4604845310c2304a13ec40704fa1b2a16bc6b3092e086433682d709790ad66c686b1191900663598161109a101c15a8b0d16fe12ec00c83a1908e2e1a15ac84d02c2101c15a8bf50d622eea15ac161109a101c24b83570d661ad425d82b500320e8222fc847192d0ad60b08367109a101c13e86b310b2125c1ab8d8d191a0de415a80cb26e64fdc37981cf26f9101e35a816f10c62dfc4308de684fb1a84139827d164d058630c828902c2100c4e241618c320a2430c884d0d66125c4a3816105c6211c203443b8b8a0af2203ccab0d62368a1e5c54923190c1664986331921058623784970fb20bfc41880f1060a05821c5c86309750ad616782b480a340cc0288cb28713120c4bd41b5836a0e22156c38b055a1b521c5c5150a42148c7e04385a11207947bd43759f9e143c7e3437180ae138a165c37112361f92010c021211607947be41958cc2199c0ca82ca868b073c9c3433d8baa17fa197c20b209a206a17dc325116a4e02047c4ff011d0b6624a832f067a0bec21d8345055e0b6407743458f9e433219ec6e50f1a0a6a0cac19510810c2e45585ee854b125415242bfa71a1ffc210829310310a962df865b254a21043c582a484970abc952423190b21ffc9c684210cc6196c3c6878b071603bc3ea88ef105d08967058814834b19743b68585105a0a943e14191834a0dd40c88143826a050c58a82251eaa2f0c12e84fd17a908960a18c2f180a30d458a86031eaa2f0c12e8bd508ba30340c787c702d20cf417787f309661dfc5fc880f0eca431a0a1c85b180a050c11287630d5a12245ed81ab070a159430192a110be10c419e87f305de0abc3bf81e32022019c3d5902a844b0e1408a86ad09122f6c0d583ef163a30e45e58c130cf6159442c80cd08ae17bc4538c2b11ea260c1184143843e3d5415f830b0d56180c42c92a108ba174c3b183cb044a050c5d98bbd080e084c35280fb03b6120445b824a844b063c58c8225068a07bc84741438cf609745e780cd0f8e050c93885ee880f2ecc0d48bbc868b063c58c8b0d044a423c3e3871721210c2e58e8bdd04ba2f2a15fcbd7162e09745e242318d7213120c8c375034a064411882bf183e125c185884918690afe1ba81a5032208c415f8b110b821ab49b993f7092e1fdc2ad830b0b220a045df8c271842084434180cd10421d8c2e985490d4645ca15fc1a506ea0644118937327ee3d642ad8849057d0cf635693f7092e0c3c3fb833c857f2f2c13a8b1c84633d5415f419186ea06940c88231068a2fdc588836d183e033c3b188270efe4dcc9fb80790a8230041779011004a217a1a2c849046328e46138b1d04ea2f2c1878344832306441188849183d08c61ba81910d02209c41086b90eee2fdc5e9845f04263d545df80d10a9216bc35384c522e6101c49887c5115608c40ac85e5066a30823bbc849032306943bb8191057d1dde6138bdd04d22c721b0c5af0d4e0d823b9c4590cf91d6e9658be48e4f22dc0ed458d8b1a4e7a2a0cbf70a822c42266c6830ece1332201c0f1075e086420141a5834a0dd2378c6f10f3a202a378d1310f56454a377c473063d1b56902851d1f9d16364d6842e8afb23344fe44af977e30840b48c08885f1d0c9e48352834b3d640d2837580ca2c6a0d2c37517e606943bf84af17f21d947aa830f026a2f0c60c8c31162a032c2be842f11421bbc5ea44af86ea06943bf8bf30ec63d540768ff903c7078c06780cd176d078e58280d1161506965f58bf31eaa0694232856509161aac257898303c62ecc1f781ab17b62bdc3fb84571855078e1ad85c1019a078c0799001179912be355848b160a2c1c57b845d0b2212bc5878b0d162e102c2c641a58fe6122c58486d5034a2ed236acbb918520c3c09a88a117fe1bbc601442f870a1b520d2c0f906ce033421781a4899b133406888a711ea13121bad12117e6212460f86810ec60c3c588837517a60d145df892d18510dd658885c1061e305437892cd0f0a15241ba86a701f6249238ac71507910d1607887f70d1a0d12378c4b7180113be3fe88ba85170a2c25d43458d66125c1a244bb812a1bc414a8095016e12ea25fc84d194512ee31d84a5909a384a13fc84d04fd0a5631d80b7012a1c9c25286b3052a18fc71544a58e4e129c04a80b7083e073431d810b16b6344c70080ed0be206747f543b999761d9463a439d9712032c6ca4095909a02520a9c41308a2129204ac09502a6218c3ad4153897602dc0a984ef0771054e3ad80950432) (ReplayFast.packedGroup 6 0x218431d8bcb17f610ec26680f3186a1cc4094866709b60d1430240c1807604d405c808b007603c43c28af702de04d435a821f012a218431d8c1d180e49bc07a8bfa812b211c14c408b87b200ee01d88c1012a022a05bc0fd19d1025682081350d6a0ea2045c1350076003c04a86b510c2230426b403b812a122c35a808b10c200ea045c095026a022c232810b10ba0d6c1b980c1080a16d434d8675208202dc620904104c224643c485ac816f030c66480fd016e033466940c38d3a18cc0618dd70282370a061c2891add0306045810b0d42022c35a846510ba0254060886118d503061b9835b0216025435a886119b6171433c81d501f602dc69e80c10b8a19e434e82e10dc222bc31c8887045a057454280e0816f489c117408b812a04d435a808b08d2410442e835b016e237c1bb82d9052a03b42da85cd1fea15040f18273178502de35a808b08d221741ad848b032a410404a8135071e10a405b89df04620b6407685b50b9a0a0c04b80c30a8217c413986331232033c63b40c3a02a0e641cd8fe720521f543e780c30aa909ce1398633058e17c41c142738b0a369c0a08d9684c3209c319845e816f08ac045c095026a1ad410f808b10c202dc31d8bca816f1ad443080b70c7616145fd408b826a087c04a848b0d6a10a42e288610116277c130828d18aa101c671843b04f20db426680f30f5e18e44418d1701ee343c0a2867f250e134c04386590fea198c33282ed086e09cc40685e506b2020c47f428d9a6216146354261826a0afc3d781350cee18cc2c28db08117025435a8861026a087c045826103aa0a3463e82a119110a3607d85c50d3a19e415e8d8915363664170848306ce21f45498639115e0b7c168888701c2057411642618dda33ba07bc78b0526137440c408ba71a224c39c83770b1e022c1664095908e03dc13088c1245e2f045d480951639098607b8847026a2d6c245803b04c24104146869b05350a363198b4284c3211c5af40f7908e122c07b803b08ce23042588377058a0c1a01dc03b2412098207bc847026a2d6c14688c101ee0b1414cc63b16390a3609a8b5b051a41043198b58851b03dc44d8847026a2d6c5a48b3316e213345d48633175a18ec58e82bf1722161c45788870c7208b45d181591556155c3318293250d03de42380f7045711a453840f796922dc41508b7a81eb11fc1c0845904224bc406582cf06be228445385a511b6235c32b8823104a129419682eb01e603d407b828d056e04a414c81970455161607d843a85372d6c590829b07b62d622b1c5611b8111463048450894f18cc6e644518c66156c3588ca4853718cc5c5428b88a22bf2139c9df0b0a0a6a05dc0bb0cdd0586253816104e60a2a125c633194905e624a856302f2233c1598721049502de31d80b6844b0a9416c822512a11a9e4238cf88d43211c26bc63b17e50bee24182fa89a3213437b4267909a1dc2057c4d7015d094e25784c104cd094695d84b500fa09420dcc1b904a513060b1816719490b9617283ae887f1ff40e08916870b07841c241438aa2050a05cc23301710a262e08288871707541c5429583aa0a52174c36f05d1065621f81948517075414540958aa2025225dc1d50975038601980e087bf196c260428984ba134213cc279110e21e41ef4261851209ac1308b328d2b09ac1308b268cef33043198cc2891b103466641bf972e032c6ce41b5884206fc24681b5005d199e14980f08c1b286494f45ff8e8e505a2f2caa924ee1b9449545bf81e219b43ab8300822b0d9408a4585886e1d7a0c1c183013608322bed47505ee150a2adcd9d0c66367a2a0c6df0f3233721ded46312ea1cfc2a24025996640cc0128bc703a50ca63e98328873b0ef430642ff819a0e72016c28b0a820e3c01687f3094e125417f428b85161504202855a8a8315042adc38f005a156c2539193109a1cea2adc46321fd15061c7802d0fb230fc53b92e3005312ec4268c1f17ee00a45df44f58516129a25ec763098912462be88cd092222fa194c7dd065112a695b9416888b124c50b8250870f0b4c22241a597d62ed42668bde82bf1c9c1c440b7908e2f72016c45d016e12a401680b70c1200643f0823512b61f640d2876d0cba196c3cb815f070e20f427a86c8805b02dc01684a88967211c70e44a98c76129e4268bc8805b09b43858a77097621345df8c1f005a2fda05bc45d016d12961af938085132d2413b8c5484ff02cc01742798cee19e462a40b784da006442680b70e5e341c3858a77194e129413084b6816f213413c80b70952129c13f84b704d60a22253c0b7084e129a254c42709ee129e3ec81a284f329dc42684f705c609e2203cce301962d221efc84718a90b8e1ef90330d750a261ef86bb252e0b8a13cc0dd14ee211c1508da284db09b4144884d1b6a10a442384a71b7909b61448019080e117413c826d04d62dd213cc2791096339a203c45d080d117e64490411905101e4238406834b1f644ad82ff046a244c32d84410eda06940af88170e7220f2203c45f0512101c237c46b084e1f6441889130eda057c40c445f88be0d8c1bc840712b61a540768ff1095212fc6c180cb16ed117e3858407909a374a13cc27904da09846e99297190109e66738cef04f24a5c6224289851212f4144840717fa410431f8db8880f0a244268db48513)) (q (ReplayFast.packedGroup 6 0x146206fc81122dd03764248d1a81b7212462a40c3896a4aec8c183270409022e012800f0116030a06cc025001e4b6c05b40c3922e091406d82c2817f15cc936408b9182009400787fd004a003c05f80c302a20b4c11b8471058a1abc24a816b0b66070431684f10846022c0e240c3846e11c440281c3036a157406c823c817f009400780bf0b524b6c4e440bf804a003c0d98111004a003c0d9823708e20714211862f05e2157491280c309e20064012800f245e172c9ca8c1b046e00940078471030248bc27080be81170b4c2388025001e085c24a816b26524d5495e878b044e0d2c045831708f21de434b8320818705f40bb83c2817f030c2e7925309f602dc05f40c38d3213cc20040bf80322de45d381cb168d00967aa8024815f1ab425c40658aee19ca012c065236e0092032c0b910920192056cf9d13764172032c01915060b14012cf55003202fc4608025147a02bc0324025816e006405780c300ca02b43048b4717362e3c0d480dd16de0d7400c8b6f104e0de43b29033004a1dfc87740dd80322d1c0d486a508da48bc5d381811756174c06e40ada52e02b2061c0af00ca11b41fd40ad8032348405680c30032388c94b8de4818709a45d84065803201945c240c18eca1d8c6d340af815e23c406188490181030e05788f1016e030a049c4ff0125030e061868d064602ba061c019015e218c5d840af815e21247aa80c18032019400c88c1173502be0578f5500322a0a057c0af1eaa006405fc06516f102be7aa8019015e02fc0328b46817f006405b80bf171e06a41c0840d24824b8c0ac87c5071232c42d340bf86ca126493c902d0992044436b81030f1241b483890430f5210840ad84a1237d02de00c8064815f230400c80b7015e130c05c40af918202ba05cc01900ca2e6a057c019016e400c7ac801902221a8c6848e151736374470d85cd042603ec2d885490ba619ec0578448816f3d54711409585a611ac2cc83fd0621022e23880df24d1014605b8b4280772d2407e8cee805b03ec01d402982062c9200cc84d005a0254014808b0032218c3858cf08033022c016809500520b5c27b80190d660ca40b684f5084e054402893728117025406080bf01861f8c0459193054a156a045c0bf0116025401480190d7602e2061c0bf018200b404a802919e2363415280188183022c016809500521ad416e80bf0b8a030453b80ed018612fc625836d019e00640789373067e173480640c3817e030416e8a7701da022c2e286b504ee032c17e40c1811600b404a802904fa33c205fc02d012a00a416b84f704ce00643fb815702c1022e01680950d6a06ec07a8b3d11362ca453b87e3046a100c3fb8211172a2e5c3b08b6701da0a0434f85bd0b9a034473c83ca805b16d442680c3018209ac0168427017e025435a80e10e161f8c3ec846f034603b414085cd04963fd4065808a81c302544e240c3909a025401482d7018209ac05f82410172377c15282c51b1a033c07040c1817e090404a81bb01ea1c2c35d802d08de030205fc84d02820904061802d012a29dc0dd8029021611b4917869702fe134411f80bf0219042e0a08241018600b404a8a7704ce0574268810b012a18cc31c84b307d6383a0aec1410482030c016809514ee06ec01480cb021b0434136919302af05e4259863305010506120809500520b5c16c80f504d6213405c40f5812a00a44268b7e81c31ad413582dd08e90376109815e81870b8c04ac45d012902be74c81f4812b025482080af005204d406e82c505b212ec0618233181e18cc60840dd826a025482080af00520064061ccf30c6633d204ac0af00521a9c09a8019043e23ac04a40af818603840578405048200a435a82a504da04442db85cd01f20374816836720da446c93c40dd818600a407080af0b6e0a94136848b04d6042c20280dd208211a4258835b049e0c1431980cd1bd5038607a80e1090e02bc061846900520b1416c85b7096212ec1ad8bf505ea2eea07ac0af08d203842438429095a0d6c8ce80c304d600a446f82d90b6e03d46378d8b0282363a07ac26b05ea322c2428c8e81c308ac05740c3815e11a401480e10d2a2c9c42e80c304da0dcc16c8b63099a2e02061c0290d2a030c5b18405096e2e02070c029015e41045c188c10c7e2c32061c0290d2a0a82057c0290741025631d82b481170da46cd407b881a0a2a01dc10316f500a635e884d0076022c04a82a5058a0b6406086b50b9a16d40768029075e03c43fa82af00ce01ec177912a80f70db43d584e518e6033481340298076022c04a82a5058a0b648c9828101821ad42e685b501da277c24a8ff5005208c406187d706020e54112843d0c720df403d87f503be382c05782ae8187150412582ff07b606fa060c84d16ce2ca42668b94812b2134045803b071e025405c87f705022bdc431849701e20ebc35982190cda16fc3ae80c108e611ec3df82f28183114425340b98d6a1714088858102ae1734202837906c6410a04ac08b00762dd404a8b3d0fee16fc1408633172d025625b82a1172a10145b3408b938a00ee09a803b0116114c05c408b818200ec0b78135043e022c93f8094818300ec35a808b0182042c229809510c2135a060c08b007605bc06085a307160692060c03b01e21acc95080c1055e022c57b816f026a0e3c35a821f012a) (q (ReplayFast.packedGroup 6 0xdec22184ef053a00441128815103a1f740a5891d24620d8a112c0f90e721d543ee8714802308941ab8443087211048c984ef053a0c3c35787fd047e0f241e087dd1026109c48e8781003248c416185df04b642d400891a523be472439a86108587096c85a81f11f6108fe1ab8439088213bc3fe814b078a08fc40e414b876a205407c814a857f19040ae42bd9bd205aa15bc28123f6087a15acb2f04be2e5a157cd0304ba328a156c6150c2643c2150c5c702d50a6e874861723b50a661698465090e11320b7c0f908960a640b781c98a8609142e380aa82df053c8268081103a10a420f842502de072427e818e8533207c214841f084a0a640b7c16f25b641640e64299831e0d14343833c850703ec07e8cc883671dfc14181b31ff10a5e89a93948203187c312810083af075c104801883e7357462f81691a81075e0eb81e703e5028e10280a2852b0ab42a3815c817b1a2c0b5402f8cd2177405e802e8527019c3888818845b13ac0ae419d89020674116424f83aa093a122c545048a0572146c08125510a2e248815c8513120433e415da43a05720f0c7df03c10a0e2a0858b168109f60678cb50196369a051c1dd00310226271837f09c101fe05186af07e601fc04492a70e8a282a051d37f05ee028c13e85450d8e057605b815c84fb0fcc1008cad0e0d028e17b83f309fe028c122427990421524448841a84ef3314938847682a34fdc03c9372811305443fe808884e746ec30a90e483b70844066830b03b509c6217861c84db15d42ae426b8d0e02a6054859084cf1d9c1dc42619196459a12dc25b137235d212dc7650ec634a2129cb9704e22cba015c02b2116079c855424f84a61304646424d90922cca067c0cd019e04520e2c5eb0389092e70880cd1949091e8058221215d091612285230a4214247e4424586ea149c288920c848303e465c88ba847f03e49ef409f8cba027a11ec5c923ed07a683383c90e3207a20f0c819000e207a0eec1e103b908de0f381fb1f0507761c281f103ba3e0a0c8c25b032108d636d929a84671aa431482318cba1b9a117c3f9214108b60b1825b048d08ae9cf88890e8622ea08fc68d004a047a112c7df12b105b62c8818e82a74cb41864115844a0454621816d02a60fbc0798c0518fa15943c287f708ba13f43278c7918de31dc63a845b0f8e0a5c351831a844b48740b6415398e60454621816d147208aa08ac11518fa3d640b64115822a21246394115822a2edc109816d044a31d4602922d18fa31bc41086810ec6054c3438c770d8e04d423b85ab18f2261c4c786a511ea137a112c16d0d12054e6f4816c822b0454639813518f20894591411582da1aac42c815318e231e48c98c6d022a035c637829d0457212463e40d7833a099403d80d7120e19542cb415382da1aac42c8c7109021a94132890b115a241c4248c7d053a31bc0cc81530fce050408a422582da1aac42c8c710d4a098c126856509161f9c31b819918ee31bc212887301ee0dda0b5c0b702d5085e2e084aa83eb425c7c68cad197d047e3738b5a822f047c7cb8ff9022e413a0f9c1f503f607cc7bc41f59f0e07c484641b38b8633743b28d1682f30be41a481b30ece05e20f4c05709cd078e29d85ca83bf14e40269448839707cc0da41c58a364a1448241c18d5644d436041bf8c2a452a0c8c6a5033e157a00cc019032106ee00c81e8836b00641f841b380322e9a0d2c0190c89068e00c8646832b006432541818032190a0bfc0190c9905f600c8e1a82f300645b7417780322fc20b6c01918f505ae00c8b5c82bb00645d0415b8fce05020abc2d30f9249a20a8c8091559050e35486e281f31d4c0868143075e2044227880d01e2056c87180f916be21245a941439eaa3d6407c87530c9e04340a8815716ae2c8459a8b5f109212dc5a9825b17c2050a0abc10d169905465a68b5716960d8459a40f98ea21d4c086864f02ae03e40a8868b180a05741be836301da05ac2c081111fb6057e0af8c5e82d70ebc078880d02b620ba07cc1570ea6043432780f911e20ebc3fb80f11022087c3c2844f1a66356c62f80cd0d061a8c1c9893511d2166c3b18d6281f31d4c08680f9199203e40b581570ea604343278d330aca04d43c2821f1a6e03ec35287b7064903e60ab864f1eaa03e46678565026a1e1410f8c4119a6336c34280cd01fa1a8c4e787630ab103e67aa816b02ae193c00c80f906ce11fc0b68565026a122c3c2821f0d4a0bec19281a9116621940bb8d2918c635d42dc846504ba091c5e882df03e206420bbc0f9139d05b66ad8d6318be11843c4856082d73d543a9864f02ae0434187816b1b7e372463f85650c0611843c288110ac6113c672416b82ae193c3a9874d02d60c3c0b6848b1a9d05b61878357043e1a8c6a980fd0f1216e41b389cf126625ac3d88763193e0a24680416b86ce043418786ab075e125c0788811123a113c1bd8dff193224f46fc8763019a40420abcf551eb2055c424864f18d635d407e82e882c3057c62b80cf18c5057e06580cd1a51055e7aa815682bb1aac0a892e30586203441e41578ea6043442481570c9e1d4469e81511a6e348c2668c5882af09d47ac8f5519110436086814082a31a2c2004141892a0b22086c59f2599042e892841d1fe5040e03b84f881eb00647c690d1041607940c840e18d1a) (ReplayFast.packedGroup 6 0xfa484f809183fe02420c0c06b1f3200c4048c14f003101b695f819480d70c94048853b0a6214dc8b3916322c201ac8af81cb213e01b430a844b21b501b6048853b22ce01ac8af853722c214c48b1872b03021b3c8ab81cb213e01247cf844b03aa436c0ca806d04b90606048806b22be258c95f81a7032901ae0f6909f012214c48b181f900d602442989163015207b40c0909e80d7182430a806a83db0244054816b0b8e07b400c41f9812202a40b585c7003207e484f81ed83da440a0fcc0910a62458c10180a9030314ec8b3872b0a6e45840248f9f22ae01bc1798923257e06042f085e903f101ae03590da8407184c30a821722dd07e68b683b7082d0246048816a834f07e488140918122458c16c9167059245841a181df0d1e0b5c04b856701fe3bac10181a7056d080e3548998834f069c048916305b2459c164916103be184c8b7880d0669069e048916305b2459c164916106860b5c04b81df0d1e03fc2fa81a71312436c30a82b6812318740488097072245ac39e916705da458407f879122d1024609a82c522c202448b3414f83ee440a018c03105bd031e40891668063095c8b080630062436c30a816b018e45b4363853522ce1cac4a493e105e5031e0188203010e031a018c20304ae458403184e9010e07541ab853502d600c40e4909f006a024c9d789650692203c8af403186ae095c8b0853502d6171c8b3872b00c607548b686fd1292257c4b18969262e4afc018803500660bcc0bf909f1ffa00942f0814f03fe15ec076820f03250d5e12b916109d2021c12283570e26015c0e0c1c102d50d5e03181d5213e00d40498871257e0d5c8b685ed02fd0d5e101808709d2203412243498816095c8b084e9010e14d48b3816b1292171c2fc916c860b203c8b64277a2ce1cac0ca825da2220bca101c1d50405095e0ea820309d2021c263854303aa08f6406916d043b17a424d928302fd085e1fb90da840706ec8b740dd8eae0372087c111021e01e40d542018272440a0a5c2c702ba459c0a59160817713f405d418b8a4a185411e41759f1a079486840fd834203f4672415584de098c62640dd8e82062a05dd3f701e20ebc9b981550175030e6658b4f1a8a316c12e813e815310a401dc16b0402085c01d9237060a26ea01dc21702d6030c026803b1336138201dc0a902d608041018257230600ec13b86c8818705ac101826b015205d40b582010406030c06e8623101e466c14040dd9a0a346458980dc818702a410b8349068a109c08f86090185085e0ba80a9023e05ac1008203010e036c140821d0c9e1b1c29b853104d61b2440783570c46313c5a18d1108aa0dbc10b43578d5a4bea10ed3f7199d086e10e821b0a7906ce07681b2869305ac1a4853b0d8d0d26054816b040220441ab86c30aba0eec1a443578d521dac1a4417582d61b1c0b586ab02ea10cc0b5434b90220d263648280868b0d148a582c9228902260268088868b0b64176914084ef203c19a424da0920b2482341758152047c0b58f590d5605d413b824d165109de17f8276867b21245d442ff90922d7a13bc6e3172a2e743b18591172e109c13b8b7e82eb05ac35586e30152047c04382ff02ea04fc6ad4175881605ac08f80a905fe0dbc22a817485ff3d6462f8173909231aa09fc0cd01f616c409f8881110622b444381730d25036e35486c70d8614c452f40a9823e0bfc054816b068a0cf47ac80db18950d1608f80a902d62ca47ac824c855f0d1462040a98152026418582ff023e05ac10182af06960d5c1a4826a86af0c6c15a827504ba0d5c2138cf086af1a8c2e9827504ba076c7ac8d0a86970bfc98f426d8d522264296826c86932264363426d813e18aa054c2ff023e09b405482b505c60c6e008828084db0c6c03b80a102d609b434386010baa460a136c16b023e0bfc100831b04d20b8c140826d0dcd0c6e17f811f02d608040548349063609a21a4c2b506370b8c1188280856b0c6c15a8b428637097418d42af810a09d41574269994a313c1348b2e84631aa4118434596420cf61348c5e84bf097412f8b52815305ac1018687015205ac343830b040601344c2868708690cb68c282c922f50ca640788bb02820b2a192c6c702d508c6118862a864709a412e8c5e86433fb430a900a863709d46824317a38e0b248e9430d85b2470a185c99b02d5047e0b580d9023d0c1e5a983671a650c16100816b0d5a095424988e1246d0c063bf825b20210bfe10093f6837f06fc86b42fda3420b248cf41a589fe06920cac4ff03290bee27f84ce85eb13fc98c418189fe06020bfc4ff02fd0bce27f84ec800313fc000415d8a3a0572178c51f02b90bb628d815c85d7148c0ae42e98c7a0572171c63502b90b86289815c85bf14440ae42d98a1e057216bc50902b90b46283815c859b14140ae42c98a060572163c52702b90b16290815c84c3445c13041798ec205e2127c24f095d0b0e34084bc8457004411541558c4205520efc71303bd0a7614e816a847f104c2088d3e844b1d6c5f3414b8e260dc201dc2812082087a016c02d007500460b5919309de00443fe90550dce1b1c119855d01024b1c40a8b13059504d628a815c802305ac35787fd061e1fdc008854d01f204d435f809f087e0f7a09ac7fd0022153407c8a330b95004651987fd026a464c1ab84410872)))) (q (q (ReplayFast.packedGroup 6 0x4067e0812d203503be16382ed1f1d02e605c8f6f05da3dca075c01723ca000c032835b24c601fc06e827104990196032835b012e172c2b8831480cb0d6c0d8840910f60d0403f4007800e000c07580ef00ca048408040ef81de03ac22383448203019416f812d1fbd03be00391e506b6025c03f82d3092a0d3a032c06502363dc41648f6e81d7001c001816b23ca01fca31868706b60efc2c6842f06a61aa42ea815310d101967b082c91ec500e662f8ccf1ac6353c6ad84610511001e8f28097000605ac00b835b0b962514003818500720c5438182d48073025c03f87750219001e04b807f05a60d6c306939d0eea1dbc33185d701de12543c687492061000e06c801700721a4401c8017128a00e400b816b01d64d5400f8111020203649be8079064a15dc3c6878b0d560d341ad856905a61a240a08007000619bc195811308d60c24032880f041217dc94a411386260aa41c6400386b61e9c0014101802e036401c937d26aa007c08882d306b6125411140eb808e26ea01cd1e501b200e41cf835b00fe0b4c06fc495167100e601c91e5002e03761b780fb199d031e7c882c91f1d00e60b591e501b200e405bc13b06b6025c03f80b702ba0b7c163907720fa27cc84140b7816e02e60ae82c7011e41e201cc0391ed102de1698573022627dc21c82ba8073479401c40af81522caa048c2d905da4062007c025001d017e02f809080a7014c2b9935881233e3c7ca82cd1f21005e00b91e500ff0dbc1834017816e0d5408384930d5a4bb405783ad11ca03641ad89531472005c128807f011e1df422380470122025e1b6836f1a49024693985170629023e003814080ff0d6c4a9803900da00ec3698244802f0d6c4a980390dc603e400b929b09520b0416980ed02c2096c7fc4017802e14f42a184d9021901b61a280570db1017e02f914505a2452a02fc2e105e2450201cc36f01b20c1c01a80b90072236414086ad092609540578355020e0eb409e8131024a0d6c1b68c5f1a4a1a8c169809508d60a9c5aa805301c60c4c6ad87610d0613142a489291266273c2d08785045a49cc2be8182807300d462f8d41060e236414086a301721ab451c8d6309fa00cc2e981db1ab61b8c171403586de0c8c667403386de3572018c33502d500160358f990066436c0f2805f006a457c0189167058e00141e683d322ae518c8b1861504ed00160358f99006a457c0189167058e00cc86d805f03ca0014049886b10e2238c95f86d1032a455c304861526fe458a002c06b1f3200c48b382c70066436c02f81e5000a00e48b0806d0c2a0602036c783032900c601a915f00d63e6401990db00be0794018916f255e06ec1eb916300da0654295852f1282252c8b0809711c615b443a8039284a05240d7808f22ae427c0a3812f0246020c7fe9057009e09fa036c06b1f3200cc86d81e5006245bc0dd916302ba27cc8b0406981f205aa018c06b1f3200cc86d81e500d201b48b180310c2a00645f7814302ed01b601990db00d201ac7cc81e50a5608f48b0406980d6001a01ac06b1f3200d4163916702ba458403689f322c500d601990db00d63e64036916303ca01a40358f9900fe427c01a806d22c600cc86d805f03ca459c0da91610a52025c04892af012621c495f817f0bda1e8c130916d01ba45a2048c06b1f3201fc84f80350066436c02f81e5032a252c43a809280ff01b48b1806b1f3200cc86d81e500fe459c16380910a52458401c86ff01a6455c041874b018e4abc0ca8943251a0bd42a883370031031e03f916700d63e6401990db03ca01b48b182c7012214a48b0821d0609024603f92d522cd01fe036916300d63e6401990db03ca3bac03f82eb02ba052c04b91610e261da402b856722da2814a2491570bc217ec075916f255e1ed439a83dd034615bc3f7407f80da458c0358f990066436c0f280698a56458410e806880db01ac7cc803321b6017c0f282df0c2a06ec0ca916f12824c5c179872b018d00ce0358f9900da07ec019915e80db01ac7cc809122c600c403f916102ba14fc1508018806701ac7cc809122c6018c03f916102ba00cc8b382f722ae1cdc06f82f31246053c03640df8122458c01991670c26037a048c06b1f3201fc8b0815d0066459c297832480ff00cc8b3806b1f3201fc0358f990066459c2959163006214d4389814f003213540e0407f85be17448b14033812201fc0808965275e00cc0d34101812204e40358f99058e01fc269874d1dd61d3c37e86fb22da45a447f8571020215ac2bc80970f720d4413041398e5a1ca48ab83ff22dd00ce0358f9900663ff42b98097220607dc09c41a791fa4ebc0358f99058e069c8ab814f032a024c304937f00c6458a0a7c06b029e3e620d3c06b1f320b1c030814f0125024603f855100d63e641639161034e00e437f930324fa0bd203fc06b1f320b1c3a6807f22c2150c0d38611213e02448ab814f01a502460358f990122457c0fd94630032070c9bf409180d602447cc41a78e9a01ac7cc82c70a861ca4826916e80ff01ac7cc82c700fe02ac84f81f1003200c40c0d1630a524b5203fc06b1f320b1c8b686fd0302458c2948081012e01fc8af81fb0032069c8ab83bd0e96070c94d41a780d63e64163872d0e9e25949d7820080ff06048b1806b1f320b1c294807f22ae1cb43a78965275e) (q (ReplayFast.packedGroup 6 0x6060e4816a82fb0ca40b5417b846605aa0bcc3e302d5006e00d816a82db05b40b5417784d605aa0bac22b02d505a6120816a82cb0a5c0b5409f813e05aa086c10d02d505060a0816a82c728e40b5415b972605aa0a9c8bb02d5053e2ca816a829b1b8c0b5414ba59a05aa0a4c9eb02d5051e301816a8287193c0b5413d86aa05aa09dc1ab02d504e6181816a826f066c0b5413387de05aa098c4fd02d504b6373816a824b16440b541218aa605aa08ecf5902d5046e11c816a822b44d40b54113a6be05aa085c56502d50426354816a820f1a1c0b541018d5605aa07cc6ad02d503d6361816a81e71a340b540ef8d1205aa075d39702d50396960874e81c7019c590407980f209bc17c40e18e5a1d3a06fd0d10c2a44e206ec54305150366022818881af08b48e940bb858e474a05cd2d70e9d02c645e8092811705f490e817d172e036435686e31c22092c2d8854914723874161892901e200449b989330f0a386407987ac810b47c40ef91e680cf05ac42d8067012a2e2c0428067011602545be8b8b02d6009c21480b1180a2e42058c631121a2d92045c70f00ce2e2c91680858032004431b8b5a80cf019c0428b3500222d6c1ec86370031019e033808582d61aac2c88b5880cf00445ad86a50902009c2e9808503220064245816b17a2119421489530c061a0c1088377021a019c40f87c504f22d2a042c16b180a2d7a01ec4250d561f7c9c2881f01f2172a013c027170200f422e8b94807b009c5c0829d0679009e0b5803d1752301405c8b41172a009c00c8265007a2ea406e816b061e00445c48b5b01ae23cc0ad8b76804f2e5401e8ba9071e02e45a0816b01162cb4042830f00222e245ad83db004e2e941b58ef516d500f605d801908b6208405c8b41042605ac355830f00223d545c48b5b165a0e0424081a90d4a1a144248b950916180c5e885910fce11945d28b6b02f21f1c2e981691056261c4c6899111a224dc0a68839112e239c91583e50c3602c416783a30bde00f40e340bb81722d040b5830f00222e245ad86a5033a3d5459640b9817200640b586ad0b2200445d2863707c502e605d80b9172903765ca841301b9035e1b280d701bb0a745c040b982d602e406e822916d503760b5849725da003c59682111752118441088e517124004079833d172a1594916878517020e04475828716ed02ee19e816b01731a2c3568219017502de5d48b3301a22dc205ac701053d02ce251849f2375029e156829a813b3d540b5409793160c7c2e64095861e05aa047d1b9059246ea03fc2b504d101f642d816a80f3099c08a40719982058c02fcdf702ca325a02dd1d30f424752027c16b1336006201ac31705da0c32019c54f2295005e21c8996801330140b540079bea024a001c003002e0c940b585c70032025c03f800704f609bc1318c5f001202e2003c16b00fe025c169835b0066001c356811c800f013c01a816b00060c942e380e1000d013e01a804f02d6000c1ad83250b8e01fc04b846b01920e9c04e404f86b60c94001816b002e171c00c807f012e0b4c01980dd01be41140fd8f68806b00cc001832500fe025c16980170856031c02d403382d601fc04b82d3002e0d6c02f842b08d600cc18883a507661664362803480670c94001816b0b8e0d6c00b8019012e01fc169805f085601c401980b308d607741d983a7076e013c91880e902f6162403e81e904620d2c2a14033802200ca02fc003064a05ac03f8097002e171c00c835b00be01e401a8109020e0254038808f26b101e602f8003064a05ac03f809705a6005c2e3801906b6002456e9329115225340ba8017064a000c0b585c7046e006202fc003064a05ac00b80c700be251499488a9129a171c07a4035864a000c01a816a80bf005c0638003064a05ac04b82dd00fe002408481070b8e00641ad8079014e021c29d8537123e07d489e805f226d029e085808f809e074203cc94d01d2042a02fc2ab2209016e18e835b088a4114090811b1f1a3fcc05a853b0e66011c4a79139227a43447cf805b0e56185488a82f327da0b9a019c1cd00f208542cc40038006017c00c82bf006605ac343808f014e4e5414040a78006017c1748018811f172c02fc16b00be038c077809700fe0b4c07580a700060d6c917935d021610ac2358341062215c41da83b30c0a188c019405f816e000c07180ef012e01fc05380e50ae64d549ae807d011e017a05bc0e301ba025c07580a700060404072935d016e3da2080c07f012e0d6c338838726ba1e6a071c09700fe0b4c07580a700060d6c356811d020e042408080e3022504762498a1704b1040603f835b012e03ac0538003020e04240808113812a10ac085813702623d7a080c07f051e03bc24986ad0d1215a492e40ef8d1223e2075c00306de2f9c1b780eb057e3572075c003018e102c05381e0818f089411f82251a9e103c6a040a78006029a05cc36f199d019607682d31401005e0b580030c9e05ac00b91e501b2001a01ac5c7000f01fc04b836f0dde00e2001d1e501b2005c01a8065000e000c00b926306b60472032c003000e0d6c099400781d6005c0b591e501b2000c03280070172025c1ad865f0eaa1cf4063812d02ba0b7c80c40b981ba01fc03280b92652251404b807f05a600cc1ad80ef020205742f585e91f023f440c9928f24c1) (ReplayFast.packedGroup 6 0x2418d403ba3a642bc0e591c2804b020400a8031006a0384006809b03aa00948e390b30bd600ec4a1817e8077010c946888f05f61be4386870522ce477c15883f5071e05c48074025804a020400a8031006a0384006809b001200ec856801d0672002400e80f9092e24f4804822118be058c0b9403b806a183c30586130102005401880e10076003404d81d503963a9c75590b907fe429c367806f12c2257c4b18501251a4b3c4719123257e0f441e782e702fe17a42f390b7008a02b403540458dfe0114151892109960e5c0824035815200c4040801503aa01ea00ac1a7001b00c4004800d002a0a04192918301ae00c400a9183006a03fc16c803100b500360548031010200342e591dd010a0b6402684e323a21b6c081400d80620204006808909d200d2018c081001202a40188281002a25541a1816b0166078c004801b238a42c40c9912a806300c403e81de806302f430483bb004a02a4040800905c6023c8e191270c26473c406803112da022c03f408f817a0b8c30483bb004a020400482c92252023c0c3817700fd023e05e82c90c120eec22382fd0c120eec89480a9017a023c09a802501020a4405791db048e0f5462e40bd8a760c9205dd1c30c2a439a059c5ab064902168e291dd237a072c858408183fa00ea03dd1b9237e06d4855405799963334620807b1212221c15c8cc519a6134c66a40478102074c0898235022900ce01d800903aa047c19282bd00fa00441058205023a03bc14084270b960c9c0be8069102a4a7406e81bf026e015c3d090cb006603147cb403b8076011c07c88b8808f021401d8087064a00fc15085310a7602a4023811f00120072023c0090502037c40f807d023e04743e28009021a02543ee80bb018600e4206848d016604fc62e403f8616048201dc00927ee047c00e82bd020e02f43308009007602141408325040e011c1c880e30522246c01f883b0eba207c1ce8532808f0214004803b064a0dec140804705221bc2071c00906f61b240c580a7093a0c1a042c00d025a13a43294047903a0eec3644009864a02144a98011008e003c054810b028e002415e906324be0e4414880ef08ca172c076877f0a6e0ddc18e825b02c240ac811901d200e105417340858022003c15e80ef01c5011e21480e5010a004402340eb8bf2207a072c42901c902162148293041a082c0b7808481cf03b43bf825b01c6058480e902b202e072c7f440e5841a05bc10540e1a12a44b40e5912681b7041c15980f481970a8429b80ab03ad02fe0a7821e816f02dc05f80cf019632ea05fc0b7019e36b2023c81d103e222402380dc817706f45a940b398c635146a985db1add02866ba8c6b19b61dcc6a6409f82c23ca200dc01b001d017e414805e8133017c424824e812310b40cf81a110923402046c15110bd01c648d810a80bf017c1c7816700e1014607d80508053019c0144085a7be05a203ac117067e04aa039c795239501b603687ab0f2a475a036d2130f3a474a024c71b0e2e04e42fe877e805f00bc16f80ba805f3eac16c8fae803b0abc017801c808f465c106401d84be333a00ac10901de03d2006c015001a0c9200ac10900e601dc0c4400d802a02a40ea800d01360124103801d0c12011c3a680990c4e2072023c0470c4e178c8f84047903a22340bd401d815200340248207003a189c446881c805f09d498e401d803a0a440bd401d815201244aa80470236026c02580150c120754036801d01220674176822122ee0abc24c81ac803b47f419690c320420e642f58171111e250c0d1400d802a02a430481d5014214c429d807503fa026400691fd2296430c2f58043034a250c946888f05f61c340468705230a1c0c908838f07ea05c4810400d83aa1824054801503fa02640db80a10436027c85e819512864b3c98291770c1206544a089770212003431492030e52007436686f9010a1bec3f783e7056247fc1ea895d08d60eac1fa80e7235608bc1a3802e801b06544a588f722820ffc8d5872d003a1be437d82b123fe0e3c00680b30831027e0ea860903fa070c04f80a0815b1c0c1c785ba813f1bfc0e2819511fa259436790a916621c9400e4099a3ce47c40e290ba811b02148fe87092429021637f86fd240101d606d80a0802b042400a80eb0c92226200ac04d002a1c8409b8164802b0424375804d0152021c04291712212069c2ce8015137602840568423037201d486e915904860262042c08d034e131c08486eb0152021489c804d002a26ec1628423037241d48f790f3048602fc8098119166902360ef81090dd6013404f914b011a167400a89bb0142108c0dc907f00ea43ec12191b101330f4c666408d813e077c08486eb015202640a681910bbe07f41e39215011a430a04fc1df02121bac02680a90c12075438081a91302160c1038537032a027c47e87bb12ca038407241a982121bac0fe81898312197407a41a78a6e0c92072d1b12152456498292d1032902361cc808c803b03940ca4015802a0074050419d833a0b2417690c2833b42fc16c90bc8337096c0b09010832717ac03f402980522c7a0c1c5af0b72009a0b5c5d50305015e02b85f2826b05ac16b8135238505ae8e882c9238900f601e816a811302240b540db81b605aa0c8c26d02d506264c4816a83074e740b5410f821e05aa0b7c16f02d5))) (q (ReplayFast.packedGroup 6 0x254001830b000a125401a86090022115c0e7808d01d225c40124005807e01a404a830b001200d43048005103e20543fd8015013a005c14e84270f2e001c22b81cf043203c424b866d00060dec07494070eba19440218300802f005404e803f00d2001440f80950012005c0ff800306f601f4000912d23c242cc010c5ed005d005e01e8015807e01a4002881f012a0c2c004800306f6002c00c842b053a005c09480370029005e04a8009007e01a4002881f06f6002c215830b003200ec0018111113e03c424b866d00421d741d84015825200b481c400b80120254001803f00d20c9401a81d5001a00047d791e121da005430a91c70a52474a002c03f00d202541858009006a1824001837b0016001408f800d000243b430a861723a6478c2ff929d13ee0102002c00b00120dec04a8003007e0c2c00c804902220c940028531008a40e40f28f6a800b0024192830b00320254001803f00d200d430480a7101e00ac13980cb02b2060494780c703ce02ec00b8005071e049c876404986160064005800906f60254001803f00d200d430482e5075e04a4407889f030200aa005c00906f60254001803f00d20c2c01a8609003e002c00c8011124e0ebc0c0880f0a95002e00f800906f60254001803f00d20c2c01a800d0016474c30991e3101e17e201ec6190021007e01a8609051a41340a94013861600d430486db253601dc009801f00fa02740c680a2806f024401a402d805a212401e403580120c6a018c035006e08ec0184011802202540e6402780ae009a012c025004d011e05080268007000c01340398072009a022c283004d010e0678026808319ac013403d8b02009a01dc0c9004d00de15c8026806b03340134031828a009a017c02703e609d46324029932a009e0048b530202053c17f40258efe066a011c099009d005610e815c80130404004815b002a00fc20f8425029a00640088023043204cc09d84890262058c5ed816d08ae073c10a810f01d2009c14c802f004a033c0034025820200fc0a68023001200440ad8019026202fc0338637165d008e0808125020200240ad8015084a063c008841f039a00fc0a6801903ba04040a781010022002400a803f029a0064212841f02b6087c003802302161e1401481a10dea067c012826f189100a608081470fea005420f803f0022008c03881ef101e087c00482db02b610940c781cd029a006431b803100a200a2018d02f207a017c81d4023820200540a387f1101e0c9401f85370a76002416d814d084a008c3bf8dd50e460432017c77f1fca01e47f440278202002400a842502b600fc0a682490031005608081250029009610f81a10dea067c62486a301fa340436e8330802b0404012881d103e00fc0a6815b0012005419980ab28ba03743a380112535005600a81d1004a207c01787dd004e0474165810a805f04040178009007e05340ad848f004e047401290df0a66118c2bf81d906ee07bc18c402f804a207c025871f08ba0ac2013c01503a20404303811d004a207c01f814d02b6177c073402580d200fa00dc25304f609bc6524017a1d20fb485740158012013a003c0071aea21246ad40078012006404e8027000e0554669801102f21a9404a8009003218dc00a803d1add00566a981470fce002400c81991a89001e00880950216002400c809d004e04ec099815110be115c2188759185604343f98049000e01e46568074800f027407680150efe3fe43c98ffb0de6009c00381b3044e164a003c0ed002a1dfc7fc86f301f203d4177800706f1005601380b71092057c15e8007804e002400c80f3020e03b4003877f1c5e09f40608ff8800f196c31b8011017d00063a681d5001a002c0128015002e00bc00d8295006a01040028701006e000400380308003009c0008b2110da4ebc967896500750106204805903621c8483384270a1611ac08a818502920a142ec8fd9008e082201dc701006e1d3c490872d05ba03440769004806b002c04a94628063468c091812f20d207ac802402f801a002c00a8529005e005c0ea8035006200ec069821d0f4246a48d28717021a501a01dc015001614a408f800900220b9400e9126806300c40698072806b002c3a3874302a500c63ca91a6802f002c0068017005f518c041874b26fe0cdca144017802a00343a6800b004a00bc14a80310f421e547d88fb30e86501c04b8011282e005a018c00d1f461cb400a800b005e3ea43d08fb100621c6c38b800501b23ed2018c00d1f461cb40ea800b004a00540178fa9036a3df437f874d0efe0b74018800501720292018c055251e0cba017c74d0a5230ca012c143002b05d4005400fa09a143494e40078e5a0184003874e8017002c08483e10c1200343a6802f01ba0754007842708120014380819511fa25943a6874f0e561cb402d806d23421c6406a400f801a1d340178245054203aa005c00d0e9a091406e800b0812036c09b400b800a003c006874d005e037412281d5002a0b740128fab006e248446193af0002024c005805d2016014c83540258e020024140800d0e9a00bc0ea8615004a3e1401880b5124201047be81ff03022a547d340318e5602e2012c03700c602c44904015801e0014006874d005e091415081d501da027c7ae80c5201500360598081002a00c401a800d01520214298803b004a) (q (ReplayFast.packedGroup 3 0xc4061833b18b9003e1858095001200e401f80690152109c06e8027109211f4023400d8012052c24a833f26ca0072005c009003a00ca001c00502960cfc04a830b001200d400c863700fa006c08e82ef006e000c0148cd48007001409e8010800300140a58141021a00fc03480950012000c000881f01ee1c743ea87dd0016063c01180c72155002e01a8609001a003c06e4001801202540018005028200fc034880f0026109c005800103fe44b48f090b300fa0082009c00500120254001814b092a043401f8069061600d4215829d000e00541928013002e123c032805301b9005e190804308d6055a00ac29d0012) (ReplayFast.packedGroup 1 0x4e830b000a0024000803f0296000c1be82a5000e125419f936506b605043f3810d00d202540c1800b032e007c0068039001e207c3ee85f9010e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37796 : (runProg 6 (evenMask 217) (s37796,get4 s37796 0) p37796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h39 h44 h56 h64 h72 h80 h84 h103 h108 h120 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37796 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3033 124),Z6951,(R u1 Z3 1)⟩,⟨Z599,Z4100,Z7738,Z599⟩,⟨Z1407,Z4968,Z1407,Z1407⟩,⟨(R Z2184 u108 108),Z5674,(R Z2184 u108 108),(R Z2184 u108 108)⟩⟩,⟨⟨(R u65 Z129 65),Z3392,Z7142,(R u65 Z129 65)⟩,⟨Z797,(R (R Z4295 u20 20) u84 84),Z797,Z797⟩,⟨(R u29 Z1565 29),Z5104,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2337 45),Z6090,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u39 Z316 39),Z3595,(R Z7398 u80 80),(R u39 Z316 39)⟩,⟨Z1133,Z4687,Z1133,Z1133⟩,⟨Z1819,Z5256,Z1819,Z1819⟩,⟨(R u49 Z2526 49),Z6410,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z498,Z3861,Z7528,Z498⟩,⟨(R u29 Z1255 29),(R Z4829 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1973,(R (R Z5410 u20 20) u84 84),Z1973,Z1973⟩,⟨Z2785,Z6758,Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u45 (R u29 Z3115 29) 45),Z7003,(R u65 Z26 65)⟩,⟨Z682,Z4150,Z7844,Z682⟩,⟨(R u124 Z1449 124),Z5005,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2231,Z5741,Z2231,Z2231⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3451,Z7206,(R (R Z190 u72 72) u84 84)⟩,⟨(R Z906 u20 20),Z4379,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u64 Z1625 64),Z5138,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u45 Z2386 45),Z6162,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z359,Z3645,(R Z7419 u80 80),Z359⟩,⟨Z1155,(R (R (R Z4752 u20 20) u72 72) u84 84),Z1155,Z1155⟩,⟨(R u44 Z1835 44),Z5305,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2558 113),Z6498,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z522,(R Z3976 u72 72),Z7569,Z522⟩,⟨Z1330,(R Z4863 u72 72),Z1330,Z1330⟩,⟨(R u39 Z1999 39),Z5459,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u64 (R u56 Z2851 56) 64),Z6801,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7069 u80 80),(R u1 Z43 1)⟩,⟨Z724,Z4210,Z724,Z724⟩,⟨(R u93 Z1489 93),(R (R Z5057 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u44 Z2257 44),Z5954,(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨Z249,Z3493,Z7254,Z249⟩,⟨Z962,Z4526,Z962,Z962⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5176,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6246,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z377,Z3725,(R Z7444 u80 80),Z377⟩,⟨Z1186,(R Z4775 u72 72),Z1186,Z1186⟩,⟨Z1867,(R (R Z5341 u20 20) u84 84),Z1867,Z1867⟩,⟨(R u113 Z2612 113),Z6594,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z547,(R Z4006 u72 72),Z7638,Z547⟩,⟨Z1354,Z4911,Z1354,Z1354⟩,⟨(R u56 Z2046 56),Z5523,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u113 Z2939 113),Z6842,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3326,Z7089,(R u1 Z91 1)⟩,⟨Z781,(R (R Z4257 u20 20) u84 84),Z781,Z781⟩,⟨(R u29 Z1510 29),(R (R Z5078 u20 20) u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2317 109),Z6022,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z291,Z3542,Z7314,Z291⟩,⟨Z1107,Z4584,Z1107,Z1107⟩,⟨Z1760,Z5217,Z1760,Z1760⟩,⟨(R u113 Z2509 113),(R Z6318 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z469,Z3794,Z7502,Z469⟩,⟨(R u56 Z1205 56),(R Z4799 u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1947,(R (R Z5368 u20 20) u84 84),Z1947,Z1947⟩,⟨Z2734,Z6721,Z2734,Z2734⟩⟩,⟨⟨(R u44 Z572 44),Z4050,Z7675,(R u44 Z572 44)⟩,⟨Z1382,(R (R Z4938 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2136,Z5601,Z2136,Z2136⟩,⟨Z2990,Z6893,Z2990,Z2990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3042 127),Z6972,(R u1 Z9 1)⟩,⟨(R Z615 u108 108),Z4115,Z7761,(R Z615 u108 108)⟩,⟨Z1411,Z4980,Z1411,Z1411⟩,⟨Z2189,Z5708,Z2189,Z2189⟩⟩,⟨⟨Z146,Z3401,(R Z7173 u80 80),Z146⟩,⟨Z803,(R (R Z4308 u20 20) u84 84),Z803,Z803⟩,⟨(R u93 Z1582 93),Z5113,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2357 109),(R Z6110 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z343,Z3615,(R Z7402 u80 80),Z343⟩,⟨Z1138,(R (R (R Z4735 u20 20) u72 72) u84 84),Z1138,Z1138⟩,⟨(R u44 Z1823 44),Z5263,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2530 49),Z6430,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z504,Z3874,Z7535,Z504⟩,⟨(R u93 Z1292 93),(R Z4840 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1978 39),Z5429,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6774,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3169 64),Z7013,(R u65 Z30 65)⟩,⟨Z688,Z4163,Z688,Z688⟩,⟨(R u124 Z1458 124),Z5014,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R Z2236 u108 108),Z5774,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z194,Z3456,Z7218,Z194⟩,⟨Z927,Z4386,Z927,Z927⟩,⟨Z1643,Z5143,Z1643,Z1643⟩,⟨(R u109 Z2409 109),Z6186,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z363,Z3671,(R Z7425 u80 80),Z363⟩,⟨Z1167,(R Z4757 u72 72),Z1167,Z1167⟩,⟨Z1845,(R (R Z5318 u20 20) u84 84),Z1845,Z1845⟩,⟨(R u49 Z2577 49),Z6518,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z531,(R Z3982 u72 72),Z7575,Z531⟩,⟨Z1341,(R Z4874 u72 72),Z1341,Z1341⟩,⟨(R u39 Z2003 39),Z5475,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z6819,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 (R u56 Z3279 56) 64),(R Z7073 u80 80),(R u65 Z63 65)⟩,⟨Z748,Z4219,Z748,Z748⟩,⟨(R u93 Z1494 93),Z5061,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z5970 u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩⟩,⟨⟨Z257,Z3500,Z7285,Z257⟩,⟨(R Z985 u84 84),Z4531,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1723,(R (R Z5194 u20 20) u84 84),Z1723,Z1723⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6270,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩⟩,⟨⟨(R u1 Z408 1),Z3730,(R Z7450 u80 80),(R u1 Z408 1)⟩,⟨Z1192,(R Z4782 u72 72),Z1192,Z1192⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5346 u20 20) u84 84),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2616 113),Z6654,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z559,(R Z4016 u72 72),Z7647,Z559⟩,⟨Z1358,Z4916,Z1358,Z1358⟩,⟨(R (R Z2077 u103 103) u120 120),Z5530,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2967 u60 60),Z6850,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,Z7095,(R u1 Z101 1)⟩,⟨Z785,(R (R Z4265 u20 20) u84 84),Z785,Z785⟩,⟨(R u93 Z1530 93),(R (R Z5083 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2322 109),(R Z6042 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3572,Z7334,(R Z295 u72 72)⟩,⟨Z1114,Z4604,Z1114,Z1114⟩,⟨Z1765,Z5228,Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z6350,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z478,Z3823,Z7507,Z478⟩,⟨Z1215,(R Z4803 u72 72),Z1215,Z1215⟩,⟨Z1954,(R (R Z5376 u20 20) u84 84),Z1954,Z1954⟩,⟨Z2754,(R Z6733 u80 80),Z2754,Z2754⟩⟩,⟨⟨Z576,(R (R Z4058 u20 20) u84 84),Z7689,Z576⟩,⟨Z1389,(R (R Z4942 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u44 Z2150 44),Z5612,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3015,Z6912,Z3015,Z3015⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3087 124),Z6977,(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4124,Z7782,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1419,Z4985,Z1419,Z1419⟩,⟨(R u44 Z2196 44),Z5718,(R u44 Z2196 44),(R u44 Z2196 44)⟩⟩,⟨⟨(R Z164 u20 20),Z3417,Z7185,(R Z164 u20 20)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4328,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5120,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u109 Z2361 109),Z6126,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3632,(R Z7407 u80 80),(R (R Z350 u72 72) u103 103)⟩,⟨Z1142,(R Z4740 u72 72),Z1142,Z1142⟩,⟨(R u44 Z1827 44),Z5278,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2550 113),Z6458,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z509,Z3878,Z7541,Z509⟩,⟨Z1309,(R Z4847 u72 72),Z1309,Z1309⟩,⟨(R u39 Z1986 39),Z5438,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u56 Z2841 56),(R Z6784 u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3206 u125 125) u128 128),(R Z7038 u80 80),Z35⟩,⟨Z696,Z4170,Z696,Z696⟩,⟨(R u29 Z1474 29),Z5023,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2240 u108 108),Z5802,(R Z2240 u108 108),(R Z2240 u108 108)⟩⟩,⟨⟨(R u1 Z213 1),Z3463,Z7230,(R u1 Z213 1)⟩,⟨(R Z933 u84 84),Z4434,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5152,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u109 Z2421 109),Z6198,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z367,Z3679,(R Z7430 u80 80),Z367⟩,⟨Z1175,(R Z4763 u72 72),Z1175,Z1175⟩,⟨Z1851,(R (R Z5325 u20 20) u84 84),Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z6550,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z537,(R (R (R Z3988 u20 20) u72 72) u84 84),Z7599,Z537⟩,⟨Z1345,(R Z4896 u72 72),Z1345,Z1345⟩,⟨(R u39 Z2034 39),Z5492,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u56 Z2863 56),Z6824,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3317,(R Z7078 u80 80),(R u65 Z67 65)⟩,⟨(R Z771 u80 80),Z4232,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1501 29),Z5067,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2299 45),Z5986,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z267,Z3506,(R Z7296 u80 80),Z267⟩,⟨(R u29 Z1056 29),Z4546,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1737,(R (R Z5198 u20 20) u84 84),Z1737,Z1737⟩,⟨(R u49 Z2494 49),(R Z6294 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3738,(R Z7459 u80 80),(R u65 Z440 65)⟩,⟨Z1196,(R (R (R Z4787 u20 20) u72 72) u84 84),Z1196,Z1196⟩,⟨Z1924,(R (R Z5353 u20 20) u84 84),Z1924,Z1924⟩,⟨(R u124 Z2662 124),Z6674,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z563,(R Z4026 u72 72),Z7652,Z563⟩,⟨Z1365,Z4925,Z1365,Z1365⟩,⟨(R (R Z2082 u72 72) u120 120),Z5537,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z2975 124),Z6871,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3355,Z7114,(R u65 Z115 65)⟩,⟨Z789,(R (R Z4272 u20 20) u84 84),Z789,Z789⟩,⟨(R u93 Z1534 93),Z5090,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2329,Z6058,Z2329,Z2329⟩⟩,⟨⟨(R Z299 u72 72),Z3582,Z7341,(R Z299 u72 72)⟩,⟨Z1121,Z4651,Z1121,Z1121⟩,⟨Z1800,Z5236,Z1800,Z1800⟩,⟨(R u113 Z2517 113),Z6366,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z482,Z3843,Z7513,Z482⟩,⟨(R Z1222 u20 20),(R Z4811 u72 72),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1962,(R (R Z5384 u20 20) u84 84),Z1962,Z1962⟩,⟨Z2777,Z6739,Z2777,Z2777⟩⟩,⟨⟨(R u44 Z580 44),Z4078,Z7699,(R u44 Z580 44)⟩,⟨Z1393,(R (R Z4947 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2161,Z5623,Z2161,Z2161⟩,⟨(R (R Z3024 u60 60) u63 63),(R Z6934 u80 80),(R (R Z3024 u60 60) u63 63),(R (R Z3024 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6992,(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4134,Z7789,(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1439 u20 20) u60 60),Z4993,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2209,Z5732,Z2209,Z2209⟩⟩,⟨⟨Z176,Z3425,(R Z7192 u80 80),Z176⟩,⟨Z900,Z4342,Z900,Z900⟩,⟨Z1606,Z5127,Z1606,Z1606⟩,⟨(R u109 Z2365 109),Z6139,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z355,Z3639,(R Z7414 u80 80),Z355⟩,⟨Z1146,(R Z4745 u72 72),Z1146,Z1146⟩,⟨Z1831,Z5292,Z1831,Z1831⟩,⟨(R u113 Z2554 113),Z6478,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z513,Z3935,Z7553,Z513⟩,⟨Z1321,(R Z4853 u72 72),Z1321,Z1321⟩,⟨(R u39 Z1994 39),Z5452,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u56 Z2847 56),Z6794,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3254 127),Z7056,(R u1 Z39 1)⟩,⟨(R Z719 u80 80),Z4184,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1484 93),Z5040,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2247 44),Z5899,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨(R u65 Z232 65),Z3471,Z7236,(R u65 Z232 65)⟩,⟨(R Z957 u20 20),Z4516,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5160,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u64 (R u44 Z2452 44) 64),Z6218,(R u64 (R u44 Z2452 44) 64),(R u64 (R u44 Z2452 44) 64)⟩⟩,⟨⟨Z371,Z3688,(R Z7435 u80 80),Z371⟩,⟨Z1181,(R Z4770 u72 72),Z1181,Z1181⟩,⟨Z1860,(R (R Z5334 u20 20) u84 84),Z1860,Z1860⟩,⟨(R u113 Z2602 113),Z6570,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z543,(R Z3994 u72 72),Z7633,Z543⟩,⟨Z1350,Z4907,Z1350,Z1350⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5514,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u113 Z2927 113),Z6830,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3321,Z7084,(R u65 Z71 65)⟩,⟨Z776,Z4247,Z776,Z776⟩,⟨(R u29 Z1506 29),(R (R Z5074 u20 20) u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2312 45),Z6006,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z281,Z3533,(R Z7305 u80 80),Z281⟩,⟨(R u93 Z1083 93),Z4556,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1754,(R (R Z5203 u20 20) u84 84),Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R Z6303 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z459,Z3763,Z7492,Z459⟩,⟨Z1200,(R (R (R Z4792 u20 20) u72 72) u84 84),Z1200,Z1200⟩,⟨Z1939,(R (R Z5363 u20 20) u84 84),Z1939,Z1939⟩,⟨(R u113 Z2714 113),Z6683,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z567,(R Z4032 u72 72),Z7657,Z567⟩,⟨Z1374,Z4931,Z1374,Z1374⟩,⟨(R u109 Z2116 109),Z5554,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2985 124),Z6887,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3373,Z7131,(R u65 Z125 65)⟩,⟨Z793,(R (R Z4286 u20 20) u84 84),Z793,Z793⟩,⟨(R u29 Z1554 29),Z5096,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),Z6071,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z308,Z3589,Z7359,Z308⟩,⟨Z1127,Z4666,Z1127,Z1127⟩,⟨(R Z1814 u103 103),Z5245,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2522,Z6378,Z2522,Z2522⟩⟩,⟨⟨Z488,Z3854,Z7523,Z488⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4821 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1967,(R (R Z5398 u20 20) u84 84),Z1967,Z1967⟩,⟨(R Z2781 u120 120),Z6748,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u44 Z584 44),Z4094,Z7709,(R u44 Z584 44)⟩,⟨Z1400,Z4957,Z1400,Z1400⟩,⟨Z2179,Z5654,Z2179,Z2179⟩,⟨(R u124 Z3029 124),(R Z6941 u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3034 124),Z6955,(R u1 Z4 1)⟩,⟨Z605,Z4102,Z7739,Z605⟩,⟨Z1408,Z4973,Z1408,Z1408⟩,⟨(R Z2185 u108 108),Z5687,(R Z2185 u108 108),(R Z2185 u108 108)⟩⟩,⟨⟨(R u65 Z130 65),Z3393,Z7146,(R u65 Z130 65)⟩,⟨Z798,(R (R Z4296 u20 20) u84 84),Z798,Z798⟩,⟨(R u29 Z1567 29),Z5108,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2338 45),Z6094,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3596,(R Z7399 u80 80),(R u39 Z320 39)⟩,⟨Z1134,Z4688,Z1134,Z1134⟩,⟨(R u44 Z1820 44),Z5259,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2527 49),Z6414,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z499,Z3866,Z7531,Z499⟩,⟨(R u93 Z1281 93),(R Z4831 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5422,Z1974,Z1974⟩,⟨(R Z2786 u120 120),(R Z6764 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u45 (R u29 Z3124 29) 45),Z7004,(R u65 Z27 65)⟩,⟨Z683,Z4155,Z7846,Z683⟩,⟨Z1451,Z5006,Z1451,Z1451⟩,⟨Z2232,Z5745,Z2232,Z2232⟩⟩,⟨⟨(R Z191 u84 84),Z3452,Z7207,(R Z191 u84 84)⟩,⟨(R Z907 u20 20),Z4381,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u64 Z1626 64),Z5139,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6178,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z360,Z3647,(R Z7421 u80 80),Z360⟩,⟨Z1158,(R Z4753 u72 72),Z1158,Z1158⟩,⟨(R u44 Z1836 44),(R (R Z5313 u20 20) u84 84),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2574,Z6502,Z2574,Z2574⟩⟩,⟨⟨Z524,(R Z3978 u72 72),Z7570,Z524⟩,⟨Z1332,(R Z4866 u72 72),Z1332,Z1332⟩,⟨(R u39 Z2000 39),Z5462,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u56 Z2852 56),Z6806,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7070 u80 80),(R u1 Z44 1)⟩,⟨Z729,Z4211,Z729,Z729⟩,⟨(R u93 Z1490 93),Z5058,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R u44 Z2263 44) u60 60),Z5958,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩⟩,⟨⟨Z250,Z3495,Z7259,Z250⟩,⟨Z979,Z4527,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5181,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),Z6254,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z378,Z3726,(R Z7445 u80 80),Z378⟩,⟨Z1187,(R Z4777 u72 72),Z1187,Z1187⟩,⟨(R Z1868 u108 108),(R (R Z5342 u20 20) u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2613 113),Z6606,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z548,(R Z4007 u72 72),Z7643,Z548⟩,⟨Z1355,Z4912,Z1355,Z1355⟩,⟨(R u56 Z2049 56),Z5525,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2942 u125 125),Z6843,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3328,Z7091,(R u1 Z92 1)⟩,⟨Z782,(R (R Z4258 u20 20) u84 84),Z782,Z782⟩,⟨(R u93 Z1527 93),(R (R Z5079 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z6030,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z292,Z3543,Z7316,Z292⟩,⟨Z1108,Z4594,Z1108,Z1108⟩,⟨Z1761,Z5220,Z1761,Z1761⟩,⟨(R u113 Z2510 113),(R Z6326 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z471,Z3797,Z7503,Z471⟩,⟨Z1209,(R Z4800 u72 72),Z1209,Z1209⟩,⟨Z1948,(R (R Z5371 u20 20) u84 84),Z1948,Z1948⟩,⟨(R u56 Z2748 56),Z6722,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z573,Z4054,Z7676,Z573⟩,⟨Z1383,(R (R Z4939 u20 20) u84 84),Z1383,Z1383⟩,⟨(R u44 Z2138 44),Z5602,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2991,Z6896,Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z3044 127),Z6973,(R u1 Z10 1)⟩,⟨(R (R Z616 u80 80) u108 108),Z4116,Z7763,(R (R Z616 u80 80) u108 108)⟩,⟨Z1413,Z4981,Z1413,Z1413⟩,⟨(R u44 Z2191 44),Z5711,(R u44 Z2191 44),(R u44 Z2191 44)⟩⟩,⟨⟨Z148,Z3405,Z7176,Z148⟩,⟨(R u49 (R u1 Z840 1) 49),Z4314,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5115,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2358 109),Z6114,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3616,(R Z7403 u80 80),(R Z347 u72 72)⟩,⟨Z1139,(R Z4736 u72 72),Z1139,Z1139⟩,⟨Z1824,Z5266,Z1824,Z1824⟩,⟨(R u49 Z2531 49),Z6434,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z506,Z3875,Z7536,Z506⟩,⟨(R u93 Z1293 93),(R Z4842 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1982 39),Z5431,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u127 Z2828 127),(R Z6781 u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3183,Z7022,(R u65 Z31 65)⟩,⟨Z692,Z4166,Z692,Z692⟩,⟨(R Z1460 u84 84),Z5015,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2237 u108 108),Z5796,(R Z2237 u108 108),(R Z2237 u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3458,Z7227,(R u1 Z195 1)⟩,⟨(R Z930 u84 84),Z4388,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1653 u80 80),Z5146,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6187,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z364,Z3672,(R Z7426 u80 80),Z364⟩,⟨Z1169,(R Z4758 u72 72),Z1169,Z1169⟩,⟨Z1847,(R (R Z5320 u20 20) u84 84),Z1847,Z1847⟩,⟨(R u49 Z2578 49),Z6534,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z533,(R Z3983 u72 72),Z7588,Z533⟩,⟨Z1342,(R Z4884 u72 72),Z1342,Z1342⟩,⟨Z2030,Z5476,Z2030,Z2030⟩,⟨(R u64 (R u56 Z2858 56) 64),Z6820,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3280 64),(R Z7074 u80 80),(R u65 Z64 65)⟩,⟨Z750,Z4220,Z750,Z750⟩,⟨(R u93 Z1496 93),Z5062,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R u44 Z2267 44) u60 60),Z5974,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩⟩,⟨⟨Z261,Z3501,(R Z7293 u80 80),Z261⟩,⟨(R Z986 u84 84),Z4532,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1734,(R (R Z5195 u20 20) u84 84),Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z6274,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3732,(R Z7455 u80 80),(R u1 Z415 1)⟩,⟨Z1193,(R (R (R Z4784 u20 20) u72 72) u84 84),Z1193,Z1193⟩,⟨(R u109 Z1905 109),(R (R Z5347 u20 20) u84 84),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),Z6658,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z560,(R Z4022 u72 72),Z7648,Z560⟩,⟨Z1359,Z4919,Z1359,Z1359⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5533,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R Z2969 u60 60),Z6851,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3351,Z7109,(R u1 Z102 1)⟩,⟨Z786,(R (R Z4266 u20 20) u84 84),Z786,Z786⟩,⟨(R u93 Z1531 93),(R (R Z5086 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),Z6046,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3574,Z7335,(R Z296 u72 72)⟩,⟨Z1116,Z4614,Z1116,Z1116⟩,⟨(R u39 Z1770 39),Z5229,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2514 113),Z6354,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z479,Z3826,Z7508,Z479⟩,⟨(R u56 Z1216 56),(R Z4804 u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1956,(R (R Z5377 u20 20) u84 84),Z1956,Z1956⟩,⟨Z2768,Z6736,Z2768,Z2768⟩⟩,⟨⟨Z577,(R (R Z4060 u20 20) u84 84),Z7692,Z577⟩,⟨Z1390,(R (R Z4943 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u44 Z2151 44),Z5618,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3020 u60 60) u63 63),(R Z6917 u80 80),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3093 124),Z6983,(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4126 u20 20) u84 84),Z7783,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1425,Z4989,Z1425,Z1425⟩,⟨(R u44 Z2197 44),Z5719,(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨(R Z165 u20 20),Z3418,(R Z7188 u80 80),(R Z165 u20 20)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4330,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),Z5121,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2362 109),Z6130,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3633,(R Z7411 u80 80),(R (R Z351 u72 72) u103 103)⟩,⟨Z1143,(R Z4741 u72 72),Z1143,Z1143⟩,⟨Z1828,Z5279,Z1828,Z1828⟩,⟨(R u113 Z2551 113),Z6462,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z510,Z3879,Z7542,Z510⟩,⟨Z1310,(R Z4849 u72 72),Z1310,Z1310⟩,⟨(R u39 Z1987 39),Z5441,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R Z6785 u80 80),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3207 u125 125) u128 128),Z7039,(R u1 Z36 1)⟩,⟨Z714,Z4172,Z714,Z714⟩,⟨(R u29 Z1476 29),Z5024,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u44 Z2243 44),Z5841,(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨(R u65 Z221 65),Z3464,Z7232,(R u65 Z221 65)⟩,⟨Z934,Z4442,Z934,Z934⟩,⟨(R (R Z1657 u80 80) u128 128),Z5155,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6202,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z368,Z3680,(R Z7431 u80 80),Z368⟩,⟨Z1177,(R Z4766 u72 72),Z1177,Z1177⟩,⟨Z1854,(R (R Z5329 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u49 Z2589 49),Z6554,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z539,(R Z3990 u72 72),Z7600,Z539⟩,⟨Z1347,Z4904,Z1347,Z1347⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5501,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨Z2893,Z6825,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3318,(R Z7080 u80 80),(R u65 Z68 65)⟩,⟨(R Z772 u80 80),Z4234,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1502 29),Z5068,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2300 45),Z5990,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z268,Z3527,(R Z7298 u80 80),Z268⟩,⟨(R u93 Z1070 93),Z4547,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1749,(R (R Z5199 u20 20) u84 84),Z1749,Z1749⟩,⟨(R u49 Z2496 49),(R Z6298 u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3739,(R Z7475 u80 80),(R u65 Z446 65)⟩,⟨Z1197,(R (R (R Z4788 u20 20) u72 72) u84 84),Z1197,Z1197⟩,⟨Z1928,(R (R Z5354 u20 20) u84 84),Z1928,Z1928⟩,⟨(R u124 Z2668 124),Z6678,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z564,(R Z4028 u72 72),Z7654,Z564⟩,⟨Z1368,Z4926,Z1368,Z1368⟩,⟨(R u45 Z2084 45),Z5540,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z2976 124),Z6875,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3357,Z7116,(R u65 Z116 65)⟩,⟨Z790,(R (R Z4274 u20 20) u84 84),Z790,Z790⟩,⟨(R u93 Z1535 93),Z5091,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2330 45),Z6062,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z300,Z3585,Z7344,Z300⟩,⟨Z1122,Z4652,Z1122,Z1122⟩,⟨Z1811,Z5240,Z1811,Z1811⟩,⟨(R u113 Z2518 113),Z6369,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z483,Z3847,Z7514,Z483⟩,⟨Z1229,(R Z4814 u72 72),Z1229,Z1229⟩,⟨Z1963,(R (R Z5385 u20 20) u84 84),Z1963,Z1963⟩,⟨Z2778,Z6742,Z2778,Z2778⟩⟩,⟨⟨(R u44 Z581 44),Z4082,Z7700,(R u44 Z581 44)⟩,⟨Z1394,(R (R Z4950 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2170,Z5632,Z2170,Z2170⟩,⟨(R Z3025 u63 63),(R Z6935 u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 (R Z3102 u108 108) 124),Z6995,(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4146,Z7791,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1440,Z4997,Z1440,Z1440⟩,⟨Z2215,Z5733,Z2215,Z2215⟩⟩,⟨⟨Z182,Z3427,(R Z7197 u80 80),Z182⟩,⟨Z901,Z4361,Z901,Z901⟩,⟨Z1618,Z5132,Z1618,Z1618⟩,⟨Z2382,Z6146,Z2382,Z2382⟩⟩,⟨⟨Z356,Z3641,(R Z7415 u80 80),Z356⟩,⟨Z1147,(R Z4746 u72 72),Z1147,Z1147⟩,⟨(R u44 Z1832 44),Z5296,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2555 113),Z6482,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z516,(R Z3973 u72 72),Z7559,Z516⟩,⟨Z1322,(R Z4854 u72 72),Z1322,Z1322⟩,⟨(R u39 Z1995 39),Z5455,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u64 (R u56 Z2848 56) 64),Z6796,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3255 127),Z7063,(R u1 Z40 1)⟩,⟨(R Z720 u80 80),(R (R Z4190 u20 20) u84 84),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1485 93),Z5042,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u44 Z2249 44),Z5907,(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨(R u65 Z233 65),Z3488,Z7239,(R u65 Z233 65)⟩,⟨(R Z958 u20 20),Z4518,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5163,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u44 Z2453 44),(R Z6234 u80 80),(R u44 Z2453 44),(R u44 Z2453 44)⟩⟩,⟨⟨Z372,Z3707,(R Z7436 u80 80),Z372⟩,⟨Z1182,(R Z4772 u72 72),Z1182,Z1182⟩,⟨Z1863,(R (R Z5335 u20 20) u84 84),Z1863,Z1863⟩,⟨(R u113 Z2603 113),Z6578,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z544,(R Z3996 u72 72),Z7634,Z544⟩,⟨Z1351,Z4908,Z1351,Z1351⟩,⟨(R u56 Z2042 56),Z5516,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u113 Z2928 113),Z6834,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z88,Z3323,Z7085,Z88⟩,⟨Z778,Z4248,Z778,Z778⟩,⟨(R u29 Z1507 29),(R (R Z5075 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),Z6010,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z282,Z3536,Z7308,Z282⟩,⟨Z1091,Z4566,Z1091,Z1091⟩,⟨Z1755,(R (R Z5206 u20 20) u84 84),Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R Z6310 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z460,Z3765,Z7493,Z460⟩,⟨Z1201,(R (R (R Z4793 u20 20) u72 72) u84 84),Z1201,Z1201⟩,⟨Z1943,(R (R Z5364 u20 20) u84 84),Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z6716 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z568,(R Z4042 u72 72),Z7658,Z568⟩,⟨Z1377,Z4932,Z1377,Z1377⟩,⟨(R u109 Z2121 109),Z5567,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2986 124),Z6889,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,Z7134,(R u65 Z126 65)⟩,⟨Z794,(R (R Z4290 u20 20) u84 84),Z794,Z794⟩,⟨(R u29 Z1555 29),Z5097,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),Z6078,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u39 Z309 39),Z3591,Z7364,(R u39 Z309 39)⟩,⟨Z1128,Z4667,Z1128,Z1128⟩,⟨Z1815,Z5247,Z1815,Z1815⟩,⟨(R u49 Z2523 49),Z6382,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z491,Z3855,Z7525,Z491⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z4824 u72 72),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1969,(R (R Z5401 u20 20) u84 84),Z1969,Z1969⟩,⟨(R Z2782 u120 120),(R Z6749 u80 80),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u44 Z585 44),Z4095,Z7725,(R u44 Z585 44)⟩,⟨Z1402,Z4964,Z1402,Z1402⟩,⟨Z2180,Z5657,Z2180,Z2180⟩,⟨(R u127 (R u124 Z3030 124) 127),(R Z6942 u80 80),(R u127 (R u124 Z3030 124) 127),(R u127 (R u124 Z3030 124) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3035 124),Z6959,(R u1 Z5 1)⟩,⟨(R (R Z613 u80 80) u108 108),Z4104,Z7742,(R (R Z613 u80 80) u108 108)⟩,⟨Z1409,Z4974,Z1409,Z1409⟩,⟨(R Z2186 u108 108),Z5693,(R Z2186 u108 108),(R Z2186 u108 108)⟩⟩,⟨⟨Z139,Z3395,Z7148,Z139⟩,⟨Z799,(R (R Z4305 u20 20) u84 84),Z799,Z799⟩,⟨(R u93 Z1580 93),Z5109,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2339 45),Z6102,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z321,Z3613,(R Z7400 u80 80),Z321⟩,⟨Z1135,(R Z4733 u72 72),Z1135,Z1135⟩,⟨Z1821,Z5261,Z1821,Z1821⟩,⟨(R u49 Z2528 49),Z6418,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z501,Z3868,Z7533,Z501⟩,⟨(R u93 Z1286 93),(R Z4833 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z5425,Z1975,Z1975⟩,⟨Z2787,Z6767,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 (R u29 Z3125 29) 45),Z7006,(R u65 Z28 65)⟩,⟨Z684,Z4156,Z684,Z684⟩,⟨(R u124 Z1452 124),Z5007,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2233,Z5754,Z2233,Z2233⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3454,Z7211,(R (R Z192 u72 72) u84 84)⟩,⟨Z908,Z4382,Z908,Z908⟩,⟨Z1627,Z5141,Z1627,Z1627⟩,⟨(R u45 Z2395 45),Z6182,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z361,Z3649,(R Z7423 u80 80),Z361⟩,⟨Z1160,(R Z4754 u72 72),Z1160,Z1160⟩,⟨Z1837,(R (R Z5316 u20 20) u84 84),Z1837,Z1837⟩,⟨Z2575,Z6510,Z2575,Z2575⟩⟩,⟨⟨Z525,(R Z3979 u72 72),Z7573,Z525⟩,⟨Z1335,(R Z4869 u72 72),Z1335,Z1335⟩,⟨(R u39 Z2001 39),Z5466,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u64 (R u56 Z2854 56) 64),Z6813,(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R Z3263 u125 125) 127),(R Z7071 u80 80),(R u1 Z45 1)⟩,⟨Z745,Z4212,Z745,Z745⟩,⟨(R u93 Z1491 93),Z5059,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2264 44),Z5962,(R u44 Z2264 44),(R u44 Z2264 44)⟩⟩,⟨⟨Z255,Z3496,Z7262,Z255⟩,⟨(R Z983 u84 84),Z4528,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5185,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6258,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z379,Z3727,(R Z7447 u80 80),Z379⟩,⟨Z1190,(R Z4778 u72 72),Z1190,Z1190⟩,⟨(R Z1869 u108 108),(R (R Z5343 u20 20) u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2614 113),Z6610,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z551,(R Z4008 u72 72),Z7644,Z551⟩,⟨Z1356,Z4914,Z1356,Z1356⟩,⟨(R u56 Z2050 56),Z5526,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2946,Z6845,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3335,Z7092,(R u1 Z99 1)⟩,⟨Z783,(R (R Z4260 u20 20) u84 84),Z783,Z783⟩,⟨(R u93 Z1528 93),(R (R Z5081 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),Z6034,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z293,Z3547,Z7332,Z293⟩,⟨Z1111,Z4595,Z1111,Z1111⟩,⟨Z1762,Z5223,Z1762,Z1762⟩,⟨(R u113 Z2511 113),(R Z6330 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z472,Z3799,Z7504,Z472⟩,⟨(R u56 Z1210 56),(R Z4801 u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1950,(R (R Z5373 u20 20) u84 84),Z1950,Z1950⟩,⟨(R u56 Z2749 56),Z6723,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u44 Z574 44),Z4056,Z7680,(R u44 Z574 44)⟩,⟨Z1386,(R (R Z4940 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2146,Z5603,Z2146,Z2146⟩,⟨Z2997,(R Z6902 u80 80),Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3080 124),Z6974,(R u1 Z11 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z4122,Z7770,(R (R Z617 u80 80) u108 108)⟩,⟨Z1414,Z4982,Z1414,Z1414⟩,⟨(R u44 Z2193 44),Z5712,(R u44 Z2193 44),(R u44 Z2193 44)⟩⟩,⟨⟨(R Z162 u20 20),Z3412,Z7177,(R Z162 u20 20)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4326,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5116,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2359 109),Z6118,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3617,(R Z7405 u80 80),(R (R Z348 u72 72) u103 103)⟩,⟨Z1140,(R Z4738 u72 72),Z1140,Z1140⟩,⟨Z1825,Z5271,Z1825,Z1825⟩,⟨(R u49 Z2532 49),Z6450,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z507,Z3876,Z7537,Z507⟩,⟨Z1304,(R Z4843 u72 72),Z1304,Z1304⟩,⟨(R u39 Z1983 39),Z5432,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u127 Z2831 127),(R Z6782 u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3201,Z7029,(R u65 Z32 65)⟩,⟨Z694,Z4167,Z694,Z694⟩,⟨(R u29 Z1468 29),Z5016,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2238 u108 108),Z5797,(R Z2238 u108 108),(R Z2238 u108 108)⟩⟩,⟨⟨(R u1 Z206 1),Z3460,Z7228,(R u1 Z206 1)⟩,⟨(R Z931 u84 84),Z4422,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1654 u128 128),Z5148,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u109 Z2412 109),Z6190,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z365,Z3675,(R Z7428 u80 80),Z365⟩,⟨Z1170,(R Z4759 u72 72),Z1170,Z1170⟩,⟨Z1848,(R (R Z5321 u20 20) u84 84),Z1848,Z1848⟩,⟨(R u49 Z2579 49),Z6538,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z534,(R Z3984 u72 72),Z7592,Z534⟩,⟨Z1343,(R Z4887 u72 72),Z1343,Z1343⟩,⟨(R u39 Z2032 39),Z5479,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2859 56),Z6821,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u56 Z3284 56) 64),(R Z7076 u80 80),(R u65 Z65 65)⟩,⟨Z767,Z4227,Z767,Z767⟩,⟨(R (R u93 Z1499 93) u125 125),Z5064,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R u44 Z2268 44) u60 60),Z5978,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩⟩,⟨⟨Z262,Z3503,(R Z7294 u80 80),Z262⟩,⟨Z988,Z4534,Z988,Z988⟩,⟨Z1735,(R (R Z5196 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u49 Z2492 49),Z6278,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z429,Z3733,(R Z7456 u80 80),Z429⟩,⟨Z1194,(R (R (R Z4785 u20 20) u72 72) u84 84),Z1194,Z1194⟩,⟨(R u109 Z1906 109),(R (R Z5350 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2628,Z6662,Z2628,Z2628⟩⟩,⟨⟨Z561,(R Z4024 u72 72),Z7649,Z561⟩,⟨Z1360,(R (R Z4921 u20 20) u84 84),Z1360,Z1360⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5535,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z2972 u60 60),Z6853,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3352,Z7110,(R u1 Z103 1)⟩,⟨Z787,(R (R Z4270 u20 20) u84 84),Z787,Z787⟩,⟨(R u93 Z1532 93),Z5088,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2326 109),Z6050,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3575,Z7337,(R Z297 u72 72)⟩,⟨Z1118,Z4615,Z1118,Z1118⟩,⟨Z1789,Z5230,Z1789,Z1789⟩,⟨(R u113 Z2515 113),Z6358,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z480,Z3827,Z7509,Z480⟩,⟨(R u56 Z1217 56),(R Z4806 u72 72),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1957,(R (R Z5380 u20 20) u84 84),Z1957,Z1957⟩,⟨Z2769,Z6737,Z2769,Z2769⟩⟩,⟨⟨(R u44 Z578 44),Z4062,Z7694,(R u44 Z578 44)⟩,⟨Z1391,(R (R Z4945 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u44 Z2152 44),Z5619,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z3022 u60 60) u63 63),Z6920,(R (R Z3022 u60 60) u63 63),(R (R Z3022 u60 60) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6984,(R u65 Z20 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4128 u20 20) u84 84),Z7784,(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1437 u20 20) u60 60),Z4991,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u44 Z2198 44),Z5720,(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨(R Z166 u20 20),Z3420,(R Z7190 u80 80),(R Z166 u20 20)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4334,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5122,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2363 109),Z6134,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3635,(R Z7412 u80 80),(R Z352 u103 103)⟩,⟨Z1144,(R Z4742 u72 72),Z1144,Z1144⟩,⟨(R u44 Z1829 44),Z5280,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2552 113),Z6470,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z511,Z3881,Z7543,Z511⟩,⟨Z1315,(R Z4850 u72 72),Z1315,Z1315⟩,⟨(R u39 Z1989 39),Z5445,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z6787 u80 80),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3208 u125 125) u128 128),(R Z7053 u80 80),(R u1 Z37 1)⟩,⟨Z715,Z4182,Z715,Z715⟩,⟨(R u29 Z1477 29),Z5027,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u44 Z2244 44),Z5855,(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨(R u65 Z226 65),Z3465,Z7233,(R u65 Z226 65)⟩,⟨Z936,Z4470,Z936,Z936⟩,⟨(R (R Z1658 u80 80) u128 128),Z5158,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2435,Z6210,Z2435,Z2435⟩⟩,⟨⟨Z369,Z3682,(R Z7432 u80 80),Z369⟩,⟨Z1179,(R (R (R Z4768 u20 20) u72 72) u84 84),Z1179,Z1179⟩,⟨Z1856,(R (R Z5330 u20 20) u84 84),Z1856,Z1856⟩,⟨(R u49 Z2590 49),Z6558,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z541,(R Z3991 u72 72),Z7602,Z541⟩,⟨Z1348,(R (R Z4905 u20 20) u84 84),Z1348,Z1348⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5510,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u49 Z2895 49),Z6826,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3319,Z7082,(R u65 Z69 65)⟩,⟨(R Z773 u80 80),Z4236,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1503 29),Z5071,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2304 45),Z5994,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z269,Z3528,(R Z7299 u80 80),Z269⟩,⟨(R u93 Z1076 93),Z4548,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1751,(R (R Z5201 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u49 Z2497 49),(R Z6301 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3741,(R Z7481 u80 80),(R u65 Z447 65)⟩,⟨Z1198,(R (R (R Z4789 u20 20) u72 72) u84 84),Z1198,Z1198⟩,⟨Z1936,(R (R Z5357 u20 20) u84 84),Z1936,Z1936⟩,⟨(R (R Z2677 u84 84) u120 120),Z6681,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z565,(R Z4030 u72 72),Z7655,Z565⟩,⟨Z1369,Z4928,Z1369,Z1369⟩,⟨(R u109 Z2110 109),Z5545,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2983 124),Z6876,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3359,Z7119,(R u65 Z117 65)⟩,⟨Z791,(R (R Z4278 u20 20) u84 84),Z791,Z791⟩,⟨(R u93 Z1536 93),Z5093,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2331 45),Z6066,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z303,Z3586,Z7351,Z303⟩,⟨Z1124,Z4654,Z1124,Z1124⟩,⟨(R Z1812 u103 103),Z5241,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2519 113),Z6370,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z485,Z3848,Z7518,Z485⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4815 u72 72),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1965,(R (R Z5388 u20 20) u84 84),Z1965,Z1965⟩,⟨Z2779,Z6743,Z2779,Z2779⟩⟩,⟨⟨Z582,Z4087,Z7702,Z582⟩,⟨Z1395,Z4953,Z1395,Z1395⟩,⟨Z2171,Z5633,Z2171,Z2171⟩,⟨(R u127 (R u124 Z3026 124) 127),(R Z6938 u80 80),(R u127 (R u124 Z3026 124) 127),(R u127 (R u124 Z3026 124) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6996,(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4147,Z7810,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u124 Z1443 124),Z5000,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2229,Z5736,Z2229,Z2229⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3428,(R Z7199 u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z904 u20 20),Z4362,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1623,Z5133,Z1623,Z1623⟩,⟨(R u45 Z2383 45),Z6150,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z357,Z3642,(R Z7417 u80 80),Z357⟩,⟨Z1148,(R Z4749 u72 72),Z1148,Z1148⟩,⟨(R u44 Z1833 44),Z5298,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2556 113),Z6486,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z518,(R Z3974 u72 72),Z7562,Z518⟩,⟨Z1323,(R Z4857 u72 72),Z1323,Z1323⟩,⟨(R u39 Z1996 39),Z5457,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u64 (R u56 Z2849 56) 64),Z6797,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7065,(R u1 Z41 1)⟩,⟨(R Z721 u80 80),(R (R Z4192 u20 20) u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1486 93),Z5045,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2251 44),Z5935,(R u44 Z2251 44),(R u44 Z2251 44)⟩⟩,⟨⟨Z244,Z3489,Z7248,Z244⟩,⟨(R Z959 u20 20),Z4519,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5172,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u64 (R u44 Z2454 44) 64),Z6238,(R u64 (R u44 Z2454 44) 64),(R u64 (R u44 Z2454 44) 64)⟩⟩,⟨⟨Z373,Z3716,(R Z7438 u80 80),Z373⟩,⟨Z1183,(R Z4773 u72 72),Z1183,Z1183⟩,⟨(R Z1865 u108 108),(R (R Z5338 u20 20) u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2604 113),Z6582,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z545,(R Z3998 u72 72),Z7635,Z545⟩,⟨Z1352,Z4909,Z1352,Z1352⟩,⟨(R u56 Z2044 56),Z5519,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u113 Z2933 113),Z6839,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3324,Z7086,(R u1 Z89 1)⟩,⟨Z779,(R (R Z4254 u20 20) u84 84),Z779,Z779⟩,⟨(R u29 Z1508 29),(R (R Z5076 u20 20) u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),Z6014,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z283,Z3538,Z7311,Z283⟩,⟨Z1095,Z4568,Z1095,Z1095⟩,⟨Z1756,Z5213,Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R Z6311 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z465,Z3773,Z7497,Z465⟩,⟨Z1203,(R (R (R Z4794 u20 20) u72 72) u84 84),Z1203,Z1203⟩,⟨Z1945,(R (R Z5366 u20 20) u84 84),Z1945,Z1945⟩,⟨(R u113 Z2720 113),Z6719,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u44 Z569 44),(R Z4043 u72 72),Z7661,(R u44 Z569 44)⟩,⟨Z1380,Z4935,Z1380,Z1380⟩,⟨(R u109 Z2122 109),Z5579,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2987 124),Z6890,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3382,Z7137,(R u65 Z127 65)⟩,⟨Z795,(R (R Z4293 u20 20) u84 84),Z795,Z795⟩,⟨(R u29 Z1556 29),Z5100,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2335 45),Z6082,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u39 Z310 39),Z3593,Z7367,(R u39 Z310 39)⟩,⟨Z1131,Z4676,Z1131,Z1131⟩,⟨(R Z1817 u103 103),Z5252,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2524 49),Z6386,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z496,Z3856,Z7526,Z496⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z4826 u72 72),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨Z1971,(R (R Z5403 u20 20) u84 84),Z1971,Z1971⟩,⟨(R Z2783 u120 120),Z6752,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z593,Z4096,Z7735,Z593⟩,⟨Z1403,Z4966,Z1403,Z1403⟩,⟨Z2182,Z5658,Z2182,Z2182⟩,⟨(R u127 (R u124 Z3031 124) 127),Z6947,(R u127 (R u124 Z3031 124) 127),(R u127 (R u124 Z3031 124) 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3037 127),Z6966,(R u1 Z7 1)⟩,⟨(R (R Z614 u80 80) u108 108),Z4114,Z7760,(R (R Z614 u80 80) u108 108)⟩,⟨Z1410,Z4977,Z1410,Z1410⟩,⟨(R Z2188 u108 108),Z5700,(R Z2188 u108 108),(R Z2188 u108 108)⟩⟩,⟨⟨Z141,Z3397,Z7165,Z141⟩,⟨Z802,(R (R Z4306 u20 20) u84 84),Z802,Z802⟩,⟨(R u93 Z1581 93),Z5110,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),Z6106,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z340,Z3614,(R Z7401 u80 80),Z340⟩,⟨Z1137,(R Z4734 u72 72),Z1137,Z1137⟩,⟨Z1822,Z5262,Z1822,Z1822⟩,⟨(R u49 Z2529 49),Z6426,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z502,Z3873,Z7534,Z502⟩,⟨(R u93 Z1287 93),(R Z4836 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,Z5426,Z1976,Z1976⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6768,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3158,Z7010,(R u65 Z29 65)⟩,⟨Z686,Z4162,Z686,Z686⟩,⟨(R u124 Z1455 124),Z5010,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2235,Z5768,Z2235,Z2235⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3455,Z7215,(R (R Z193 u72 72) u84 84)⟩,⟨Z926,Z4383,Z926,Z926⟩,⟨Z1637,Z5142,Z1637,Z1637⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6185,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z362,Z3651,(R Z7424 u80 80),Z362⟩,⟨Z1165,(R Z4755 u72 72),Z1165,Z1165⟩,⟨(R u44 Z1838 44),(R (R Z5317 u20 20) u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2576 49),Z6514,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z528,(R Z3980 u72 72),Z7574,Z528⟩,⟨Z1336,(R Z4871 u72 72),Z1336,Z1336⟩,⟨(R u39 Z2002 39),Z5474,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z6818,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 (R u56 Z3278 56) 64),(R Z7072 u80 80),(R u65 Z62 65)⟩,⟨Z747,Z4214,Z747,Z747⟩,⟨(R u93 Z1493 93),Z5060,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R u44 Z2265 44) u60 60),Z5966,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩⟩,⟨⟨Z256,Z3498,Z7284,Z256⟩,⟨(R Z984 u84 84),Z4530,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1712,(R (R Z5193 u20 20) u84 84),Z1712,Z1712⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6262,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩⟩,⟨⟨Z406,Z3729,(R Z7448 u80 80),Z406⟩,⟨Z1191,(R Z4779 u72 72),Z1191,Z1191⟩,⟨(R Z1870 u108 108),(R (R Z5345 u20 20) u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2615 113),Z6614,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z557,(R Z4015 u72 72),Z7646,Z557⟩,⟨Z1357,Z4915,Z1357,Z1357⟩,⟨Z2067,Z5527,Z2067,Z2067⟩,⟨Z2965,Z6848,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3337,Z7093,(R u1 Z100 1)⟩,⟨Z784,(R (R Z4262 u20 20) u84 84),Z784,Z784⟩,⟨(R u93 Z1529 93),(R (R Z5082 u20 20) u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2321 109),Z6038,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3566,Z7333,(R Z294 u72 72)⟩,⟨Z1112,Z4599,Z1112,Z1112⟩,⟨Z1763,Z5224,Z1763,Z1763⟩,⟨(R u113 Z2512 113),(R Z6334 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z475,Z3800,Z7506,Z475⟩,⟨(R u56 Z1211 56),(R Z4802 u72 72),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1951,(R (R Z5375 u20 20) u84 84),Z1951,Z1951⟩,⟨(R u56 Z2750 56),Z6726,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4057 u20 20) u84 84),Z7688,(R u44 Z575 44)⟩,⟨Z1388,(R (R Z4941 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u44 Z2147 44),Z5606,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2999,Z6909,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3082 124),Z6976,(R u1 Z12 1)⟩,⟨Z618,Z4123,Z7771,Z618⟩,⟨Z1416,Z4984,Z1416,Z1416⟩,⟨(R u44 Z2194 44),Z5715,(R u44 Z2194 44),(R u44 Z2194 44)⟩⟩,⟨⟨Z163,Z3413,Z7183,Z163⟩,⟨(R u113 (R u65 Z866 65) 113),Z4327,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5118,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2360 109),Z6122,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3620,(R Z7406 u80 80),(R (R Z349 u72 72) u103 103)⟩,⟨Z1141,(R Z4739 u72 72),Z1141,Z1141⟩,⟨(R u44 Z1826 44),Z5275,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2549 113),Z6454,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z508,Z3877,Z7540,Z508⟩,⟨Z1307,(R Z4844 u72 72),Z1307,Z1307⟩,⟨(R u39 Z1984 39),Z5434,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6783 u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3205 u125 125) u128 128),Z7037,(R u65 Z34 65)⟩,⟨Z695,Z4168,Z695,Z695⟩,⟨(R u29 Z1470 29),Z5022,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2239 u108 108),Z5800,(R Z2239 u108 108),(R Z2239 u108 108)⟩⟩,⟨⟨(R u1 Z207 1),Z3462,Z7229,(R u1 Z207 1)⟩,⟨(R Z932 u84 84),Z4426,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5150,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6194,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z366,Z3677,(R Z7429 u80 80),Z366⟩,⟨Z1172,(R Z4761 u72 72),Z1172,Z1172⟩,⟨Z1850,(R (R Z5322 u20 20) u84 84),Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z6546,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z536,(R (R (R Z3986 u20 20) u72 72) u84 84),Z7594,Z536⟩,⟨Z1344,(R Z4889 u72 72),Z1344,Z1344⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5489,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z6823,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 (R (R Z3287 u60 60) u63 63) 64),(R Z7077 u80 80),(R u65 Z66 65)⟩,⟨Z768,Z4231,Z768,Z768⟩,⟨Z1500,Z5066,Z1500,Z1500⟩,⟨(R u45 Z2297 45),Z5982,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z263,Z3505,(R Z7295 u80 80),Z263⟩,⟨(R u29 Z1044 29),Z4536,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1736,(R (R Z5197 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u49 Z2493 49),Z6286,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3735,(R Z7458 u80 80),(R u65 Z434 65)⟩,⟨Z1195,(R (R (R Z4786 u20 20) u72 72) u84 84),Z1195,Z1195⟩,⟨(R Z1920 u103 103),(R (R Z5352 u20 20) u84 84),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6666,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z562,(R Z4025 u72 72),Z7650,Z562⟩,⟨Z1362,Z4924,Z1362,Z1362⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5536,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z2973 124),Z6857,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3353,Z7112,(R u1 Z104 1)⟩,⟨Z788,(R (R Z4271 u20 20) u84 84),Z788,Z788⟩,⟨(R u93 Z1533 93),Z5089,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6054,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z298,Z3581,Z7338,Z298⟩,⟨Z1119,Z4616,Z1119,Z1119⟩,⟨Z1799,Z5233,Z1799,Z1799⟩,⟨(R u113 Z2516 113),Z6362,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z481,Z3830,Z7510,Z481⟩,⟨(R u56 Z1221 56),(R Z4808 u72 72),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1961,(R (R Z5383 u20 20) u84 84),Z1961,Z1961⟩,⟨Z2770,Z6738,Z2770,Z2770⟩⟩,⟨⟨Z579,Z4070,Z7697,Z579⟩,⟨Z1392,(R (R Z4946 u20 20) u84 84),Z1392,Z1392⟩,⟨Z2156,Z5620,Z2156,Z2156⟩,⟨(R Z3023 u60 60),(R Z6932 u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u124 Z3100 124) u128 128),Z6987,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4132,Z7788,(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1438 u20 20) u60 60),Z4992,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u44 Z2199 44),Z5723,(R u44 Z2199 44),(R u44 Z2199 44)⟩⟩,⟨⟨(R Z167 u20 20),Z3422,(R Z7191 u80 80),(R Z167 u20 20)⟩,⟨Z883,Z4336,Z883,Z883⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5125,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2364 109),Z6138,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z354,Z3637,(R Z7413 u80 80),Z354⟩,⟨Z1145,(R Z4744 u72 72),Z1145,Z1145⟩,⟨Z1830,Z5283,Z1830,Z1830⟩,⟨(R u113 Z2553 113),Z6474,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z512,Z3892,Z7544,Z512⟩,⟨Z1318,(R Z4852 u72 72),Z1318,Z1318⟩,⟨(R u39 Z1990 39),Z5447,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2846 56),(R Z6788 u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3209 u125 125),Z7054,(R u1 Z38 1)⟩,⟨(R Z718 u80 80),Z4183,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1483 29),Z5037,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u44 Z2246 44),Z5879,(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨(R u65 Z227 65),Z3467,Z7235,(R u65 Z227 65)⟩,⟨Z954,Z4506,Z954,Z954⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5159,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u64 (R u44 Z2447 44) 64),Z6214,(R u64 (R u44 Z2447 44) 64),(R u64 (R u44 Z2447 44) 64)⟩⟩,⟨⟨Z370,Z3684,(R Z7434 u80 80),Z370⟩,⟨Z1180,(R Z4769 u72 72),Z1180,Z1180⟩,⟨Z1857,(R (R Z5331 u20 20) u84 84),Z1857,Z1857⟩,⟨(R u49 Z2591 49),Z6562,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z542,(R Z3992 u72 72),Z7625,Z542⟩,⟨Z1349,Z4906,Z1349,Z1349⟩,⟨(R u39 Z2039 39),Z5512,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u113 Z2921 113),Z6829,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3320,Z7083,(R u65 Z70 65)⟩,⟨(R Z774 u80 80),Z4246,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5073 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2307 45),Z5998,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z270,Z3531,(R Z7301 u80 80),Z270⟩,⟨(R u93 Z1077 93),Z4553,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1752,(R (R Z5202 u20 20) u84 84),Z1752,Z1752⟩,⟨(R u49 Z2498 49),(R Z6302 u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z455,Z3756,Z7489,Z455⟩,⟨Z1199,(R (R (R Z4790 u20 20) u72 72) u84 84),Z1199,Z1199⟩,⟨Z1937,(R (R Z5358 u20 20) u84 84),Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6682,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z566,(R Z4031 u72 72),Z7656,Z566⟩,⟨Z1370,Z4930,Z1370,Z1370⟩,⟨(R u109 Z2115 109),Z5552,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2984 124),(R Z6886 u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,Z7129,(R u65 Z118 65)⟩,⟨Z792,(R (R Z4280 u20 20) u84 84),Z792,Z792⟩,⟨Z1553,Z5095,Z1553,Z1553⟩,⟨(R u45 Z2332 45),Z6070,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z306,Z3587,Z7357,Z306⟩,⟨Z1125,Z4656,Z1125,Z1125⟩,⟨(R Z1813 u103 103),Z5242,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2521 113),Z6371,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z486,Z3850,Z7522,Z486⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z4817 u72 72),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z1966,(R (R Z5397 u20 20) u84 84),Z1966,Z1966⟩,⟨Z2780,Z6744,Z2780,Z2780⟩⟩,⟨⟨(R u44 Z583 44),Z4088,Z7703,(R u44 Z583 44)⟩,⟨Z1396,Z4955,Z1396,Z1396⟩,⟨Z2172,Z5636,Z2172,Z2172⟩,⟨(R u124 Z3028 124),(R Z6940 u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6998,(R u65 Z25 65)⟩,⟨Z671,Z4148,Z7835,Z671⟩,⟨(R u124 Z1446 124),Z5003,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2230,Z5738,Z2230,Z2230⟩⟩,⟨⟨(R Z189 u72 72),Z3430,Z7203,(R Z189 u72 72)⟩,⟨(R Z905 u20 20),Z4378,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u64 Z1624 64),Z5136,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6154,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z358,Z3644,(R Z7418 u80 80),Z358⟩,⟨Z1154,(R Z4751 u72 72),Z1154,Z1154⟩,⟨Z1834,Z5301,Z1834,Z1834⟩,⟨(R u113 Z2557 113),Z6494,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z519,(R Z3975 u72 72),Z7568,Z519⟩,⟨Z1327,(R Z4862 u72 72),Z1327,Z1327⟩,⟨(R u39 Z1998 39),Z5458,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2850 56),Z6798,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7068 u80 80),(R u1 Z42 1)⟩,⟨Z722,Z4199,Z722,Z722⟩,⟨(R u93 Z1487 93),Z5049,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2255 44),Z5939,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨Z247,Z3491,Z7251,Z247⟩,⟨(R Z960 u20 20),Z4520,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5173,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6242,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨Z375,Z3721,(R Z7439 u80 80),Z375⟩,⟨Z1184,(R Z4774 u72 72),Z1184,Z1184⟩,⟨(R Z1866 u108 108),(R (R Z5340 u20 20) u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2605 113),Z6586,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z546,(R Z4002 u72 72),Z7637,Z546⟩,⟨Z1353,Z4910,Z1353,Z1353⟩,⟨Z2045,Z5521,Z2045,Z2045⟩,⟨(R u113 Z2934 113),Z6840,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3325,Z7087,(R u1 Z90 1)⟩,⟨Z780,(R (R Z4256 u20 20) u84 84),Z780,Z780⟩,⟨(R u29 Z1509 29),(R (R Z5077 u20 20) u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),Z6018,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z290,Z3540,Z7312,Z290⟩,⟨Z1101,Z4582,Z1101,Z1101⟩,⟨Z1759,Z5216,Z1759,Z1759⟩,⟨(R u113 Z2508 113),(R Z6314 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z466,Z3793,Z7501,Z466⟩,⟨Z1204,(R (R (R Z4797 u20 20) u72 72) u84 84),Z1204,Z1204⟩,⟨Z1946,(R (R Z5367 u20 20) u84 84),Z1946,Z1946⟩,⟨(R Z2731 u125 125),Z6720,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z570,(R Z4044 u72 72),Z7673,Z570⟩,⟨Z1381,(R (R Z4937 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2133,Z5599,Z2133,Z2133⟩,⟨(R u124 Z2988 124),Z6892,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3385,Z7139,(R u65 Z128 65)⟩,⟨Z796,(R (R Z4294 u20 20) u84 84),Z796,Z796⟩,⟨(R u29 Z1564 29),Z5103,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2336 45),Z6086,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z314,Z3594,Z7390,Z314⟩,⟨Z1132,Z4686,Z1132,Z1132⟩,⟨Z1818,Z5253,Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z6402,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z497,Z3857,Z7527,Z497⟩,⟨Z1254,(R Z4827 u72 72),Z1254,Z1254⟩,⟨Z1972,(R (R Z5406 u20 20) u84 84),Z1972,Z1972⟩,⟨(R Z2784 u120 120),Z6753,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z594,Z4099,Z7736,Z594⟩,⟨Z1406,Z4967,Z1406,Z1406⟩,⟨(R Z2183 u108 108),Z5661,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 (R u124 Z3032 124) 127),Z6950,(R u127 (R u124 Z3032 124) 127),(R u127 (R u124 Z3032 124) 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37796 ok37796)
