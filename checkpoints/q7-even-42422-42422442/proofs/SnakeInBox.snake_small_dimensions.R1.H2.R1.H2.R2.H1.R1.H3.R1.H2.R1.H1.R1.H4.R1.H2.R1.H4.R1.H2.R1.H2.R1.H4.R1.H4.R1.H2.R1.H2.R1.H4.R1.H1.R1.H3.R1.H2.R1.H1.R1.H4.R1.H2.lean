import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s38198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 1153011674090078222) (lf 57349)) (node (lf 8486322024707295297670) (lf 7527091322972686172188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012041) (lf 9298167915131978907694) (lf 15638012041) (lf 15638012041)) (node (lf 2023655) (lf 936833944711200790) (lf 2023655) (lf 2023655))) (node (node (lf 109962438189188) (lf 3178861) (lf 7674593222366639472676) (lf 109962438189188)) (node (lf 3154468903) (lf 9371756724247253647390) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192781) (lf 9371954895824997842998) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 972885282054144068) (lf 1957999) (lf 1957999))) (node (node (lf 3557007381) (lf 1134993975838007326) (lf 1153049061109858372) (lf 3557007381)) (node (lf 65424767508519) (lf 9371765736944066543656) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564376776) (lf 138552827412566) (lf 14564376776) (lf 14564376776)) (node (lf 139104664576181) (lf 1152998479547695112) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14832345229) (lf 131948912214083) (lf 14832345229) (lf 14832345229)) (node (lf 4228243487) (lf 9298077842039919706156) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457315920) (lf 972862741059141644) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249067249) (lf 1153055654153191432) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 872488965) (lf 3162443) (lf 1153051256509267982) (lf 872488965)) (node (lf 57728185999397) (lf 1080949679992766492) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679563) (lf 9371846808334429126708) (lf 1679563) (lf 1679563)) (node (lf 128108474212521) (lf 1130504672546062372) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293049483) (lf 3228023) (lf 8781587017975575740452) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 1080950779504394270) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132506252353737) (lf 8855401035659521736776) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040911023) (lf 1044949473161969744) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691175955) (lf 918828887084392492) (lf 1153055658985029712) (lf 3691175955)) (node (lf 135801968418967) (lf 1144006672785244200) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 698136016694919176) (lf 1827019) (lf 1827019)) (node (lf 135805995245751) (lf 7969660047360073564168) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15033680028) (lf 16107044931) (lf 15033680028) (lf 15033680028)) (node (lf 17181425848) (lf 9371954890327439704108) (lf 17181425848) (lf 17181425848)) (node (lf 106994141370981130044981282) (lf 1130485979371716622) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 8707538819708075819020) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 7969876226739257507860) (lf 11074183301)) (node (lf 828755251310133384) (lf 139648446742556) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344237589254090412032012) (lf 9371909858729212428340) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930667) (lf 1130504672680280102) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9961448981879698046982) (lf 3408255) (lf 8781623047872106397734) (lf 9961448981879698046982)) (node (lf 7717969971) (lf 9372080983420424912926) (lf 7717969971) (lf 7717969971)) (node (lf 102762089264516544363790356) (lf 117661435084876) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 1130534362850115672) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963870386419851398) (lf 1144009971319988270) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107974313) (lf 7379481350381815316524) (lf 101717107974313) (lf 101717107974313)) (node (lf 6241820701) (lf 972862740790706184) (lf 6241820701) (lf 6241820701)) (node (lf 2089211) (lf 7674593206973476683784) (lf 2089211) (lf 2089211))) (node (node (lf 125905692598437) (lf 7527028272577902870556) (lf 125905692598437) (lf 125905692598437)) (node (lf 125357748953220) (lf 7379517380278345973806) (lf 125357748953220) (lf 125357748953220)) (node (lf 7047258149) (lf 1071941932995690510) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 7969876222341210996748) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171591) (lf 3440993) (lf 7969822184643240591382) (lf 1171591)) (node (lf 3020251173) (lf 9371720695450234617886) (lf 3020251173) (lf 3020251173)) (node (lf 8707854109071898083468) (lf 8265060179407863906358) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091621) (lf 882806692436803640) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5435924489) (lf 1080949679992627228) (lf 8560262128882793775160) (lf 5435924489)) (node (lf 101716973740197) (lf 8264925063722461151272) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134423) (lf 1135024762163740756) (lf 14430134423) (lf 14430134423)) (node (lf 16443662515) (lf 1108015261108060268) (lf 16443662515) (lf 16443662515))) (node (node (lf 1261056277933621256) (lf 1080973869248479299) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 2056371) (lf 7527091331768779194412) (lf 2056371) (lf 2056371)) (node (lf 6376054815) (lf 698139315498287116) (lf 6376054815) (lf 6376054815)) (node (lf 1139548161054703836) (lf 1153029265873731592) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88859811120685952419553314) (lf 9371720694350722990108) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259970569) (lf 8855355985369596788782) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 1044920335634071572) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 7674512145478718750734) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 7674674275065304383502) (lf 1106053)) (node (lf 22542605918217) (lf 109961632350236) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 9372026949020989390894) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 1130531059885998102) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9597722763) (lf 3342701) (lf 1153012775078117412) (lf 9597722763)) (node (lf 3154436111) (lf 8855256897381701435422) (lf 3154436111) (lf 3154436111)) (node (lf 7583965257) (lf 138550679928886) (lf 7583965257) (lf 7583965257)) (node (lf 13503521126143666995246) (lf 1062957274601717828) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46732801187861) (lf 774711505823563816) (lf 8560262142076933308496) (lf 46732801187861)) (node (lf 93694038668630720082395158) (lf 109962437656616) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761939) (lf 9372026976508780085344) (lf 761939) (lf 761939)) (node (lf 138554908754100) (lf 6124958618387998687240) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10551960965571011592206) (lf 138546787287107) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564847) (lf 1080958476085788716) (lf 1564847) (lf 1564847)) (node (lf 15101305049) (lf 1062934733606715404) (lf 15101305049) (lf 15101305049)) (node (lf 17249050849) (lf 7674485122781442850828) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 7969669061156398088212) (lf 2483134469)) (node (lf 7046766601) (lf 8265105201110486532124) (lf 7046766601) (lf 7046766601)) (node (lf 1663115) (lf 112162266251316) (lf 1663115) (lf 1663115)) (node (lf 8855486620552901755048) (lf 1130517866685792292) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112710479093893) (lf 3449251) (lf 8560262117887677497380) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 8855401012569777553438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 131954818023496) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856946281) (lf 1071971070926241872) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832447049751) (lf 1080958476085649452) (lf 8781713147352444665944) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 9371909852132142661672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 698140414741495816) (lf 2056403) (lf 2056403)) (node (lf 135805189939383) (lf 7674521149379438624776) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 417827) (lf 16912769148) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 138550008840236) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 1130494775464869902) (lf 1876131) (lf 1876131)) (node (lf 3490059) (lf 7674584201973245181964) (lf 3490059) (lf 3490059)))) (node (node (node (lf 1105927) (lf 3473751) (lf 9002947938064399990804) (lf 1105927)) (node (lf 1044936279962468488) (lf 8264898036627138740254) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306155323589) (lf 9371954894725486215220) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930605) (lf 1130517866820010022) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911367) (lf 711654507528044572) (lf 9076861025044543668262) (lf 96217938911367)) (node (lf 12282388627) (lf 774711500521963560) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 123158993305676) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507057856721) (lf 140754334449752) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5972877333) (lf 1008905279020490804) (lf 5972877333) (lf 5972877333)) (node (lf 516157) (lf 8264925065921484406828) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 1062934733338279944) (lf 15101305037) (lf 15101305037)) (node (lf 68727329366077) (lf 1153012773199069192) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 99517413499013) (lf 92369446043676) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646727) (lf 8264961095818015064110) (lf 1646727) (lf 1646727)) (node (lf 7852564549) (lf 140754333843470) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 9002947933666353479692) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3162467) (lf 7674728322658879438870) (lf 1122313)) (node (lf 59926403915789) (lf 783713202218582046) (lf 59926403915789) (lf 59926403915789)) (node (lf 1958097) (lf 1008906378532257846) (lf 1958097) (lf 1958097)) (node (lf 139104396091565) (lf 972878684984377400) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1543675923) (lf 1144000075715338268) (lf 9076861034940148318264) (lf 1543675923)) (node (lf 134702322573461) (lf 6715425583125804515368) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 1135039055815114836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 1130538762373087342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 221195) (lf 1144024264971190339) (lf 221195) (lf 221195)) (node (lf 1126004372394033306) (lf 9297978762848117375020) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 17114603743) (lf 738675560435449868) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902529118) (lf 9002947931467330224136) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 100617059377319) (lf 783712102706954268) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745161) (lf 1008901980485746734) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986815079) (lf 1071941933398343700) (lf 7986815079) (lf 7986815079)) (node (lf 3260711) (lf 6124994650483552600078) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 7969930266636251168782) (lf 1138823)) (node (lf 7046766631) (lf 7896125283639350624284) (lf 7046766631) (lf 7046766631)) (node (lf 119311039013001) (lf 7379517383576880857140) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282128667113555558440) (lf 1130534358420930582) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624500363) (lf 3285391) (lf 1153022670682914852) (lf 13624500363)) (node (lf 25841409253391) (lf 7527172388865490616350) (lf 25841409253391) (lf 25841409253391)) (node (lf 15101206733) (lf 8855355999663247949896) (lf 15101206733) (lf 15101206733)) (node (lf 132507192058031) (lf 1130537660042870852) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 810733704834072708) (lf 918826693899681832) (lf 1153040265822011472) (lf 810733704834072708)) (node (lf 135802102669491) (lf 8855355982071061905448) (lf 135802102669491) (lf 135802102669491)) (node (lf 680011) (lf 138554572243056) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 7969633025762309292040) (lf 2023543) (lf 2023543))) (node (node (lf 14966579351) (lf 1135024762163740739) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 8265105209906579554348) (lf 12819292319) (lf 12819292319)) (node (lf 17248821465) (lf 1098963530625744908) (lf 17248821465) (lf 17248821465)) (node (lf 3187075) (lf 6789068428839538032652) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3539277) (lf 1153012774004375572) (lf 4630814725)) (node (lf 128104447402149) (lf 8855446047466539712540) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 1080962874132299828) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 1062939682415673380) (lf 7449976939) (lf 7449976939))) (node (node (lf 918820095354028164) (lf 3391869) (lf 9076861023945032040484) (lf 918820095354028164)) (node (lf 7583686697) (lf 8855446048566051340318) (lf 7583686697) (lf 7583686697)) (node (lf 133055269986450) (lf 9372081006510169096264) (lf 133055269986450) (lf 133055269986450)) (node (lf 7584211049) (lf 1130538760359821392) (lf 7584211049) (lf 7584211049))) (node (node (lf 100615985488007) (lf 819750800632234030) (lf 1153052360986968152) (lf 100615985488007)) (node (lf 9076653869361651826838) (lf 9371954888128416448552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956932425629850) (lf 747682759421771784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1112522164304265398) (lf 6125057697579801018376) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1466531) (lf 1144052852273938499) (lf 1466531) (lf 1466531)) (node (lf 97926681079912863791333380) (lf 7527082325669036064814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1130511268139532302) (lf 1990891) (lf 1990891)) (node (lf 3391763) (lf 1153011673955860492) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 1153049057888632852) (lf 2617368583)) (node (lf 11745468587) (lf 6641602572536254922782) (lf 11745468587) (lf 11745468587)) (node (lf 130306960629957) (lf 138550545711156) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630956) (lf 1130531060959739942) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 783713206178758790) (lf 810733699330375708) (lf 8707746009480191049784) (lf 783713206178758790)) (node (lf 1482805) (lf 9297933724652820332584) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 9298239989218691383372) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1085498367919587536) (lf 1130534363923857512) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825377289) (lf 1144013272338382900) (lf 3825377289) (lf 3825377289)) (node (lf 1007679) (lf 7527082324569524437036) (lf 1007679) (lf 1007679)) (node (lf 14832738461) (lf 1098963530357309448) (lf 14832738461) (lf 14832738461)) (node (lf 14020088513050138345532) (lf 8560117987306438590472) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6641602578041397330052) (lf 6641602571436743295004) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1761415) (lf 900815588623450158) (lf 1761415) (lf 1761415)) (node (lf 16443580645) (lf 1130494775867523092) (lf 16443580645) (lf 16443580645)) (node (lf 3473695) (lf 9076770938758344933388) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899282953) (lf 3309923) (lf 1153035863883120662) (lf 4899282953)) (node (lf 130303739125901) (lf 9297942726354516951070) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663119) (lf 1144014369366638646) (lf 1663119) (lf 1663119)) (node (lf 130307497500845) (lf 1062950677531951160) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161191059) (lf 918821190502998046) (lf 8560226106682844512324) (lf 14161191059)) (node (lf 134702322458773) (lf 8264952085320225423400) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 1144052852273938516) (lf 6510288983) (lf 6510288983)) (node (lf 64329148440629) (lf 5239505895649074839560) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1269899) (lf 1008918473160097859) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 8265042159511796252716) (lf 4094009373) (lf 4094009373)) (node (lf 2089183) (lf 828739301008433164) (lf 2089183) (lf 2089183)) (node (lf 141304358953199) (lf 9002983960264349253640) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 127005875314855) (lf 95667980976156) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564270277) (lf 1144009971320127534) (lf 14564270277) (lf 14564270277)) (node (lf 7986798631) (lf 140754333892628) (lf 7986798631) (lf 7986798631)) (node (lf 3244337) (lf 6789140487533087719438) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335435) (lf 3408201) (lf 9002983963562884136974) (lf 1335435)) (node (lf 3825541157) (lf 9298077833243826683932) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 8265042163909842763828) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 140754333909014) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3020136461) (lf 3195253) (lf 1153029267752779812) (lf 3020136461)) (node (lf 131403384971431) (lf 7896125284738862252062) (lf 131403384971431) (lf 131403384971431)) (node (lf 16175079633) (lf 1080973869248577608) (lf 16175079633) (lf 16175079633)) (node (lf 17114718443) (lf 140750642700356) (lf 17114718443) (lf 17114718443))) (node (node (lf 810733704834072708) (lf 783720904101576748) (lf 8781713142954398154832) (lf 810733704834072708)) (node (lf 135802102669479) (lf 1008898681950863400) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 137999849668635) (lf 1810635) (lf 1810635)) (node (lf 13798732086116386390070) (lf 1152999579059339272) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1302685) (lf 1135030262339436640) (lf 1302685) (lf 1302685)) (node (lf 17114325151) (lf 9371909854331165917228) (lf 17114325151) (lf 17114325151)) (node (lf 876645) (lf 140746884603916) (lf 876645) (lf 876645)) (node (lf 3318163) (lf 1153002877862707212) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 8707691946493453205524) (lf 13221568645)) (node (lf 101716168319113) (lf 131951865233436) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 8265105214304626065460) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 1130537657895387172) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828892453707908) (lf 3506557) (lf 1153022670817132582) (lf 918828892453707908)) (node (lf 925737) (lf 9298239963929923944478) (lf 925737) (lf 925737)) (node (lf 64327403610133) (lf 1135019264605585484) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584161873) (lf 1130531064315183192) (lf 7584161873) (lf 7584161873))) (node (node (lf 819742003734659206) (lf 11678277678) (lf 9076861061328427384936) (lf 819742003734659206)) (node (lf 3825655849) (lf 138549740404776) (lf 3825655849) (lf 3825655849)) (node (lf 8389402717) (lf 882790748243132424) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 8560027915313891016712) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414891845003001860) (lf 86871887822876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 8855247898978539700270) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 1044920335231418382) (lf 1876069) (lf 1876069)) (node (lf 3424537) (lf 7969822179145682452492) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 7674584207470803320854) (lf 11208302727)) (node (lf 15772016811) (lf 8264916051025648255006) (lf 15772016811) (lf 15772016811)) (node (lf 8117504253868195217548) (lf 8265042165009354391606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873069) (lf 1130534359494672422) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 122889) (lf 85767544659996) (lf 8781587028970692018232) (lf 122889)) (node (lf 64325255864341) (lf 7379481348182792060968) (lf 64325255864341) (lf 64325255864341)) (node (lf 16577667287) (lf 9372081008709192351820) (lf 16577667287) (lf 16577667287)) (node (lf 1990771) (lf 1071986464089030764) (lf 1990771) (lf 1990771))) (node (node (lf 1261038683465875464) (lf 1135007169977540662) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1564827) (lf 8855247897879028072492) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 140747891343368) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131228) (lf 7674728314962298044424) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412526040113556504708) (lf 8264916049926136627228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 9371846805035894243374) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 936833944576983060) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 1153051256375050252) (lf 3195173) (lf 3195173)))) (node (node (node (lf 109960357789828) (lf 3260777) (lf 9003074039953478221846) (lf 109960357789828)) (node (lf 129753983303820) (lf 8264952079822667284510) (lf 129753983303820) (lf 129753983303820)) (node (lf 1071978771065159822) (lf 9371909859828724056118) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 8855504637150434525356) (lf 1130537659237564472) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7748434236364146507923) (lf 1008893184392585246) (lf 8560262135479863541828) (lf 7748434236364146507923)) (node (lf 1098977826827436180) (lf 7527091329569755938856) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973385289) (lf 9371954913417183887446) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101522781798452) (lf 7674476113383164837896) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10478164998020038606868) (lf 1135019264605519939) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 7896125292435443646508) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 882790748511567884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002353) (lf 9003074032256896827400) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6715398561535624495238) (lf 8855247889082935050268) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638077641) (lf 9298122879135705120814) (lf 15638077641) (lf 15638077641)) (node (lf 15638257831) (lf 1130494776001740822) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 8560027918612425900046) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 7674593210272011567118) (lf 286725)) (node (lf 1384489) (lf 8264961085922410414108) (lf 1384489) (lf 1384489)) (node (lf 119311039013061) (lf 9371954891426951331886) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 1130517865746268182) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3195245) (lf 7969741127546529169444) (lf 1006739467)) (node (lf 3154468879) (lf 7527091324072197799966) (lf 3154468879) (lf 3154468879)) (node (lf 6510223437) (lf 131953610063926) (lf 6510223437) (lf 6510223437)) (node (lf 69826572574767) (lf 1130522266879852612) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704491029) (lf 1144003926154002462) (lf 9076861041537218084932) (lf 5704491029)) (node (lf 65424767508503) (lf 7527172394363048755240) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159866687688) (lf 139652339056726) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104664461493) (lf 5460875831733246869512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990878240020267148) (lf 1335380) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341871) (lf 9371864818334892130348) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323098192) (lf 1130522263121756172) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17249067233) (lf 1153056753664835592) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1153056754067488782) (lf 1409359877)) (node (lf 57727112224777) (lf 10469670940) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 918833285667848244) (lf 15772262603) (lf 15772262603)) (node (lf 132506789159081) (lf 882795697320525860) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 112710479093899) (lf 3252619) (lf 9002947946860493013028) (lf 112710479093899)) (node (lf 1071952929991475342) (lf 10603888670) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1080987069898653896) (lf 117661166649416) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114718383) (lf 1130531063778312272) (lf 17114718383) (lf 17114718383))) (node (node (lf 3691241495) (lf 94563637682220) (lf 8707908156658962727000) (lf 3691241495)) (node (lf 105015642742935) (lf 8265105207707556298792) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 1130481580922486792) (lf 2056415) (lf 2056415)) (node (lf 140204310323415) (lf 8707529810309797806088) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 303139) (lf 1135039058432458864) (lf 303139) (lf 303139)) (node (lf 565315) (lf 131952938975276) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 738675560569667598) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 1153003977374351372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 1153029266679037972) (lf 13221666949)) (node (lf 1044936279962468516) (lf 9372080982320913285148) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827939109294114947084) (lf 8855446060660679245876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 882796796832153638) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938911371) (lf 3441023) (lf 1153040263003439142) (lf 96217938911371)) (node (lf 12282405043) (lf 6420241649148895789096) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 9298122895628379537484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074449) (lf 1130537661385048152) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026205551422750854) (lf 918833290969448500) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639145) (lf 7527055302971760164908) (lf 12416639145) (lf 12416639145)) (node (lf 8389369933) (lf 1130522262853320712) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 7969741112153366380552) (lf 2056435) (lf 2056435))) (node (node (lf 99517145063557) (lf 756690504942682140) (lf 99517145063557) (lf 99517145063557)) (node (lf 125358017388676) (lf 7527091332868290822190) (lf 125358017388676) (lf 125358017388676)) (node (lf 7852630117) (lf 1130534357884059662) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 1153029266142167052) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 8707691947592964833302) (lf 11208417415)) (node (lf 3020201997) (lf 6641611579735509680158) (lf 3020201997) (lf 3020201997)) (node (lf 1712331) (lf 8855355989767643299894) (lf 1712331) (lf 1712331)) (node (lf 132507057823949) (lf 1130511270958104632) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 663565) (lf 10940022812) (lf 1153040264211398712) (lf 663565)) (node (lf 134702591025331) (lf 95668786282536) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577716439) (lf 1144031961552699476) (lf 16577716439) (lf 16577716439)) (node (lf 16577880275) (lf 1130538762238869612) (lf 16577880275) (lf 16577880275))) (node (node (lf 237595) (lf 13423108168) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 819749695819005996) (lf 1400987) (lf 1400987)) (node (lf 8523603999) (lf 1130484879725854732) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 7969930263337716285448) (lf 2089087) (lf 2089087))) (node (node (lf 88859811084653856798556166) (lf 6641611578635998052380) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333810761) (lf 112161863598126) (lf 57730333810761) (lf 57730333810761)) (node (lf 9003074085041038983332) (lf 1130531059751780372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162407) (lf 7969660050658608447502) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 7969822180245194080270) (lf 1138821)) (node (lf 57727112241189) (lf 9298059818845317169180) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 138550143057966) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960349040712) (lf 1062934734277804054) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476770955) (lf 3162479) (lf 7674674287159932289060) (lf 11476770955)) (node (lf 7449468967) (lf 100066161770526) (lf 7449468967) (lf 7449468967)) (node (lf 7584096337) (lf 139650191573046) (lf 7584096337) (lf 7584096337)) (node (lf 16175194347) (lf 1130533261996294212) (lf 16175194347) (lf 16175194347))) (node (node (lf 83418980840616371454885892) (lf 783718705078321192) (lf 8707836094666878156880) (lf 83418980840616371454885892)) (node (lf 93696104730989123407855638) (lf 9298059825442386935848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007709) (lf 138553498501216) (lf 1007709) (lf 1007709)) (node (lf 134706416615604) (lf 6789041405042750504968) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10551960982613777399830) (lf 139646433132611) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564831) (lf 11543412780) (lf 1564831) (lf 1564831)) (node (lf 15101305041) (lf 1130533258238197772) (lf 15101305041) (lf 15101305041)) (node (lf 17248952545) (lf 7969633027961332547596) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630618117) (lf 3440973) (lf 8707538824106122330132) (lf 4630618117)) (node (lf 57728185999369) (lf 8855401011470265925660) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 9298077846437966217268) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 1130522264732368932) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835717) (lf 3187075) (lf 1153040262869221412) (lf 112711552835717)) (node (lf 385069) (lf 117658348077086) (lf 385069) (lf 385069)) (node (lf 16309215443) (lf 9372026963314640552008) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 1130534362313244752) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100615985488019) (lf 11544059948) (lf 9003074076237361938520) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 8855446054063609479208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 1130485978969063432) (lf 1728667) (lf 1728667)) (node (lf 1144050111280365782) (lf 7969669054559328321544) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1351843) (lf 16912449603) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 139649520484396) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 828747553117241358) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 8560027917512914272268) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 1153035863748902932) (lf 1543577607)) (node (lf 1044936279962452104) (lf 8855193846986918133790) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 114912724033677) (lf 131953475846196) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722466349) (lf 972868789379727398) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480967) (lf 774708756574732316) (lf 1153052357631524902) (lf 10671480967)) (node (lf 16308953267) (lf 7895981175048344272936) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 9298167931624653324364) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303419347153) (lf 1062977065811017832) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825393673) (lf 12080930868) (lf 3825393673) (lf 3825393673)) (node (lf 499739) (lf 8855220876281263800364) (lf 499739) (lf 499739)) (node (lf 16980386013) (lf 1130533257969762312) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 7231952413996934955016) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229502117) (lf 9297915703657241051164) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909065) (lf 100067235512366) (lf 15503909065) (lf 15503909065)) (node (lf 7852564517) (lf 1130485979774369812) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 1153035863212032012) (lf 3359007) (lf 3359007)))) (node (node (node (lf 73735) (lf 3195235) (lf 1153029266813255702) (lf 73735)) (node (lf 90673421238057828838834188) (lf 7895990176750040891422) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1712271) (lf 1080963973643927606) (lf 1712271) (lf 1712271)) (node (lf 132507057627309) (lf 1130522266074546232) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 82814444134824463330082835) (lf 783715955963707422) (lf 1153051259327840312) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 7379508369780556333096) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1144046255204073556) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 140754334629998) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 112155823800355) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 9371765739143089799212) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 1130493675819008012) (lf 1827031) (lf 1827031)) (node (lf 14093884496544902529086) (lf 1153035862943596552) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 96218610196615) (lf 7895990175650529263644) (lf 96218610196615) (lf 96218610196615)) (node (lf 12101460473106039078920) (lf 1080959575597416494) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7047274535) (lf 1130537656821645332) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 6789077437138304417806) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 8560226076996030562318) (lf 1204359)) (node (lf 31338833174537) (lf 8265060165114212745244) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035209) (lf 8264961099116549947444) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282160193960348811304) (lf 1130537656955863062) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7453250302387237781643) (lf 3309935) (lf 7674728330355460833316) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 8265042151815214858270) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948557) (lf 112163608428616) (lf 16174948557) (lf 16174948557)) (node (lf 17114734831) (lf 1107993270875504708) (lf 17114734831) (lf 17114734831))) (node (node (lf 85771907383428) (lf 1080956277062172707) (lf 8707908152260916215888) (lf 85771907383428)) (node (lf 105015777091751) (lf 112161460944936) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608356753915930) (lf 139654083887216) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975260759) (lf 8559928836122088685576) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12819095695) (lf 1144031961552699459) (lf 12819095695) (lf 12819095695)) (node (lf 17114325175) (lf 8855401020266358947884) (lf 17114325175) (lf 17114325175)) (node (lf 17248821457) (lf 1130537656284774412) (lf 17248821457) (lf 17248821457)) (node (lf 3195139) (lf 7674512144379207122956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3244369) (lf 7231952420594004721684) (lf 9463472261)) (node (lf 101716168335497) (lf 123155772080156) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132727140421) (lf 12080283700) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449960523) (lf 1130533259848810532) (lf 7449960523) (lf 7449960523))) (node (node (lf 918828891447050372) (lf 3416479) (lf 1153052357497307172) (lf 918828891447050372)) (node (lf 925743) (lf 123155906297886) (lf 925743) (lf 925743)) (node (lf 64327135158341) (lf 963882476215369804) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584211025) (lf 140751448268880) (lf 7584211025) (lf 7584211025))) (node (node (lf 118208171532423) (lf 918829992434565166) (lf 1153055659521900632) (lf 118208171532423)) (node (lf 9076653868811560468630) (lf 131952670539816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 1130494775062216712) (lf 1810525) (lf 1810525)) (node (lf 1144050110474928310) (lf 6789140484234552836104) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1351717) (lf 7526983236581629083676) (lf 1351717) (lf 1351717)) (node (lf 97926681115941660810297348) (lf 810743596075876398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 936833944174329870) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 1153012773467504652) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617434119) (lf 3440987) (lf 9076861015148939018260) (lf 2617434119)) (node (lf 11611234443) (lf 7527046288075924013086) (lf 11611234443) (lf 11611234443)) (node (lf 121509793800333) (lf 139650057355316) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016382146554406048989228) (lf 1062940781927301158) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1006739465) (lf 819740898585133084) (lf 7969930289725995352120) (lf 1006739465)) (node (lf 64325255864371) (lf 9371720700947792756776) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564384979) (lf 9372026965513663807564) (lf 14564384979) (lf 14564384979)) (node (lf 1153054011731837136) (lf 1130537662458789992) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 5972860937) (lf 918834384642424867) (lf 5972860937) (lf 5972860937)) (node (lf 94905178124558540946620442) (lf 810742496564248620) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353181) (lf 1130537656016338952) (lf 16980353181) (lf 16980353181)) (node (lf 114852565098911132447113276) (lf 8707691939896383438856) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8412526040113757855906) (lf 7527046286976412385308) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126458200129670) (lf 8265042160611307880494) (lf 126458200129670) (lf 126458200129670)) (node (lf 15638241477) (lf 828747553519894548) (lf 15638241477) (lf 15638241477)) (node (lf 3490079) (lf 1153040261258608652) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110512261111943) (lf 3342691) (lf 1153040261929697302) (lf 110512261111943)) (node (lf 130303739076749) (lf 9371729702649489375262) (lf 130303739076749) (lf 130303739076749)) (node (lf 1958111) (lf 8265105215404137693238) (lf 1958111) (lf 1958111)) (node (lf 139104127393965) (lf 1130533261190987832) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12013723795) (lf 86867056287774) (lf 8707800059272789360708) (lf 12013723795)) (node (lf 828761849185206420) (lf 8855247895680004816936) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5973401673) (lf 8855446079352376918102) (lf 5973401673) (lf 5973401673)) (node (lf 68727329300533) (lf 5460866824533992112136) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1286173) (lf 1080976068271767619) (lf 1286173) (lf 1286173)) (node (lf 8389107757) (lf 109962706092076) (lf 8389107757) (lf 8389107757)) (node (lf 1826975) (lf 828747552983023628) (lf 1826975) (lf 1826975)) (node (lf 9445881521099733975230) (lf 1153040260990173192) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100617059360903) (lf 9297942725255005323292) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638012101) (lf 8265105211006091182126) (lf 15638012101) (lf 15638012101)) (node (lf 16040927463) (lf 738675561106538518) (lf 16040927463) (lf 16040927463)) (node (lf 3424565) (lf 7231862345302922264590) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335443) (lf 3424585) (lf 9076770939857856561166) (lf 1335443)) (node (lf 2751766537) (lf 9371864809538799108124) (lf 2751766537) (lf 2751766537)) (node (lf 7181279307) (lf 8855337974269622157364) (lf 7181279307) (lf 7181279307)) (node (lf 128108608430249) (lf 747687708499165220) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5167620109) (lf 3277173) (lf 7969930278730879074340) (lf 5167620109)) (node (lf 131403384971407) (lf 8855355976573503766558) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085556937) (lf 13422461000) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040943791) (lf 140754334285892) (lf 16040943791) (lf 16040943791))) (node (node (lf 98966516703364) (lf 810742495423397932) (lf 9076861048134287851600) (lf 98966516703364)) (node (lf 135802102669463) (lf 1080956277062533160) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 138002668584987) (lf 2056413) (lf 2056413)) (node (lf 13798700558169410289718) (lf 5534689829625983565832) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15100797085) (lf 1135030259721961539) (lf 15100797085) (lf 15100797085)) (node (lf 1564857) (lf 8855446056262632734764) (lf 1564857) (lf 1564857)) (node (lf 942181) (lf 140754333827084) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 6789077436038792790028) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3391829) (lf 9002839851673342902292) (lf 10000375941)) (node (lf 128105521160357) (lf 9298239962830412316700) (lf 128105521160357) (lf 128105521160357)) (node (lf 59929625468997) (lf 8855401024664405458996) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943787) (lf 140748495478820) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3539325) (lf 1153029267886997542) (lf 1171471)) (node (lf 1369155862459154472) (lf 9372026940224896368670) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 64327672045637) (lf 1144026463994544204) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107241) (lf 1062968269717995608) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963857191810515078) (lf 1135002774548742190) (lf 9076870070726705397868) (lf 963857191810515078)) (node (lf 3825639465) (lf 139649252048936) (lf 3825639465) (lf 3825639465)) (node (lf 6510321693) (lf 1130511267736879112) (lf 6510321693) (lf 6510321693)) (node (lf 1040507) (lf 8707601867903835865096) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414894044026257412) (lf 6346436651858344083484) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125358017413317) (lf 98967723868206) (lf 125358017413317) (lf 125358017413317)) (node (lf 7315726437) (lf 1130531059349127182) (lf 7315726437) (lf 7315726437)) (node (lf 3490073) (lf 8707691942095406694412) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122439) (lf 3318163) (lf 1153012774138593302) (lf 1122439)) (node (lf 15771984011) (lf 8855211861385427648542) (lf 15771984011) (lf 15771984011)) (node (lf 8707800064226900869260) (lf 109963377180726) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639757) (lf 1130537658029604902) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5435940873) (lf 963856087936163868) (lf 9002947957855609290808) (lf 5435940873)) (node (lf 64324987297813) (lf 7527055300772736909352) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384919) (lf 1008923970718318676) (lf 14564384919) (lf 14564384919)) (node (lf 7986913395) (lf 1130534364192292972) (lf 7986913395) (lf 7986913395))) (node (node (lf 1261056275651919880) (lf 1144014371850010678) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 2056383) (lf 98967589650476) (lf 2056383) (lf 2056383)) (node (lf 8523620447) (lf 140754333794312) (lf 8523620447) (lf 8523620447)) (node (lf 1153060609606975724) (lf 7969876220142187741192) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1368103) (lf 8855211860285916020764) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 918829987132964910) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 1130517865612050452) (lf 15906676901) (lf 15906676901)) (node (lf 3227941) (lf 1153052355886694412) (lf 3227941) (lf 3227941)))) (node (node (node (lf 900812293645844612) (lf 3309929) (lf 9076861016248450646038) (lf 900812293645844612)) (node (lf 1062944631225090188) (lf 8855247890182446678046) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 8855446061760190873654) (lf 1712209) (lf 1712209)) (node (lf 9298240007368015970476) (lf 1130538758749208632) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 1080950779504255006) (lf 8707836088069808390212) (lf 1220629)) (node (lf 1098979476296204436) (lf 8264961092519480180776) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510288969) (lf 131955757547606) (lf 6510288969) (lf 6510288969)) (node (lf 13724936101522781667380) (lf 7969624018563054534664) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 10478164998020038606860) (lf 1144026463994478659) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309039) (lf 8265060173910305767468) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 1130511268005314572) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002337) (lf 9076861008551869251592) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8486322024707362447522) (lf 98966515908636) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027399305) (lf 9371909855430677545006) (lf 14027399305) (lf 14027399305)) (node (lf 16577847527) (lf 1130504671606538262) (lf 16577847527) (lf 16577847527)) (node (lf 3506487) (lf 8781388847497343172622) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 548871) (lf 3506491) (lf 7969741115451901263886) (lf 548871)) (node (lf 2751782949) (lf 100066027552796) (lf 2751782949) (lf 2751782949)) (node (lf 128107132035269) (lf 131953073193006) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892519) (lf 1130522263792844822) (lf 1892519) (lf 1892519))) (node (node (lf 5033271307) (lf 3244397) (lf 8560036937906308562980) (lf 5033271307)) (node (lf 7449468971) (lf 819741999237611550) (lf 7449468971) (lf 7449468971)) (node (lf 7583965261) (lf 9298239977124063477814) (lf 7583965261) (lf 7583965261)) (node (lf 69826438324271) (lf 1044942876092203076) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5704687637) (lf 1144001175226966046) (lf 1153051260133146692) (lf 5704687637)) (node (lf 65424633258007) (lf 900812290088566824) (lf 65424633258007) (lf 65424633258007)) (node (lf 15034163400) (lf 131956428636256) (lf 15034163400) (lf 15034163400)) (node (lf 138554908754148) (lf 5534662808028219293704) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1302559) (lf 688195) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 963864884029325356) (lf 8523341855) (lf 8523341855)) (node (lf 15101321433) (lf 1044920335097200652) (lf 15101321433) (lf 15101321433)) (node (lf 141304224686305) (lf 6051171644292049518604) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 6789077440436839301140) (lf 2483101701)) (node (lf 3825541129) (lf 1134992876326518812) (lf 3825541129) (lf 3825541129)) (node (lf 13758980235) (lf 8265060178308352278580) (lf 13758980235) (lf 13758980235)) (node (lf 1080992019110461640) (lf 1130511269615927332) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 112711552835723) (lf 3277175) (lf 9076734923155465437220) (lf 112711552835723)) (node (lf 1071961176664260750) (lf 1134993975838146590) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 123158724870216) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017710) (lf 1062963871671484496) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5838725143) (lf 1080958476085461027) (lf 8781695132953935151192) (lf 5838725143)) (node (lf 135802505322663) (lf 8855401018067335692328) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 698139315229851656) (lf 1826971) (lf 1826971)) (node (lf 140204310323383) (lf 1153002877594271752) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 319523) (lf 1135039055815114819) (lf 319523) (lf 319523)) (node (lf 614467) (lf 9298239971626505338924) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 1130493675953225742) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 6125057699778824273932) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 7969930269934786052116) (lf 13221798021)) (node (lf 1044928033423917192) (lf 6420223629252828135454) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939107644646129676) (lf 123157382692916) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792478765) (lf 1130511269750145062) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671480971) (lf 3473791) (lf 8707908129171172032550) (lf 10671480971)) (node (lf 12148170899) (lf 6641602578033813061672) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 9371909871923351961676) (lf 1761367) (lf 1761367)) (node (lf 141303419363537) (lf 1130538760896692312) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1543675913) (lf 98966985932852) (lf 1543675913) (lf 1543675913)) (node (lf 12416622761) (lf 783720898799976492) (lf 12416622761) (lf 12416622761)) (node (lf 6241755165) (lf 1044920334828765192) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 8560036922513145774088) (lf 2056427) (lf 2056427))) (node (node (lf 125906229469349) (lf 7895963154052764991516) (lf 125906229469349) (lf 125906229469349)) (node (lf 1761481) (lf 819750795330633774) (lf 1761481) (lf 1761481)) (node (lf 7315693637) (lf 1130537656418992142) (lf 7315693637) (lf 7315693637)) (node (lf 3473693) (lf 7969930265536739541004) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1237127) (lf 3490145) (lf 9002839852772854530070) (lf 1237127)) (node (lf 7315234853) (lf 7379481342685233922078) (lf 7315234853) (lf 7315234853)) (node (lf 16040730827) (lf 112162400469046) (lf 16040730827) (lf 16040730827)) (node (lf 132507057823917) (lf 936849887965347896) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 663561) (lf 10469531676) (lf 1153049060304551992) (lf 663561)) (node (lf 99517816152213) (lf 9297942731852075089960) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038103) (lf 15033172052) (lf 14967038103) (lf 14967038103)) (node (lf 16577880243) (lf 140754334613612) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 13422362691) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 8264961094718503436332) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 698140415009931276) (lf 15101321431) (lf 15101321431)) (node (lf 69826975227999) (lf 8560226073697495678984) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 88859811120682653817520134) (lf 6715398554930970476572) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852041) (lf 9298077843139431333934) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 1062934734143586324) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 1153002877996924942) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1153022669206519822) (lf 1204357)) (node (lf 3825541159) (lf 9371846795140289593372) (lf 3825541159) (lf 3825541159)) (node (lf 128106595131529) (lf 139649654702126) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040680) (lf 1130533258909286422) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476787339) (lf 3211631) (lf 8560118002699601379364) (lf 11476787339)) (node (lf 4228243471) (lf 9297978755151535980574) (lf 4228243471) (lf 4228243471)) (node (lf 12396716473473078755400) (lf 9372080996614564446262) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192090799) (lf 1071964473856475204) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626131) (lf 810740302842593320) (lf 8781623070961850581072) (lf 99516339626131)) (node (lf 101717107957927) (lf 9371846801737359360040) (lf 101717107957927) (lf 101717107957927)) (node (lf 778323) (lf 139653010145376) (lf 778323) (lf 778323)) (node (lf 1135041812513980596) (lf 7231763262812585050120) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551960982613777399822) (lf 1080981565829988419) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2089151) (lf 1135001672419541036) (lf 2089151) (lf 2089151)) (node (lf 141302345441489) (lf 1071941932861472780) (lf 141302345441489) (lf 141302345441489)) (node (lf 1157564759124345056) (lf 1152999579327774732) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 1153003977911222292) (lf 2483200005)) (node (lf 101716168335525) (lf 117658213859356) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388921925) (lf 963869282075836468) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080992019110232232) (lf 1044925283906158628) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 112711552966797) (lf 3219847) (lf 8707908128071660404772) (lf 112711552966797)) (node (lf 7583686701) (lf 9298122870339612098590) (lf 7583686701) (lf 7583686701)) (node (lf 14430134419) (lf 138551887888456) (lf 14430134419) (lf 14430134419)) (node (lf 7584211053) (lf 1130537660848177232) (lf 7584211053) (lf 7584211053))) (node (node (lf 118208171532435) (lf 1144008871808360492) (lf 9076861052532334362712) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 123156577386536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 738675560167014408) (lf 2056395) (lf 2056395)) (node (lf 1144050111280365750) (lf 8707538817509052563464) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1368227) (lf 17046683715) (lf 1368227) (lf 1368227)) (node (lf 42336097181701) (lf 9372080991117006307372) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990887) (lf 1130504671069667342) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 8781388846397831544844) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 1153040261795479572) (lf 2617319431)) (node (lf 1400875) (lf 92369580261406) (lf 1400875) (lf 1400875)) (node (lf 130306960662733) (lf 9298239976024551850036) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792233005) (lf 1130522264866586662) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 7674728341350577111096) (lf 11745222791)) (node (lf 16308920467) (lf 8264916056523206393896) (lf 16308920467) (lf 16308920467)) (node (lf 12617996333166656897046) (lf 9371954907919625748556) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 141303419314385) (lf 1130533264412213352) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5972877321) (lf 1135006073083625524) (lf 5972877321) (lf 5972877321)) (node (lf 1007677) (lf 95669054717996) (lf 1007677) (lf 1007677)) (node (lf 15101304989) (lf 1071941932593037320) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675347516) (lf 7674674271766769500168) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905692565637) (lf 9371702679952213475356) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430052487) (lf 9297978763947629002798) (lf 14430052487) (lf 14430052487)) (node (lf 6778560549) (lf 1130493676355878932) (lf 6778560549) (lf 6778560549)) (node (lf 3408159) (lf 8707836057283482812428) (lf 3408159) (lf 3408159)))) (node (node (node (lf 335881) (lf 3228003) (lf 7969930271034297679894) (lf 335881)) (node (lf 95119232770189) (lf 8264925058224903012382) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730767) (lf 12214501430) (lf 16040730767) (lf 16040730767)) (node (lf 139104127590605) (lf 1044936279022436408) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 900806791725080606) (lf 1153052358839484472) (lf 10134659219)) (node (lf 134702591025317) (lf 810740297540993064) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 16912449620) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415253) (lf 140754334679156) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1302683) (lf 112155823800387) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 7527172396562072010796) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 747682759690207244) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902398014) (lf 8560262102494514708488) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 127005338443943) (lf 8264925057125391384604) (lf 127005338443943) (lf 127005338443943)) (node (lf 12101532535098593320968) (lf 11677630510) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 7986864231) (lf 1107970730417373204) (lf 7986864231) (lf 7986864231)) (node (lf 3457325) (lf 1153003977508569102) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1153035863346249742) (lf 1335431)) (node (lf 57728185999399) (lf 8855355975473992138780) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 9297978767246163886132) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282160193960214593576) (lf 1130538756467507222) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1155085) (lf 3342703) (lf 7969876235535350530084) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 109961766567966) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206729) (lf 9298077857433082495048) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735727) (lf 1130538759554515012) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 98966516703378) (lf 11275624488) (lf 8781695128555888640080) (lf 98966516703378)) (node (lf 135802505339063) (lf 9298077839840896450600) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827037) (lf 9372081028500401651824) (lf 1827037) (lf 1827037)) (node (lf 69826975162455) (lf 8707502788712033533960) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 105014031999119) (lf 15033720928) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819226783) (lf 117659287601196) (lf 12819226783) (lf 12819226783)) (node (lf 9445746397716005191888) (lf 1107970729880502284) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3219847) (lf 7969660049559096819724) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 7674674278363839266836) (lf 10000343173)) (node (lf 128105521160359) (lf 9298167905236374257692) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162629) (lf 1135006070466052148) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176133265261412394) (lf 1071946881670430756) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 918828892453707914) (lf 3441021) (lf 7674674288259443916838) (lf 918828892453707914)) (node (lf 368681) (lf 9298167906335885885470) (lf 368681) (lf 368681)) (node (lf 64327403610181) (lf 1080976068271833164) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584194665) (lf 140754334384208) (lf 7584194665) (lf 7584194665))) (node (node (lf 118209782210711) (lf 963865983540813870) (lf 1153056759033544792) (lf 118209782210711)) (node (lf 1515577) (lf 9298239969427482083368) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 828747552714588168) (lf 6510321749) (lf 6510321749)) (node (lf 9372058511608756486326) (lf 7674584199774221926408) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88253503491431971867082756) (lf 8264852999531353325596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943859833552900) (lf 7896017207143898185774) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 1130517865209397262) (lf 1990819) (lf 1990819)) (node (lf 3375385) (lf 7231952416195958210572) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3473755) (lf 1153052356423565332) (lf 9597689991)) (node (lf 15772000427) (lf 774706002963824670) (lf 15772000427) (lf 15772000427)) (node (lf 130305886822541) (lf 9372080995515052818484) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 1130533259983028262) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 122893) (lf 900805692213452828) (lf 8560226100085774745656) (lf 122893)) (node (lf 31339638464533) (lf 6641611585233067819048) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415315) (lf 138552156323916) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153054011731804368) (lf 1130538761970434152) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5973155861) (lf 918834390481076278) (lf 5973155861) (lf 5973155861)) (node (lf 1564851) (lf 7896017206044386557996) (lf 1564851) (lf 1564851)) (node (lf 1135030266232406172) (lf 1107970729612066824) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 141304224719085) (lf 9076626821371245559816) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412490009117514285188) (lf 774704903452196892) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 8855337970971087274030) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1130504671472320532) (lf 15638241445) (lf 15638241445)) (node (lf 3522847) (lf 1153049057351761932) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110512261111941) (lf 3178857) (lf 8707908120375079010326) (lf 110512261111941)) (node (lf 95119165653132) (lf 6715425577628246376478) (lf 95119165653132) (lf 95119165653132)) (node (lf 1826959) (lf 8855401025763917086774) (lf 1826959) (lf 1826959)) (node (lf 9298240007368016167116) (lf 1071957876786708536) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 963857187447791646) (lf 9002947964452679057476) (lf 14161207443)) (node (lf 1098979476296319140) (lf 98967321215016) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287332425) (lf 123159664394326) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329169461) (lf 5534653800828964536328) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478020865789331144716) (lf 13690830915) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107741) (lf 9298059827641410191404) (lf 8389107741) (lf 8389107741)) (node (lf 17114587295) (lf 828739305504964620) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099197104318) (lf 8707908112678497615880) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005875364007) (lf 9371729701549977747484) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490495625) (lf 8855401021365870575662) (lf 13490495625) (lf 13490495625)) (node (lf 16577798375) (lf 1130493676490096662) (lf 16577798375) (lf 16577798375)) (node (lf 3359031) (lf 7674584203072756809742) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 729663413244969092) (lf 3457353) (lf 1153040261392826382) (lf 729663413244969092)) (node (lf 7046766629) (lf 963856087936303132) (lf 7046766629) (lf 7046766629)) (node (lf 5167996939) (lf 109963242962996) (lf 5167996939) (lf 5167996939)) (node (lf 132506789388489) (lf 1130494776941264932) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5167751181) (lf 3309941) (lf 8560226089090658467876) (lf 5167751181)) (node (lf 131403384938639) (lf 112160789856286) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178579145) (lf 1135017065582329928) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 972891879123910736) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 900814488306475052) (lf 1153051260938453072) (lf 1237015)) (node (lf 100617327796375) (lf 11274977320) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810587) (lf 698134917183275016) (lf 1810587) (lf 1810587)) (node (lf 140204310421719) (lf 6789068426640514777096) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1843359) (lf 1144037461594194016) (lf 1843359) (lf 1843359)) (node (lf 2105535) (lf 123156845821996) (lf 2105535) (lf 2105535)) (node (lf 942183) (lf 698139315632504846) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 7674521151578461880332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3424597) (lf 1153022669609173012) (lf 11074117765)) (node (lf 128104447385737) (lf 9372026939125384740892) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 117659824472116) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 140754334023716) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2080497675) (lf 3359103) (lf 7969930279830390702118) (lf 2080497675)) (node (lf 1466419) (lf 138549069316126) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 8265105227498765598796) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 1130533263338471512) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 963870386419851410) (lf 1135002771931029550) (lf 9076897092324469669996) (lf 963870386419851410)) (node (lf 1405154423445291048) (lf 9372080988917983051816) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6241820749) (lf 936833943771676680) (lf 6241820749) (lf 6241820749)) (node (lf 1007723) (lf 1153011673687425032) (lf 1007723) (lf 1007723))) (node (node (lf 99517413531813) (lf 6641584557038233780252) (lf 99517413531813) (lf 99517413531813)) (node (lf 112163609419908) (lf 9297969756748374245422) (lf 112163609419908) (lf 112163609419908)) (node (lf 7852597349) (lf 1062934733740933134) (lf 7852597349) (lf 7852597349)) (node (lf 3522841) (lf 1153022669072302092) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 7231952421693516349462) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 94568603549726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 918834385179476022) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639725) (lf 1130538757541249062) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 663567) (lf 1008892084880957468) (lf 9076734934150581715000) (lf 663567)) (node (lf 93089501971846011145191444) (lf 783718699776720936) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415255) (lf 1080981565829988436) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 1099008061853302892) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261056277933637652) (lf 918844280247222339) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1466539) (lf 9297969755648862617644) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 698136016963354636) (lf 6510338079) (lf 6510338079)) (node (lf 1153060609606975708) (lf 8560172030501967134728) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 30239724216359) (lf 94568469331996) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333745221) (lf 7896125293534955274286) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 972862741596012564) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 6051198666989325418510) (lf 3260709) (lf 3260709)))) (node (node (node (lf 900812293645844612) (lf 3342697) (lf 1153052356557783062) (lf 900812293645844612)) (node (lf 129753983254668) (lf 98966650126366) (lf 129753983254668) (lf 129753983254668)) (node (lf 53331750395977) (lf 123157516910646) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298226494919463764140) (lf 936856485035114564) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1946329107) (lf 10603487262) (lf 1153040265016705092) (lf 1946329107)) (node (lf 1499191) (lf 100066832859176) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 9298239994716249522262) (lf 123709622509769) (lf 123709622509769)) (node (lf 13724904574675183108148) (lf 8707493781512778776584) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10537312397) (lf 117653516222531) (lf 10537312397) (lf 10537312397)) (node (lf 4228309023) (lf 8855355984270085161004) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348696) (lf 936833944040112140) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17249067261) (lf 1153051256106614792) (lf 17249067261) (lf 17249067261))) (node (node (lf 8486285992611741450374) (lf 9297969746852769595420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 8855446057362144362542) (lf 15638143177) (lf 15638143177)) (node (lf 1958119) (lf 882790749182656534) (lf 1958119) (lf 1958119)) (node (lf 3277113) (lf 9002749776382260445198) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277117) (lf 1153012773601722382) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 9297978754052024352796) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455598217) (lf 9298239972726016966702) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 1044920335768289302) (lf 1908841) (lf 1908841))) (node (node (lf 80396297311661228071944203) (lf 3309933) (lf 8707610890496253411364) (lf 80396297311661228071944203)) (node (lf 4228243495) (lf 8264961087021922041886) (lf 4228243495) (lf 4228243495)) (node (lf 6510223433) (lf 9372026953419035902006) (lf 6510223433) (lf 6510223433)) (node (lf 69826438291503) (lf 1130531062973005892) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 29139004465157) (lf 774711497837576227) (lf 1153052359644790852) (lf 29139004465157)) (node (lf 65424633159703) (lf 8855337967672552390696) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 9298240000213807661152) (lf 778333) (lf 778333)) (node (lf 1135041812513980596) (lf 6051171642093026263048) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551816850382935736334) (lf 138549404860500) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564855) (lf 1008900880974118956) (lf 1564855) (lf 1564855)) (node (lf 123709890961617) (lf 1130531059214909452) (lf 123709890961617) (lf 123709890961617)) (node (lf 17249050865) (lf 6789041407241773760524) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 7674521155976508391444) (lf 4630585349)) (node (lf 7046897705) (lf 1144000075715477532) (lf 7046897705) (lf 7046897705)) (node (lf 1925323) (lf 8855355988668131672116) (lf 1925323) (lf 1925323)) (node (lf 1080992019110461608) (lf 936838892849070116) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95118293049477) (lf 3342711) (lf 1153035864822644772) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 1144001175227105310) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5839167571) (lf 9371954905720602493000) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 1130533262801600592) (lf 1974385) (lf 1974385))) (node (node (lf 5838921751) (lf 1080958479508570156) (lf 1153049062452035672) (lf 5838921751)) (node (lf 135801968320663) (lf 117659019165736) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 1130484879457419272) (lf 1728715) (lf 1728715)) (node (lf 140204310192311) (lf 6789077433839769534472) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 352291) (lf 1144046255204073539) (lf 352291) (lf 352291)) (node (lf 680003) (lf 9372026947921477763116) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 747682759824424974) (lf 1990885) (lf 1990885)) (node (lf 3358987) (lf 7231862344203410636812) (lf 3358987) (lf 3358987)))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 8707800032884510294036) (lf 7231862348606289805445)) (node (lf 8560118005452542083208) (lf 7527028273677414498334) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886871749) (lf 9298167918430513791028) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930637) (lf 936839992360697894) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222795) (lf 3506559) (lf 1153049059096592422) (lf 11745222795)) (node (lf 16308936883) (lf 7527046293573482151976) (lf 16308936883) (lf 16308936883)) (node (lf 48934106587159) (lf 8855446073854818779212) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303419347177) (lf 140751984877656) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3825393685) (lf 1008905283517022260) (lf 3825393685) (lf 3825393685)) (node (lf 101717040857256) (lf 7895990184446622285868) (lf 101717040857256) (lf 101717040857256)) (node (lf 8389369885) (lf 1130531058946473992) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 8707610875103090622472) (lf 2072701) (lf 2072701))) (node (node (lf 125905424130181) (lf 8264898035527627112476) (lf 125905424130181) (lf 125905424130181)) (node (lf 1892553) (lf 7896026214343152943150) (lf 1892553) (lf 1892553)) (node (lf 7315693605) (lf 1130538755930636302) (lf 7315693605) (lf 7315693605)) (node (lf 3490077) (lf 8707800028486463782924) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1368199) (lf 3514795) (lf 1153022669743390742) (lf 1368199)) (node (lf 7315234829) (lf 7527055295275178770462) (lf 7315234829) (lf 7315234829)) (node (lf 1827025) (lf 9298077847537477845046) (lf 1827025) (lf 1827025)) (node (lf 139104396091597) (lf 1130517868027969592) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1225023080049508360) (lf 1134992876326379548) (lf 9003074058645175894072) (lf 1225023080049508360)) (node (lf 134702322573477) (lf 9371729708147047514152) (lf 134702322573477) (lf 134702322573477)) (node (lf 16577650839) (lf 16107044948) (lf 16577650839) (lf 16577650839)) (node (lf 16309182643) (lf 1130537662861443182) (lf 16309182643) (lf 16309182643))) (node (node (lf 221203) (lf 1135017065582231619) (lf 221203) (lf 221203)) (node (lf 2056347) (lf 100067101294636) (lf 2056347) (lf 2056347)) (node (lf 1843423) (lf 1130485979237498892) (lf 1843423) (lf 1843423)) (node (lf 69826975227967) (lf 8707800026287440527368) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 88859811120685952352403462) (lf 7527055294175667142684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 963865983540953134) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1130533258775068692) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 6051207674188580175886) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1153029266276384782) (lf 1335429)) (node (lf 2751782921) (lf 918820091528314908) (lf 2751782921) (lf 2751782921)) (node (lf 128107668971721) (lf 9372080992216517935150) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 1071941933532561430) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3244399) (lf 8707691955289546227748) (lf 13624270987)) (node (lf 7449468943) (lf 9371765731446508404766) (lf 7449468943) (lf 7449468943)) (node (lf 14027432137) (lf 918844280784126024) (lf 14027432137) (lf 14027432137)) (node (lf 16175194343) (lf 1130534361507938372) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339626117) (lf 918826688060915747) (lf 9002983999846767853648) (lf 99516339626117)) (node (lf 101717107957911) (lf 918826688598081576) (lf 101717107957911) (lf 101717107957911)) (node (lf 778315) (lf 9372081019704308629600) (lf 778315) (lf 778315)) (node (lf 138554908639412) (lf 7674485120582419595272) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10671546511) (lf 14362001475) (lf 10671546511) (lf 10671546511)) (node (lf 12819292335) (lf 1144008871808499756) (lf 12819292335) (lf 12819292335)) (node (lf 15101272273) (lf 1130534357749841932) (lf 15101272273) (lf 15101272273)) (node (lf 3162371) (lf 5534689831825006821388) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 7674584206371291693076) (lf 4630683653)) (node (lf 92919941079177) (lf 9371909845535072895004) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 1008905279020630068) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992018976014504) (lf 1130531060825522212) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 774704907278172292) (lf 3375485) (lf 1153049058962374692) (lf 774704907278172292)) (node (lf 385065) (lf 9371909846634584522782) (lf 385065) (lf 385065)) (node (lf 16309182611) (lf 139651399532616) (lf 16309182611) (lf 16309182611)) (node (lf 62129856913489) (lf 1107999867945271376) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782145171) (lf 810743601377476654) (lf 1153051261475323992) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 9298167911833444024360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1663131) (lf 1130493675550572552) (lf 1663131) (lf 1663131)) (node (lf 1144050111280234678) (lf 1153003977105915912) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1400995) (lf 1144052854756982908) (lf 1400995) (lf 1400995)) (node (lf 97926681115943860034904130) (lf 6715425586424339398702) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892515) (lf 882790748645785614) (lf 1892515) (lf 1892515)) (node (lf 3358995) (lf 9002749775282748817420) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1543626759) (lf 3359067) (lf 8707908119275567382548) (lf 1543626759)) (node (lf 3154485291) (lf 9371702681051725103134) (lf 3154485291) (lf 3154485291)) (node (lf 130306155323533) (lf 9372026952319524274228) (lf 130306155323533) (lf 130306155323533)) (node (lf 110016824881924623630630988) (lf 1044926383417786406) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11745353871) (lf 783712101566103580) (lf 7969876246530466807864) (lf 11745353871)) (node (lf 8929043885775664726162) (lf 94569274638376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 131955086458956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153054011731837160) (lf 1071984265065775208) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5973155863) (lf 1135006070465912884) (lf 5973155863) (lf 5973155863)) (node (lf 516147) (lf 9297942734051098345516) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 1130534357481406472) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675216444) (lf 7969822176946659196936) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125906229436549) (lf 6420241642551826022428) (lf 125906229436549) (lf 125906229436549)) (node (lf 1892567) (lf 7527172397661583638574) (lf 1892567) (lf 1892567)) (node (lf 15906709733) (lf 747682760227078164) (lf 15906709733) (lf 15906709733)) (node (lf 3440927) (lf 9002983962463372509196) (lf 3440927) (lf 3440927)))) (node (node (node (lf 598025) (lf 3260771) (lf 8707800033984021921814) (lf 598025)) (node (lf 130303739125925) (lf 95668115193886) (lf 130303739125925) (lf 130303739125925)) (node (lf 1958091) (lf 1135007169977679926) (lf 1958091) (lf 1958091)) (node (lf 139104127590573) (lf 1130531062167699512) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 918823944785068062) (lf 7969930296323065118788) (lf 12013707411)) (node (lf 134702591025301) (lf 7896017203845363302440) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973401685) (lf 17046683732) (lf 5973401685) (lf 5973401685)) (node (lf 68727329415221) (lf 140754334695542) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269907) (lf 1008918473160097827) (lf 1269907) (lf 1269907)) (node (lf 8389107765) (lf 900814489111822380) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 1130494775330652172) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544365527102) (lf 8707836055084459556872) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 100616656707719) (lf 8855220867485170778140) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027399365) (lf 1135002771931168814) (lf 14027399365) (lf 14027399365)) (node (lf 7449927719) (lf 140747891441684) (lf 7449927719) (lf 7449927719)) (node (lf 3457327) (lf 6125057700878335901710) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 8560262105793049591822) (lf 1204363)) (node (lf 57727112241161) (lf 112160655638556) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443753096) (lf 9371765743541136310324) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 140747891458070) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1946263563) (lf 3482023) (lf 8560172045895129923620) (lf 1946263563)) (node (lf 96218744414351) (lf 918821191039942686) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948553) (lf 9371864833728054919240) (lf 16174948553) (lf 16174948553)) (node (lf 16175194287) (lf 140750642249755) (lf 16175194287) (lf 16175194287))) (node (node (lf 98966046916740) (lf 1144006675268616232) (lf 1153049061915164752) (lf 98966046916740)) (node (lf 101717107859607) (lf 963862685006069800) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 139654889193596) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 8781289765007005958152) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8191210140077751713934) (lf 15033172035) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 9298122878036193493036) (lf 17114325167) (lf 17114325167)) (node (lf 843877) (lf 140747891376140) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 8707529812508821061644) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074084997) (lf 3277139) (lf 7969822183543728963604) (lf 11074084997)) (node (lf 128104447402121) (lf 9371954881531346681884) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 1144013269855010868) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1130534359360454692) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046286980775231620) (lf 3473789) (lf 8560118003799113007142) (lf 7527046286980775231620)) (node (lf 925741) (lf 131951999451166) (lf 925741) (lf 925741)) (node (lf 48933972254741) (lf 13690896460) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194641) (lf 1044953871208480856) (lf 7584194641) (lf 7584194641))) (node (node (lf 118209782145159) (lf 1008901984982138926) (lf 8781713156148537688168) (lf 118209782145159)) (node (lf 3825655861) (lf 9372026945722454507560) (lf 3825655861) (lf 3825655861)) (node (lf 6510321741) (lf 1130504670667014152) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 7969732104954111623176) (lf 2056315) (lf 2056315))) (node (node (lf 88255274378863047984037892) (lf 8855148809891132719132) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 8264952088618760306734) (lf 125907840344261) (lf 125907840344261)) (node (lf 1089999768121016482) (lf 1130522263255973902) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3408153) (lf 7674674273965792755724) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 1153055654958497812) (lf 10134560903)) (node (lf 11745452171) (lf 7895981169550786134046) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132676) (lf 7896107283534492270646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 1071947981182058534) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5435940877) (lf 918820090991370268) (lf 8707800052675719594040) (lf 5435940877)) (node (lf 64325255864357) (lf 6715398561528040243240) (lf 64325255864357) (lf 64325255864357)) (node (lf 14967054551) (lf 139651667968076) (lf 14967054551) (lf 14967054551)) (node (lf 1153054011597586640) (lf 140754334580840) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5973155849) (lf 1008906383028650038) (lf 5973155849) (lf 5973155849)) (node (lf 1564843) (lf 8264952087519248678956) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 1130538755527983112) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 1153022668803866632) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8412526037914533249156) (lf 7895981168451274506268) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852101) (lf 109962840309806) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 882790749048438804) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 9076861010750892507148) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92368171745412) (lf 3211625) (lf 1153049058022850582) (lf 92368171745412)) (node (lf 129753983303844) (lf 7527082316872943042590) (lf 129753983303844) (lf 129753983303844)) (node (lf 1958031) (lf 117659958689846) (lf 1958031) (lf 1958031)) (node (lf 9298240007368016167084) (lf 1130534360702631992) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161436819) (lf 1008895937332641822) (lf 1153035866970128452) (lf 14161436819)) (node (lf 1098979476296319124) (lf 7379517376979811090472) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288981) (lf 9298167937122211463254) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101522781798484) (lf 6789032397843495747592) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10478164980977407000588) (lf 1135019267223158860) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11658900734476825231388) (lf 918828887621337132) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1843297) (lf 1130504670935449612) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 1153049057083326472) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127005338427527) (lf 8264952078723155656732) (lf 127005338427527) (lf 127005338427527)) (node (lf 14564335817) (lf 117659421818926) (lf 14564335817) (lf 14564335817)) (node (lf 1908967) (lf 747682760361295894) (lf 1908967) (lf 1908967)) (node (lf 3408183) (lf 7969732108252646506510) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1089541) (lf 3539273) (lf 9076861011850404134926) (lf 1089541)) (node (lf 31338833158153) (lf 1008892084881096732) (lf 31338833158153) (lf 31338833158153)) (node (lf 12175328511995280900106) (lf 9298059832039456702516) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132506789388457) (lf 828752501791981604) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 42334217805837) (lf 3162487) (lf 8707800041680603316260) (lf 42334217805837)) (node (lf 855780147877691534) (lf 9298077834343338311710) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 132506252353741) (lf 1144024264971288648) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452463) (lf 1130522267685158992) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 2080563219) (lf 918828892922937388) (lf 1153052360450097232) (lf 2080563219)) (node (lf 135801968418983) (lf 1134999473396285480) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827027) (lf 1130480481410842632) (lf 1827027) (lf 1827027)) (node (lf 140204310421687) (lf 7674512142180183867400) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1843357) (lf 1144037459110920259) (lf 1843357) (lf 1843357)) (node (lf 2105529) (lf 9298167914032467279916) (lf 2105529) (lf 2105529)) (node (lf 942187) (lf 1130484879860072462) (lf 942187) (lf 942187)) (node (lf 3416479) (lf 7969669056758351577100) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 3473749) (lf 7674728321559367811092) (lf 13221601413)) (node (lf 128105521160329) (lf 138548935098396) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344827939109294114947140) (lf 9298122882434240004148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 828753601303609382) (lf 1941613) (lf 1941613))) (node (node (lf 3154370575) (lf 3383707) (lf 1153035864956862502) (lf 3154370575)) (node (lf 3691421747) (lf 139648580960286) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 8855401037858544992332) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 1071975468972752984) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 963870385950048390) (lf 1144009973803499566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12416639157) (lf 6641611587432091074604) (lf 12416639157) (lf 12416639157)) (node (lf 8389369941) (lf 1130517864806744072) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 6789149491433807593480) (lf 2072827) (lf 2072827))) (node (node (lf 95119098552453) (lf 7379454319987958022172) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878649892996) (lf 9371756733043346669614) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7047258181) (lf 1130533258372415502) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 7674728317161321299980) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 7674674279463350894614) (lf 11208351879)) (node (lf 1417261) (lf 9297933719155262193694) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 7896125297933001785398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 140754334040102) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 106505) (lf 1080953531236483100) (lf 1153035866164822072) (lf 106505)) (node (lf 93091568025198314593337364) (lf 7895990182247599030312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650899) (lf 14362001492) (lf 16577650899) (lf 16577650899)) (node (lf 16443662547) (lf 1130537662727225452) (lf 16443662547) (lf 16443662547))) (node (node (lf 1261056277933637640) (lf 109956800512067) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1466523) (lf 9371756731943835041836) (lf 1466523) (lf 1466523)) (node (lf 8523604055) (lf 639588121155059724) (lf 8523604055) (lf 8523604055)) (node (lf 1153060609606910172) (lf 8707745983091911983112) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 88858040197222780681601030) (lf 9297933718055750565916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 8265060175009817395246) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 1130522263658627092) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 6789068429939049660430) (lf 3309861) (lf 3309861)))) (node (node (node (lf 109962438189190) (lf 3506539) (lf 6789149506826970382372) (lf 109962438189190)) (node (lf 1433647) (lf 9297969747952281223198) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 9298167919530025418806) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007367613317292) (lf 1130517868833275972) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 29139004465171) (lf 10603749406) (lf 8707908145663846449220) (lf 29139004465171)) (node (lf 31339772698647) (lf 9297978760649094119464) (lf 31339772698647) (lf 31339772698647)) (node (lf 15034163414) (lf 9372026971011221946454) (lf 15034163414) (lf 15034163414)) (node (lf 13724936101521842143284) (lf 9002641686692668473352) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 14832345237) (lf 123151745450051) (lf 14832345237) (lf 14832345237)) (node (lf 8523341879) (lf 112161729380396) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 1130517865075179532) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358904033) (lf 1153052355618258952) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8486322021408760414342) (lf 9371756723147742019612) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270217) (lf 123156980039726) (lf 14564270217) (lf 14564270217)) (node (lf 16040911015) (lf 1130511268676403222) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 9076536752677232869390) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p38198 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3649408ff4a5c305f401d80b0864b1b841b4431f863e0c941b452df82fa0bbc38452dd9012229a96dc8ad10d6168296cc1ad03fd1e663cc8814913f22ac44f52d78bee0fcc96ac5d30c554b4e177870aa5a3053484d52b78ba64ada967d0a108ee3fd2966c1a5009a49062f89240a5970fcc31252c9863207fa963c3a3004e0eca962c5d307814b0e2739058a5831f043e652bf84b20da295ec02725154ade02192b6a57717e48f652b99166217c2bd52b788120f0295ac6c1214d4ace14481e2a563053482c52af82ae422a956c17d0076482a955c1e324fb49f43f552a980124a9e0098112a54b164428252a382a640ba950c0650296416294fc00900264a761778116a53700240099292a533164485352978b621a9294ac5bb0c214a4e0be8112a5230a2c0f1528f8cee4a362d88704a5170e8c2e484b50765489e1fa9226a51312dc1d952878a0a0f1427f52858bba102a941c03b250305f4923527f860e499a93ec80910fa18320c8c19124ad49ee02b807c8663180402d83d2865f0cbc1aa8330a4f300cc92752778ba218aa908c1a3242149d638282c70cf5499e0d29266a4e700dc02d807ca4e304fc0068078a4df0694180821503ca48c4309526d89b60f4a935c00d001204e2934c0090275499e2f5805303c9499611f9263882a01fa8bdc06722f546361cb918ca4c310142e98624828300cc03b8011016504f60a0801302791c662f485bd0db6182c43a88ab113e1c62387c1ab007a0742384c0ed022119fe37a8a228cf71c3c2d387088b4b19fc2d2867a8fdb22dc44b87eca4bf17840ec525d811202ba92dc5dd0e0d0c5618a831106d149661c78328a4af03b409d52558b46169435241b7834600a413481b6a4a703b408b525181120342927c08901654936076873381120072397c72f0b5a1cca100c603040146461c4919091870c2c46187f991521fe2925c5e10785492613b827d04a602c2923c089016149160b8816b016122664568898a48706bc129801ca4830c040f2523f802a16da91ec7dd1137224444d523b85860da291cc043022548de0d685ff0b6d1fc645187f0a46b183c919c1e3246321a443a522f84a20a7a916ce7905aa37aa915c4bf245322d441ec8a91079102e205922780720f02912c5b70e861b8c298522388121892910c5f30c4d22c60d1917703751e7e458879f10be15f290fc3a3076148760d181b68e9b1ce43a6521b80ae01e290cc243049607ac03c474b8e721d2a909c7432425485e1718368a42b0e8c2df83d90761484e36f8530a4230b542e0802d0371483e2df83dd0c214836128808d01a1482e0768112817315d41cc8774816b02d400580b8a4131d042b687270ee5481e0b2837d0246062a902c3730c9a1d423afc741071a15a43c187730bf6152c3af92038c6e046a900c5690e821e0c8ffc38d0ee947f626787a10f9d47ee0b1857d097205e28fcc54f0ebd046e39f875d0ebe1b742eb85b6822b0454006811a810306ac01b85df05da08e40eb407f8102002403f479580860ef23c9c0070f2a1e4a8fbc57f0ede47d645e885ca3e721843dcc8a90f7147c61cb8776a3df174c1dd51ed835a0c5c11a81fea3d71ac42f38612a3d317040db51e789b20f4a8dcc32723714796046829701a1478e38d859b0c2147861658368a3bf0fe48eec5f707a5476e161832aa3af063c8eb80d0a3b3010c08b51d7802e04ea0c1c16b030547562c18a1723a702744ee51d181da04fa3bbc7410eed473e44887fca39b06ac022801ca397168c8e4c3c3091e0f028e3c5d908a20f0a44ec25104e9222e455888a8f331e6444e51c588c6119c8e1c4e10a6147066e18dc10a6146fe2f08045077d46f642d8814a377063c09c801701a11f6645687d8a3731b7439851b789b60fdc1e947e181de0da23cec79d0fc1024e0b88092a36b026c04e89daa3670b6461951b18bfa181415051af8a9210842488458a35b06fc00e519788d646a23e5d1970f9546ae34082a48f4b1f2c3d2885d0afd46a623482a4a34f1d0410085ff0c061dda8d2c60303fd468e0d68200a34303cc09c519f81da04e28cec25123371a8c8ccc0cf0549465e45f885ca32b0da43728730a327033c8c8c2510549463e425857ea31b1d042b886a30ee9462e0d68605040146262a4849b08b122164518884a30f1b743825185a30a341c3358b9ea30b199c3398b9aa307152422c51818a9645fe39f875ea2fb22b4407517b8c0a07fa421c8bf108545e63e0885e9097451c42f484790ce212a3d0c7a1108d45de40a885b0fbd45d62a7845ea2e71fcc45487c2a28316848a0880c800b001400085bf076218448b8c80f115a21da8b7c7f3115222d28b6c251054145ae2fa8624a2d3094433881c104ed18be2d1872c8c5b18b42d1862ea2cf1e8c45c5165812a18fc8b0515586e245528b1c1af03620da28b0c25104f1457e2128530a2bb1cfc3398760a29b1ce48a647c191661f028adc1bd04e9456625384cea2af0b848a851558a8e19243a85153858645461288368a29f058c2a38178a29b151c3a7514b8bba0f02462c7d710d322ac3f147918f2221a42d047ef918a225c3f7514981da00728a3c8b31161451645f87caa287231c3e9c8670fa522f645f88bca28322ac43447a38f461f1a2c1c09901362dfa2c0c42308ad141e2c185070b0144fe31e83630a61) (ReplayFast.packedGroup 6 0x1f1e3e38353260b219c402432781da0c9a97ec2d1022d4bde02c823321391fae40487eaa5e71dc439741ff844e07fa453c215114d0c9e193813ea5e300d490d52e9861a0da2205c04b00d616e42df840aa46708440d291eb051648ca96ec42108b94b4602580392593015403c487d8bf621f291ac1a505161ac491a52b3a462183a958c13f001a01da957c02f241e45c494452a3842a4904950d2310c2146960d68327234942760d6909c907722cc41d5289874616fc944526da42614c407a84b0a3c7069414981e287670e8c1d94f35834a0792453c1a50bd64bf243ec7710e55080603181ad064e0802025cf3500d608a495983e924da131495792a300964ac4840814d20b2019427390a502a640bc43e82fd254121f62f581a503ca1fac404887d114e478a958d29925614a8e9578f35256601ac303824500ce053482c831702a640bc950d19f031e4bca936c06b1e6a4acc1f48229255e4a8c025814d20b24a6484085eb24da1fac404887d02a640bc076920f0c22424c2de90a305de476294cc1ad253149b603585eb034a08a40f1926d25414a8e957806b1e6a4acc303824500ce053482c831723a24a8a95cc0c700394abe79a92af25654a460d292908097013402581ad210145ee0d6831922f54ace435909a80970134025908120b24a6618b917aa4db17ac95951f78b7e179c358860ea3674ae441d509d8c064b22450c27106d121ae94c9286902b1a8c8f841ff8d6a183a035c06b07aa46cc0ff8f3500b6427411f931f205e4b5c84983a30bee205498c807c83ff07fc107909d00d60f54435905900ca49b484d83df2126174c8fb486b90d607fc18388a12149138e27192e8a59f1fac2d0880910e52256032926c90d701ac84e88950ba6424c1ef909b07aa21ac1e8850090d701ac84e88950ba6424c1ef909b0746173c84f85d1214616e40ff804d034a17dc1ea8e291c4e0f4c8f3856b09a642942f886db03ca1f94456886b0b424bc4318853108de428244ac06b07aa225484d83df212647de8fb92a2a53f11d4298489583fe069402692cf214a17c40f287e5115a21ac03583d5213a17dc31291b3112a019482c8145205e4a7c95b90a321261b6c2e483a3264d22560ff81a5009a4b3c85285f103ca1fac404889500d60f5484e85f70c4a1a9c7148e2707a615ac26992f10a6211c42378ff521420a2498952cf80d60f5484e85f725864164450c8a125a14b0e03284e707a5228603583d509b214020ffc1ff2101223e34485a1111a22b443541ffa36642742fb806b07aa08d493b90a300ce06b40ff8319214a1b6c17e81fd04fe0f4c262862d0c561a9c34b85cf2142427c2f686310d12223c45188a10e354a8614592cea367422c8d9805b2542426c0aa9321006a40ba950d09d2366016c936905900d60f54982908aa3ef010c1e051b3a1163cd495091b32102422c79a909d0bee01ac1ea83d3098a4b0c8fb90a325ba42948f3909b07be424c12092d6a5bb084c02685f125b947de03583d5213a17dc8d985d1048218aa8f6c55b23ed46ce03583d5213a17dc03392f723da08dc31585d1260e4c7c8d95307a13a01ac1ea908b24da4c1a97bcf35213a019c97b908aa6274c4c34453278b424c4e85386c10d8e4c4a441c8ad11054c962108530a647172425e86fca5c7228c447528184ce171421e92f4902b01ac1ea909d0c5a1a9c31585b90b9e427c133843d25c6205442d88870ca618c4940532180d60f5403c531f806a01f298ec6890fd6202444a52e38ba6424c2dc92e3005e0ed298dc18f02754c660198fa8a62f4c2c8175315807201e23ffc8bf0ffe0d4a035c06b00c23fd402d80d91e694b2e2fb92ca8817102c8495313a14218c484f52b3834a083c95953118ace1652987c6dd0e554b8e2e985d125c6424a981c20300fd01ae84e806b1e6a1004980840121164c3c936909b260601e2987d05921161004982d30500f146ce84d9093205e12dc84590a305f646ca986c1ad22f54c1e9839058a61700d403c52dda4821b6c38d92dd0fd54c2625a8c9aa60f01f4982c035028e40ba981c03502aa40ba980c23f00fd4bfe01a8076a5db17d431352df806601da95ac03300f14a0695a90a0a3db17e411b840d25a901ae84e91ed25ee422c035928120b249b484d8153205e00ec97692df21454bb62e185c9213e4bb4849528181b24a047fa52fd85fe0792975c03f25d54bee26e831b02794be62108478a483069492052c386020bfc96190a4a5ef052c0ab905924da426a97ac6310ca545063189140a5cf0bbc08a43b182fa02c2035c06d00d60ec48f6c0df1f510ec697992e7214a47b484085f1034a4a0482c818f24a209fc0f187e5115a203c936909b07624bd4849526d8bee49b2940c5f71c52389c0a68145213640bc1fe928107a6108423a84d30a624bc62c48504a3db037c7d485f725e247b48458157213649b61fe926ca5eb174c01f83f307814bc697892f381b23fd2978d059035a17dc0a681450296426c817908b07fa00ec0be9281046a49740fe862d04a219ac13b52ef8b5e0072976c5cf007e0fcc975c455077d4b2e2e992caa5d3137c29852e781b23fd48f3909b255e053482c84e70636063c09e52e58ad614c2971c4bd214516162c285028763009c1d180df1f520ec41d9842b096e4a0481751e78bea0ff48f352818076)) (q (ReplayFast.packedGroup 6 0xeca198d1fb1f4a3fbc3098ff900d63f9c35c805b042217ac0298331229a3ffc7fd927f051622443f38599116544fe2b98391032d3ff614481e28c2747ec30991e91fdd184e7d291fb1fce01ac30991b71ff244fc02d8331229a17ac01c92851ffe3fec03e8ffd060e1abc10185bd24fa499a904c23700fd48162e983bea3ff0b0c17a51fb81ba01aa8fcc24300fd47a602c88aaa3cb17d4315461380d6184c8ebc0392153016c03c5097896e469284ac6c10c4942162fa930e90674214846821120fd204621084588c2b20cc408461380b6477484b909507b242a22cbc6150b2e184a8ddc5d925b946de02d91dca34f15d40cb4fad884a024a7d5c437243d3e9602b91dd00fe01ac02b921b007200cc101800d027e469c00f83d3115645342f28fa51ff23e147fd8ff30d5e428c7d3d17122a93e9610182fd234e035c7d58fa51f5a3e9c0288f350d5e48c48aa51a7a27e035c7d583d91f4d425e1f183d7212d46968aa85bf005e21dc8be83b2a31710a423c515d80a20a242f581e2a2ab16fc307514d8bfa0f4a89fcff907b23fca852c5cf0c49428e21b9214a14316f430a509f8bb20efa842c227041a421245fc5ff03f922ce9718688915718141e948a98a7647ea452c05d24e1228e2f5926e912f00ec99448918bd648d20ffc5bb03fd21fe2f5923290e717ac9514871808a492a437c05d237521b602e91d690cf06b48d348658e8a44fa193c063064d216e356928090b3068c8f448578e7248123afc75f240121562e9922282f3058c0bc418782ca061a0c6c16503191d4e39c87528377068c0dd41b5834606d20dcc1a3037105ee0b1817a82eb058c0ba417782c605da1d7c3a3075d0ed61d183b4831705940c5418982ca06220f3c1a503cd077e0d281de83c706940f141e1834a07823b5c73b0ed51db639d876c8ed31cec3b448538e7245523a7c7390e9d1d4639c87508edf1cec3b7480b87ba4a223eac80b0fa91f2640587c88f7b202c3de482190ce20823c7c8670f1d20be43388649013219c41747bb90ce1eea3cdc8090f351ec642d87b08f2f216c3cb482d912e20b240ec89710391eb644b87ac903722a440d47f391521fca403c8b3100d1ea645987a88f4f22cc3d34829916620a2411c8bf104503ae45f80ea810f22fc04347f5917e1fd2402c89110090dde448837690a3224445248039146200a419c8a3106512a645584a8900322ac40040079156001a31ac87f0c69168643985a0909f21c42d0483790de168241ac86d0b41144e42c8512904f214c289482590aa144a411c84f0a25208642b8512900f214428944a9906a12a2402c8370951107e412841e9007208c20f48019042107a3d8c827083d0dde403837686a720141a947af90060d4a3d4c80106a503ae3d780ea8f4f1ec407540878f4e021a3c7c7a9010d001e3c780068f2f1e5c003479b8f36001a84dc7550bae4a3a849c5b10ced422e0d5925e836f171c0db50818e7e47e2817c22124213fd63a091fe9f5301948db4e2980be479207cc16f01f11ba63a186e884bb06bc12e47738e821dca3bac7410ee907f60d681fc83f706b40fd41d9835607620ebc1ab03ad074e0d581d283ab06ac0ea41f9835a07e231ec7450c791d7639f875c8eb71cfc3ad47598e7e1d62167c1b1059d07460d581d0832f05b40cb47618e7e1d82713c375229922b603191a4902b15c440a486b8c024b0a407c06325751ff61c9920881731d0405c47e380ce462a3d5c54f22b9139622583be81830d741ab832a80d7012c435805701824cd484584e507fe426c0aa902f01da01ac1fa90930b7e0f541e28327027e495c85282fd031e17a47fa93330c2221e444887fd009600d443580d51f520cf40be82d10e111396025886b266a422c30281ad00ae389c71483d309b61384272909b02aa40bc01a80ed003a10a4298840b82fe482a0f2c6db0df90306840806b042201ac02580c107ea424c1ff909b07aa42042f5886b255e483c817887501da22ac3f1806b0bd60694025886b00ae0f14998813b03ca063c0288ff48183420402580c121164c0c03585eb034a012c4358057101e426c20584db07a649c42fe82fd0f564282407c06b0bd6427c23b90a125a2424c1ee920f255e21dc81788ad101e4a740009232a13f01ac2f5804b10d6015c7fa909f21260f74957931681834204025886b00ae4cdc19883d3214a17f485080c11fea01e4006931aa13f0144851806b0bd60694144909f25554cde43584db213601ac84085eb0096015c10a8079007200d4849902f214f0f7495747ab85161ac493e81e0818301ac10a804b10d6015c028829324821f9c45187ab00f20034019813b1f52061406050a3809601ac2de85bf2146429c849533584664a62999c22700d54a7643580ed009600d494e52a18bd6069495081e4a663012c1fa909307fe426c1ea83c500d617ac17e804b10d6015c09f800d01da40bc98392aea65f146423c50a78bba489a84fc04b00d61ad484f85d9244d21ae853886aa53b4a2c94e532d8d52182a982c51306a64c1442b50a7873e429a82cc6b10c1921ae435909b20b2053c845532b80720fd403e5289805e4a22994c17d02224c9e00b80aea46b084491a53218bd24a8493f531987fe136419853138c6e19d2983c20300ed4a7694e90a28183020c06052eb8bb24baa8a9c38f22a5) (q (ReplayFast.packedGroup 6 0x4a162f79290a4f705f492e501f88163dec06c901ea27b163c282513b85d6075a88dc2d7223544e62e88624a237172c0dc4fab8b9a3eaa881c4230c7943a6161832ca19317dc858c3fd0c55105630281fc8817102c20a805b07fe4ad2829c44b07793f5e1ff807c882b3f5c20584150822414a20acfd7082a01fa83dc47b086e116c5634415882a43a41018239047e08cc85891392192170401487d710d2457480f846b20a7038c88d4ee18b1e140a452d21f22e2183a20acee1219210542f7913b08ee11a480f80dd2235105620a9052805300a4131921c882b102c20a90b10b9617349a24415914a44e477090c9041a0cd4205823d082a41ec19782ff15f9414e45291391dc24324106833526b241ec19782ff23f61f943ec9053216208f457e5053914a44e477090c9041a102c93d9103250a4adc89e905305b24d3293dcee121920834018927b0372487482982d104c648447eb5359914a44e444a840aa4f700bc16a81b8882b105401b823d24f54d3601681b8a3f7014c17f8f34914b3b84864820d081617ac1ff934d26b2183443a886922ba47ec80f805308ee41ec89d84db0516078417e88a4a6b3102c2df85bd268b440c942913ca3f717ac8ae81e323f6407a770c40b07fe4d1411790b11dc20b548298ee380b24c2a770cee12272089c771805900f14d169ac8059263e414c9a282d905aa44f4858803726a7177c0eb534580b23b8489c822700fa3b8e01c803722064d148584ee1a6b201642058ee31dc2105411b93530bf24c7c858927720a6086489e82db15e94d66205935f26b244e420a82370bf249da9acc40b26be4a1488182d100b2089c9a2935921614d162df803103721f649a688770b2e18341ec85e726894d7e02c833526be0bec98583ff08154d7e02c9359806e08bc03b53578a2a13a29a9c23d006e01649a953558baa0752981c7d910ee183a926c0310b9a3ffc16a912d902e1e740dc4fff896e0eca7fcc0310b823ffc1d9880d22fa21a443b81e3055a183a205d12d0816007c01c8037006a00cc88190b120a63f5c25b82631ff24c0c131935b26b2035480f4fff843a0f749ad4ff987aa10049ad821d2271102e205912d1ff2407c7ff820324953ffe02b8fff2192486c1ea83f508020fec8819139223616fc2f586b90c1e3e1443b8fd722fa022497e880b2162414c0d591489fff015c03c81ad00ae0f541fa840107f6440c89c911b0d72165c43b917d1016184c829924d1fad3fe62058057225a02ec90d83d507ea10041fd91032272446c2df8fff0d72432499a90e9044e165c43b917d0fb2202c82980ed00ee08bc7fc534d8d721ac49a2d3452235102e9a68fd70066016c20591392687100403c523182fa0682205c05b08164d347eb80332462432403c8fff87aa3ffa918c05b20f64d347eb8033225a4d5403b440ba69a3f5c019805500ee4d347eb907b225a080c9a190b126ae4d7c8648233046e44e40d683d50112015401983f52462440c97e85e722763f9c14e840aa6bf0f549a190b104060fd42009103227248c42f592fca6af4d347eb8055256942562f99094a3f70a2c8fd534384724d0a9a6d07b225a035480f935726994d7601b8078a69b01549a6535b8b9a48748bb83b2a6b30f5c99f535781c60fec88d535584664d0a9a9c5f90baa4d4696c81fd03ae454c0ea534f8bc2075a9a6c079006a0524829534b882201fa9a4c5e103a94d1e200807e9fff0fd41fd8ffea68b11a489d5343829e43a29a0c03700ed4cfe235911aa5fb00c42e0860f10ee45f43ec921f243a10ac12f9278a4630fec88d86af23f711dc89d4fffa236440c1088ff3203d3fe68588ff780624bf40dc4ff38bd648c27f8c5eb042e078a230c7f70615116e22d851908c13fbe33586d09fcf0a747eec5ff234522fe14e88be9f4f07a4067813c9f0b3e9c309440b803a034416483b187220cb2198c4af0dca03e20c8c06b06623fbc8fd805903223f9c1ff8ff7076201dc01a81491fb90ec6119933e832310047fc83ff266a3fc41fa8ff300b23fdc7ff8da51b4601641ea820300ea038c35c8f850b2e21dc8be880b1fba03b40c8817d076204fc384840b063a0bd28dcc60323714cfe0a78ff09fff4bfc7ff533d870e0e8299dc57d100e217a99cc45507854cde35c8596a6670b0c17953318c0607f2994c17d05f54c8638d885110f14c5e460876ea5e709642db43b1884210a41d8440b881649b2971d1710b2d4b4643b860aa5870a3c34452bb8b5619d2957c573032d4aae31d9223811609727fdd1710c153fbe198806b1ff647ec7f783d50802016c1fa8ff91fe617ac10886b924464552951c4f119f54a762f985cf0d76189a947c5cf0c4d4a2602d8076a50310d490a52718842115a937c39306d1497e2bb81a0a497015c03b52358a961d62919c5d90ce9488e43b917d0c264b7c7c248a780a6229a7fdc33108023fea7ffc1551fb93fee0358ffb01ba3fe27fdc33100d6488c10183d507ea03747f78ff300a621fc2df8ffb26424a847ff82fd25e64002911c331244601aa918c5bf0d72183c43a886922b9488e121807300ea080c1ff83f501ba3f9c7f78ff71fe617ac8538fdd01da47441a08116a42305f408a51e98dba21f2851c6e309613e960c085309167152422b4331a3d20cc23f3c5bd0c21184e01590a2866346dc19845998b92) (ReplayFast.packedGroup 6 0x363410181b70fbe46f4a2b803901be3532a2bcd8d003e14bc0b5851d08be3a3421e89d3076a037c6a68035263b040c6f4491f85620d8c13c852f02de05ac28e8171239a00dc020845f123e3a346c68d4d1bd210f413389d3263a070ca26c10116a14c76563820f0452395e72b8ecf124f17e40fe491f8a3a14bc0b8816f239a117c158803706c609e431886ad124e4c7468e891f1ada07f42f285f91b0a08a4a26491f841e247a98ec26728ae10f45a182af158d249e020803702e205bc8e6801f0386249c98e945781be34e2a28c4d906594c76133816b087a171442d8b4313a62d44443828b237a487c1da81091b9e349411883e11bc1249e10186ad0c6200dc68e891f1ada08c46c285e72899247e14585ef009a246698e81e28563517c1584909851e03446ae43f3923e51446c442b185620d8c13c816f06b205c400e81ad0542232c4848919123e0fcc6c4491f84c6099c718490992120a3c1448e56921314bc292851d0a56369c14591c0919705c40b680d08563517c1ac836304f2515c23b829f28b205bc0b883f3056200721f9cd6d1aba35a4144826512310ac61ac836304f2515c23b829f28b2099c48c82b11196124c1f948cb82d6099c465809b123d0fce159892685630d8c13c945908ee0d64a2b829f056224242d4852f0a3a117448f83f328b90ac6a2b852f02de14740b8946304ce2464158945f28b6007449386c308ba5182a2fc16f02e2517aa31c2031ada08141088d6926aa3612a30c16f02e2099c48f945d08724734723820500d5517e0d5801c923f05bc0b8891f00395176a2e8439086a35e2a2ecd7d087a39f270dce1b040a086c6984e1b9c36083c696545ba8b608741088e1aa8b738b41028e4ea8b30d8c13c816f02e200746c481ab1c62098c0b588cb28b2026c48f54599b1214bc28e845d08da4de606a8dbc87e714bc28e83f326f20efa1f9c3f507e60912a2bc16f02e251560d6801ca60708749818858a8a7055c6c0491982de05c448c801ca8a309946b4544f806e0072a26c17102de47346bc8037008234746b083e1234a12f46c885df02a235cc11681d2a89704940c453518c0a019c9a841d385da074a04fc09f02f5512632b86630b6d511e0d781ad053d511629d93b0877312741dc8416a88704b4099801ca883156c39d81630a76201a9dfc2f1277d50fe12b82a4a87b198432a85b6a8771c0438185b6a87316b42d1870aa86f07a492c824906ba1b0415054358a765082a19c4212856115aa18c53b284245e42be542f8a7650848bc857ea85b1f2c283542b8bba4d141e094298152060a290c5270a4213a2a13c18d284b1f2c2be542389264be2a10c371013205eaa0fc1e90545507625384ef09851d4e2a188b70ea5506e2a9917ea15b49d417950879e7642b410b9086a77f177c0ec42a78d460a8e15383570545215e29b93bf10ad506612494130481505e0f4832e8eff1dfca08c6952821505606082a0a82717540ec5411872e1dd2a01c54b2805503e37a82dea81b12b407c53eb80be07e245ad3eb1169502e1c285630edd50262b68ff4a80f10a404954058bb607529e2c0fb27894df63c4875d22fe175c9be8678a8071e248bf540181de045a94bc5ad252d4ffe2a18750a7fb07ac0f98346a7f703c485153f98dca4e128d5c0bb23554fde2ed81d2a7eb1cec39c8cb08fef1ea43fb8308a7e707a415053f18ee20caa9f7c5df0bb61d823a9c64d0a861d4a9f6c54310ad4fae41e84c2a7d307cc92c53e78cca19642db484786de1bd43a744cf908e133a9f2c6830edd4f8e0de8240a7c317641e053df8e22047419753dd8a961d729ced39d087d45be1b7916f0e9d4f562a593d483f717fc0fd53db8bf6046a9ecc8bd0edd4f5e3e48840a7ab1e149e053d384ea4f462ed81d6a79f0dd42a3863f0ea14f360de93c927971d5413b53c9837a0bd29e3c3cf0b6d4f1637582f6a787017c00e53978b4e4e5a9e0c66922fd4efe45c882f0af14ef61c2876d2777450c0c653b9a4261c2a9dbc095276b18fc13c53b38e2e33ea9d8c10102f145be8b782dea75f0be49d6c35d04ed4eae05d9190a7530d5c13b53a797d60eac5ea53a58c9a28ea9d1c38905494e8638b876ca73f4e7c22047b78f6e05629cfc82d0f89211e42388c6a73b202445c539b8bbe074a45bc8b7105a110a3dbc7c10f6d4e6613a82550ce9427e021909ea72f16c433a5395808207429c9c11d0e220cb29c8c1e9053d4e3e2ea81d2a71b1eb43e840298b9a00a29c5c03703a946de20091b6a71300c488d91772515452602e9148a70f48ec3855305894e4c129c2c0ef059d4dee9bd81d89fcf017c7f353838d72183a2ccc4bd0b314e062f0840309c922fe02f88bea6ff0b440dc537d8b621c2a9bdc0ad02294de6234845c9fff008c1ef8ffea6ef00f40ea41b585aa06d27fbc5cd1fed4dd61b493738dc20b3a9a8c5e1008a4d429b8c1fd22a64b629b7c063062e4b629b6c0410bbe0bc40eb536b87e20f029b4c5c100514d9e9438416a6cb09741b453638c7609729b0c5c10bce1ac49818028a6bf01349425299845a4a629acc4db07e222aa9a6c5e1008a0f0299fc4d709a614c2829c03f20a53e9e1e28fa6a03f0a4c7f84f7b87de1392205c40b1ef6407c072933e880b174c20284e4a68b010c8a544e5807e139294fc443105a2092948c471253d)))) (q (q (ReplayFast.packedGroup 6 0x3b3a6b6cd6d01be35e26b6c22902de05ac0b891cd01be35a42e080251ada21dc3ec81b905a205340a98d651ac2010c3844d6d8b2e47ac35c8d6d1b190aee7d5822920f636448be88770b2e47dc35c8dab1afa3aa406982ba9b5711a42358d8d01a637026c8c02710164a2c6c88d7301a6184c6d5846b1cc9364606f816b1ac24b9c6c84faba0f616fc68e8d3500564994101821d042234b46988fab10164a2c692936d1aa13eae84e8d550bd245f443b860b0d621ae47d55265a4ca179c2f485eb1a9a355469883191fce4bbe06a8d20a4cb00ac2df816f02d6184485388771a4a45f43ec928b0052354469682ef0082046283dc5bf02de05ac113907b0c22429c43b917d0fb2055c68e8d25005600a49458d2d1aa201041788118a0f7089c2f3926510ee41ec0ab8ecf8b2e1ae476752658bd6089c0b7817122fa1f6440581571a3a34c46928029035a34b4020801ca0f7055c6a64fab9a9a3b3e2348d3c9d7f18dc91b4e938bb238d273ac5e90c2139c622483ba9cc3072413a4e5782de05ac08944038bb2100c71ac449077d37ce0b7817125dd36562d5867c881f173c364840f0c492d0e2e786bb0c490fce1808ae88563102431541bb83760ac46f98d49006a379401b8e3107e62d0c7448d89003e395c71a8d951d960f647304d9583760ac46f98d49006e38c41b1827916863a246c48e5707e600d46f28d951cc33a9423593789b2b1474297845f086e365483d4e57840608749a38eca9c6b00a49ad87df096e46f475d8fab1c3e3a926f9c1bb01be36226e9c4691db12df60a88e70911305144448eba968700e40218d491bca054c75d81451c162cfe0b7816d09b604ea444c8951c15171e0a98eba83770ac41b182790a5e14740dd8b3f1112171c6e9803908be38d403a8b4307f637ca5a1c267087a2b1c15782b916861a5c5be4e358a3a00e401a852f08be22241338e35087a2db45bb8e571bba0f5c2348dd89caf05ac08189d29c6b00e41338e8108d251745b684f916ed374e1b18279056206ec59f888908d2383a2e3c36304f20ac40dd8b3f1112374c2e38e0f81c634f26e9c8891ba6383c70fc16b02da37b2707c0391be7038c73e4dd38a3a14bc01c845f006a099c21e8dd308d2038c6ec4ded8b1e06826f4c16b13a600d401b835f02022d441a282f29ba705ac4e9810316ed36560b589d3006a00dc1af823f05e65132444c01f0a5e147468e8039006e00d422f8d7907e635a46ca8d851112374ca2e8b7e9ba717cc20986c3227122266b08d691af20d7c4444d95843a21643ef91bd250235b62348d7c967f06ec06f846901ca35f2484c43d07c2487a2e3c46903750aee23b8db283770ac4007836304f214bc29283590a3a14ac43282bb0542171c10181bb043608a41128b3f06be14ac6b48d851ae617542fc909d12112cfe06f81ba910f221c8de921e921316dc0e986e8837706ec6f982ba83770ac401b83f30a3a14bc01c845f06c609e41ac82bb0542171c484816b0a4a14ac0dd8d6d1af2087410c8e851cc24bdc40792651d2637f474084e90996275c04d8b7883770d8c1ac82bb056200dc1f9851d0a5e00e422f80350b8e0a8413f801f04f206ec6b480e3232e01aa0ddc6ad04060d7c10e8219037610f4a2e8d851ac2104c2fc92771113364417c84bd05b62d4a0ddc5c50c6205ac4e986531102221c444888b237a1e7434483b5037617942f6810925b2374c18c8dec921335346ca8035043a08646f48ecf1cea203c707926502923afa2e3c2bb0562007c59f89091ada09942e3921d0fb6221470f8d4d00723a3270fcd6d0b8e09941b183590c621ab43298df30072465ca2e4df386c60d6470f490986c609e41ac82a50a5e14741d4845f121236543568df31c3f347407191971a7937ce28e852f0752117c0b5816d006e0fcc6b480e3087a01ac5be8499034136566a680371c6924262e2801f02d6099490e87db0fbe22148de89091b1a353421e803513a64c741da49098b8a0ea431886ad1212194a6b6cd6d008a00e46964d6d9a7200dc7114b3f86c60d6415d80e501be465c6be4ac39bfa398448fc31724d5246e2358ea8921311aca2e48cb82de05b40a881451c3e37cc18b81388fe31574a1342bb8fe20aec0b8816d01aa232c0688d209197037c3f8c2bb06c609e4158891f1cae0fcc28e85250a5e14ac432801f1ad234742e3821b243a1f5c43487f111964d7c6b648cb8c621ab46b485c7003e086c90e87d910ee1f5c0d1800f06be232c6c285f9046a468c6b989091af20e8c48d87910db216dc2e8861f1b220bd416b8b58923717b46ca91e728a524266b98d690346003c1af80430ba6358417985b705aa1b6448d8b3f0f2217b43438d950e3e2d7a465c5e70c1e0f841f48d791b02010c9ac8d61028a35923f8c36304f205c40b6890915850aee1b182790562247c72b83f328ae35a415d8203043a08146c289271ad90aee2e386ad003e48743ed87f11196357414782baa8af147429782b10072117c1b18279123e395c1f9817102da515ca2c81b70fb6221442d80d501a236baa2cc03902e205b4711843d16860a3c0688da2a8af00e4a2c8e23087a515aa2cc203007208741029457087a3a144938e42a8af0abc5a14e5787e614bc28e8d8d1c6a515ca2c8d4d0072117c746843d158e08741028e56a8b3037c6c654578b8e) (q (ReplayFast.packedGroup 6 0x382e114821b1c5922261e6888904060aec6a28d7d043a34b26f6c22926d10f361018e1b0bea173c31383cd06b2382a1e6ce1b0bea080c2e78ded1afa046400481d70a4a0d6494e91e51bca1dd419f83cd0e5d386e2fb8ded040635f408c800926aa173c0eb81ab06be14ac70d82ed0dd216dc32c86269c370d6410185cf0c4e382e36383a09afb00f46be4ded9112080c70d85f91bda37946ac4ded9112386c101821b0bf238ec6f2c5cf28c1374e297852523be11e26decdbd1a8a34c410a8d348f331e649914dbd9b7a39b410b8e3e9b7b08ac1098e4e9afb176c13981d49a93113c922488991122b5601980090231222602d9306837735f4752888903762b522e3c035022506ee4448d7d1d4a0fdc75d85c71bca05347058065255a06ea2e3cd7d1d4a22241fb85c695ab0fec6a4488991122b54444805b1a92222400481451cae37926c2c1210f252b560328e0a911306ec4448ecb1afa3a9456a8e890b7e11a476c8d85003e00cc01e8d491c620f841118dbd243e10ac4854dbd9afa3a9456a8e8922fa21dc8fb4d8591123b2c6be8ea508d23b642f38ad51d1216fc0b7816b02e202bc6c4801d08d6097c72981ab1b7a38c402882930062082c6c24b7d918a487256ac03f08964912485c36302d605c405880b5007a09da444c1bb111235246f68e34911306ec4448b7d1ca6083c6be8ea506c605bc1ac835f02e211ac23485f71b7a3b6415482931216007401e803b24ee38c46f28edd05f20b6c56a4b7d911235f4752836306b217e48cb81fc911306ec84f8de51112394c11a8b7c911306ec84f8de5231238c41018d7d1d4a0134444880d10d24a146e948899afa3a942028e890b9a3ffc444518984762df284fc36302de05ac01d909f04ee06f4088509f82d605c40574e35806601ea6f6c36302d605c411e811904ee00cc0574d8982de05c40d680670039361683d921c9afb36146be8d8908f60d8c6f4c2771b8314bc0b5851d02e202d4057803f08ad36166be8d8908f614bc0b7851d02e200f46c2805b00c2352406d8dbc9b1b00f4a2f4d85a39a115c9224d7d81ae36f404a8061037535e603381189ad32b1c04c89c09acb158c0c64d5d8a8e0dd43a84d1d87c20fa4740441580ce105260dc20f0452393a314c16b02da0682250c5cf0c510aee15d84a101aa036468e44a1857604642508d1d1aba370402e8d6502d605b40a68ded1b01128615d811901be018469042bb80b6046608c82bb1ad206ec2038c1b0a5e0d8c0b583590a3a05b40d084a12312164c1d08239068a09d46bc4d61806217346b080289ae711ac6ce4d6982324d7c08c81bb06c60aec6b4803704ea306c0b583590a3a05b40d0859307420d146b98d79a6fa16926b9c499023135a603c82ba880f176401c84071c69306e15d811902d605b40d0849500fd046660d8d7d28a604646b488bf289935a615d9453035a518c60d8d7d0a5e147422c836302de05c4119822f04ea519400e806b1cca05ac1af80351bb20bcc6f482d50136274260dc0e3183535868bb921e9837514c08c8c1b117e517260dc2bb28a606b4a318d79023206ec1ac835f046e08cc1178d851ae635a435c83d9213e00d403a8d6105e60b5460d86bd0741046615d9453035a518c0b7816b268e513c1018233045e515ca2c8d691b0a36346bc8d73006217041ec91f710ee1f640dc902f05a2358401a8118a8b30aeca2981ad28c64d1ca278203045e038ca2bcd7d1cfa3aa4750806b0052179c35885bf0fb221dc306544fa68e14bc28e82bb28a606b4a31845906c605bc0b5817128ae513c6be8ea1003a00dc13a806b043a26ec04d8ac6a89f0aeca2981ad02de05c4a2782bb28a64d1c0d69463213e007c01a80e31b0a35e41ec9466a8af515ca3281ad28c65164a3483d91b0a098c7165469835a518ca2c816f02e2007400f803501c6519e0b58d691b0a36346b085cd043a1ae42f391a523ee12dc43b8d810fb20ffc0dc8109137d4d1e15d9453046e4d1aa32cd7d04c601aaa2cd4591af151863638626a8a7509ca2980e328c1518e0b7817100720072a30d45328bb03746ae545b8d2e0a82a2cc2631c45515e0b781710356513aa29cd7d284e513606a8db2a84f0d8c1ac817102da03449dfc47705414ef616b8ac49c1f173c35d8e0ea6f34de474083db1d394de61ef83e51cf94c762b193bc9cd322540a28e009bbb08d46c88ddd1c8705447344d9186b20d7c8f3889506590aee15d8d91057637026fbce4707b6390a6e7cdcf028a054c6fb88951c9536e62358db885770aec98e8d4501be36129b4c2251cd94c762fb8363263a09d40dd86c90b9e06ac0b7817107f200740df8628a63b4c749afc16b02da4d6624881a0a63b06ec36485cf0cf216ac977c3f90c49499616c8bb2a13f05bc0b8801ca0f723140f14e7180824efa707c5f30c4936ae6d583e107ce39f26d5cd3d07b234e215dc2bb1b82364215dc2bb07aa06ec6d583e907c239c46c08d790892427c7074e7188d639c406a8dae9ce317647384dab9a3a11ac97742bb9b56370415d4fab9bae37f659f81451bf93b3e2d8867c9c1f35840a28b3f1ac9370607280df1af936ae15d846b01b2037c6ae42bb8576350470f8d919c1e34726b6c21d26d10aee0b78171057635b468e8d39239a34b410e936926c21f646a6887702e205bc8e68d2d043a) (ReplayFast.packedGroup 6 0x38fe27885069c6b10842a787ab0ce645d422e827d0bba01148e44e2d8afa47d43b64e2389da456270fc38f2721383e2ba83990ee5381e34980b89c030d740de82769bfb0a841528089278537de9d682f49bc3151c0bd4ddd8842124422e4dd98246061a6e7c17b1b731f2445d87509b6712642ca4d919b2211e26d7c04327c136ae33990809b4f1e940c64da389264b726cec09b02f5364603092509ae704349214d55837a092a6a8c399234d353601e827303b1114622384510a6120962eb8ebe86970d341a588249a9303bc9b94d41809a3fc269ec5bf1ff64af269cc3fb1c6934c63ec8ff69a5b010c1e14d298b764cb2692c5d3244d348602b91d0967f04940938a8a95ab13643974ac38eaa246e2c6878c91970b6c0dc4405897a0fe616d8aec86b34acc0f1414385fe4a82011c0231236050c69e8ad501ba34820a1cad506c60d648d48b3f15aa050c011891b057606ec5618d290d9217e46ce83f9119635221fcc5f903fa08d415d8d211a9a0a3c69a84051a7217e46a0835f1b120fe401d91391a4a0bcc6a884b724c934a656180231236050c6a082bb111206ec6a284691a9a1ac42f38d891b4e00ec69c8d2507ba425a561c02312362b5469081431a8206ec69880511a620aec6d384691a7235346088ac31a8930462df83dd11212cfe15d81bb0012352256ac061284e11ac6b9891b004635340a18d41057622240dd8d3d1b12007c01f803b007a34e46928d2d07ae12dc2e6935b0766376412f917d1aa221dc8fb8d451b9e356248dcad502de05c402d945500b6509c02d811915aa06ec6d9891b07aa491422a817102d602bc12f842b1a9222246d7840f1b45246e56a90a8881f173459f41438286016c1ff8ddc8287008c44481bb02d60aec20783d507ee0ff41f88d3d1a8a34e435c85bf0286362400f803b007a34946968dd91aa2175c48d887723ee183c6a685e90c6e48dc36e8d54923745f43ec92151bae10ac12f80b482870fc469c83fd1a8a16fc1fb8d3d0d720f5469885eb1fe64554690887510d211dc0308d310bd60f540b7816d1a9a2244145805303c20f1469482fd0285149619687e2881f304401182bb03764bac2078d451c3e36aa207c2bb0b9e17dc2078db90c49103e2fb85cf05760024707803b081e349444a8d290a5e149423c94271236051c69a4c1180460aec0dd835f1bc235142e788951a5237dc03091e7284e35546c4891b1b3a00ec69a8d911a5a34941798c109bef387c29785251c1e11e26f0c02303760aec70f8d3d25d634e444486070d7237842df80091bee21dc8fb860f1a9a17a48a684d91aa9378615d8889037636246f04df78fb245f42df801f007600f41d98d251c9e34b26f0cdb91b6609145834ddda56a046259fc031167d37662cc82db225936be73e80dd1b5d368e03580dd1b45375e01885cd243936e60b58171015e2d0e33580b089430184a1340238376008c2e784a10d9217dc97744a1894236246dc9427168536e60308b429b6705ac0b88273015d36761188d7c9ae705c40b6829d00be03425a1c0e51b652cfe90f9177243912860048119004606ec29785250bee12840ed8ac3167e0ff45a1942708f12cfe01d8b3f01ca376259fc15301ca3a72465c00f0b9e147431b86bb0b6e1a947168675015619da250c0230bee00240dd836306b22cfc46586c907f211ac8cb84a10fc608d46c88dd70012046401d8d9c91972cfc46580230bee002408c803d007600fc44481bb1ae603946dc82351bca3aca6ebc1531c85373e363909a9b7339f46ec806b1cca493474e4d738012173c1af91e7112a0ff448d82f31b2203946ec806b1d5e38047328c1185aa0c0c6084d1d820205d259fc0230012046401d8dce958717dc2e786c925dd232e01185f70012046401f81bb11960f7c5618df7081e392a561c3df004600241ea85f7023200ec01f81bb06c60d6456186c9232e12846ee87e295870f6c9bc8e691bb1246e11a90c89197002408c803b007e375c0a98dfd1d01008e03481bb0576008c1ea92eb11960f846d58d1d1ae6002401d8faa918b231442c48cb80460aec0dd83d525d63a141ed8ea11a920f7c75b8009007637840a28b3f1c0d14ae0d5803d0039008e01180e501b236e4750404b8bb200fc99c4023857601a40dd816b02e20394295801f004e00940118d891c7e394c05b8da704e6012a295c0e51c460aec29588891196362401f803b007a3a343588ac291970aec072852b119606ec0b781711cae47346d3806b1d52391c2e0891a9caf509c06c8dae9b4f17647bd48cb837638fc00492448a57039415d81bb0a5600240308d491b6514ae0728e23119616fc072852a9ae735240dd452ba84e03646d3852b1237013444848cb81ca0aec6c4803b01b2232c6b98dd89197388c6c4803d00ce16fc44480d90a56246c2f386b110ee46943ec88ca9c4711dc2348db381b236ca6cec0d91b39246e8fb852b8a5e149428e852b12364702465ce4f11952b0e0b68e231bae170474685e70c1e21dc3ec902f028a2b0a729ce231bae176c6be827303b20bac1244e4f820a06e271fc44f08aa39f2716ce3f1c5a046a71fc52506b20d7c29586e90eaa1dca71dc42b1c6316fc90f4e2d8c6e1dc435e86a49c370fbc7494e0b87de306a6bcd18f0ea1306e22491be911306ec10183cd1112306c7058d7d1af1))) (q (ReplayFast.packedGroup 6 0x530ea618f48aa0715bc39755018396174417a54ff80aa53f403b45f58bea1cb2a7ec00b01a131ee63d8bc8a9f7158c1c2906703160c043e988c71d5d04a62b083851d3a04a4a4f4c7b98f62a1c64094db8702536a3dbc3750f6e453aa7cc2e506d153de3fa87bea9eb0ce485c54c180ae530403b421fa1723d2410f9088a9830724a6054f38392043c17954f1a1c641cc0a58f72a9cb029ca7253b786ea4edaa77d1991a0d53b601982749cc3398403b54eb819e0a7aa74d15328fe05c401182bb003a18fc055890aa287094414f916d01761a048a18d649bef072c6fb52b180ae4ac2730d2df1cc1539e12891990f1951363a1944ca9cb05f4050944f05e548c6179923122b5538e00880b0a9c309dc1b4874327cd39b68d286591cd9537e3a185b69fbb01647ee54dd819e4642a6dc683275a450e8a1940aa9b3510c74054d7a4d6492aa6ac2512331469633291a4a3330e548cc54d3814e09d28acc4ef22b15346091830aa99f456ca66c35d05e5521ea438ca4a99713e467254c980aa4abaa63c563240d5316056855125b9530e79e820b1eed50ae8a78e2701f650aaa60c03505e552fe91e86fc840315d41cc8200a97b0b1407682f2a977125c03f54b986ba0be2a5bc7270eed466634b9198a94f1a04a5354b18a9e52c2a5ac1bd04f952ce335827ca963108422f9307269932f62428cbca95f1d84a1d94ad84b2514aa55c1c305e551960e182fa8d3f0e5c34f82a10c064d1a100c20128ca4d1aa54c75505f5522696b845a8d271a4ca4450818cce4202a53c0bb284552965198d9d199141ee029907aa9472b8405f8a489cd30d541ae8e68a9433abca4fd14303154e4e75793930315526e2b986972935527628b852708bd526e0679422a93306c4a2746958d2a02e28d5d40b23563592a4bc43d2199525604a8dcea3271a8c8c9549386aa0bca9dbd1470f82151c7548de10ea20d749db54918e8a09541b4548f8ad6508a9d6c5632759523634086d0a8d351a45fe544b815a512aa45c2c705e552262b8877490cf032c433548788fe3322a42c0550481520e2a38750a9030e040c652b9819a4ae2a3fc16f058a4542a2ec54706ea51ec0bc40c981925172a3ec727065950a60879428a63702fc1c0931aa8f7459c713449d893a3fbaa3cc70505e9470613691c0a8ef13bc67254758e0a0bdaa39c10d021e0072a38c53f283951be1ae82a0a8db18dc13b546b86ba0b9413a5469817e2ac2a33c4b10a61219e062801c84030804433805f1aa151967f3886700c6065aa31cd05173a4794519546186ba0d8c979545f86ba0bd2a2ec0c300390c9e19382f6a8b30b1c37447998f3200baa2bc2f505ee01040ea54558c922dea8c9c3972325514e213863ca89f0b1400e544da2a2458c16385b69b730dcc2a38db923e9512e2a88182a8571bac17c54278f72057a99cc72526714ffe0f580c9054547c615093c5054937060b582c327fd108e211842504b91b8e3a091f10a62180437184df0e6114be28e852f1b8211729ffc3970e821c9438f92f3a2c64bcc1b453e5a5560974048845ca78b017c96c53c3a41a49448ad53b1858e0da29d6c0bf03194e862d385a30e614e4616382f8a3bf477c17c537d807e0f0a9bdc017027d4de637185b6a6d701640fc536984a2008c8ab8274a6c3023412e535f839209f29adc27726930b841b453478aea0e643bb53398e3e16da996c25522054c8e31186d0a63715840c65307891e4b72977c0ad04f14af605f8dd8a56702b48b0526587220da2926c1290ac2062a922c64727fd47f60e2824aa3eb151ca1051ed8d1a0a828f3c3b70bc54796429854722ce50828efc35d04f5474637692daa39b01b40af51c182fa0bca8ddc68b0d1e16da1d8c2c3076146a624b86d4a34f15ac23c51a583961a4612882768d1b1a3434885b6a31f00ec9bd51898e7647b2725c5671c9534f61f48d3c9f0b0f647c24ff387b23fca744c5dd1d1145de1c193e49cfb108473e4e238ab2388a694c5e71a5145762de8e749197172c465513f8ac2512a158c5d3056144e61b693b0836b00b40da512d843a4d8280fc05d26353ff6026901e900b01447fe40eb82ce03aa254c3a709511cf61d388048c6b1cf431a47a782ce1e9a3c7c1690f1d021e0b4808690070e9440147b1874a1ec2400c3a51001107e1d2841e813f0dc404f4eaf8ac63aba74ec37f1d393a4e2b38e929ca7159c7294de186ea37826eec5491bb934e602d8d3883a7177c0e948478a7e211a2ccc3df257900be0178598a13f015c92b509780864daa845c21122b940be14786310d113a062b98e809a9b176c6a64d4985d235227ffc5dd1a593fde02293489fe3154c3ae48ab80ce22aa7d5c04521153b7639f816b0ec219b432d8531095616da76cc385228a22f42b18eaf03161c4408e84e89d9707b48b64ebb8a6e12042bf409f8a8a027a75bc59309453abe1c2876c9d530dd42a387c1228e05e49e28e269d4b14fc081837502f13a860f492589d3b157c9d04e938842124423c4e8d8a92127c2ca4e8987761544a154e858a8250826cec5451b393a061ca80cf032d39f68dd84589cdb39942db8743058e4542734c2c51bf939960f6869122d9360e2ac853b0af936066c18d810a61395e09a913e9ca7152424885949c9f47f40c54e4b8932391e23c85190b29390e2b081250315) (q (ReplayFast.packedGroup 6 0x54be1bd8383190154b6a94952b85562ffa349c38d0d2554a60ee8b9ca8f751ec8fa5527871a1e041d05525871a547a047c52d011e109c9b25523892611e434785b7289254862ee8456aa3f1e04349551d8f7e545e1c1914527595446a0394429c9f1584727550b8a82542aa87d2510012491aa71d2df0066538aa85c10302f153d602a8059053d4f6e1ae82e704ed0bc613e82f103054f3670793db017134d6139818283bb077469a8345037a53d41c4825107424f348ad8277058e19bc339875505f64a0ca7dc2a51d7e0a7aa7ac1dd1a6a0d140de93a9292b34141598bfea7531e1c3348deda7520e8269ac1dd1a6a52541cf8deca9d71cfc9ad82770a3a0bb43b04ded871218a445081a107120cfca6e94eb0bfe37b2a4acb2d292a0a52450c73f0aa63fc4a0d82ef05c622840c154c9a496532403b54c185c228daa4acd35067e07743c386692102506c3ad82ed04fa4924019800903f21e1ca26c06d29294886081941c9a6b077439f94c10c52454c69a8b2c9be704747404d3583ba53041c483a10efa1e1c128873f1a6a06c41638df324420664a26829d0bfe4b640319521032e3afc28a94f504ed51361c483a10e7e51fc128944d23214886a60838903ba0e843c3877d1be61cfc69a82c7036251fc12881a10aa6528491094f504ee19bc75f54f5858e072c1738ebf0ec152860e494d29be7094414f80cf1be5513606481c904ea09dc05592832951488695c91909be751348a1951c9b7b0724a764d35a8fe09441b48023057618fc4858277015606ac0e58df31b7a528469a4dbda2da48846de4df3a9ea01646f992d8a9eb05c4128829f00aa0072a72c77d074153060ee94c129ca1e1ca828ae0a9cb53040ee8ae107420e2c0d0941b0cd25412953d2ff006a4a9aa60c1dd29820e2ca7254e78bfe1a92a60c1dd298253961d08787052953060ee81a1073a506c3348294a94715c43ba87730d324ce2a50c5f92a1d527e2b1838505860caca8c936b8e220474a505343813605da14ac2af2a15077614a838903b94c761ba8d9ca53b0894114820f216d3986340940a83bb0a541c681dc94db0dd48a741dd852a0e6c14a838b06ae0d547308295070e07749f581f926d6018c1c3838b253a0e7453694a31492048c7f64a6d855e29b4a888ae083bb0a541c5835706aa398414a838703ba4a765e482af15f548c6335915789261b4a82dd3e71cdb514c2db41dd852a0e2c1ce83871cda0a541ce94f5052a0e741c5835503ba29b419c806d0246419ca608f569cdb528c5248b31263a048c736886f200e0c048064e6da9f6416a730c1bd24611a7e1c28563293e502a14ac29522ae1a7c1a294e502d6539c73681f70bf22cb412883451cc205ac03693429cdb0d1419f92d904a247c402c869b165a39b40e58277253a53a60368f77043a3cf2a73c39f0d3d53960d08199052a455c34f8345067e37b42ff94dca687356c7bb9151043a0b8479e4ded82da09449b793c525b247c40cb95211cda148c31b935a8d3f455c0d6829504a21a7c6f681bd22b607aca7281a09bdb1a7c14a83a122ae06b40d0816b268607cc0fa91530e821e348d28deca6870a5434f915726860e84128919d0f1a2cb434b919123e2017c2fc8ab318fa0ce4091806d1e4e544ca3f81389bdb53a46a2c7430e8a16da69acded1a8a089c69a544d85722ac28cec6a3102a180c8f84e6da89a48da34fc2950742455c0d6825102da1a7c0de82771cda46743c6469f852a0e848ab94e702da09443a0869f22a64dc49e280631aa1455ea8b951f068a548c14a8251053e03340d0816b04a239848ab8b2caa470e7ca8fc2950742547c8b65521801200440e5827704ea19c4058551f8d461a5c3c6551d857234228a1c3852285455e03694951ab6455aa8dcf4904223ddaa8cc2c30651545e14a94eb84a253aaa15c3752855545670c94cf828a37c214ad4cf0529541e1578bfea9c348341b454cf868a541aa4acf49040a3cf26e7c3750a8e373a914c1491e492d0ea3d8de0946f09bc1b447ef968609d23b5c8bd1d391cce43392ae852b1ccca8381bd052a1f8c16181ef05e60684a79817d021a490c8ad42959a16541ca4a81bd0e6606b40b6819913da1f8c16181f12792524417986eb01f60a5412595010b6e1b7419692ad143e04d413e853f145218fca0e92290e950a561d09495033206b40b681bd05864f240f881ef03b608dca678079052a0acc518878129c2490c095832d032e1b742b7872a852b05b4161949103320e8405d818f065a1c4436e85b70bae09dc924824d056628c43c0849d146e1a041c182950fde1daaa89cd37044e351aa88c06d0672048c793550faa02189aa85c2b917f9541615982af16554d0e02c95048e670e84a8381bd0482090c9a18733034152560de8375292a4f2417986eb01f6389c8b3914ea92b151c1ba835d1c02456c31f9494a687533c0de950b27920bcc2e8817d021a456c13e8705035e094c36385ad2685542ea6781b106ba0b14700915b0b9e1b1c05680a10cea16ac9a1c01d00e61892399d507037a0904a67824307420664a85873305e64a9c9a1550d8c3216da399c1b106ba0b14700915b0d8e1e346a880550e65542e0de8241299e090c02b9342aa1348349288278aa0f2ffc1578b2caa0b4bfc96f807703920bcc1ae8274a99f06f401a8033299d) (ReplayFast.packedGroup 6 0xec179459b8dfe166c37d519b872a466aacac3c50945564eaa78760ab23482c3a653ff85ee010417a41dd83ba4ffaac7cd05056e2e729bbc17d26ed563600880090165562e3be918ca95f1d84381870129560a840f694aeaa5b153c2109307078245d29ddc563070a062a6b2c3851ac90776a96838903ba1e1c9dd83a0ab13033c34b9484ab0f1d3401b82f2a997532c65255858d2e508aac0c2151e9155f608e8188998f193466355718aea033c74084210d46205423c848f10d554a612b80a31f59540e2ea85d105f5522e067948a83bb4eec0ee549f8d0202ec151548b8d2e0a8aa42d30d05454eee1a295809b8319346dc4b2b82624fa23f6c5d70ced09ae301873083bb2cac0b5952d03ba0e241d0826b05861fb44cc93bb0f1a1d041b4825727e23e5c6e0947305ed4fc63b89502a7771fb4595952d07120e841358199156a07745cf87811a1e527c0f482b5165d4c8e12b94068fdb54b4595838902d609ac16183a126460bdc17a810f021a06ac3f6878d0e820da412b801d03e64fc47cb47ed85860bd40d582f7021a043ca96838907420664a9487ed0d8255f40f48ea1038a0cac124868d0e42427a3f6c2c305ea06ac3f6532384d60b0ca96838916560e840b593232ae254b4595816b071209ac99193bb07421b0438295292a5a177cabe81e904854eee16186dd2a064ec2991c26b2a5a0e2459583a103ba4eec3c68dc1a8ca0b0c40a8dc12ab2043c99153bbaa5a0e249dd9465835e06b415053bb9656549ca96826b07120664375952906e60b0ca9681dd2646043cab582f3007a060c299874f115e0ad4598939314914c8e16187ed021a55643a6870503d21b741954f9783e64fa402e82a28fdb4ae4a45426b9a1609ac9ff44258ada1dda135d52d165609ac34b81dd173a54b41c4842503620b1ca32957c884b54b41c4816b257e0bdc17a810f021a06acac081c52b06095c00e81eb25720a8a135d52d0d2e09aa173d40b070a158c9dd426b965606640ee8b9d2a5a0e2413581b106ba0b1c16282e905ce0a94150958500be4684abe84250fda49d42eb8fbb1f2e051c7d047ed9bfa00cc125861f0e0910961ae82a50542017c16281b10c7e193466485512852440c734842484d72cac0ee8b9d2a5a0e24ac0956b04d604340bf817d1ce21fb499194850b6a16a4382548582d64afc00e825706d2560c2eb8d8b04c638ca991c63f0c9a368c6644425803a095c21295830bba117a3f6c1eb290a0a8a3a6c2f32ab20752135cb2b03ba2e74ac282f3036606acaac952d071205ac95f86eb06e6560c991824d0e9a1fb41355585812a02740c1855119914c8ea968b2b071205ac95f955905e606acac182572ad607745ce863f0c9a33242a88183030202cc24993232865560e0b593b1054207b42db557b8bb619daa32d57b06ba0b1415292b9021e5192abdc16b2ad64afc17b82f5021a071495c85b703da0a8a95fc745257d55c63c687410ee20da4a81c2990655496614b9258a9571a6c35085b69cc316ac33b4305917a398439d837d02ca451445e8d65060a02ec3ff824d054904ae098812b003951ee0678e81288f55e4031829e96572caca9482b52a5a0e241d082c30342511c17b82f5008251ec596548b854650fc0f9801ca8f7482c75054478dd655c40f48ea1288e0cac09a91e8a88f3a840c7941e96572cac9ffd52924330adc6824b43819e3a04a1f9442860b0dfc2b18eaf060a062a595d52d0d2e54a415a8b432a5a0e241d0878116560aec0d080cf0712511c15282a3287e0d741b2945f05ee010459693ff03da071400e92f301da03c40cb95030dd1479e686837f18f92d0ea948d0b0dd651ec5194b2baa5a0e240ee809523ce549c59594ab16861bacaae925d0d460a925a1cb43056e560a8f3c1dd016a54b41c483a12916557492e80af2af6511c0b88257287e4ec43c686c10d7a1a340e291e724314ec63a193b0aabb00ec01e82faa9170254a9681dd0dd656045a182b72b0652acac2948aa9570d7412b80af007652aaa45c0b507120e84aae824b04821b1c30c861f0d8206b4152910324ba00eca4585b6aabb0e240d582e70bbe070c92e80af054a05c4aae868cab0b0e24019925d015e1a5ca1f55839a0e51ec5184b43973e2d0c4ec5571aae22cbaac0c1dd2aff2e74abec2b516592caeabe8acd056e2caaabec2b505722e6aabcd579054955ee92e80af0022095ca1f9579853e4b662ff92d8a6c702349b15577873215d43bb84e71aa14f362a9941b279a18dc05c54298aa250a28d4c623235155d697f92df030555ce3e09420aae351ec4e3556f8dba18bc382547d873204d4a3e556d895a14c2ab5c10f295555a63e795678f720572ab2c17d2ac70bdcaac9561a4261c12aafc6eb01f650729e3c479084e4f1a9bbd55926ee0bca9c9c563070a4e4aaaec74306d14e4e8a288bd2725556ea958b9caab30bcc2ef82f6aaaf125c2825555884e19f2a91c421092611e43459522a4cb0b0c9325553a28a44faaa8c7d306a5553e17a85db28ad55363e787b902b1552e27c83ab097e144421f55498486092c02c91a28847108c1b45547a75a4af4640554589261b5aaa1c0f1022520264048442aa83153c3338760aa7f005c089553d807e4972a9dc56f032d54e60d0953787160e82a9ac73b0e72343aa99d25100124972a98c6010e59))))) (q (q (q (ReplayFast.packedGroup 6 0x491633592ee9a130afc19b94d098f7004c08b4bfd8b46176caa44ab19562041ca0d8ff10e7e563c32e94950bae05ac1c4825122c60da437085b703da52ac8b64be9ab2a469a16fc33705bd2ac6083819915612ede1c781e9070a158c750936b06552ac6083958f1a1607745588389074234146228d0d06de09445599143229e08b44578275248a02b46644ab1a9de2edc63d8ab1057e0cdc6cc82b317d12ac65db94ef18f60afc1b793f10e7234245fe9469156235940b287cd0fa61ea4463828528152ede0ee8a792b322edaa2ac7cd0f9e1ea43fc82810611331e6638ccb173e192c6834cc7998e191ca2a4cc7998e2e6aaecc1bf2bb157960e0827cabc7177438555e18382090aa86c61f2a19479e2ed8674928f006400a80d0820f068408391e72326251aaefc3370615577631f827c8a1704041b681632b460b7428587aea2e745cc89c55a386da0404ad19138ab5b0dd4ad655db80760442aecc0ab04e9575e37384ad059d251e68689471659575633995970f55574e33495970eb556f61c495bcaba30b2c19555cf83d20e3c8a1532f8a2a4cbaae5c1e9071e45b2ad4c3fb00f112be25786e8aa23529407180e51e01536680a80d91ed552967e580df1ed546ae3a182cd06d145be00b800d0161251e4a381a0a29f451445e91aa928f251c5194d998dea14fc082916e928f077462281dd020e479c4a38d9906da529408391e7128e05b41c482510e7e0da4ae582bd0f7e56941b6816307121cec63e837f146136660b6838904a21cfc1b491690f56310e370870a928f09440ee89471b32311c6128375263a1f2445d9245188536664a3816307121cec1b68d990f7e572cad28c7d06fe0afc5184d9986da36748a78cca928f09440ee8d99188e251cad488bd2b96536460982751d3a06fc61c8e81019e5442a6cc0a50156251cae58c131d3a536461c4d99a93636623b4c6810ed13666128878d29de569463e82bf0202366468555cd866e0b72ae5c251019e387aae4cd911b45479e8f381a088db1b5c23686ceab8f0dbc92255c5ab6e459c42355b58dde4b6aad7c1ab035a090aac4c46d255d559e1c583470741479e59691e703ba31128f3d1e714650d3e24b834ea3cf041cad791e72b4a2ffcac4839f06da559c334917f0eb614cc375810122721f0c3f982df057e31f2ad8c1bf015609f2ac4cbff071656241d055afa3ce2ffca7795898f0e559e1598d04a3cf077462291e7146554de01980b0a433168c352479b824e1e6a8f3cd0b0a8e44e43e488bb108e33928a7c101229d36661b685472b62453a68ec1151f25041e0838b9c862f451445e8d65281602ec18b434f8c461b5a18bc6810551041e08383170f0e486218bca330342041caad81dd2432420405a8c452b3a0e2439f816d22c602641b88d1d0f861fcc18b8d99069e0cd474091990d2e522c1ae81ed046a1b3c36a943d092e54dc37591e6aa6f1d7428b886b0dd10c5e740948b062e56226ccc0991b320dc404c8d1d0f861ee43df94ef2b3a0cd40b18e8123321a5ca45811d049a08d43ff86d5057e125c62c810100de0562a97c63f22fd541e8b98174a96f0e4ca5b54ef870e51be1a183a0a8c717dc2db54158a9e199c6d1540f8ef2381a3d7c7f30f5d4fc6a978bc906fe300a3e3c7c702e94d8e0f48e1f05462e1e1ae93f093db0e3c0f4834313da1f4c4638eaf28161c44340941493db0d0c1c285631aca062c05d811d1187230c70f49d983120474a0b8ea10ee251ba4e3c37d0fea4514184818703b602ec14f48c386ba3a82083c10703411edeab387c285370a6c9b14107820e342a130c37f04c21ffa083c7b71186271c4ec8107055627b40f4948a93b3271c4ec8b8723ea1f2445d93ed05563324a4d8bfe970f518c3c649d9aa0e54da060c1e90182505c0c78e1e938f27640ee8b572b721f2445d95ae9187230ca9589c71187230c5b24a318fea1ffc1268e81019e047414f81db0611230e0ee8b57057e27641b695b9066e1f0c3f9940f170d1e6e1bf871711863a72083c2b7146103fe07f81070f35271e4e3946329dd569619b8c7caaff1e047035507aa0e556a34ac7810d29518e3c09462aa0f0d0c5ce839f29df46344e3c1dd138e27dcad28db90c9a526c61249c79466271ca3151e782020b7a4e3d1f50f7e058c1b9873918fa479c15f95b48f6f1edc59789c70a8e077457891390f9222ec4238b188f6f55fc0d095070f6e0ae412894ee8f6f541c0d082b90f6d37ce18e829e8f6f5714a6a8a31067637cc3db55c584a20774621d1991885570e01e95c18baa075aadfd145117a4e4c1ae91aaab7b09448b288c10f9a46aa50fc105143d1ede03681010f6d56ee2ea827ca81f0424a0751578d2e455aadcc547227156de1b68541021205e28b2c3750a8e1f048a39164ab570e24ad551ab870a46aaadac7ff2b6709348cc55b18f861f243f988bb05ba1d440d9863f04ed56be4238b86ab570944ad555ada63a459c922524d86fa4932ad5d19d0d4645b2ad4c3750a8e1efc45791659bc245943a8547b84a20e54a3d55a78f8205e2ad2c1dd13ee2d5c8f28c42a69f01149a755a38f861fcc16e5373a6e603cc74055a18ba21c1aacfc24d0ffd56761c483a0ab3700340098076ab33077462494db1885565e13c827726a700f49a95505aa0a0a5457046ff843a086c7a846fb807a) (q (ReplayFast.packedGroup 6 0x10f47ac5355a8761d8294ec4530aa935a621e8d68a4eb0b14ab14e2d8ab638b28e3c1d524e9420e94e90830422089c79f5083a53a3d141068f509d9f153c22b42c5858a4d52432c5a71d9d11d633086670785103e84183c5078e018423a8471092e15dc0d086290f0e0e7c1ce80c5031e4a1ca979479081e1b4420b85d90772471ca4c83c3093a5124909954e877300341dc8043008a15549aa82f2881f033c20a9479250e03141e283c700c211d4238849707aa1b1c30e92d726fa526439984a10a361554a27842b08b6497412f826d1e862194072806b081e43ba432cf5b081e3cda250d47908ea11c4ab180f109422194a6f537d801a5574b1d855526aa558c0209560a6ab0d841639466a10715dc9439082a15b526417b82f5035651ca841d0ad078e125c84186d1082e471c2ec83c30cce127432b8455030604340cc839f073a5894a3c92b90b61420e85683c700c218749aa4f43a1063d0c1028f36a107086c1079082a6ab1e1c363816b03320e7c1ce947926aa4834b055355a8f24d5493a810d28e64ae404685b128a549d63a6927505f542b62bb92872852043c24b95530da2105c438937d0bb2060c2a9839f215a0beaaa9c6c70f0e125c0cc839f2aa655748b09640aaa70f14006901f2a5e18743639429021e0f1c24b80bb0f021e1c0cc839f073a32e4b2094ad2c460b1cafc832d2aa6580c7b1904502a2434aaa9c55d0fe215f41c2837d10ba554c63c5603ac060ad4b024b7586e20dd45ba5637835658dab26c55d0f4a0622b25c63f0da1514ea299624877f0efc00785b6816f1bec05b538b8bb64e2a6cac5a31b2950962ae94250311592637d80b0ac8f14e429d85371431591602f8776ac8713c427d8ca2ac83002c00480d0ac7f35a404d809d137558f63a88b151b3a272ab1dd4890da15586ab082f4ac7314e429d85351449525ea4b90d689eb258c27a8982ac6f06b412056078c46581c20b87e310e20d0412547778ae21f8c99883930eed58d62ec83baa6fb17649be471f87261c7cae85633887a2db23e5c7cb031558c62ae9425031558be99c8776a4df1d04161926eac5b13ec584562b807e010c8ef562987a616b4258562780c2180408c84df07a558962db94652bd512862509290a973492413e8277007652e2b11c5b70e0a06ac17d44df89be4a42b10c4f709f6326ab0fc05d00be5462b0ec5390a6e2a7ab0dcb97094e2e32b0cc4871929585e0b5944fa2c6513c1b45615a84611e428c842903065574059561381b203747b156118fc60922860c28f05124302aaec6fb2aba49d42eb85d10da1583e1e8952ea8f306ac0d89478ac1b19ac24994c4ac174ec482d560989ee2a8aa3cc5b50b5251e25bac4fb16e9581e311824510e2105ab02c48314a516c60b585b126c24ec2b01c483148d2d0627d8b40ac030e043f855ff89062c0a65cc5390a6e14d465c55fd8306007428b80f8abf7402c06c8f4eabf30bdc36e946eabef188c4355559905e141aa97c4f12a0b13dc66f548389f601bc24383eaa8eb188c8f7546faab251d29bdc01126f51d4e32683730ea50a461c08165052147b628e952f11111f461ba87c1228e3784a4180952bb90a468a287f50ffe061c1488308861b0da4186829e820f1f44083918d2a09041ea3781070fa246342b8838d07421dcc1a2871123d951be3e8839328dd57d62a9811aa3db31145598bff18fa0e048f692bcabe70df48f655f19c520c7aaf7c421091e115aaf6c343068a0b3aaf5c9470b6d53f602a94fd00f157a62ef870cabcf176c0ec558f9f5607642ed8456a9a706fca6941078332041a9e6c39902d61d048b193cc86430c84ac755bf9df23f140a98f92852b00cc9234107820e1f448c68294ab4b005c00980d0a6f34de429855998ae211a47fa539ba7364fdc3ac558f81e6556e37282ceaa9b175c38649c78246271a3e8cd050fa20ae4596554780c64682a9ac18326da09d2a95c3832759287e0808a1ea9a30e3cadf5495822a3e6263dc03518f5521eaa6818aa8d31c3c0e880371ded1f4610187d094630e54518545b808209d29f8c1351d014b3e0d292cf03c14dae2558530a44b15bc0b5873302fa12b407c83610a612ac630092248fa31f445584a93820a50723e8c1dd188a041ca7781990fa23fc4a0d85d70cd2556cace83350e7e05ac1c48ab31fd62a4c63e51ed8f9e1fe46844a9382460afc0b29163173a34341b5873b298e1f343e787a90ff20934184836903b61b848f647d1820e07743e88c4529de06641c4959d066a2acc7f58a9318fa343409182bf298e1f3c3fc830903b61a5c8b64feb86fa0e146404a93a9de06641c4959d066a2acc63e8d0d02460afc0b29535298e1f343e787f90612076c5ce836b0f520934a2d47d1aa6a041c0cc94ef03ba4fc43e8833517fe311455981652a8e1f343e787f918fa0afc0918309057e342c1b782810f511f46a7793f103ba06641d0835717fe3114ad2952b173a49143e88ab32a8e1f3c3dc87f918fa0afc091830903b62a4c31186c9290e437a549c24900d205640828ce48fa30e841ab94ef033254ac5ce924503ba2ffc62295a527e209e413b809502fa3fac311823d152602fcaa387d10f5a3294a43806f01cd2a4e549806f1ead3fae9f886cf0dae11ec55980bf2a8e1f443d680e700d209247f385ff23463f7c03181451fd5) (ReplayFast.packedGroup 6 0xe2c1cf80470332155456892af232205b44518b431aaa1464841943716ea1b2c2319457255a4d7c9054b75ac2640425a1c06528f215cca1186cd0d8e477423c812d08520074b2c935e968314dc29a8cb695a315dc943808d0ae6508c24b847908520e7c0cc8787078a5964b2a49c18b460f4a23ac0d501b23bea023c577250e0e7c2bb808d008e11d435e85730d9611e421394230d8e1e1c1c5928d0cfa36540cc85db23fa2d04a8982f488eb1af42b986cb08f2109ca1186c7078e4d9c2ec867d0eaa11d4438800f00864e44a1e4753a7b221720fdc35505e904c60fd81fd072204c495741c383020b149bb4047873e15cc0b6808d0f0215dc023847b0926125c36286cd0ea658dc124824b03861e1c1c592af0332155490588a323322d0c1ae952f24ea141c20c885f228e1f0465c89c117562774754961b28812706a1095fe91471f8c72b88aa8ea7011c249839f092e1b34362847b0ae605b404685770f0e0e2c65c92af0332155428288a323320a8c1ae83652b224ffc4e0952f0a0e217c25087c10ea5270672b930c8ea71bac9368419159e50844e089cb013a1d4a451c5190a0e217c3e0914715a11466b16952f2106395c3f14047873e05b404685771146011c36086970d1e092412581c30f0e0e2c957819900c6482c8d182c31cae51bc27f952f27624aacb274047873e228cb1b857302da02343c08577284611e436885270a32109c21485f70c46187ca3a85b726aa32e41c592af27624a1c0cc95f700ca0974b2c945907a60a8c3758b430462011c07d964f191e3f1c5ba81790f821f2442f88bb0afe389c2ad956091470e7c04685771ad21b043c3838b255e066494386970d4e15dca5e841510d6420cb1695fb2c26405c8028f11203640441f3804d11452d0605a8b40a97b15cc0b684171fee11bc1e283c9297a0ee409f82c32b2135a61cf8573011a508c36885f70716066405a965b0c5635a42ea8c8f2aa5596e2b99423016a1b449578895078a5956a97964eac9b005c00680b2ac7706acb2a55eb8aa61d82046c47701195576b268a4c962b14e429b8b14aa270d7416191f0aa0306ac0d78274a7870e14573526580de057a568d26527862b1c568931d13754f0eaf595fea4cb0ad41578b4ca30f0f84877463d82da4992207d513044a08a4737408d811a103c2bb863d092619aca628787073a0e7c0d084931fde033c06280cb031e4f0c0de861f0482461c3f153c39fde17dc335963b0c565574a4c95008c7b11ac31e8577034218a41cf839d0f0e0234030920d27624f0ca5080c7234a1c1485653c38aee18a41ce808d0c7a103c3c3839f00c248349d885050cae51e4a8493c30d8e4f9c9f583cf2a5d4fae250943722123d8c87783e1161118f60468787073e0e7420780cf018a032c0cc818f08d65964b2d8d5527d618f4b2ed0832c59596e363827d039652d42fb862a8c7b15dc282863d2c555966aae80b0acaf00fc1e0506d9ec641b40a29044acab06bc13b56538a6e14d45ed56518bb619f2afed473293257f2b13cf6320da052c869560b8c7e008a7e3ca1713ba027477c8fc71f7e19341ef8a0aabff285c9f68a3ea7d74fac99890e8abd70aac5728dc115b5560e1c287f0aaa701acaa98acf2ac709941318fc6aaa7086410d8f4ca8af558c93a8361238550de24395fea1c3037c7dc408d88d6023232bd1bf07761e542ee82fa8943128411282271ed912867a7822921c102361cf840f0aee18a404681a10f0e0e7406780cb031e51e4a1b94570942554c363865704924d8430293b12891554e368845b0c32187c9a6918723460902250d43728f2063c06580c5019e1554aa986c70c32187c8c391a30482070c43394990941554e0c780cb019e1b44124824b1b2a468c0e282c3065a19f43a29626a30f0b0ca8c832d0462461c17a5457873e02342bb8787286e0684067840f0a0a2d065a0964ea86f557492e4b41968258b28e3c14b20d935a62bb85050da247bc31e90d31ec643bc7e2910b044a35a231ec5770a0a582a046c787081e18f4a97839f28ae58dc2bb8629073a0664046942908421544aa986d104920f3ca248e292761023631e85770f020664b04855d073a103ca2b8629073e02ec6478cb90afe217442f9145228e35940c6956106920df43a8863f011a471a31ec39f28ae58dc2079651285210842a895530da20924331865727c2017c408839d0332494471495828b6318648d1408d8da2187c30c82c32c3e0234a1b81e9011f21ac195408d8b6257ac04780d1011a18f2a2bc39f081e02ec3c086672ca2323c3c38cb9033258242ae857f10ba217c8a291471aca0634ab0834906fa1d4431f86d128ae0b0c8e3c4f718e1199ea1484210aa2554c36886670cc64f848e3817d102159462bb839f081e14143c396512c9d4a362eb928d0cf95946aae924eac9f582cb15cf6301be3f12a2bd6250c56515c2d68704ac4b17442ea82f4ac170394b02c0e31df5323e241848709ee323a5a0c2af056a2d02aa9c6c7258a115a207c40f0c46554c0de83450495580e27b8a2699c313dc2788ce0aac313dc6785553881e188c24b86d10c7e008c2bb83c7068a58dc12495530cae5124ab093b1052e4d82ab0c38707121f8aaa9c345049621c49b354df8a7614dc29a8a0ea8cf0114b1554539dee038c7a6544f819e06829becef91ece))) (q (ReplayFast.packedGroup 6 0x132c0aa8e091a42378a8aace511cde1d141b2852d0e860d9c291835b0a360d840d585e107ea2ac42db8ed5065617f418082a11da20a2c5e041ff806e1d14296874306ce148c28d81ab0fce178455885b70bca17f4a3281ff0b2e47ac35c8edb1c363aaa3f3c74506ca0d6c3a087e71c82398c2f591f722aa39dc35386b90bfa1a948cb8e668fcf1d143a181ab0fce16dc2f285fd28ce47ac74754678b7e1842850cedb23ee3a2a3f3c5db0bbe1f9c2f58e551cb61ad485047e783fe1f9c76f54659cf639d42dd85970d7239cc2038e66a8b316fc2de8e90a8af08e403f435980a208441448358a88b016401b822f00f5161e2c3933ea87f20c43e4809ea86712043238d78a84717cc2ff8244a70b0b949c253eb8bd618421acc5eb06b137ce1ae8df2a7cb040c3db950aa7b31a0c8c453b5891602fc9c853ad86e619246bc53918aba14e46d35367871e58ba997c10314da45e499745cd8246481c19b9568876b17341da535385da4d4a10fc21f0426081c79e535f829e3cba443c43d0056221c42d523d806212d416b923d22354d0e16d9034a65f13b46c1532980b24c7a991c3ab19d532465c4864d1969147e28f85949163121c2418c9083f707ec1d043b591620ed2960c06b22420b5c86f52ab86ae0e8291ed23d0b354a760bb91790af546ce29a855923665072946c12306fa58c293ac7890eb949b62a68182a3bf06f48ef51c194da4b040c551aba2724b04721479b857e1e6a734c2c7295639a2881c7872101196e32d9102916b211c37a88b4a3330db40bc492780be249a860c3831c59228e0b594c10a36228a82dc5350a722c7a80bc34301813fe62a2934295871b2c5614ff384223fca465c02d11953fbe1b694449f8f031c99144af859a12ba7c5c69b29593d6e1b193b500453b762a98edc9e2317ac7fc4dfda8ca37f277cc551286535e629c8d789cdb05bc8d54df78ba237da3a9c55b0ea615f26e9c4db09e935ce7ad83d91ed935a62788b94962b0dcc3a74ae58ab615742ac8aae8ccf15dc943461d817e5802233c7c11bc2025413c835d1d510bc605f948084b72eb498e89e0808f15dc9438046838758dc315413181b2035406e8ef8811b148c2968478808f011c2bb81a1011a070c09884970d9a0e7c3c386c5232235542338463082a420cb1684750142029c0be818102d649d473683d1293104c612d81c3011a187434b8131073e355420a90831ad104c60e1861d0d7a096c1cf80470aee105c1e481a1298a04c49ed85dd05e1187612d81c3073e35541ce8787008e02343c086d11fde464420a863f2106008c58a86670c3a35cca1b89c91676156c2bf885d10be45143e091472c7a0d241ba8abd275a2b926b9c3c7082e4f9c16393b104de0bcc7ff945e8c3b070c1cf825b1fde199c6aa808d2322105484186d11ad20f1c30e84168ccf00640d581b12a024b84179461d8cca4f9c16382f1a9e60f0a12dc1c3008e02342bb86c10d8e4cbcb1d85f7073e0e74178861d034205ac0be825a8c3b52d413e81cb0c55096ea81818315a2096c8e093b085e315dc02381c3011a1b0499785f7073a0e7c363963b078a0f2430e8dd315a2096c9d882f10341146607280e31de10bc612994f323820bc485644f580ca0f4a250c011001202ba239c7cb0afd10a630285b684b706c428c41c384b61a2c34786970d8a1b0435e8681073e011c04687810aee06841ce8787038611cc65c84292c123c446478385231111ce21085512866115c6d1934d265110a62508577034218a4b2792ab02fa4ec4b1191fd286e2dd20e1c39f008e15dc0d0878728f20e74314825b0d161a5c36286c10d7a105c239846f078a54bc0e1855127ca0edc9d891ba8387581c0e1964e84b70e7c333842908f6125c36586cd0f023c44023960909ea0234a97856b284615742bb81a10c520e743c38cb90afe217442f91471db2149c1e883cf04b639b41ae8519054a47f40fe965c84b754bc7888ed9095614a428b84f51ae6060c12591fd05ca51cc2db825b06d13c4627d8cae9ae7451427a855d2a5e58b4841930d082a0b0c9c9943f2ac251cc0c182f72bf2145c37584e90e9e04741a4818a88530234a97856b008e15dc8d3960f078a10a427a81a128e61e1cb0a4667873e199c24986cd0d96011c046857703420e743c38d73049247f4a3c85770c52119c23186050a3211d4736c1812ac935ce65c8577034239b423a93772b1a0d7415281f908f635ca736c2c326ee11d26b9c5770342128415195fb08ea05f46b990c115c535ceaae81471fc511d623a8f1101be3e2a333c7871ae602341cf80470aee06843688e6d0cce09248fe88ab0ad6469ca1195548ccf0e7c333865727d539b620b804b2c9d35ce04685f70d8e4cbc1cf80470aee06843c394791ae639b430f85192c9e05f417b9615286615acac691dc9cdb17dc1cf862b2a0605f4b274d738aee0684a3c85f70c3a188c28c93772c9d14661ae82c71cd90ee629b8535161d011e2bb9287008d04c6a338871297209dc6b993ae808f1464360839f011a1a5c34780471aaa04c484183b90d8a35a6b168d35ac262dd40728f10877314643608577011a1b1420b846f073e0f142b9816d0f0e0e2c9578199077254bc905964f253a49d25a1c88b25852b462db825520b5228e1758d348a3315dc56885050aee02342b994230f0e) (q (ReplayFast.packedGroup 6 0xb048e594590bd64fac30683e907c21ac46df43778b7e0f8496342c187de4d320aec08710d221d411d85eb10a2080c8e582c1259e0ddc185834502b90dde2dd85bd1dbe037c1f892eb1b250c2e18583e727050c2e2fe90591d550b0642891cb010e21a443a87e522fa08ec101945901d6059e0b383e707c239fa0b3c5eb0c1e059c35c8e7e82cf17ac307804d004e38c4242889101b2059a075c3f72279021e026823b10a2080c04383e707d20f84075834521164a140b3815d050311a4747415d82ba3eaa0b3ceab08ee36d20aec04506ca100a090c5bb0b7a3b7c7058eac81d74a146df408790a2472c101804d04764a1484580eb010e3b9c23b8dc481d70134101823b1a8a4a148458e8f08ee36c2043c04d0406214411d8d45248221ec06f887722fa220c43c94591a820a0484585eb1e6a0dec0d283350e6e0e8c0138e31258e00bc25d84b32516059c07282b30556021c96d82c10db61bb4378865101d610743c981210f4e1182075c78f08860d4c41883770f9205da043c20310a208ec6a29241004e039443b917d25160134a2c92c7096612ec0178e310746037c44c8d4105024a1484585eb1e6a069419a859f083618d43c7863f0c861fec37c82bf061649fc0ae87b5010e03ac3c9430b836608ec6a0820310a20a0419a85eb009a3cd41bd82bf0a160aac684830b023a049c1b2852d06b6146c39f81ab175228fc55e8d01037e489413c478f8f761e3c6c2815c8c6b106c4048634a483516410193eaa3971d0c39f92408e1b0bb43864d45809a080c94291cb1a8a0394755524185da57a28e5d2cf008a472a11dc8510476077c6a391eb23f7039475151eb88d603646dd4403a702100c13c515582ae3ae268cc1ab0baa1e5e3a2874328c505a623b8d4e82cf059c0b48d19034a1e5a769c7450a5a0d9c291851b15623a5273dc15702a2377a70ad27d259924262fb8248804300842dd89089c1b10f490f4df9829638326e3c04d10e536fe7418ec11a8b17f4967473588d2353a0a1c04d0e8a1d0c3a081ab259e16dc2dc8d451b42050c39a84d91b7d050e0a18e149b7f1d0c29187410a521cb42744da1829638226a2c7430e82351476a8e870e6a0f7c26c8eb89a8b1d0c3a083e907c23a5474184d90e6934869a68d3a978316ec354860c90a3077c12485f70356077c12485d51a89201639f87410b221e322fac7430e8217d23f4c7e91d060f6474f47e987ba0f8c73f41ff880e3b7a0efc05b03be0f549ae41df847208bc11e820306b60d843f4886903fe39bc72888511c12077c98c83ff1daa0cac8f58dd283bf07fc11e82030fd221a411c8e6f045e39444288e090e861d045e08dbb0512014440281df2482179417e93bf1da92f0611e822f047207fc8aa82030fd221a47378e5110a2382401b874506ca14b41b3852306b6146c0d5847705423b446df85ef051607845e0830115623b525e0ced11d0e3ae42ed85df1d9a3b4c25a86ad0da22faa428c05305fe4a140ef88511da107fe3f48869047208bc10181ff10ee45f45e08d210bd6422c6e38da100a647ec9428dad08ee39da6d0cdfb1b4238146fc8e150e8a14b41b385230a3606ac3008ab1259e176c2ef8dff1c1a384c93c846b1c05371e84585eb1b8e37ec6d093191c2a37e618081e1051611dc7084dc78bd647ec93f93191cf534865e0822f1bf208e472080371a42016ca334d21829e39325e0c203045e08e40ff887722fa2f042f285eb28c92f0610187e910d21d0c3a08bc11a42422c0f18f3504fe0bf46e38601277f139c39a4dc785fa08e46e3886f1b59371e10187e910d249044378dc69a4308bc11c820303fe21dc8be803706b60d849df832b28ca34846e8946f1c8a0fd490d546f80ae429c726946787fe01e2690c0571a420f2c03c5465845e00dc3a2874303564b3c2db8e450bbe071472d802f24a637429dfc7450a5a0d9c291851b0356180498c886b15624b3c72683fb0bb6177c7228e491caa49e472d4bc1840608bc11c87e903fe21dc8be88690e8a14b43a183670a46146c3a081ab00022f04300931909ce2ac496787350bbe0bf49df8e4d1c8a4a2c72d53bfa116078413f886d1b6e36c49458dc497830d841ad822f04720cac1b293bf178208bc11c87e910d200dca32908b1b8e0c046d654659b5203747248dbf87f6486a5e0c36106b608bc11c832b04061fa4434874506ca1d0c0d59465053e2f04a33908b0516370c2fe92cf0b6e36c42ed8469000a36fc21a8db4a8cf1d143a181ab1b520a3c72c85fd259e16dc72285db08d2001472a84351c912f0610181e1178236a41fd80dd1c9151961b0835b045e08e41958365277f4efc43747e990ea203411c822f040607fc3f452cf8e8a1d0c0d585e10b6d49e62e184b5086a0eba3f4c23d045e394411c874506ca14b41b3852306b6146c0d591551d0e1fa476a8ab1263216e42ed85df03823ae47668ed3096a4a2c1d7802b085610d46c38ea324f20fec14f8dbb05122f423f4c23d045e08e48aa8e870746394473782030e8a1d0c1ad836103561c442f88301065647ac2db85b90bb6177c7668ed3005e1b6c6f192cf1da21fa4428c28908ee36ea3f4ce51060217c402d820303c21fa4428871b098a453469083ff1c12053c75c52cf851618c496751eb9ca20c041b2835b0bfa0a84768828b17820f2c1ff8bc71d72) (ReplayFast.packedGroup 6 0x48668c8ea31cfe03fc03880211afa00f43878ea703aa0b442ef8ead02420bac6ed84bd005e1674409889b0b36180e323864916fd048668c8ea3004200f40ea85df1d5a168c6be8ea71cfe16fc1d180ff00e21cfc30186ed16721d0c3a086f102423ac2378d15d0db617a443a86f1158e241c32187908de31914326890f0f211bb67568e7f0e7e3a7c25a8b0f1592193458f464f8e861d04090459d8b7e00bc3cc917d0b3a4b4231ad17d10ee1ad43054603844e399a2d0c26716fd167e6dd82111b5116663a2873f23cd163675e8d7d1b0114960108edf1afa364a285c02b1c19137696f8d8a8977379c6be8d6289671d0c3a0860306321cb21bbcb0b160a1bd457542c18b7e1b6c305887722fa22641bb83b3075e1bdc1608d4a883b067c05a42a9820a37aa118c0412275073e39f87411235071e6f3936d1dbd020e2c6873f0e82020a07fc0210a5a146c22c8d7d08ad020e366878c80e30f5403880ff010501c60388d1907aa071c9a68e86838f01c41ea83e707d2073c114934d038d079e31886a90ca5071e0108e7f1d06071c74881e71c8a4c3445582fd08d2131426c8e8f1d2a179c82c86db2641079e2f584691d1e416443a88691ffa13720e3c0210e8a14b41b3852306b6146c1b081ab0bbe472c2148ab11da60cac73181c71c89073e03883d50e8216ec9a68e7f1d0651647458ac31d35071e1808afc810701c41ea8d2080e306ac3a18745010616dc2fe85e5085201c41ec83e10b7e0f5407f8d3f1a66353c2358d230d62084493e908a81ff0084939408380e20f641ee83e107aa008402492731a7d01262ef85db0b7e0e8c235808300920194033805b1a5634cc6a18d4b1aa6348c2f584691a9e18c414980ff02ba355a07fc1a50db60c1c2d087eb03cd020e2d1846b0bbe176c2df83a3075214b428d83d308d2071c01b8041007a073c6a18d4b1aa6348c6a78d270306347c22f8dd309b2179c31884bd087a020c6958d57141e308c4b5804f0db603fc2d041c780fa350c03e81c7093214120e3c73f0e82163c3c68d5a80fb008403e4071804234640388d4707aa49ca038c3df07b60f540108ea31d72071c118807084770a2c56b40719c12057476a930d1ca20c1c1b2835b08d211ac76882a91b760a4c0388ad684630574010836506b60d8419981dfa32e10520e3c4db1dc1021e9869451115500861b2835b06c2077c0438231045a00841ea860511564b3c11d841d1a8e0f6c1ef8ea3038e3ae220ec3d5115618141b2835b06c20f841ee83d91a86071c69f423b87aa22ac302836506b60d8469d8e8707ce0fa473f8e83038f465c6e984d90a4907162358dc4804306ac0438429038a071c0e085df0bb6181425d84b3083a08b411882030a16166411d859f004108ee1018087046208b420e84b3035610a42ed85df097618140e381c50a1636847374021847600846fc423b847647dc2348e76804300840a58e128c2311a477340218b2e21dc8be802f0042052c6e592111acd1666733814b1c05142e2858ea31d5a3a9c92986b51bb6165c8b8802e8a173ea428585990b3f1ad435884691db5142e2858e6e8b33009c2858e791cd64b8c945450ba4a639ea25dc4bb09661074043822d1cfe398c302814b02ae37fc7d48e8289bb11ac6d844bb810e06ac2f084298e8a1d0c21444b381ca1076043823103be080c3a2852d0e86146c0d58d470c0a4b3c2db8d3b0b72176c2ef81c1038a352c6a986b50b2e21dc43a888322fa222c20e8d4f08d234fc22b8435075e12cc32786f5185112ce39f8cd50dea19145a8446191064744327441d9a8e352c35a8d3b0a5a146c39f86810bce18c420e8d3f0da2115c21a8c2719a21bd41d7441d88d64b0c69144038e8a1cfcabd867504e610ac68f802b1c610b06321800325b508ee013887722fa38c421580df01b235dc9278dac82d313740b3c7430e82180c395408783be080c428823b010e34cc0b38e4507c20b0472691cb1cb6057472e915d10ee45f40b4415d8e861d040ae42c187c21d1429683670a46146c0d582c11cba2ac42ed85df1caa396c35a92e30b310b061f085bf004e1d0c39f85e91cea429c43b8dd122fa0bac94595e91cb505a60178dd105d604540be80df1add059e0ef80871a6621441b285e101ca39247058f7b04f20d147d540878406077c11d85eb010e21440b3887510d2422c691816910ee472c6a985bd0582350c20183d507ba3482201cd5305fa106c6ab86db1a8645f40d287450e861cfc0d58403259e16dc69d85db074612d46a592db19da190c1d7440385fa106c6ab836506b617f41508d4f08060a2c1e58bd688371d0c3a09530858308ec0ef808710a2080c2f5816710ea21a48458d2302d20b046ab927f1a56136c23b840386ca0d6c3a082a11a9e0a2c606871717ed05a60f0828b02d10b0616082fd0636499c69542c18e822b520b3c08703be059c69d85e1047617ac10187450e7e0b0494a85971a961a9c35c8675089234fa160c08703be059c69d8851047617ac10183d5058218342de91cb1aa50c2e69f83e31a850b0635c86b51a7e306c6a5416783be021c11d85eb040616fc308860d07b21ac439a8d3e82bb1804090c4d90e55021e043886910ea1f948be823b0bd6214410187430e7e057416081670bc21c34967830b02420f9c99b41678582472ca2c81668583)))) (q (q (ReplayFast.packedGroup 6 0x69468f84290d4e179c0a18d328003016c00080f9034a01246c5802125bd012600080f900fa069475e81ab0e861d1476d85fd0b6e177c76f84b50b7e000c23d80ff086e184c8be88770d7201c430585eb009239520d2c00308f603fc01087450e8606ac6be85db0b3210a42db86a70bca17f46c78e59028708447c240f98e8a1d0c0d58e8b1d1e176c043c5fd0b6d0006001802100023a2c6be80e31af500062f380030d5e01c401085bf00fa182c43b917d0c26021c40580010a4a4db425d4087804214b4291851b0a521632000c0710bce000c35785bf0c1621dc8be861300b600840d5928b000213746be85db085230446b7407d80b600dc0108fd6805f0014001847b01fe01c4010874506ca1d0c1ad81ab1d9a3a1c6a38d7d0bb6361c21485b7086e39442fe8ed105420a2c5e783ff07963ae45ee84ef17b50016010802f0009012601084150d2e32d2002c005000600846a38d4f1a7601246998ff308ee348a024c8bf01ba348a002c003009234ec21a83a31a8e179c2dd86ab0d0218fc23d80ff00e200841b2835b0e7e0d8429481cd110e1b445f08d1f1622334400282a1007a103c0309299213a37f48e580f91aae354c17582c10dea309a024c021005f00dc944400596221a041b2835b054a10545f0828f0b3d000e0018005005e34640248d46805f346400291eb000500160178003000a012439a4005805e000c0028469073e3baa002c02f000600142dd81a508d20fdc303807100420d6c1b08e77045601f47d480870652384472c8af70606050a0d2c02f000611a476081571ced01f630286011cb2371c774402f800600bc024c03700b60fec03e402f8006179c00286a90b7601c4010836506b600bc69d82290c1e21d4434804903be3912024c28b1a8100be00185e7000a1aa42dd863f00e2008444381a5038a347c9a98d531ff60e8c2f38071004200bc6938231009212d494582c10002355c448917b1a6501266a183f70091071603885bb110e179c354863f004208a48fb887722fa07449a980d9038a01c40138e31085634f401781d308d6367a0e9c07100421cfc175837707ee4a0c6db41d180e200841b2827903a6364c0178d6305d64e520d2c0710c0e103c8fb88751116000c2f380050d5218c401081a50d12073613f828b082a34ca0d2c02100e2000c00286a923ee036443a888b0bce18c41b2835b0d1211ac8cb828b082a36a2002c0211a3200147668d7d1b0e037c0d28d46800b11a400241c7a51645c4907400580420d941ad800503be008410882291a6606961fd9272800b071c0028021034a3b6c6be938b1b1e037c6a741a580e200842f386b123ee21dc8be81cd034a009c0158d4b1a72362a0d2c1cd0b7e01c401083b3034a07540e885a30bbe3b7c017928b1bce3af417583f71f5239cc6fc8048834b01c4010851b006e010401e81a51bce060c1fb8103137d07360388021280a167400f8e3a838f01c4010836506b606ac7458e8f0bb610a472282a1051621fc56c804d07f634ea002c0710e8a14b41b385230a3606ac00290a123ee176c2148ab10fce3ba48e5915d1dcd001643a88690356001476d85db08523964845846b1b85001643b917d0b7e01c401085e70d62001458383f707f606942ed8599080610ac013921e834b008475e8d4b101634f40e3400590ea21a4002802102430d941ad81de800b00841b2835b0542001436582791caa34e41458d411a95001603880211cbe0a2c6a08ad907f6356a001c07100421d141b2852d0e860d9c291835b0a361cfc3a081ab01fe39fc68c8ea30242000c75385db0cea4f9c2148ab10bca17f472482a11d623aac108828b23ee2b9c56c8875079621a456f871703c1000e090825f1cfe346475185bf074601c401087450a5a0d9c291851b035618fc10a8ead0632399c0018eab0c621aa42f38d2910ee21d444186510da2089c48987910db61bbc7588af303962ac2001cd191d461ad409081ab0e861d142fe85b7039a072c68c8ea30632399c11382151d5a39fc03880210b2e21dc43a917d005e376c00185eb0bd239247588067115a380c0a592ff1a7d000e7568e7f22fa00bc6ed8ea30b7e0e8c39f80050c9e3a7c94584b500060ebc58f8aed0c8656d2002ce671d463ab473f85bf07461cfc75886db085e4c3472481a510e60c043c880050c862bfa217c35b06c2494c19643199a323a8c10a8ead0242097c73f85bf1a3601c401087370a163924986806725320bf418c8e031d621b6c2f4842f1d5622fc6da86b50c1621d444f871b098a132c8a68e9f07fe036469f442f8bd21b6c2df83a30c621aa4694871910ee21d43b38765110645f496d889f03ce19440d3800303521c6c217843b0e924c141d9450b842a3ab40908e7f01fe166c0e685a11a323a8c2df8071004218d443b917d0a1635fc35a8359250636d231ad3eb042e4a2469f45a19a323a8c2f585bf00e2376c31a802e8b37346475185eb034a16fc1d1807100421d14296874306ce148c28d81ab156208c42db8eb11bb617f436d802f22823aaa10acd191d4639fc03880210e8a14b43a183670a46146c39f81ab0bbe4db42148ab10b6e376c2f285fd1d561aa43868eb11c9216fc1ad83611cce0cac10a83011c2a2bdc8538d3f07fe3a7a090c0ff024235fc2ce859b1d4d16763a2873f2ca1166e73f843d0b41) (q (ReplayFast.packedGroup 6 0x366a1dfc5e9000238f42e087450e7e18345e086a724663b920f3c0011c7a170421584491dca09a40f341b7800238f42e081e3038e3b24296851b212e17643ca8ee508560efc6cd845d04d206dc3ed888503ce11a477543bf83c61e541df844b1d6a0f9c6ad83f980b64ad21dfc0011c7a17040f181c71d920574777852d0a360efc1fc8e19096610146f890970bb21e5422e929b256a05f46ad8115004a4dfa259c7d70fb221a443b927f22ba397c776845f835a106e2ee8428880b000471e802d0e861cfc0dc88cb05a2496c77643f9838e3b2426d8500877f0fe46ad84051c32533c0f1879508d6112c1df440583c6071c7648dd30b4611ac27283bf9b92034c6cd41e3838e3b2489e81e31ab6039475a41e3877e3a6c02d81e31dae0fe475a80011c7a03e495a8d9a87f3016c0008e3d08d24ad4775912d1b350efe74d83bf1dae0f841ec8d5b1d6a016c95a8d9b01aa11ac6e443bf9d36071c76481e31ab60f6c89e8eb483c717dc74d8ad5000238f41b0805b047e4c7c93b8df105f2101477641c782ba3bbc291835b06c214a427581e31d36071c70c84e9099622ac72f8333060e315c1ee83df1dae46dc6ad41c783c63a6c0ae8eef15aa071c76b83bf07be4c046ad43bf82ba3bbc0f181c71dae17dc3a28743077e258c2db43bf9d3617449848eec838f000471e8e9b00622b543a1873f0bd20f740e390a7241e3bb46f8887705de03b4698803b2a9a117a0f1c15d03c618142fb8ed7077e106c1f483f8883705740f186050bee0efc0328e5f08360fe61fc8d5a877f3bbc72f84eb0a460d6c1b085291c3213a419984cb060e31da0f1c4eb02ba3bbc0008e3d0a4614a41df8ed70b82078c73a887510d212cc70c84e924fe22ac72f44b382ba3bbc1df8ed7000238f42e081e31cea21dc3ec806507f2356c01288590836397c0d684290bb21f9220dc0011c7a3bbc76b85c11cea21dc3ec802503720b4443a88690bd201340a98f351be20bf402187090332467a1fcc0652629078e0ae8eef077e3b5c2f484eb15aa148c29483e907c6356c75a805b08d2101c23583d31dd63b946e484e917824cd443a8e5f10d20a4c02881e2877f2b543a287430ba616dc1df896325964b5c249823f1d6a0f946ad415d82ba21ac70c841b1dae0fe42598ec915aa2c2411f814d1ab512ce4358e1902ba3b2456381491be10fe656a841b1dae12cc72f815d1d9218040008e3d096e08141fc44b78e8a1d0c02d923f1ab6174c1ef8e9a87f3106c76b815d1d9218043a2874307f2356c1ef83e51d363ad42e9926109260efa1fccad508363b5c0ae8ec90c02000471e8361047e4b5c93b931f1d363bb46f882f9096e0fe220dc86b1c322b540ae8ec9000238f45768d5b25ee397c10585eb00a6106c1f183dd1d6a3a6c234840708d63bac7728dc90c621aa41498918883721ac70c8ad515da356c97b8e5f00a6000471e820b0b824a8417e841a95db21ac70c815d029a3b2256ac35b07412b1e10180011c7a086c1028d5b2652397a22fce9b1dca000471e83650a5a146c6cd827b08be09a4b194ac3820605da558c27904ee02248d64425923609da0e2c38d084906960e281a4941f012caf18760937b26f458c84f1162d26f627b84ef164525ae2ed8ebe9237363408c4913801a49a2487c90f12263f1421a8fc0922710e421e90ee921f442c7e6843721f5241e41e882a90e715d443948b1870a390c278942c90a30e1c42848ad867e476a44fc55b22ed2266245889187064f62443c38d29c9220e1c4916c90ff530c3d38229215d21ee2ad859890e71df47fa4851867e43a2419c833211e089479d48338432086c7a94813870a390a405c39f04952026ab9885e8ff720cc10c821d040a42da3f5c5392b051f9e0008e2b1c4a12d471c47e584ca3b923ddc79f0ea11ebe000826500d51ea629f84a7020a22d23d3c21b040a08747a24799a0fe083c79947939fb21e461328fb08f1f42bc10890888ecf0dfc8c447658b3e3fba2c6c4f70b191d262ad86f68e6f1df46d5473582063fe225bc4b5096d1cae000836504ed1c6e0a890288e33122c458470d8dd6190a37cc4f1024a58c22e6c1050b991bde2bd86f1a2f23fba376c38123551abe09393e48d570cfca93465187360da2327d4930741190e334875a8c6b045c0c146138f0e4f0216ec7af05b9182e33486908bfb0f5428245e5867e4cf22ddce0127911686161833f05ed167e8bc85068b3b02ec0c4459b87061d4a2ccc4830afd1636081929c8a4b04740a281970176039a25bc4b720ad142e1c4922e89bb09946eb44bb87264d8a239d559117110ee44d86f8876b00c41da442f8aba0df423942c1858229b2181c3032639100e0d381a90f510ebe42f87c11d490dde1c093b486cf151c9ce8d5c86330b0c19f8ea886270afcaef430381364e7a175c7c3107a1302160d1671ab9085637580fb28b9078631f80951b9d077e18992e883a718dc31c82a483a354fc05741cdaa7e4b820e2c1050202270a0d2caed020626f20a1cf6d043a3cda07fc3730c9214e43a840f9886e358203ec4490bae0eea038c637243219d2024c54b24e900be13282192439008602280011b124d42002c211044e3902001c483199d000600092cf078e4d34000c00101ca000a000cd19000611ec07f80210356001401780011a9634ec6be85db0b32) (ReplayFast.packedGroup 6 0xbc0f1815d00020d9439f874100b201f4018802903721f7c3ec91bd10ee487c90785970856179c35381690bae09dc5b9878d083a079a0b4cee70d7211a475640298106088401781e3000a06b4214860700b201f40ae800105a20fcc2f181690b2e32a443b86bd0d961f64773808d0052179c97e8d9282d31cfc3a086a70d721e342c98eac80fb00041b28e910bae0cf4132827716e5016600083610dd60b5c17a8c1c805f00140d680830c0e078c0ae800106ca0d6c1b0802f0dd60bd403e80590fd211a4214846b0bc61b2c0b483e907ba34ec71282471b620b5c8cb8407051e2ee20b4c7e908d201f401785bd000238ac7418ec104420f8401885e71a86446c3ec8877080e183202cc1e30106001401786eb00020d8417a81ad00b238ac16c84290bb23af4224826516b501661f183e9005e1bac000836105ea06b421485d900b205a4225806b060211245ad416980ce11a498a8d4e80b306b421485d900ce0fa402c93151a9501662f383e307d201f400086a90c6201641858d2f08d608846918bc1168621d202cc6a90d0206b421485d900fa00bc375800106c20bd430380590892112c03586d106022d6203ece6b05fe0f7402d93151cc500be0d6802f1cd639e41ee84290bba398a017c16900fa06b401783e307ba0a040e181ff08520cf62ee85d71d1507fe75681ff1d210a061ee83e3035a10a412385dd0c223ab2123c2810fd1070e01783e302d201f40d6842900b23ab42ee87e880b300041b286050bce0164303835b0242465c1019549178221e48e7930b00020d8417982fd04060cf41f981e4805f06b40008e2b1d86170422f87e91d0610a4234803108d6175c7608db71d7a179c3548631258622343ec802e82d306b41f483e11d86106c741407d835a350c6a983dd083634ea002c0830c0e078c000836506c2001425982470bea0c2c0e182ff02d219dc6978d431aa60f7469d85dd268a01f427282f31a4e352c68f827b0c0119de00083650a5a148c28d83610a520fa41f08e2b1d863a0c2ee934500fa13941798ddf1d7a09ec6c0860185aa09a456242ff9cd60fa469b41c39a660fa4726416980020d8437582f50c0e091c002835b02d234bc16b81c310d60ca469582ff15d105a600083610dd60bd400283e91c56009416c911b02d21f5c4358869114e38122fac1e30106001430380010966091c58444b383c60004041860723f10fce39f867a877f053c6fa430185b20f8c33b42d99cd60b5c761416986c20d6c1958e6b1c9a05a47624207840e0b645a8864716b10b663268649184d081e6158b5d0c9631320e1cd57000234bc69b835b06c234cc1958169840e0fca047c0432589020e0b481e302ba00043a283650a5a1d0c28d873f011e0b64ad081c301062014363827709660c041df85f503ca4adc22b860100d619de73382d71d5918063008b0907b6398c16b8e908c0300047128e3307b610d458145f580020d9413b8aeb158a112c1ed85f504ca4b5c71245f5a5ae3a2a259d6372a190efe18080011a6e34bc25993bd1aa50c0600083011a6e086469743018002086c1128e2083871cfc3a1815d03c60b64ad0800106ca14b428d87410386174c2e782770602187c3c68593033e115c08a80b503ca079c5ad43018e7e1d0c16c95a10386174c2e7862d0d9a0c040008d2f01ca01aa180c00106ca09dc18085f5077e354c74883db1d5917d67358e6307be34da1dfc21905ae2b1403784b2860300041b28277077e20cc75e8e731d164e2476f42d986c258940e1c7970b5e070a11dc7450e7e173c33a41e5800207947108e3905b237320f2d22d05ae0b6c6ea41b58b9e06d2047c1692412023a0e7ccb1141a3084ae28c9e811f05740f181cf06b60d8404783650a5a148c1ad873f0e8207943c686c10d9a0a84437847883cb486c0ce926a839f057495281e306b60d840e785f524120ca20e7c5290a4613a48db41b58d8e19da0b4c1e302ba00041b08e6f039e08ec12180590602180417992b51bc60004717821906ca146c39f87411b0e09d40c18263036a2d745af89d10fba05540a381030a8e226c75c8e090b2205a45ab8ed50ab615f442f91471c4e172c0f24601839e000411d8ee304850c060e780010476090c02c8e2f1cde0b549858de2847701fc0e7cd4723f600041258d4706b60d840e781210c020caa0e7c0010496351c737930d0c02394476a83010002092c6a38e2f1cde08641b2835b03b6073c3628ed1054208ea0e7ce6f039e4552300ce6f10d636822e2c03518f601e2203c6b10d6a3b0476d83dd080e3a3a25bc001043a08a4697430b86160f9c1f48e9e8967000469782651a95112e3d78ea683cf000422581e71c65112e13282631b151126000836504ea4bac39544058d6a1714018826526050efe1328b7283cf099c6b541e3873e05720e3c205043634ca0dbc5d70e0905760008e3d02ba06dc10e8ed6836f05745638df10406000471e83610bee49dc77682f905b606dc74d84bd186506de6f880011c7a3bb416d836105f21d143a185d3056216dc76484b91289057656a81c71d92078c0ae8ed70bee225495b82b11c3237c411f81451ab505760f1815d1dde000471e85c10bd206dc6f884050fb221dc0f38eb50d7218320f3c1e3000238f42e081b71be210143ec88770fb622140ae8eef08d23bac1df844b03ce))) (q (ReplayFast.packedGroup 6 0x21e6a13886090d706c40d582f290b31f04419c85f07e5209623b934682630d04098421585ea0854179477f8ad21dfa402c88d0d111fbe2ae92068fb705b43ed47e99aca527ca0547e79ee641cc0a2904c8fcb14e42be47df813205d23eec4f703851f6e3a0839922c51ebe2a9818283cf079c1c48939055624aa142c8bd0ffe0a143b7479f925e0e1c1c489310716005400d813902460cdc1cd906685530a3c145900683cf0aa43cf892b001e00643d780af03ce18fc6dc88e28f5f1e7c3ed873f0f5e24ac3ed85a90b6a1e7c39f87070b6606b40d58e391cb63bb4131820504ca0e7c6c98edf02fa06d40f295af12190aa63cf87db0b5216d439f8707001e006c4a687af130e045c15447db8f3e1cfc3ed834528f11f6e48a82b51255099e13382651f5d1e7e0d781b10f3e0da23d7c9a90f5e252a3e5c2111e711eee1ec88a48f5f1bd44c1479f801e005400c816b015e046237fc1af036258ecb0583688d7b19ccb1d46af8716458a354c00f035e06ac00c87ef2c7505a63e0914702d119de38b83128cb7159c6d9461189de1aba300c4a50981126e24d85948a4705ac39f91628a3305ac28c451b8e4e205228cc38722c50c061c78251054a05ac1b482c905960c0405080a70039115ea9794ca826307a48ed40ed8262146478780df1f1102de04e809b13c101de03b8f5b071209441af80b705e603b46c6440f881e3ca482f8151204d103e2078f1f029640d2207c147028a3d320dbc0ad034101de0db80b707120e84207807704e652a203bc389081e06dc03b915322a2094413b8e0127b61d8401e87ab0aa6115a207c1b7071201dc8a8916304a2103c13b81cb007a39a222bd247002255e2207c0b7036e09cc17d85d7071209449d88704836f01dc8a9838922a209448ad8275039206dca4c80c72af10d868b2885e836f094413a838900ee45842ed93b122c652ac8c8805f110502de1288077071202dca358f5b06d103b60308067053d02de1c48077007651fc9494093812602dc11382251e7102de049908d04523cca049c2190dfd01de1b0873f0e86000417a8077036e1caa03bc36100020bd43a1873f0e0a1d141b0800105ea1cfc1c483a100ee1e2c3f685930b2206740cf82f301f61bac00283650a5a148c28d87410a521774b12841708ae180403a80b7048607a490581e72ade13a45d58a5d229e20e4049945d1751024e4ea89df28e2275a03bc36100020bcc17a874506ca14b43a1851b0e7e1d041c483a100ee05f402c80b5054a0a7c91b88250bba115c362878c80ef1cfc3a0838907421e341b0800105e60bd43a1873f00ee00d438296250bae103c125861080ef0e241b0800105e6001417a87430a461cfc0498013021a03b40d08705032e58942eb81e70cb60a74368807707f647f203bc077081e2b3a32dc2430ff62b3a049c36100020bd43a1873f0e0a0e241b0800105ea0d9429685a92c4a175c0f3865b29ea007406380928cb70004207824b159d18460f38ace816f02dc37d953e8c03001439f8741100a1e342c992a7082d00460088009016117d633992ee8b2f1ce429f88068a2315140818ac307561f143e1882d107a110428884c089cb096432d44b3890e141a22fc53d2a95112e3519190889313c42be441d8ab2070a20dc4ad025a13a2203c017002642b2202c7230e3a16da1f9c4f11b050efe2ae82f086b710842a986730f5602b49838e8922e90cf633992b28617156c29a879f108d0c06128829f22c225ac13a42ff84a20284063940685b315a43c1838d0ee50a0624a9310848f15a42a581ff8ee607fc3ba404d8d3a1a642db4025804a08240268b7d1e6907fe2fd920322fd021e31b808683c74e441a48d78838714d42be415d8ac605720cac7bf115e05a66f08d5d012a18fc6ee415d870a451445e8d650ede02ec3408e928243129c2ac84cc81f315743e5857a811b00fc02583c30bba1d82041c063032a0c8c8cf407d8a72156c3dd4059807649ea002c15d254a0012017c53f116900a601c83bc800b00a40f18005035a10a42ee802f00020d8417a8059183a079402185291156148c92984e880b3078c0148005035a10a42ee800106c20bd402c802f183a21ac0d684290bba019c0f2804300fa020c70982d71bf5020e0a7814d00f234da03ec001077e388202cc0011c56078c014802f000a06b41b084290bba0bd416c8c1c805300bc00281ad0106078c00080291c5639ac74182210852016443b91f71d8211a499b8e9e80b3000471580311cd608842e087d91bae06e416c85d704ca3af2014c02f000a020c0f180010052016435886b91c6e11a40354059800238841138e2500ce06b4214859710ee21d48be888b00b2007c01380791a5d01660008e250b720ecc3f385d71c664a04035846908d638dc6d285e7205d00a6002802f0106078c0ae87450e8200a47318059011a01f435386b129ce39da03ece6301f2048473b807d225a35da090ce6300020d94296851b0d8a1af47338e7304ee115c132843516d901f610e8e7700fa179c36584051ce503e610e87450e82539c5ea8e77051e179c8968dad25fa35da046c21d06ca0d6c8cb8e670d7203e46bb807d08ee03746d6407d9cee02342f392fc80b3181c0008d37049604840728e66805300bc041860703c60004110802904962c22014c083044200140d684290b72) (q (ReplayFast.packedGroup 6 0x2bf631f86472806239a4d1c9a311ce15144bc4ac5874e2b1257bc15d03292bce4c884f312cd2bb627c896c95d30e8c574481f832a151c41147bd8f7a207a575c4f909e625f2574cf7323ae43f2423c3a3074e211c37a922a95ab261400a84f912c90fae1d1806f07d52b4623f895e93830ef41dd800913812b2600a896112ce4f5448e4ac7887e241e48384be91b313e446c436787460e941b34ac592ee211426642eb8a8e0e8c1d3810305d63a92561c3a3074e26ba00ac19d002a23fa51bc163158523260ce819f1191165e88189a68503158c1c28e4309de28da00ac5970a9600543c4828095870e9c1d2854501364a7a2cbc3c51356263c4c285698ac205941d383a509de165c2b44ab18a9a0a0251bc7cf0f422672467c563135915a6422899c89370bc446786a30ad106362a4849a81af05941d383a50a261f543e4818d01ae05ea4d1c5470a86235a1b3c64706cd005627e84eb131e268c4d48015135926be08184c0802b15844ce884d0faa00541bc8e42935315844ce884d0faa204a4d1c4fd1346263c2758561135226bc4c48547141b067c46c49af82ca0e9c1d285970a82067c47349a98ac2267442687d502ca25dc1a88e42934713f44d18561131d268e42284eb131e26761d38125099926663758048860f01b419d8160804b0c1c012499582fa516c08b424b8382187c125428d84da0a32109d0e51eee084c863452b84a20b2413b852b22c1261eb0c8cca930725548bc88b490f7150c43d4313a27253dc1894977874a0e9c403402f89ee211c01788b90a1a20bc3ee496b80c247724b1c54b0ec1256e6228ce50dea342a0e6c03b03991da61c38ea1282e07a41ae87110ed20a822cfcea509ee167a4abc66b22c1255629b887a92a30e342a7800e929b077460c494b891650ba4a3c2db0c1b52fc0dc40d18b820874306400f801e03420d8c00f0361079e00781e683ff003c0ff4087801e021a026c00f009910160078404802b003c00a4301801e0c024a2c00f1561250e0079148927f003c9b34797801e1e5a1afc00f06bd24ee00793549273003cafe4937801e4de2499c00f28e524c600795f48257003c095492f801e52ba495c00f2955246600795228b67003c2d94917801e46ea399c00f0e650a1e0078286922b003c95c4867801e219a064c00f019124460079338921b003c9f34903801e3b72346c00f0d1923de007944291df003ca1e4775801e51223afc00f287516de007875e8237003c08d4325801e16da00ec00f003907563ba81d484470c943ae42198c7e5232105c20d04323cc2104d087041643141048f748417088c1058f4691d7045c3d7421f843e42e484882091ead238e2ad88cc91bf157446648ad917a45142b188ad0315233624593ac8ad30e5c2b448ada7be3aba453c3950d7922860e08690911b07ac06682a290d7153c3b04323a5de18fc6bc40e9849200dc121404f86460c741b4400781d2013c0034859859250323acc5d10b9e1d623edc00d001204fa3cfc8591fdd1e6e13e934f08b51e6681b81451e9d1dee1c7835d059653ea3bcc393170d048627681208eeb000451b47078a822b0a1aac3551be51bfe19b879a883715bc20d4407801a101a214c3871159091e1ab8246835b06b421446af8cbe4cb2354c0011c3919d60008d2e8b6b0004717430d871e0c32108c2111e2116ce2b593c68b5f0e5c8ce435fa3762b42162c35f058916a62e78bfc8a3305ac45043b98b9e37da146c00126910a1e1c994a2848f0d94a3041ff8ada10143b941e78ada06c20f2c3b920b6440c29a8b1b0a76270c1ad82b7159106c61c680d0835f0b2c37441ab890e122c58340d18efa07fa00dc779210100661289244802b1dec123400f83ce16bc007963b0c7e008c0d881af035609d435480ad01a2005449d892f127e24cc1b785430ea222e4417819f10f624da00ac0150a3218fc01181b1035a00640cf819925c2251c0f2801b13290796143828d1b51006e2d485b50e0e16cc33a82af03ca244400d894283cb06b415786af12a2245c00dc34303c900562d985a90cea18fc01181b1035a005400d819f033204e44a387750dfe256c4aa895707061aba37fc5b30b5219d40d6837b0f321bfc47789030d5e23da3ccc5b30b5219d40d689af12ee2664357c5370d5d1bfe31f812306f61e7c29c855d03161f348a386ff0f32250a3cfc1ad133a02fc34f828b1fd11e661b787508eeb24ec49989310eea24dc47585430dff120c21740d18d5224e40d781ab04ea02b40d6801903324b844a3886b07360e7c0688e5f051237220d8c1af03621d041c683688d531bfc49d86a90566268a37fc1af035609d404a963b0c7e373c46686a90566237a35ec73f06d11abe241918905160a3c15486cb200516be0f381ad110611dc2854523872e0da2102c205043a431a0c9c799040a086c79f40d18dfe079a007c73f03ce1bfc00781e70b6616bc0d68015003606ac00c86af07360e741c483872752223435e80d10d4a4b84435813903260aa4453907d028e41520c9c3890f3e23aa007c7db001e0e3429140d1802a00640c980d09197011c0ee45238a46068245ac36d1b39229e0d690b921da403483382930eeb23ac0918930801f067c00745698ad21dd2007c88d001e006405786bd0161229635f82a2911b06bc0d5827503cd1abe0b6873f0d5d) (ReplayFast.packedGroup 6 0xf4c00984b080371f344608eaf27761c4408e8850802b05a400a80a911fd00560c58015069a55fc06b801b0a760e9c1d2873902c64cec2ac83a305d625f44c0848b0a0e218c40e9483078a257a0c5c01b002a0d3440d82eb131500561a8816903160d443be81690036035c29d8163002a0e9c1d283032675062e06b801b0ab2062c283885f105220ec21f8441093510fe06b88190035062e2ab8951015210fc0c588f0887f155c4a880d70906035cabf848b12e50d460b4881b0036035c29d898b02061344420883b0f92217c0bb85070136122c2cb897a869b035c21f881b136202a448080d7003655fc4d2848b0a0e217c41d8819131102a600d80d70a761574054834d02d212fc2be873906a2217442f9631228a1f0408e81252272481c4c8894f12b21c9c428434d8152035c2ae881b003614ec0b183a7074a26c439c83750a2620844bb87c91172217c71388a9131502a600d80d70a76209c412834d015212fa412c827104a02a63be80a8904b006c06b853b0aba15f442f87c1104e206c00d877d1049209e06b855d003614ec00a8169097e0c0e1818ec707e21412412d50b1315207e2ee83ba8153206c05480d682d305a406b481b81ae156c00d853b074e0e9439d816302d24cea40cc10309a1201e19f80768fcb4ffc095401b802a006c4cb47d58ade23dc0cb4569904a354229ec521234d0fde2228626815313dc4c5404b87ee3a2402587ae8147028c054801c888b17442e795ea887f13dc4c4401b803605a627b89848037239400d80d7087e14e439d84bf02d110fe00d80d711ca10fc0cc88ff0e76111488184bf06b614d449182b71301111639d8445097d10fe472801b01ae0664480873b087e12fa268c3a3074e14d426043f780864d149f095ea87d70fdc282404b809657aa00dc8e507d6006c4d589ad03cf154c0f3443f8a6a262200dc01b131d06c62a981b087d70fac21f816887d700540ee894907d625fa25fc3a7074a05942ae933a893725b44be856d12a110fe2ae843e888b0054222897f0a7a25c2222c5350a6e25b221fc165074a0e9c39c8539100e217c3f243eb8a7e211a181c3a3074e0e9474c8e972675006e00d8984850315c44a841b18ae206c2046c553011a1ebc0218fff07861764af5418b802a23e4240952511f5006e00d801507460e9c0b488dd0ab214d420e885d10be210c41d84cd098212fc09380fb020a1bac46985a111a105a60cc88fe81af00544cb401b802a0e9c1d281650ac204944ce8569109a1e843ea828103160d4441385350a7a267c4cd89710efa006c083401581ae00540cf816915aa0c0c46488db050223a2181c169033a0fac181890487d700542a0816307d60e8c1d383a50e76208c41c89ae86070fac0b480d71326049418143eb82d2035c1f585630ac2264a1f5c169033a035c47a855f120905a60cf8168860700542a0816307460e9c2668ac5108a1ce441d89b1133212fa00ac43f01ae00541d3819f02d2264c4b4819d120a158409284f3099a2124426881d0faa0fac0c4931b08fe122405d894112f6269c2b3958482d316dc06b8015033a111447a88ed1192240427985472a4a23ec244830307d623c40b48818888b0b6438887830b6e035c00a83a7088a264457981251c9e0e048c6893c888b480406b84452a4a1a8c4c682b31269111616c87110f06158439c8165074e0e9409284d1108a213440387d50a8e126a21fc0d7002a25f44af8aeb1352067447943678f1236aa06bc0d709d60d9c21f8445105625b41f588191076206c40f482b888a10fc06b84eb10560fac40c8829141a11061d183a501361514220482b905620fc0cf881b11c920ae222843f01ae13ac40e83ea888b10fc1b380d709d600544ae895f088a20c44b344458a7a035c27583a3074e0e94a0180490c7e1bac563443f86ce005421f844512ba12144b0444588fe12244b9443f802a0d9c21f86a71056111423f8979033e4f5446b892110364f5c742444586ce035c275801507460e9c1d2895d12ce2b2429e94030092027431f86eb120e1112415c01501ae0d9c21f84eb105620c6175819f11a920ae00a80d706ce10fc275847f05d6207e0cf88d6887f2b444b64367930a035c275843f05d610fc06b84eb002a206c41f8841103a1f244d589650f12440c1f58dab1d0a0d9a40dc54101ae13ac561443f833e23921b3c929091224721a5c3d100f1035e0cf881f0aca005406b8367119e25d41a588d500de206a1a5c8cf0a8a0c0c2a2819d07460e9c1d2809b088220c441687c91b3a0d2c21f89010ac626c221fc19d0b6e23821b3c0d7103e10fc1b3854507460e9c1d2809b088220c441687c91b3a0d2c0ce88ff0ac626ac2db89ac887f035c40f801511aa2bf4037843f11ce1e2440dc8d915d110fe1d183a50a8610fc415881b11b20faa06bc47b103e159400a8485125a151423f89610f1654942ca819d0a9611fc476896712d24fd42b1838506ea035a496c47f11a923862a594030b2a18fc496873b134228dc24c88e09343158c24c88fa925b0e8c1d288e9134e15149ea843f287e24b24bac01512ea11fc349896092eb16dc21589a30d262694470830387460e94181481f802a207c729895d00de2bb457448cf8f16268240fc783135a067c4ba873b0f061e241d383a5033a23944d588cf02c6207a467c8cf11fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24de4aa8cc0926b481c63c492d84a2565a494c0a70039248e29a8a1c8c9f193c55749218a7614dc508491d80da0cec0af49078cde197419249059552240615b8a5691ff0e3c9f9483f907e23e247dcbf7056623e667f93b318e923de67f82b7173123d647a8acb056e2c9247ac2b9056a2e4a468c8d117ea0adc5a348d185660aac5c9484791a228aa422c8470566211218fd16d04d70c7c372826a91e3170c478487ba63a45e443d48f38b4e424a476c8ed187923c600a92f491db1bd466f45578aae2b94474c7812821239e3a08421102a15c48518530909f1ec4427484b8a7215fc42593ec91cb2fcca6d8cf291c308acac048dd9456234c51748dbaa3a4c7246cc8d9013a026c4eb48d996f2026450847a58aba1e941df48d7891632f2469ca29113227aa44dc69709321b4c32c86d4910b078468046fd8dfa226c41b48818e86478213dc16b015a512c1b4938504f5194e3298015910a20d2003c015000d118600a8460906b005441a484f802a213a41bc015106d144e04a8ddc83c322040f0449f893e1a5c72983fd0da913463359156876f4c9c09d42878292449a0f0c019145a144c0ce88d30032144c516819d11ae12442b3854924020b6434e869911b22aac3a0842109a20a1c73e83b703c113469d0813d126e134470b48d98032144c516819d11ae140472948d78f06234e0ca8aab02ba340a289ccc111a600645168513263a1f2445d878b09321a5c9e786d28cb318fc01185cf2b3a09448c888830cb208d42fc93c5064a1d0c0ef451399821e2c98e87bf228a0674a928aab104a53bc5fb952b0a2520964128c7917f60df495e48d585e2481c5e348d3945a3304ad68cfa81fb377407e91ae862b0c548ca48d185722712288c09b08fe13e42884601884249c429883a90c0122a608191c09103067c00c46959aca4e34073459781c63e3207ed64127c1006607e8cf70032066451481dd1872571466d40fd8032340407e85970332464c34a9571145a33ec8f295ad16f1165e07e8d01003222040cc838b02da1e342cb82512b3a033c74091910a160c0c350836926de372411980d91ab5165e2cb8b94910303f468080190332526ca6a8a2d172a370466040fd9a02006407e81992a4a0d34447859f17ce2204447c48b19f522062cf82b319b90d364f582b3145503f6680801901fa06641a6880197f60acc67f434d8a72156c1a6848b254628ac2be888f10bd0d3629c8cfb11222fda07ec19901fa340a0f0c1e124e103f62ad80fd08f6120c400834d145a14e445487c110be54bc2be434d945a2fdc660952f0cd60e0c1ba855b0a7215f41a6885f0f821f446f081bd012a5222400ca2d0ab62e54254d52f286103f64688bf704be14e42ad857f10be451c3e0885d117a1a9c39c838323121db43428a2d02c64c746f08ea514da389c6ae809701fa170c36d865311022004254882291a3156c46889eb285e2d1a468c5390ab615fc42f87c111a250bc7528b8491a30aac4eb48cf8916120c65f48c986de50ca460c55b0afe217c3e088c911222302464cc3b1fde28aa460c9eb1fde2ed245cc2af138922a67528fef1859165e2cb855b145e479467f488f8f823a9466e484d8a0e156c40e48498ab633fa420c28f01cd20e600a8373070a14e42bf918910ba217c45e91471d5e2c543a886db0bda170c322888e904f22f47578711228a4eec08e832f03e64e4c16480a28b2f233451585972861006600c8cf490370ae459141e3856e2e4200cc0190342206c4138d011556078c41c8cfb107f0ae459348398aba14e41c48839107e0e7c67d848b0afe21748a28c77064707a442041e38aba14e467f848b119a15fc5cc885d228a481c63c81e305722ca20f1c251091615741a18e1f00ee02ec62081e306de191c1918cc4908312ec05d89d8904f206c41388411061211e5fa82b915bd21161578b24908333ec1bb8bf6907f53bc63b483982464a34217848b254520c653582b3155120aea2f94cd0dd605f4aee874a904f2fe41598cfc9043048c07c481d89ee338a40dc0192a4a340a289c2af1651006600c8cf4860b1a5c4414019860a0064289825107122074555914f10ba206a40ec251155a33f48a7848b10ba338428345138a2614e4327881d103714e42ad857f0fba122c66e464f94d622645544019860a0684327825107120064555914f1035006600c838904a22ab4661914f10ba2552327c3050342193c4108aaa9037217440d4825aa56531c5e348219036207642e91452a562fda40dc87b2c1a330240cc22f05e5193e5568bf92a56451442e89552c1a330a2eec1bd22b605f4327430599ea156c18285dd172a233467d45dd972e0adc67e459789ee3372289caad17f2536c67e44d1824631da182c49b07122aac2688b95056a340429c837318ee048c94683050d3e10bc5939643115e1a0423d86232c961d42268c9ed097f2e5415a8b2689372fdc1558b9488832434295443f8aa6184a1d3d5f3240d0e962a787ab084219cc29886df293a4b742ee91c9001a12c210ac1bd058608521d1d26f067e24440e5945e827f1a04a6e40f381e604fa1a8c77d27990d3629c807d04321d4a181c0f30a160d5409fc063027d0bae334857302da1eac2a794150842124c76792130bba02ac1af83c70781062e3c1918c82d30b0c1a08bb681af1cac0fa890c8153) (ReplayFast.packedGroup 6 0x1cbc17482e509fe253c41f913482ef003c2bb80b9018205dc42282e5868a54e205cc38b02da0304442873f1c1e02e42fd82e504a20c54ace42e585ca0304a77884485cb15dc44280c1129e13fc007834d1c1e02e42fd838b02da36ac39f87310dba1b943ad836904e233ec1598bdd01363f4a0f1c57703c509b62ad858c83c7003c0d040c1910a1e243c3826d19e603040f1426d801e22143be8787018228b45ca888f0a7650843e0885f109a50ba0bbca2d111e09b2060c39f02ee01dc1ce88850f0e1df43c4800f034218a467a82510e7e0da425f88810182575417288468183030443e95ca897f0ba49b987aa85d328b4172cd03126e0dac660426d8a7609b20bbc8850f1233d400788850efa1e1c1cf834d0f120e7431482e502ee1eac339854f034214ec1748801118211ec2b9842124e2484c50742e9801e22143be8787073e0d3429d8789073a18a417281770ce6153c4b3826d9182340a0bbc7ab0ce61cfc0ee93db129e0da471a809504da0bec07d82e90a7605dc3e0885f0a0e15f4245884885d328bc515892311a50b9644287870efa1e2400782e905c9126e40e850686d7217c3e088b518790ba6007888505d21e1c1cf836b05f606f4422436b801e073217dd4cd27960bea174c7870efa1e2417482e599ea233c49088dd05ca340c5fb8983056630ea174c787073e043442242e5997e33144488bdc821b06f48ad827d0eaa517a007c885001e154c309810d097d098e0ef88810d1a0a82086c885001e154c3c38ff10c26440c0cf819902d61cfca77810d2b3a0d14172964d04c6022a172c00f110a1e1c086959d068a0e24a7785531fe2184c0cf819902d61cfc3d78d4906d2098e126952519ea155c5558c3d172a31dc6818165240e0dac15f837d0e765542086c885001e154c309849a81170e6c1a29374801709740058116801f22142a9810d22fe3fc42eb808b001e1ebc0b5873f11ea211405382712b3a0e2411183690a3253ec2fa8346821b022c442800f0f5e067c08688cf015a23d2086c08b033e043440d8cf2821b0e7c0458885021a57ac47a884500ee24b2086c39d110a1df4045800f0f5e06640b5873f11ea211433780a704e20ba41b482c9122a1dea045c19f0116041c44788850aa6022c8bf94ef033e041c00787af0332098c086838905d20b9448242e9815a09c449a410d833e0432131c1b11109022e0cf8cf5111e0664442877d033e33d4572839d001e1ebc0b5873f04c657ac04582e9007a177c0ec80ad04da20941b4885d228a2aac1df8bf712be387c2fac2c912290ba60cf877d19ea17d417488d111ee27b4172c2e5118e20bc28392a3056e35a2174c5f50efa067c67a8ae5073e0e7405682770d220ba4412835d0c9e0acc42e939319fd17d6418869112090ba63be819f19ea2b941cf839d015a09dc348882506ba193c5fd939310b9022e4428199001e067c3be8cf504c60e7c1ce87af0aa605ac4a7850710ba451445e82e906ba022ca66956b04da02cc46888f7120a209c17242e995ca1cfc91d8aab125e2352131c77d033e098c4a7850710ba24f446888f703d227b4480895c84c71df45728755073e0e743d7819f02d602b4337865d04e2209442e914504c620c432783bf11022fec192838503e222b2131c6bd12c20b244af410d8c9e02b44684013828e41ca007c8850aa605f4009800f1fe217d40098389110a003c0cf8ff109fe05f40b5873f29de35241b482511ce2253c8558fd304c62e52007c00f073e004c44288f5071201dc087400f821a22140cc819f02fa004c1c4800f073e1d548b08e7105d2154c4b3894f12b223e2174c16b0e7e0ba41b492bf04ae25924b3c47b25ba233a4b2c553127624cc0f68241048601542f982a285cb0b945ca49618f560944467895f2b96387c440901f10fa505a4afccf5126b2b94412885d228a2aac8a78934821b2214af5839f001e004c1c4817d033e06642a9816b0e7e043408789590e5e24f423d88cf102219b402591d901de12bc1e392f292b307a44ac82490482111402081d892b3427c01a9401065124f64a788f999ea141c5ca885d117a2aac172c8f7056e23e4757410f82d609444ca80ef0d7904360cf894f09fe22141cf800f00260e240be819902d61cfc0ee810d021e01dc49e82e506d2095c85681eb12be256448a807308e9257e283885d12ba0adc5ca495d917a451455487e919fd24f61c4945f1f8e245485694f508e917d647a82512a69003e0098389110a154c0074013833e0664442801306ae0e341c3839d020e193c2fa88d08c9f2b94467864f11aa451442e893d0afd004e00988d092b3122c2438ca091f7005c0779364802705f40cf8199002600d4b2084ff129e11d2472d1f3060d193e54c85370c9d235e7e280d52021209649b857f0a6e3312009c8850aa6003c1ad817d033e066441281170026235a412c94f119e0774a358ae5127a193c2bd885d228a0efc5fd8825067e4e4a46bc88506b6154c007819f129e13fc467817d0332256408b80ef2b4a11d497f88e511f5233e46b88cf19e523eea7788fa91cb0e7c41888fb12ba239467c495d8a0e21748a29393077e2fea47dc72f11f63f4406a901a92b305ac499946b04a61af2007c571001d253ea978cf4929354f493840f381e60a7a48cc421242624624a0c7dd196524f629a85371965)) (q (ReplayFast.packedGroup 6 0x43447549738ad611dca5b4971837e59044058241033217e431283b9022a103a484c629000a26b402e818f12e225cc48449998ad613a42e2c3cf0e420d7a2d8c137132d116e00481bf101616c4120404d873e15dc22d899f1332395c53581a128960fec494804d0cd652d42e24a6b878a267c4d1c57712521414b1084749333116c53583fb14d6267c22d839f0aee01343668998809b24a402689a328960f44985404da4364bc40df95b12bb219cca66878d0cf60132535c3c5133e116c249839f12cd267e22d839f0aee267c72b81a114d60fec75b86cb0aae42a2535c3c514ad298e1ae8255065a1c841924a579d6e1e1c366824b119619ec12481f106be06be25581ae935f15ac1e7846312f214c24cfc39f08b6267c36689af13330fec02d87e3133126be4cf845b0d9a0e7cb08499f8aee565422d42fb837a0bea4b3c7e3121124a6055896691af217c333c5a90f8224a22d4c7c11bc2282222dc6670aee16a446b866b2b62116c4b3c0a5015a267a22dc66b04fa116c1e2934c91af235c2d4839d073e15dc4d7899703de04dc197872912cd26be46b85a9073e26bc019834a94970f1403c49af935e188cb0849af92ba28da4b3c96706522686165835e91af0f144ae88d6932f395c0d0812f897e05f40978858926b06fc4ec90a504f9242648489348b530e7c2bb856b078a0f44525845925f226844d792b50fc6265c2d49095133106be39081ae94970f4452592b50e32235eb1088d6932f265c13e4a4b878a292a49ac249126a0902525c719146f58845ba4a2b849209042ea9094928b490c4a2495f848a508c8d1440598562ec4613837714ed071611c895f04f9013613e82750ce20d74202860b009a0712496d161125a09da470c97b23122b9a106c8e1044a083241fc45d2029085e3a1865f0e55084e109883f1eae085c85c4a29a7e251ea507c4db1d0128369468ad69417105484149eb80be015412449d9837e090a4ebc25127a645824e2ce6d064926f69a082749363168c95d49af9cae068203dc25129ea01ec01b94ec931b26343d293c311a126b60c781a0935713dc64c49a986ba094cb2449a7934a444c3589118934b1ab435a9114934706841ce953a8fc305bc3f049a181da02ac052899f83420e743ea499da73209f24cdc1bd28be456a4ccc243132f06fc03c47a780da1e9a4bdc7a50552293a490c7a512420aa61c182a88f97141c42e91450f9615749038baf178a00bc5e647cb92f629a2154c2a9231112de25b8d468f4f1e9c3e58f309323264478c80df1f19264e7b980d92039264606c80d51e01263e7b9820f218508361068f40931b293c52288911495262e38c840e93130f4492845f58ad616cc23788f70be908c613a898104612616ad29641022d260ea7a92de930309e42ed827492ff544422e94fd2029087e10f95c3210525f6440865e92db15ac1e2896d000a0da23b3ccb90ece2482294c5292bae0da23b3c55b23121d9c1a48c83150650cc546434b878a0d2a4bdca71005e298a4bcc4ab2bae25dea48832492eb122c2418be092e704bc921804e92e3029cb2080ec92db575c27483d1234125a624584831621259e30f95e085bf0afc08082de91cb041427b88e50af525961f483dd1eb10ebe1d787dc92c323dc48a495f806649223b8c0ab11f110163b8840492bb120c2438c9292b30ea422d493d820632ea48bc9171b2124de2a7893a880b1abc202472798a633bcadb8a408ad31c9c2b449358baa1892453c251114d24be30f86d0925b00f49234929992a282c45a8c1e924712ac1af4921954e2a040178ac08f3702acad8879a920b451445e8d65294e502a469c57711a52406237933e91f3219c39748f782de55b247ac4f715411cbe39780a50039148e3a082510a45116622c944a91c33d3410790b491bb1b3484148d5828e438a469c4a30e324442468c55d1b4d11662a880ad08421162467c4f717d905de0bb8aa28007122c00148c1826e04bc00e48b999aa30a40178cb6909322fc424427b8cbe09ea456c3cf06bd223e2d682ce909b145c9ab484985860cca32fc6710cbe0c92397c72f0039211e2699290908b1ca4390923e907f2384109445d81ba03547e5445988b236bc22e45f58142029c2fa4831a09641c40a390de904f0004a7c4825878a141240ec14d21a5206e2438483192d18d628b84ad0c6920068719067029a3d5a017c105005d1dee1e280048e630b5c855472fa4863eb237bc25129a51ba601a87ae8dbb045c00e80a10f5d197648395ea8c9f219c25692908c1712ac374453da50e14f22fdc3c50e3117d61e8801c8aaf029c0df827c897f0284494436b8cd245821a6c4f719dd0c5666a8cad075633b2174c05b2b5107e629a8537152d035e06b81de82ef1bd453e40b983c6221405c86130a3a030432186690e7e0e2c1d0817704a2182ca7583690bbe310a0bbc0c1110a36ac0bb8483198105de00780c101722214a9281f929de0ba42f28dab124205dc1578bfb176a260c5ee41779652156c0bb42e9917227aa0fcc0b92a4a15dc44280c1129e13fc1c583a10c8619a40078dab124228b466082e905ca53ac176825304fa2c9ca9b801103f23d0a174c48306d615ec2ad8d0282ef15dc4de86f715dd02e6007925f0182221439f816d02ee0944ace80b9019e0c3205cc0c1017222146d58577001e) (q (ReplayFast.packedGroup 6 0xe6c85f836906b217f42c6434b814e53bc347843f0ad61cac36b8277092e11941ab81810cf60ef429885e312f107fe02680711322075c35f85570695075e22e8597107d01c60ff925500e217cc1e2862480e307fc94b9255009a09ec340849d09aa01c439f8ff1283609cc75f827103ae0e1c9c341d78332000c0eb8347073614620ebc3a10ff60de40f288e080e3127426a80a703fe01342bb8071080a49542f2838703ae09dc4cb85b106ba0954a7388450665101624e8199080913560ff929724aa013426a8ff10aa654d41ab83a10a321c2a26ac1ff00e209e412a83cf0d4912760ff929724aa013424e84d51fe2506c1398ebf04860d1438544d5809a06640ff94ef0006127403884d5037a1a0465c87670a4e1e943e544d58e564a5c92a856b0aee09dc12a86a50302508c3cd85f4893b264494b94ef24aa3f7424e8ff109aa06f438544d58f5e3fc49698242893b4954038899d04f208e495541ff809a06643fe856b071a1dcc34e8699126207fc202c40512ea0abc4b444059972155424e41ff8ad6013434e838d0ee61a6449881ff0e220e843fe81990aee0d1420284d5047e188425194d889ab01340cc87fd0ad60e343b987110d3a1a6449883a1068a10140ff81c10e8209ec2bb877703021fac7ee94d908ca14c465c852709aa264a3f5c17d0302080c3a0825f048a1e6c0359015217e445c825908b005a23123cdc4a308ca01cc47b84be880b122c2418a9b190610142ae83a68eef0134acc883e8eaf50e43ad472d85ae4d0a391c25122d257640f689c5122911060f9844112360da238ec51b0f190c0628581f3060117160fa85c488df094449642bb8a164ff4397427b80460aec087c63f1215013613d804d04a215dc0878a291d0211bc099812d2bb223e2087c62903420f1417f839f00ee0e24128800506d2043c3c686972322220c06684410a0a1632220c2cb03ea1102087c077071209440028369021e14143d780a70b1a0b2448a84bf0c5f07cc285458d92da1b941e7872c88df0f1402693f1073e01dc1c482510aee18a413d94d50f1a033c294850b29ba28a42518719141e1cfc2b5846f0a621d5c348822f146d09ee0268781073e0f1403b851b102a1d041c482510aee18a41b493f9089603348cd91a12b56068437b87230e3a09ec03c84a31315127665c849c86230c444bb4569855e594a2aac5270aaa4a3415c8ab68aab2f2c3d28a8a8a4f58243d288ce866314ec2c642278b9e56ea106d24b29ae0b0ca79404d878a089c23583310f0e013438c86731c6a1eac2a792710156452a026c331041a013403f8787073e15542bb962d0a0e217445e852700de14147b14527960e2b6444f8b0c8663149c2bb804d044e01fc106878d0662106e2438483017615dc2b4898710362a4464787ea866315dc4658199031e2574335879b10ce0454282833110b25034166862f0835149e026822700fe0e7c29385551159149e1cf818f0aaa149a106c04d00fe1df402682270eee1e04316820d035616a61cf9082841b01341138777073e16a410688ac8eef22fcb2245a9873e063c0658527041a22fc3bb45278aee58b4282962688b3169c3174227809a01fc0268577073e089c3c388cb08b211ec293841511b9149e82d849d033258b44e4876515e9116611387870f02013407680950a4e120c24384590b521b04a478c928b530e7c5054459a86e2b645858b0d08b2523c1c185a90ab61a0498b4527873e01342938555882a0832293c2270f0e013429342278aee24243c682271d6e24a471a4227809a18b41cf8917009a18b42aa839f10de089c2bb962d0a0a2dd2484c90913463ada484c04d0c5a0e7c4848917941606aa484c04d0c5a0e7c2aa886f044e01343be85278a4e22b682d849c90df402406c8f4c8aab3d9406c90128a4f0e74957962d09b62dd224ecae30f4a2932027cabf0f4a3032026c04d009e12741e294fc893b0134027839d073e063c2938555078a015403c81bf006609f4332849c8aab149c026804f00aa0e7c1e285548e4f120c363c5070c6b217c30cc7c10e4d155603c81bf006609f436387e313b1149e026818f0aee013c02a839d073e149c2aa8a4a8b8b1ca41974555837e00cc13a827d06ba51f4194878d03e219bc5314527809e0e7c02683c500aa01e401987e3079e24d224ec5c5065a0f3c4d0445b8a0e15fc27d855b195d013e026839f0aee116c31485270cd61cacad8849d009e15a40cc85550c4627ac6aa8945022a21622b4d60d0341155628285270cd61cac314849d009e56c41258554893b149c2b485050c4612747f382488ad321bc293866b2b621cac1258629073a25c42aac1990663032c47c88cb115a106c08a83308a4f0f1429386290aaa59044b981a08aab001409a85690f1a153c33995b10c9d149e1e2896688b70f14002804d073e15dc31485051212092c22d8a57009e18642aa81a10ad6232c4cc85270956245c31a45558496013c30c87870aa918660df880b13321864491404f80ba063c9069509009e1b1c124445b92121e1c2bb85050c520014026839d073e21bc22d89710aab06642aa864e92e3092cad288cb12e225e4294861913d648324b8c56b09d20f44aad94e0921315dc026839f0e32128c4b3890912e225cc0d092470ad21e34086811510b2219a4b9c967033256944b9878d1312) (ReplayFast.packedGroup 6 0x1ea2226c37f08990c7618e95468173000c05c452987ea475a293c05525bd14661288e1e82630e3c09844618b861182268c5bf0f7511c627891b284230f74108444d824e19da220c5671c8d0246048825c885f1d7c3ae441b8a6e14d465a4405824614d4217437989ee33aa1acc4f719d90d2e42593ed0c9a143c45b431199ce2244677430589ee288a15dc7030eb50aa604a870684ab2e9c3238bac846324cc3d741d983b2010401e87ae843f00cc37442138ad64ee20dbd255010d065e121935d0491043e128844081af008c0878f5a814f00dc01a94cd1b7901ee2bb850511a500e601c83c280e30aa4172404d8e425742012c5f10049000e026800300e2134403d800304f601341c4959d014e01c41288577032e06840db834701ae000c1828070838b08a410790c6836f56741c48251234a127445194a10d1a22746fe865928fe1b5424b800483571cac9ad419791024ec41a340a7809a000cace83890aee01c403d81a1060a3994128822d03d6227434884bf1cda243203dc00329aa01c602680032b3a09442bb807100f6029c0d0812da89602b411840a7800628a403dc071009a000cace838904a215dcaec807b019e0684a2580ad113a00043f0891480f70d1412895d922d20e248c8850b057617fc1168e6d04aa0c92038c003071201ec066812d00e209444c189bc80e30f14096800300f6033c06680c704f60134ace838904a215dc038800506d2068405384bf2c2e0b241a3412d800601ec06780cd0aee068437b8a4b078a000c1c4807b019e15dc02681a104f653bc128959d068a14a4038800503024a4203dc003009a065c1c483c50aee01ec0964197878a000c285804d2b3a08cc2bb812d894607fa001c3c5042601fc096804d000615dc0cb848f036e54420cbc003025a01342bb81a1015a1414b1081c4825b0134001819707160c440964197809a000c10983c50aee105428281972c42263a0cbc38b025a06ac10f412d8ade065c4c8812d02661dc2146cf8701be3c2a109c3c50426000c026828d062311dc918428d809a084c146821f88d6087a146c48b090e32a210fc5770a0a5884888421384260f4400183c5009a15dc0d0944b015a4c2c4c8421380060f140028577009a15aca77816d071606640cb82e5025a04cc39795b1015619c40eb844d135d079666b8d17263a29020e2cf7301be3f4a038c5770946165a001c1c5069607942358003009a07942bb81a1051a10fc2b5807128120c441e2841a83cb15dc00181a1051a0714026821f0bca1f8c13d8071281207fc4c8847b092e05f40f282130d9217dc1bc41e583ca58b44bd8a0d14890a360e2804d000601c4a04828d01760f141ac428d8aee013403881ff08c62fa2109c213051a21fa10fc3c5038a01fc2bb8003034201340389409043e02ec20a8359087e106c45685690a0a149c4c743598aee128c38c862d0b623dac1149116843f071403f85770006068402681ff132211ec251843f115a0d641a387e3043d07162bb8003034201340e282a9868a4aac2ee41c5878a01342bb8003034201c4a0481c5087e0aa4a7e841b0ad611ac188d4a508e23642154c577000606840e2843f009a53bc0389409055211ec3f18cb91242149c3e542a983fe0fe40eb41c5809a15dc00181a109461c644bf80a7131215dc25190a903fd000e001804d00e20aa40e2849708021b520e2c311038a0134038827b0006063c15484050716125c13d86d50da6185c48693b104e25442202c38b0742559c24b86d50da6249c2e78617018a163448642a9809a0c4403f82a886230714001804d07160e840388311047e11ac36a4311809a000c03891a9009a0aa60e2818f12ba11ac28c423d8daa1b4c2e783c5079e18aa0e2c1c5009a000c0cc823d080a538c18841c5809a06642bb82e5071615bc0cb811d00060e840389409080a11ec24b85f300d2071411982390cd2591c2f1855b055215fc42f89f10fa2302a2f1c3350bc617f443c85068bfb335c04d96028be7000c0268199080a0c4624b83108bc70cd42f1850710be218433387b924c9178eb23845b09f6235a188c5770a0a58844c940c58e421ca41884003809a0e2c1d081990aee178c0c780c50be654dcaca804d00e20d2c101823f046608e400185f5a23e41c47e59117217e01ac6b685e7051641ea2f9c5e308d6178c026818f00061466a5292830a31178e0cc804d00e215dc5f48463080b10140ff43cb8796189a2d8c96903ca26322cbc719294901c623b80708b1b0b2c1994555947e31443a48d168a33412c83881451ed5135657a8fef13911276395935b074109b659d89c904da2c72232c4f7196d01c62348070851b0e6c1464071809a01c42328405880a075a232c04d03fd095612a946c880b00440198a4a86f318ac2ea85d11bda4ebc1a3835987a2265a039c387110101c60398071087e01340cc857706b211ec24b807f19721414293899286b301340ff834b878a01fa11ec9912976075a039c071009a01cc36186bb03fe08fc11e8dec83ff0de4a6c407383fe01c4347804d0ad609ec039800104e6070436b835f08ca12ac7d2407383fe0134a7780710d1e10fc34986a704f615dcaa483450696243435f82710e860d641bc80730dca1942039c67b12ba12bc03984be86f3039406e8f1886b31d0c0cc911700d64054a6c85c11fba)))) (q (q (ReplayFast.packedGroup 6 0x255442f87c10a6e36741a486ad23110d560678be885270adc51d425b8906096c136c199003d096e12d8003016a0d5400f856f00f615dc3c39539052609b405b834d056a141c42f88630f821eb404f845b068a2732136c5772a7214dc2ad857f10c61eb404e82b508b60d14136445b9f9654e41ca9567022a3e642928fa3135a26441198239114a1e4a149c6990a6e27742868b8a84b7000c29b82930ab602dc1e2845b10be1f048a3825b0e5e4fb452142938a6e15fc42f87c104b6212c04f8a3e84b70a4c12d442fa63a2ea21aac01f27e201ea1a5c3430ed10cae1a2959c8237296c3268ab8803f046c03d801f0ada000c474832b056e000c08d8a5c8657120c47a8a5b0a0e027442f834b0f822ae40f385fe8237007c03d811b056e01ec001801f0aba14dc241857f10ba4514903851b16cd046e2b688e90a6e1574241857f0a361dca00fc01f023611f4240411b86560adc001811b14b90cae00f8ab7023721748a2855d240e007c001925f02360cac3b982b716d50cae03d80030236217c8a3855d10ba45141958d1306aa0adc15c8ad286ab154c39f816b07120d0c0f984df09ce230a195c0030fd5098e45e8eaf0e22502c34091451aca02ec9dd811d0a79046e08d885c83e707a4a0b832b023a16741aa411ba28a22f42bb8520803f14dc2cc848324be007c42f91471052046c3c38ff10aa645fc32a86610c7e05ac001853714ba02742218419085d046e00187ba8217156c52e8857157902ce1c7923a803f120c92f885d228a1574903885f105205ac001853700f6007c2a9878722fe1d74ace863f0cc21f2c0598b6b013a0ad42218b0108320d1410940b38f0e154c8bf86550cc256743ae873f0712157442e914502d653bc2f2826306ba50e408d80b30666047409b81892aea02ec45281fe81670d34a77857703e60a5caba81ff2aae264a00fc85d228a1574903885f228e497c001883f003e2164a77879b10f22eb200fc07b071221748a2855d240e217c8a388bd000615dc1c293bb1aca1fa4757914f023a1c4412b83eb0e32001e05e80bb023e05cc4f685e503e619ecaba8991112e1c3c059801f007e03647b08f811e7a3c940d184bd05b6001c3d9810a87d7060442683eb08b920fe03d885d228a15749038003107e21641cf884490ff4bfcac34879856a2cf242ccc8d10962daa422c85f228e0e242ae885d228a1e6c5d682b5167a07a434b82a1283e0d7405d957d065120fe03d885d228a1574903885f228e000c1c2871910430e7ca6847cb8f0e154c8bf885d0aee194694386508b3316642ae84831041166629b8598890314dc3e588210ab6120455d48218afe206e2ad8abe821f000408747fb878a588238cc5370e324fb464447eb8f36345a3e8c09f17451f2e29b8ebb11ea15f23ddcabd27da29723d4c4f718651e6e9f68baa8dcb15743724777a272027c5ae477390ba45149038c828e331a6438c423d8d2e08f223ec55d0a6e15f42bf83c508f91dc689c809f16bd1a962b688e8885f084c1e7842e8a1b120c04d810306621c1c287850d0f8a1f0c416883d0d491d9e32593a48d4b110c35284c28e93193468a472f9bc2027c5d6471990422d9a374ca3d03322aea352c63f0d491b9627b85cc8d87179408a46919376275447289d08a4335949dd8eaf281602ec08e87110d022fa4943852080f701ec3488be28d7f14e466a46b78a76285a239c48b08e603fa352c6eb0eb51a768f28a168d2301ec155800316fd17f609a885080f7120c03d85fd0d221a7404e834b056e301a1a5c53706951a76348800316991a4603d85fd0556000c3488ba88d3313dc5c546918d22066429b87a514b91a464ee95ad174517f62fe86910d27549460646918bfa000c03d85370ab615fc42f91470cef302c9f68b4c8cb31c1c5c645fd800617f41e282ab09f62dca2fec6592a4a01ec2fe4659800614dc3d282ab14b917f60cc850710be1f0400185fd0556096a2fec2ab0525117e3e0931d13b90a4e4ee887b17510a3e55c93ed14b506de9f68b34811b191c3258a5e80f70f14b108483036e1e1c1e2808d00f6506c2bb850522221afc898828f08d6407203dc3c50aee141403d81b7011a000c05a87870a6e15dc8888fd3034202dc1c1875308d6395c80e82930fc6430a046c50710be20ec414885d036e1e1c1e2807b0aee17f40cc8ff10dd6506c31f8505011a43f432c865117b2117c5f846518ad63b641e784ab11dd17f60db8787078a15dc00185fd016a14147e9462789f613dc5e845f389f626aa0dbc3c52c4206da23ec47d090226aa0dbc5f3078a1c642bb84a300f61414328808d21de06dc9918caa8be7156c1e287190a0e21742bb84a3000601ec28281b70be6545c33b81990c4d19de05a91b51f8917ce2bb84a30e3217cc9d3808d21dd196653283ab14d119461e285770a0a01ec888839f036e32ac51e8ceb0eca0eac3288c4e836f444432c910b036e443435891090b9e0f3c31241b7836e442a32cc6b50d5a44248868657a4aa4252328c65721dd189e1558a5a8bff296c04f89b68bfb026c04e89ce8be727bca188b4a8be30aac1598ba686230c445f6407b8efa0f14a92962100f507562ed81d48bc70e7c04941b7a52e06da2eec6b7134916c6332892e85bf0db416f45978f16226a20ec4ed083907863a381e08b1b0e1c91d456989de) (q (ReplayFast.packedGroup 6 0x10fc2ac84f10afa217c8a38d1718a60dbc3a8863f0e5604fe09f8c8b251a066455f413f8ab213c42be885d228a066455f815f227e02ec18040b7800e04fc05b81e50432120c2218b990ab20cc45c74219947a0adc4f041e5816e120c2bb821903ca28bc4f0855910960ad452189cd0f0e0b920f2c1e5013e106210cc483148214dc3b881e58f82217c1f9849a827f079429b80b909e2120c2ac857b10be1f042bb813f05da08645208b3b1ff20b941a280fb05f50bbe15c8c8685db13c439342198572344a0f2d25f071614dc05c84f1090615642bd88630f5a001c2bb813f0f0e19a430986432a7213fc28a808103ca0bb4177827d2492413404a87db0a4a41ca0f2c4f10d8d04fe29b80b909e2120c2ac857b10be1f040f240a1827e066421480a1000e003c29b8263156e083615b8a5c814310a400380a1001e255442e88bd0a6e098c0f3873f001e098c0b5855b070e083412883010d7a0b2480f834b04310836131820d14dd10c60be82fa8853001c007895510ba028429b8263087e1e1c0cc800f117a29740f382b529de2932136c717099d02860cc80a082170adc52f40a18a6e001c007826309e2120c0858199000e003c05085370ab613c42be885d117a3a7413185770f1a2a2ca778219956e0ae4526420d91322ada050c007001e14dc2ad84f10afa217445e8e9d04c60834545880704a20e2442f914702d614dc55e8a7d06de1d4431f91610e5602841808369019a14aa106c537001e13c4131855b0afa217445e81e714de43043888219067e0b0c2f2804710a210a4106909f10310866131826c827f086424184df0a6e156c278857d10ba22f474e813f0862281405a84e708b7116c4ee44e789e21e1ca7784e7013a0ad47e58fd326963c040378497137d139e29b878729de156c2f28690886313c429b855b0afa50bc42f8b8b10761f042788537094e040c38394410862130210cc48309be04fc10c84e68a1b0a4c4ef44e7827e28fc2ad884b13b9135615589dc843314dc2ad84f10afa217c3e0809b10f650bc32c413f890604fc92f838b02da001c10c82510d7a0c0e06783031d010c468c8888308de07d4483421989be086429b831109aa28e2086c10d00e1135644889f08623156c27885370af2217c3e0809b0e0e0c4209fc48309be156c27885370af2217445e8e9d0432497c26a850d027e139c503413f8ab614dc2bc885d117a3a7442f8c830c8e04fa286c5370a1a21ec642889117991436641889113c9135626f821909aa143209fd1470ab614dc3a88349027e1dba26ac8070aee1e3426a94ef0a4228ec15c89ca8a43156c4fd88c91471143626f82190ab613c429b85790a1a27c4287c2b31471143642f87c110ba22f42ad8d9d10f60d243b78d110d06302a10cc48309be13c40038577043202043c3855b09e214dc2bc885d117a3a742788537140a143463640818f0e54e432186690bca53bc27f95d3022a094c82681a500da3dcca9b808104f9086626f82190ab613c429b857910ba22f474e8a0509cf217445e8e9d10f6322210cd25f02da001c2bb821904a201cc2738665121a1a340fa888289cf201c128838b02da4584395846f04ee00448b7836923221464186803d25be0c0ca9c81110d8a103a26ac4f10a6e21ec2aa42198ab6137c27885370af2217c3e0925f0716139c10c85e529de27c415784d484330e2c1cf855b09e215e443187ad10be451c42e88bd0aee28fc4f8838321821dbc388850f0a420254420806900de232c51f885f13f60dbc33384970c460862290c5210c7e1d443a5836f0dd6266c4fd452184f209f41ae8253037e04ac196450f855e2722273c55b09e214dc2bc885f10ba22f43e08d9d1ff221ec1a480fb0eda1554388833f05861794023832d05e6015c0de934089bf001c05c84830ab628b4a178b9488bb1dac42e435596964fb46034339957601ec604426d957a2a8c2b48a7c8433217442f88bd228e1dbc10c875084c70e1437c41e79d3a2a2a0afcabf181a340c03dc3810df1007e036833902bd001e03d81e7000e09b41aa400783ce001c00f8199199e122c2ad800308b9079e00f8a9d04c6000c003801f0aba497c6678b7f19ae23340f38cd484c7000c003801f04c62a6c15b8a5284c7007c00384650bf615dc283885d2b2a098a23eca531d0a2a5a003c007078a25721f5c9b3227229da003c07b0d4a001c1aac01f19ad096e4048506800f156c003819908f9001e03d86a5003e335c5a0855b04b6497c00f85770afe2174003941b0ca22a72003c55b0afe21748a2925f0006096c353801f00f609fc1aa885d000601ec00f8577153a22f48a28389229e4eec6b28eaf0fd2095c08e871107d6001a240ca17227230a212dc07b0d4a007c66b825b0332156c23ec003003e11765bf942f142d096e03d86a5003e335c00f87870ab6096c42e914500061a9c03d827f08ba0d5654e920706a9117642e801f00f6208454e435598ce254c41c8b6084b71afc2bf401f803e01ec12d826d8d46033cabb425b84b617ec136825b06aa007c0c2845d08860adc3744443813a14dca17809f0a1e1f143e0882d10be110c283864b06f111762ad942f08b70adc51c435584b6000c1aa8baa88331c1c5c74355800601ec00f85370aee255442f87c110522e8c4ee809b1b3a116c221834908324624340835488b7) (ReplayFast.packedGroup 6 0x9b60af8081009e001c09588850d7e0a3c42f914710ba45143a08a9d00f644fc05d826c83970d0c0e5426d99aa333c5f180ff06022dfa0afc08102be497c0fc87410c7a1df4439833f1c1e18ec39289110ebe0aec2ed945e83f3013c0038a170a760cc4660412baa4a020205bc2c3016e04aa0afd647009e001c442828f10be057c50b82fd0671057eb238007009e0cc44424081809e020466b410d89e2156c1bf871704da1424716408182be0664003804f01023304278855b021a142429d826d14010436027828f10ba22f474e8c64810307e40af83190102066402786b7009e333c39f828f10ba217c45e87c1113e0cc431e810d196e2dfc7428a16821b0cfc0278577100e26a408682b915b507e6003804f02be06642ad8a11196613dc05c943116f1057e027800702be07e402784f10ab60c8c2848535069209b4541434982523172191c263051e117454141f98ab62a6462f9207228a21744a0415f8102057c0278323069213c40fc839910250d26027842886472a6c20d826282bf1064040804f02be0d24a6f832304c60a3c42e885f117a1f0444f83eb14ce201c23e43499536285429d8262863332e418c819907250c66003804f01022214147885d117a3a7442f91470f820c645008c6718c637844298d5d113e02545b0863f22c22f0a18cc04f0102001c442828f10be1f0442e88bd0632286466891390692227c615880717c90c66027828f10be451c42e88bd0632227c07f828f10be0cc419f82c316fe01dc75489e686331f0450a91390632309a1c9c04f0102001c1c985392c3a3344661881309e20e668a2885d0916141a1c9c04f01020e4c1cc82631536098c027828f10ba22f444f8a67153e217c8a380ff14a6094474e8a83071e05ac2ad8007100e29dc245836f1af218fc395830106d20b2415c901f0696291a1ccc007001e0e4eb23804f0852156c027800714220e4c661408196820202136ce9d024e09b2040c04f19ae0e64040442984c62a7220cc007001d0e8e278828f10ba210c860871121d204740904399809e001c007826303322a721c9c3af19650206a6f8080869350845c04081809e0c9c1988349051e217445e804f0f0e020450d8e9d0bca2802040c787051e217c41d885d117a13c42ac804f010232ec49e9431283a1c345c140819d3a13c42ac804f000e15dc632808128622dfa1a4c3310692285a1aac25700390d26147885f10ba22f466b8e9d0673335418c8c6486630a3c42f87c109010c9e003804f19810c8e50d8263136503e6092838501f10a9e08087b685271bd4549428f8ab211220e4c3412a31042e7cb8932809f042c0cc8537009e042c147832309e2120c2ac857b10ba210c1cc80070aee02d40e4877d10e6383c27f871122223f4cac4809d0136047471189d4839314dc027810b051e0c8c27884830ab215ec42f9525000e072414980cf231a3a0440a839f23360a9c1ae91b9064d0a4e0279525051e0c8c2ac853709e2120c2bd885f228e0cc4241942f27da0a4a198d1470f8219dc21784d48393451c3e084830a6e0724286884b08bd0c8e00385770182003c46c80b52a5e0c7e27f8fd2851f013c241828f05df1df405c84f1000e15dc27f959922210a3e027810b2326042c0cc8537017213c424185590af6217c3e0828f13e24c74605428f809e0a3c17742fb80d20d149f142efaa4a143a147c04f2a4a14dc05c84f1090615642bd885f0f824c741598d1083cb02dc19f9332836f02dc19f91fe8217013c2bb82ef0215057e00381e28217057c29b8007110a13c424185590af6217c8a381e5009e06dc147810b090615644258a5c836f14dc27884830ab215ec42f914710ba451498d86f906920bec8c6839f036e0adca198ba8836f217c8a3885d228a1dcc0e58ba3056a06da17dc355056e50cc5a741e5809e07942bb82ef83620682176c2b314dd018e375806283cb497c0b5804f071a1d0400381e504a2148c351831f10290796a9281e514de094e1598ab683cb14dc05c84f1090615642bd885d228a4c6c37c8349181650cc60241cb871a0c8cace41c98eee44e41038d5c82bf5494027412ba28e1f04a1540b7837a1d0431e825307260b0c0b6949103960724488812b268e21246a8406387261d04161816b06d2094ca48833f29e60e8c856885100c6476a050c4ff209901c61618341037a0bccaaf93c8809f02840278071016d04fe15b8a60816f2eac15b8d1280e302dc003800f009e01c427885770f0e066409f94ef027a13fc8398127024a2a3a09fcb3b056a2eaa038c53709e21564241857b10be451c3f5404f800e02dc0078537009e04fc0af81e505da066400784f10aee0cc41a282ef00e10bb60f28007001e13c42bb878d00e2066419841e5800e003c2bb880705da1e340f2833f05df10c408642ed900e15dc03881e583320bb20afc13f000e02dc007804f0a6e1564278857d10c21ee400f82ef000e003c403819905720ce209fc007016e003c02785370ab213c46898c531192345c39f813e809f120c29b843f03ca013c17d819909e214dc198834500ee057a198ca4f251a2c0217dc55909e215f442f9147067e201c161819905da06f49e482f30dd603ec0be847122b620ac67842ed95ce01ec527404f83ca1564278857d10c21ee400f804f1915007e093801e809f201c0cc804e83cb))) (q (ReplayFast.packedGroup 6 0x27c4100d4311699079688181991816000c46789f1181a156c1d780e9a8622d12042c10d1789011e1008047010a06640f2815f0e6e000c15980e88403057c02380850aea25440f28b5b18a21ea42398c4a83cb5494042c04703ca066410081990172314c353808109e2440c628808513f5079602381e5033208066298c4b113214ec4fd41e5808e06640f291030101079662987a90ab606dc29c857d10be1f0421741b793fa50c45ae40e993f2112462640a7848603a4af34047814e011cabf857502be0c141d1820103ca06dc07d86eb0a76254405c82fb283a0acc67442fb817220ec41942018746057c05c82010aea0fcc43087b912a213c46448ced024e007c081815b05f62ce21d1d57f0332057c2ba8951056628ea182c539008e029c05c84f10ab215f442f87c1228e0c1405b932f1bc229b47138d5d012a03ec375863f23be156429c84f10afa21843dc8c6d003e2c72182c0472afe066428740a7808e55fc15982ab1745025e1558b88810b0e0c29d8e2d0ea61c4c38a8685012d011e042804702be440c1d880470332057c881840280e314e41d1404787d6106420f8199008e0c141c1815f0aee10a424996390ea6430438883c50bfa14143f1828b2179011e26a88850716043451f8a05008e14e419f80a714460a3ca64807110bd107e0cc841907d615dc20f8019060a108c214c487078a2822211c15f0aee124c9439110883f04342f28a0488330fac0cc84038ab6100c3ee8a228807217445e889f14710fae0cc8a40876306641598a3c874b14b421142eb9d0a2eb2154c4f1076102160428080812f156c29d857d10be1f04a18931d012d048641b88350e7a200c99d40978ab614ec2be885f228e1d4c39d816306ea01f43a7840311e102160908097010a54bc17582a9017217c2154c0972a5e360c42f87c1286a025ca978d8310be1f0439f857302da0acc6758ba705520e92175c8850a76360c42f87c1228e21843dc846505660baa1d8cd8310be1f040b98ea507d610641a293b685d72e9c68a83751bc229b43a78751012a03ec375863f0b42477c643801f166d02162108573085614ec0b1816d0e76156c1c182eb07621d1c39f854f2a5e14c43a990c10afa1294342868310be4cec3e0883b08521c4c67381030e0e507426080850b9210ec20f442981722e4a1d8c3830ab614ec44284f10ea615f4341885f0f8234447528ce685d7156c25440978ae605b421083b10e7e153c29884a50886000c215853b02c61cec2ad838305d610a427b8753218215f499d86850d0e1a0c42f89250f8220ec08187070986130404b86db0b92213a1d8c3b10887000c2f843b1800614ec2ad83b105d60ebc214c89917110f2e1e285f28763000c29d8899174a0bae29d943511321f0442f83ca824305cc175853b08be11c4442812107620dd42788d8310be1f048a38de10ea2025431f8443296a0fae1ba853b1b06217c8a3874f0dd61f0453680fb10c21ee49978b210b42007c63843b1892614ec5d684f107e619ac42f87c1107633c425381030e0e130404a895885d715cc0b682eb085104861c1873b0d4e10ac29d8163110a04841ba84f11b061d4c860807d10be1a14343871308b90486442853b09e2360c860885d0e22210c67683eb02420cfc08e83b088e315cc0b9816d04be10a444284658ab213c4a18445f8006117c1558baa88bf05b42b98173000610a42ad845f17520ebc5c5445f8ab61feca18445da28e100c3a785c30ca5112661d932f1861110e9978b8e886314d45f7442f96b631448fa89fa8853153c84094152a82011c48c841b80664972038c83b00e110665c791f5144d0fae0868c8887970a242ad87dd07330f1464c428989f612ca141c165024651540c3828905061fda16ec2bf06f60b721c9d3f7271e1b3a1b5c8f309610d261a4835186a22594153435187ae0f8c1f28f5c869335cc7b14333828a411a062c3330ba2031219cd477129d07662a993ef03b10b1e1ae82c729f50cc63aa954e83530f2c31641a7834e06a43ff432792d611e218cc70111dd022e12883890e7e10fc3c386130cd20dac321959d0a3a11bc24e916f2b2e0c340454311857e0dfc51842e394621efa167c0492806175c3c4854b0e7e0e24128959d01ae1af4111819f05c6241c4958883062207b4167800d22de275a177c46309c50b969ed9596857719bc2e88760854f43c488483df1ec907e60b5852283630cdc153913882bf0aec0af8081009e001c2bb877d03f20d4423284ff027a003c0d8907283f307e415d80810efa013c2bb94df24be383c38882ef064e1564278828f024e217443088430f72456400f82e5161d0bbe02780070576020492f815f18be28042ac84f128620c641778b6085770aec0cc804f19aa013c50b804f02be07e42bb800700320cc4b23828f10be451c71386eb1aba18fc3e08a6d01f6378404a833923be160a19cc4f12c8e0a3c43087b9003e2c4a198d647051e217c8a387c109e215646338a01286237845368d5d1c4e2d8404a80fb0c7e1bac8b091df17860abc57c4319891655fc63142bb8aee001c15d801883f30c6400381f9001e13c40af8081009e15dc00783510efa04f40d8832389fe41ca18cc04f11710aee0af804f09e22a7463286bf251909b62e589468363049c0928a8282bf06c40cc815e836309b40af81b10101) (q (ReplayFast.packedGroup 6 0xd7418f429d83d607b414e952905e642b412c875e826f0b4403880070aee04dc0d085512852108406380cd040a24cca4c873f0e861d14000800505f2123c3f695210e090a761c48e29053a07b49d884e5083d08c629a8cea81670e2419f961f06aa02ca102c56b0842258209bc2d100e204dc2f2832b290a04dc00386810bca0814b04834d09ee1a7c0918c6c840b0b440388137065615dc1e2850500fe264a0fbc2050f1d04de16880710aee001c09b81a12a5250a41a281f7215a07ac151805b078a28aa0fbc5770f1a0b4403887030e0207dc9d182a303da091a0fbc5770f1a1c0c16880710e0224aa09bc5770f1a0b440388389026e21ac33682c7073e553a09bc5770f1a03cc16880710712001c381870103ee0b0c19f81a10c5254a49bb92f3046204dc2e241f7873e15dc3c687010e060b440388389000e0684a14841d05ee24ac9d182a303ee091a211c0d91fbd10762bb878d0e06001c168807107120684a148755288e0d749bb952c88330b0c059800105e90e56ad3885e825b094409641c5838a546a18fc33112750bdeabc835d04ae4ddc49c400782be001c168949b00e10bcea14961681a7186c3108324800f0b44038800701a60caa003c41d05a201c474082d100e2034c8c682f301a6001c262857709fe54bc04094292496264a179c2d100e2033c0af82d100e20e5406983a102da0bcc12881ab0ce24ec4a7d42f381a60b4403885e5000e3a0426292b126f61f6c057899081a7034c0af42ad855a1ab43589122855b44a435a9124845708c4a4c937681a70b440388e81031e034a079c7410e7e1e32069c2d100e23a0407982d100e2001c26280d3068a0b0c80b81e91c3e0a8c12b91e90fc9034e00384c505a201c40798345033201dc1ca87db26f6482c05780d32ae20bdc84d82f30aee52c43c6422183da186c12440f3873e0b440388e81000e0b440388077098a54bc2bb84ff072a066407982c31656564443f86fb08e903ce3ed959101a70d74079400781a60ab4168807101a6526c0034133901e1b52069c5770172034c003800f018202d446c894f063d034e168807102662214060854f0eba45fc19587030e02033c2bb80c109fe253c80e80d30ae624ac97c40d3889e3f4c0698f7307f601fa099c2d100e2033c16880710266108c214832b0aee1fec1e2850500fe407488880db1ee504ce1688071019e108c0cc82d100e210bc19583952a7604cc08e80b9086211ec3fd85070832088443083350f724732110c47b0832438c1109127078a18b2110c22b04423dcc9a090aa886315dc41244198a0e217c3e0963908322722217c42308530b4403885772ae21e32211c2d100e2033c2a7873f0ade0b44038839502da54ec21091c2883f24dc3368324883b0b440678070883310640818b1c883327240bc8371159d078e38d8f2a80e3078c023801f00e10fce3a08571264903fe55080ff14a901c6278855900e20e040928e4300f61f3c28487a10999094e544810d157501c60af8253220610641f98387067e2af45518071157d1066a928252880713142bb84ff09e204f459f907287e70fcc553810d15090fce20e885d117a079c55f42f1920a2172156c0f91109013e215804e83c7007c0f182f105590bae67882eb14850bee2ae96390afa217c3e0928d18de2da47428a0685e3011c17882fa87d71084249856b1b220f3c1d8c7751b450bc602380070006440c2ae82f1228a21743fd861d038614e41d2c2ab17190bee3fd861d0a6a0f142ae82f1228a2174283848709163262156c047003e0ab400180072206011c00f952505f6582452e8abf157a0dcc2ad859b00fa50c4340863f074a26e2156c003055a0acc52d42ad855a2ada1d2c421092615ac2a895c88747124c93843058a7214d467442fb8a7214d455242a989161e92100c53b0a6a2882095c53b0a6a27a207cd1030255011e0238bba80c705540a791c0808f007c0af804714de440c605855d00c62f2c161833f01f221740f2c7dd17d903e61c393930d25018e29c88cf2519011e0af925f008e29bc6028c0b0aba122c46685390afe2d3442e885f0172512c8a2883b04c62fb407d924d181a50740318bca81d314e4218404794de1574602848b008e27c4a178b4d00061cdc074404786b629bc1408c0d070a05ac602848b0a9e1cfc4678bed0a6a4a3407c96311796003c08e8046816f122c5f54047870e0b0c42883a509c5007e023801f177502164fa89ef139e238c4f9401f808e021400f8081003e02dc10081e5033203a605c820101d2217c41d8c0d13e2043429d8bcb05860cfc7548c0b0f561bac9108bec840313c45fb41e5816e0664074885f0f8227c4a1a8b4c81d3141c24589ef07e62fd205bc8cf000602dc100855b181902de0cc800313de0adc4e7401f82be15d42bb895105520064278819901d2079429c828f10be21843e091470f7227c499780b71bc229b46ae8e27012a03ec31f86eb23be007a0f2c57512a2302a074c577003213c42ac8c0b03ca4cbc07442a9800606644678c0b0552122c60242a98a0e217c3e081e5286a167c5a241e593de11cc4e74085aa4a021200fcbc5003e2b72042c047010a2efc040855b22062ef40cc89e3075e2eca042c0812206302c29c85772206079400c8199051e217c17d866b13e24cbc233833f010a0aa217dc4f10ab2) (ReplayFast.packedGroup 6 0xf1466e423183960a04118861d03960de2140c3bf228a21742458507069a072e0e5828123260a041a881ca82cf205435182991106035c0b3852283970d54140958b000e072c1ab835916b6237c53e4359839654940038c4a86af001ca928c4d056e2d720e5c1cb06ab0a04ab8815e83970a04ac581cb05020d4614c815e83970d440e5802f1546237c5c541cb8396221455e835519121b9467643558a360a020e5c35109160a042ac84f10a0e217443091450f720d549d68a5d024a1fbc48e8b6703962b3a1aac351091613c428388610f7221748a2820d09e2156414081250fde247464481cb16710d46140952506a2221455b855d102a146c38883a719050d46a928351060a0a3a1a8d525156e04942788559050221744308351228a1ee40e5891d16650aa612891611eb625f214cc251071a1d042b8844b102a1a8c06688830d5e1c8c2d7893f2be219c4212428185320a040af4299aa4a0a6400f8199055200bc1aa80b9144600bc7f787c91176339c24588530d321d921aac299003e0aa401781990f3e288a154c2990332007ca9282a9017214347f787c110be344424583590a0d0aa614c8199003e1e7c51f42998532011c038952518a214e415482b314f50aa61548c4a85330a6400188852a4a0d542b4835715460ddc5f64355800622142788d110916141c42e9145157a0efc6054299aa4a0a641ab802f06aa237c5514357805e339a14cd5251a22122c55e8c0b05321e921aaca5d06ee2d3203dc53900f50d4642e9145249a320a19fc2ab17590ce625092b48663015c09d43238a6a289a172c04717e25714607428587061cec142426b86ba0b920b3c16704d50c7e2a0922085f754bc19c42f789d60d42149c53f05250bceb1094ca8117440c04542eb82da229a038c2d100e107de0fb85f4858f265408a42c58a6a2392152c16d0c9d0a7e1ab8a6284d70d74135429d82de23ea136c5cb0c19088e3a18222805b00b4136429baac601aa12bc94b137104261b6810884ab30d44668c30821314d4084855d072a15f20f3cabf03ce2aaa129c64919b108ae31986890f62224a0e4c421042505a682282db221d04de13290d68263175c109412d92562454152410b951a2b0474e8aac818f09545c140b38a0e15f4245820080cb1e1cace400780ca0b44038815f000e15dc03b839f00ee0cac09681a080cb057c098806509e21fec0074065826250a4063853900ca0b44038810b0aba15f442e885f228e04dc19f94d10bca0cfc35582c302d62eac58a86eb0b421064203817d06ca095c00e80b327d23e5c02b86c501d904de063810b026201941688071000e04dc29c928d0aee322c3c086a5001e04f40e441378a7215742be885d117a45141c48263026e453a085c06502161aac0038abf00ca0b44038810b0bca0cfc1618131285205ac0638539000e15dc2ad857d10be451c52e8b150dd6168420c840706ca095c00e80b327d23e5c460909f0d8a13fc69a410b826201941688071000e042c55f87810d4a100c007410b818e14e403282d100e210ac353800704fe156c2be885f228e2a8c52e88fd15160dcc58a837f00fa1d4c71686450bda042a098c1310ff654ba098c131018e019416880710aba14e42be885f10ba05a416186ab067e53447548a4082d3157429c857d10be1f049468169075e378404c8b6282d314e49468a048263031c03282d100e20e24003951f13722a8c40d83ae818f0194881835900ca04c406381690d56440c115800f04a60a6629a8cec84a704942ae857d04c621746788843094e1332115c065026205a42ae910305a201c411587dd0a0e121c1e28c9c84570cfc355910310ba534468b41c9824a0c8a0b4d10319da14d427b9103251a322209bcd650fd2003c05d8299291d031e098806522060b4403881370d4a1aac06341378262019488182d100e204dc19f855d02d21f74676416990ba217ca6887c105d504de098806522060d6417d413180ca440c0038abc8217118440240c799c20bea032c15f05a201c4032918d00ca001c16880710aee0684314839f110e50a408580c7072e0b0c25d926f03d204c40e48257128657e2063c577000e06842a88065073e221c31482d100e2031c2b88421102a0fcc47382c501e257e2063c577000e06842a8862900ca0b44038856d018d042e2bb8007034250a41cf862900ca0b440388137058649bc3a682570ef2042a09bc577000e06842a8862900ca0b440388571018f108435186e280cb031c2f285770f1a04dc07980c7067e0b0c003952f09fe0b440388389034218a4a14858d04ae08ac0f481310392047403280bb2c3e0a6c8568755210a0ab455b816904625092032c2d100e207a41c481c9026215dc314858d04ae001c0d0833f054647a403290ac845750a42a783312b264ddc381952c818f04dca97857709fe001c09e80c720e608860d08b3f001d031e2bb8007034250a41cf86290f1a03cc1688071071208ac14e80070aee04dc060822b034250a41cf878d01e60b440388389053e031c06682f3215a09643aa875f04420f1c03c4221817615dca9781a104423be423d850710ba451489f820d04a50a7ea1482d100e254a415186a10d361d7c856805b079228aa115c5770f1a153c00382d100e20e240d0839f285208ac986829e8457031c066822a853f0a8c14f86a10d36))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce3cf855b000602cc42e88bd1d3a2812059c003220602ca027c04b0ab6013c050c53b0de215f2027c04f0096156c0af8003220602cc42e8861117a1ee400181150ab6007c0508a1d14420ae44e189ed069604d455140a18172156c001801f020a0c1c05089dd139228e44f6834b026a095a050c57701820282027c79f02be13140279103015b000c22d407d856e2772027c003003e072c2bb82510f5650e4aea8e1f261e0d0c4d694168097057c881804b0f820422025c15f009602e48818fef0006072c10c404b8006012a023d25f00070664001800714fa007c0e5808100fa02b40278539008d013e03e804f015b072c001800718a501f603e8003000e007c05e80b7003e001c001807d017a156c0e5808114f6233452880b9021a02b453a40b78ab614e4001800704c602e400780e9186213dc3ee80b710b903a62ad85390006001c24588df0afe2d4c42e84f7016d02f60e580811502313c61b848b11be10145af80ad182d021621092e480fb01f40018007010a313453f8c35091613dc458810f187d02160e5808100fa007c19e80bd0006001c3d48003000e043c04240bd803e072c040833d0ab6003c27880bd0006001c3ee8507091630c205ec007000621748a28813010b294415b8a7a80fb000c00381cb0102007c6278c55067a0adc5af4003800601f40178199154501363668196800701f40268539003e000c0e58081008f098c023407d800601f407c8199157901f60268003009f007c0e58081009e011e007816b0d2e011a027c01f01f21a9c027827f01d233b2001c04d000601f427880b9001e13ec1e5802f0ab623341e28b6e80fb000c1b7802f0a7201342ad81cb0102007c2be807d10be18fc8a392b30e9e1bcc3778085033203fc2ad857d10ba22f48a2873b009e05941c28d652776502c75781a7017a047c2f68631024102160268003003e072c040836f00fa18fc95985390ab615f442f914710ba4514409802f033203fa001c00309ee339c27880b9056e1a62001c199010a2adc085808500060832085c085156e0214245801f03960204283885d117a08340e5833d015a042a042c04d010a003c087c55b016e21743ee82890a0e122c1cc40b78ad6072c04084210aa205ac8a283c51aca00141e8933f01760d52042c01f0dfe098c4588813024a14d424587cf18d61ee44f6891d16350136026802f039633ba026c04d039603e468b404d8396021402681cb03322afc2ae81cb016e1f7467740b7839621748a287ef191501360e5804d1a2a072c040801f015a0adc5d6404d8396344c05b800f0332007c0e58081067a04fc2ae8007003e072c040833d03b20d34283885d228a013467782c5167502de0e58d13003e072c040833d016e066409f40b7816e007c0e58081067a0adc5c740b789e2141c43087b9024a21748a2913f020a03640ad40ad871e05ac1288881289602b413a8981000201043f0812c809b440c1c48551068607a4120824303e60134222872922d6091c069840d08260a8431b858081470d0c461407b82d601ea038c251071e2204346807080f70bfc34b807184a20e3c440916d03ea043c4868276808f15aca4780cd0145007e0388047003e02dc09880f900f6156c0958fef0f82217c0f2412b808e02dc07c813100e2007c4f4802f13e502de0e1855b026201c4023801f025602dc42f87c11fde080205bc0710fba02dc2bf420180e227c20e1c23100e3070c07c807109e21fec4424071838603e402381992c7201c42ad801f0afa217c3e08fef01f228fc0178a228387011c0cc8071038608ac15982008457156c05984f10fba0a2444c82811931070e023819900e2007c42e885f117a1f0444f8fef1471028e2a884210ef623dc1e78531014612ac1d84071808e007c038802f0396070c05c82ab171d070e0e580470262007c038802f0f3e289a098c199008d01c60e58081008e007c0cc804b017201c4881833e80e3011c00f819900e2042642f81cb069a141c042c48b1a2501c60e582d10c31012e04b81cb05a218d414740478096011c0388aa3005e29f2025c04b008e057c8818abc80f7072c17289f4808f497c042804b02be011c03d8bed08561a9c074800f0aba1f742b582f080f7012c0428047070a057c2a8816b0aba0efc3e988c70ede1a04084807b001e10842b5877b26d60faa03dc07b2c1a0e92084c3bf228a21742ae87dc808f072c0848047181e00bc5f8410983960efc8a2885d19de15740e5834d0385025e0e5853b064502160af91030097012c55b804b010a02e404b8a6f113214d41558a54812f021405c804b039617c4539408580960214537848b113e231c4178e3e810b072c55f404b800e025c042815f053204c45fa804717d613dc0178109180e012c4f7413188562fac074c3850e7615740b2853509da129c71687f10ea64cec38a80bd0455021614c809702be0c1405c8131110a122c2ae81cb01d215fc42f87c106a202141c280e90aa205ac24588d1017610842b583c507a20014313933f06ab23dc0518183261611d21a8cfef008d04c60af83050aee0684007804b82d6153c39f84210ad60f141e783d10a6223dc0258903014604c4a4e4305891622c414cc0970463072c606409782be08c4a6d82990a6a0c14100835b012d0a66118861d077e536c8a2885d0aba17cc27887dd0503) (q (ReplayFast.packedGroup 6 0xa6408081750f7e503c098873b008e0a64155817727e2019419e8335062102ce062810701660adc20e40b3816608aa065c09b23a502ce06283bf019602cc067410985660d32067c15f0566056a059c1851d02047405984070a8a06c404040cb877e03149f880cb06c20acc1b240cb9cae032c083813527e20e440b681090596033c1e7890682131cfc1cf842b06d20ca419693310e421ca4483829f038209f49419247052a00fc129880b0c42128c20780030a0a0bcc21a9040819f0d74164827704f200f443340c5818a033a073c6690f0e0a3cab38511069e0e5a067c047039e0f141cb8511051d0316202816306da367404d87bf018a07f4067831f04ae0afc1e595250876098409640cf885602d41b68d9d0f861ee43e287ad0a8a026c085940f02020db40738e81019e01941e2811d066a056403780d9021e0c8c6af837f05c5039e1c587872a720cd4073811d135a0564034806f01da125c08440e7808e4abc05d80e700de042424b8d1c821711ec23f8133078a042608482ab021504ce74080650d2e522c3c3813283fb03149f881fd0f0e53bc1358373056a086a135c2ab07d507f61b282ab04ad03160fe835b008e1e1c33486432a721d5c06241fd880a0db46ce87c30fe6011c0fe831f07320b7a0fec36d1b3a1f0c3f987870c861bac16f8080818b53541c5816d1cae04d4a7780cb08da09ac0fe80c488771cec39c812c85c7058c19b82bf05c644e2218d05f103a3d3215dc54b057510be1e883c90a0110a62ec8d2c884b434486b84371f75107e99f9628822f12b408b441d82b61e246884419866e098a206c3852355007e00f8b8c880f0b14202c19903950f2e08095070795100e99f84b086c712442a489491bb90c262d18e60853b1524938425384a640ac83181511e59094e1299039028a3d4a129c14b028e3c8a0f1c25303c6055c0aa8f1a84a73c9c83081532049031e063829d0c96094a14ec74919a509164e98649143102360468a530c922a7a08dc11b1535087e4ed8767142904660b78915004618fc0b5816d001204640ed935912150866132821883b7046448d8363004618fc6f4400b8aa61e1c8bf865500161ebc91181da8017154c3c3917f0caa1cfc1cd829d0016076e1cd85530f0e1d748bf85d702d6088c3854141843e011cacd814111d5076618282bf02460df419b92070f9e1fe418481db020a1734a43806900da04ac17981a7048a0e741cf87870d3e09040ad868303b2450c0af42458aa6041c025862303b209121f9c2ab023d08c615982ab04610fae157821887970afc08095cc877f011c14443b1824a08021d7c5d30bb21b5a1d3c5dd134e1acc35c9136874b158409288a88007000c50f43998006256a1cbc0031299041e0018106872b000c7f5438f8006331a1bcc00323090dde0018c7286e7000c5a44365800630021b0c0031a0d0d6e0018d0a86b3000c6654357800628d21aac00319910d46001896e869b000c5e443498006280a19fc00318250cf60018c608647000c62c431f800631fa185c00319010c1e0018c68860b000c672430380062e4217bc00319e90bc600189b485d7000c54342e5800629e2162c00315650a9e0018b568533000c612428f800630ba144c00318890a060018c4684c7000c624425b80062d9212bc003173d09560018a588487000c5bd423180062e6a115c003173908760018af08437000c570421980062b32100c003149107ce0018afa83cb000c59741dd8006284a0e7c00313ed072e0018a328387000c59841b780062c620d3c0031659065e001848c82ef000c5ef415f80062ffa0adc0031a0904fe0018ab48263000c666412d8006343a095c0031a1904860018c02823f000c5d0410f8006329a086c0031949042e0018bd28213000c5b840ff86e21f7a07cc21d0436351a074c6652bc9032628c84772b9501c631f8665004601c205ec5cf262502e63a18745064902de0018c3914f204a460940ad86920bdc05682a707b643e2056c3e7230d028643780dd01ca3c2a04bc1771579012e001804a8103000c63e404f8ace14c2025d3c1020d011e00181dc803f3244324864716ed001e36f84b08007001c00f81cb00060204a4d8046805f1cac0274003805e007c04b855b00061d1c29c80b7009613dc6188255091602b45a9404b816e000c04b855b005e0284a1883af16a5000e04b855b005e02dc00184f71862252c5a984f10171000e05b80970006497c0b681cb010214ec2ad857d10ba210c0178003003e3a0402580b9017a0f1400284e1010a153c0db40bda8622d52025c1cb0102156c0178003003e15dc262810d009606dc740811d0ae610840b6873f0a9e14c425284cc8097033c0b683030a160bac0258c14816f00bc00189fa812f00bc00181cb186e27fc627848b012e167c62a4097839600bc627848b0006025c4ff8c37010213dc283825b10be2d7c41d80b90f561bac18f40ad86c215fa017c02f015a1feca8240b3878a0bca056c4f1005d028600f80b906c2360a025c25100e607d432f872b009e0682017c02f0ab60284001804b005e288c00180ac805f012c00181cb005e1e7c4428fef0f82217c2838487078a073a056c30b147d013e0b6838f04a245841b480ab014a0b24064862f003900be00181cb144e00bc521404b82be440c025855b009e02cc05080b90159) (ReplayFast.packedGroup 6 0x3c6c12fc18f1f4e494212ac0890bc24b840dec059037a463a127d6052c55092e2c48846837f17dc42383d283673c7c06e8f0282c7078c3cc8149029a3c72039c07302ae471a088d06d022205240a98f28828f0904976832e82234114813814d1e3d02b605684170131001e9488847000d030e67381031471025e0a3814f02963c82045c439292d01ce7b1814f1e5101c62a58046807b05cc01e802f034100f688183bf0202011c1ad809728b900be1df810100e646643e187b9005e00f40388161014a0bea039c5330a8e1514309835880e30efc1b6810102e6058c19a95272a7204ac1aa815f0f0e22d41ad87bf014a517406082d30abe0a1201ec02f02da0e1c1df836d0202058c034806f013200f4a7783430496188c3c08787049210ec0f8807106b604ac0af95b928ba0d7c1c187bf05a6567c4404071807a01bc04c862300d20d0ca77880b037e0e1c1df810102e60abc399849722de073a01ec06d034d00be0b68387077e0404023817304a2022c127807304a600bc038872b04ee00f41b481b300da0af4ad1854703c901c6128866500e2030ca7d403d84a24584395827708de538c8b7803d061a044478e402f8cd600ba127d44f1c3d09361d783c2842b198c3ba80b926d5074e04083370511073e07280df1f6d05ee2128fb5086a3eda08fc3ab013104361ce8368817745bcaed409f8682085204cc10d039e027c65682551952093c657810d01322dcc0ce8a950b2e2f5ca9588db0f9a047c64940998132027c65683750a8e0954654824f195e04342b381d31926067454a817b0f7e45146b2952b017656145eb41d3821a0a0421582551952043424c825f013e32b42a3878b049e32bca1088db0f7e2f5c8a283890d2e359436a86d30176173c0e9867c813f093404f8a08849b067c086409f849e32bc086819d152a152c12a8ca90c262dcc8818c930f16027c3df91451aca4eeca9594c7093202ec08e8bd718b61a5c051824c84ab093c657810d04aa32b43c4819d152a067c50482991b562dcc04c82dd0f7e4514a9582a717ad0b763838c9a854f043412a8cad0f120a640ce8a95049e32bc72984210a961cfc6b293bb1026531c05d811d1946316c99f80a323da2c2214cc10d04aa32b41598bd7059e0adc5b94255821a0954140c19d152909561278caf021a536c5eb82552b7a073a12ac10d16e647940e7424f821a1e0c12795251951093e159918d17ad093615186d503ea1d6431541cf833e28220bac5170a3d042e0e08f948007000c08581ce823f1f0433585131bc1025e0ba811f012d05d60ec839902ea1bd40cf8a3f06da542c3df9145049a302c3bf8d17298e32244f6859703fa0ad45d4424daa56549468b4175873205d40cf8a2282eb33b40ba88ed03b20e642a391390f7e45143c5952519de09345f6819d012e531c63689ed093208f2126d52519de0e640ec8ced0a8e44e43df91452a5609320bacced02ea288c2a3824f19de07641cc819d081a025a127c39903b233b4127819f0cfd093e1cc877f17da33b42a381d907320674376809683b30e640ec824d833a025a0ecc39903b23144619819f2a4a27ec629838515ee0e9461488ed0a220f1460e41d998a230cc29f83991896047c04b817513f60dd408a81032a161f0c41e95ad058230a431f85490ace2bdc2488c530e821e0c6f78e5309d618020bac19f0731047e0ce839881cf312c68886f519cd00660ec815b01ce1e043c3813f025a0c7c02382810dfe0062073c1d902b6039c18f813f1c0e056c0238281057e06641ab836d0202058c096843b06fe047c1b2824d06a61e8c0ba8ff9012a02641ac895704ad09360ad80470502047cad98364823f04b41bf843b066e0afc0cc835706da04040ad811f049e093412a81750f7e1fd42268019814a006212ac257012a026c13c837906b1093e1b682bf087604b41bf811f04ae058c1a982dd0f4606cc0ba8ff9012a52cc1ac411f82c6026412787c681cf011c0ad81d9023e10fc32186130dd614cc12a80e705e20a9c17240e7880a184c29986430dd6440c15380e705310a9e8b982de84ab056c08f843f0c2614cc32186eb22060764175833d067e0d2418388b502021f0c41e941d014a0dda0eec2550332277208fc11f03b2101a08fc173034202040ad910303ba0a9c12188b50f7e1fd4a9280a5023e113418141dd8512056c881817303ba02d4080949483b3056c1ad80470622158c3b18185034202040ec828886235494095416586fa05943ff824d138d0b8e02e9256855f011c38481a1031e108a152c35d24b10a7e1a18ea083fb07f459c428f81724bca135d3ed045509861b787510a860d52129c2890676069a107c6a9041e19d20fecb1d0dea2bd209dc60b095e04ea027c5490842013a0eec09d013207720e4cfb91f36053477b41c18382054c0a48ef483833e3c0a68ef2836317bc8f1417796fe1a7466a4135a0e623548264013826a004c0a781552059004e009904c826b438c099d03d0292419a052c199008e0a240238405014a0404062410f855e069a062c74707325172059c3cf0ee9029620280b306aa03141ad838b008e05b439f854f0f5619cc0e485df04fa02ac05282a50fa9031606280990455031611582b70189042e081828e818b0314085841d020d042ea4d910305560d92062c37102c602cc0238ccf06b2))) (q (ReplayFast.packedGroup 6 0xa7491a81fb1bda447496082068117471427a401f803e1e0c038c61f02b60c142e7861f1142033a031c2b302bd007e310801f0a0a01c200fc01f004a0a0c2e985cf0c42164c86b90f30b22442c0a78155055e41bc82392f11ecd007e31092a500e2164c2ea828300d6007c2e886210ba6018c03885cf053a022c05d910f05ae43bc18a802503b20ee430140bb812e33b43238cb68117173c2e98071053a1754141806b003e17441018747088a0aec05a80bb21de022c7e240bb816a47547e4923d1f7d01c614185d50b9e174430f86210f1a01c422280e700d604541798169077d007e01282830b9e174430f8621003e1e3407382f321a5007e0318025050617542e985cf0ba2187c310859300d60a7486d90cd21a612d409b86ad21b206f44508963003d022e21e826916fd018e01282830baa174c2e785d10c3e1884101815b00c6022c62582f5058611642c9815b00d60a7486d90cd21ba333c08f825f04d9022e168861f02b6009414185d50ba6173c2e8859300d60a7486d8ccf0e5a0c8c045408da19a434c1578f4c80c7187c0ad8025050617542e985cf0ba202ec1138c4b00e216ec2c9819d033e0a7404680b5043e333c06383850ac60a6c48780631749089e30f85d10b9e174c2ea828302b60b442c9806b053a0b5c16a8ccf21ea412421e83231f9102ee2c8815a8133025c00f40518b1e44aa012c5cf047e009402880d9073e3df2028c39f017600941138099046a08fc2ea82031e923cf426e87d710d201442348f7e81770364012c227013211ac31080bb055e00941cf901c804b188404c8333017608d444a846b0baa16e41cf858f0a0640048038fed09b209940129022866711ac2e7839f204102ee113809908d608d411f85d50b9e080c7848f071e2a13743eb888b08d202ec78b4227813211ac1cf85d3047e3d8406c900e81771ab4318828b0bde1a2204cc22701320a0c11f85d3112a02ec7ac903f028a41a2142c33306a902ee05d862100dd02ee11380990baa0a0c11f806b0b9e17447b38f691e3e099416d84bd076a02ec1df4227847e174c310839f0699058626b858481330a0c19a862109d603ec303806f01321ef40b04101873e041a073c86b094502ee310811f047e0a0c05d842b0ba6173c2e88445246a0aec05a937d055e164448740bb847e0a0c2e785d10c3e18841a28285044e067c21580bb00de3d9c7b48f1f01ce191c08042858856174c2e7819f016a01bc9be426d8db609b2141c2830c3e18841b28285199d0d962e785d308f6187c141829d02b50d8607682811efa16447b742838c420a0a1abc7fd1905091612290fb045a43fa122c2a7055e448a0bdc28104aa43ea045c425011605ea10fc21f13ba192c1224101944a040461a810313f90d568858dd320dd0d4e89381e322210d361a690fd22220a047b9434d869a43dc12a8f60869b03b41578f6a8693506c3c3820f841e0cee0ad8305856e08aa082c1050609083e0af941b2bd605ac7c58251008e1cfc1c4809506761b84450892b1d960c920bcc003041e041c1df81d30102072c182836d0a8218440bc82f70f7e45143be812b298e0d0605282c4841f000c1cc81150cf6415c0e9839f0cf6000c08a83992075071e0e3820e84d7582c29741bf8922159c2a485972b0a1a5c3c5865b093e033408c83630daa198c3cb81be8487090c8a3826a85a716fc01582d283bb080415a81dc867b05f402240f581ea3ca218ccf7705323d82032c25705560ad41b28065027e04b44f681e482c70c640b1433b8eaa565a118c15b04620adc1b9432f80b64b7a196c885018236aa191c17d0175065e90a8615032d0c462f384d0861b15241f895ee8607244c25083b685e33fdc4598d7d230503f6a9980fc844753fc1ff84408123484c048822285d72ce41a18c8885cb03b47a742df999e30146898ab71472236c68842dd87aa183a169c3d50765065e1ea819681330fb404c42af87be0262154c60901310a9e1f0809885330f7404c428588fe0262141c48901310a061ed809884ef0f6404c425f875a026212ac3e50131093e2798098845b0fa404c41e387ce02620e7c3e3013106f6360865683630e241544167a326059a028c051036102f635d80bc82c74f74023407180e21d8208dc37b050503b61eb809880e701cc218409789f2026204ac25107120da2037c06f01310236046811a808b025c0b14021a69a0fbc010822d0bc2489c033804501da025412f80a0812b03b40228095269a0fbc1f88021045a1784913843101ca06f2076c045269a0fbc1f885e1244e073c07680731a6a05540ab92ad1e3d073e022934d07de0fc42f0922701da34d40aa814f02ae06cc95680f581ba3c12076c0f5008b4d341f78021045a178491380ed008a063a041c083031f073ca294045a69a0fbc2f0922707e20114041c08301ca037cadf40838106055412740839e3e038c7794045808a36242f09227269a0fc41f780fb010601cc07280e31df6053c13b4083831e020c9298e29104d03d602285e101ea0f0a04bc09703c503d60338045011200740008d89269a0fc4010822d0bc2489c2298255012e03d40f141bd800201146c4934d07de0fc4010822d0bc2489c03380a11dee022400e83c308a603d40de816281eb03d49484277a69a1784913802100ce09dc7798ef5031e0f1492b427784aa) (q (ReplayFast.packedGroup 6 0xcc4164803d020e0e7c1ce815b008e002c0b580f30f1a0434025823103d24afc3bc871f01a6029c1d3841105f60ab2025c03d00be056a020c03d02b6011c025804103a6017e06480628083012c01e8107073e011c11881d3033207a402082490482504c48984ff0089012e01e800b110a0494083839f008e00940cc8f27027a244c06781e90192506201ec00b110a056c02382b901dd009601e8199001622140cf806d004a08042b081e5008e087408f80d903121f3441d8293036d0096080803d0332009409e8069009605f402f404b807a0664012813d0096067c066806e80d300f40cc8025027a012c08f819f00de033407280df1f39012e0808069008a05f40258120804b04040cf803d00de01a40cc8047068600940ab8151009606040be80e901b2046c7f1404b82a2055c08f8101009605fc09780df1f3d012e06f8f94804b067c1a18101007a01bc034800b024204dc025818f025e21b424b8551019216941c78024826f0d0c0cf8121008e040401e806f00d206640c0817d01b204dc08dc86d0192046a09bd00b02a63f7a097c101007a066402582e3030504860808069067a037c0e4411f8202067c01e806d001622140348199023a052c11083b1029a0d0c19e90e08237244c436924f03d21084247958f048101c6038830a8203067c01e84fe81df08740f28569036d02de09f8569154501c605b8071063d010612082490082504a025c06908ea055c02540e980de01a402f8045019b125c080405f80d20394088405581b203947f0404b80d20364146403d878a01ba005c19902e61d1c01e804b033e041c02a94ef001600540ee400b807a067c083804700be012c3a3805529de0e1c1d0823d0015017e025819f008e00f4083874700aa53bca0d816b0aa61d742eb873f2206050427f82fb0e1634d436f929080ab041c3538018809700f42a9819f009500f639f816b0f12011c01e805504fe0e241a4875501d219bc04a8251019a017c6a684bf059a197449582a103da17e429385e3034d017e02387af01de0b1a02ac7890f0e056c02a8755023501562a9876103321e243be80470f0e056c08f803d2b4a0154090813700be04bc1cf866f0f121e1c0a182410351050e023827304de0b1c3d7412f873e59044f5812e826f5694b2086dc825f4f442f181368243047c02a81990f121df4023878702b60e7c337803d2b4a154c39f816b203e04840c192511a9a09c402f810d048204bc3d381378402070ca6d821a825f09041fb8147111d0486023898480ab06643c48047007a5694b2080550db9047e3c38789046100f63c4878702b600f408dc2b3041d00f6074866f0f121e1c0ad877d0e7e0ae4159811b007a05cc203411b82d604840e182ff23220254285811f059a24aa01ec7890236057c1c482ff2322142c128868112561a7c736803d023f1bdc0f5801c82371e2439f830102bd03a63c487870675039e2a587850b29031e0b7801c818b08b4157910081770c647b9409d86fa3762032c1451f3d01360b287be802b013424c815f0932043c0268499092e061404e80bb068606840af94ef0d9a1e1c12481ef03e201941e9812f013a125c24c849300de549402681850176057c05f94ef0d960d0c366824903de1e1c03295091e2a1b1478b8631101646fc7868f130b7e179c0f8847b018a03a41af86d9087a216c1a8801480cb12642499525030a0fcca9587cd0556090c03240c5817e061477886952a120fca05dc499008e0a2424c804d02be1a9c00c836f0e720314040409d893201340c281a10176057c05f80c7013a1ce41b780c50235027624c849700de124ca92847b0d4e00641c394ef06861b2c3c380e706b204b404e82568237126404084990926549424b838729de0d0c36580e707e654ac15582430f99039e13c827d0aae0d74a22921b0651031e24c83be818b0afc19b811a8177125c1fc404d893206140d0827f0932011c24b806f0176013403f80c503ea031c364862b0692174428282f307323dc2063c46b017601ec026849700fe1264023825300de031c0d3839f0d2e125c03f849900de0e4c28282f30285031eace8f0b0d9603547a994691e66178c10c40c58d2e11ac151409d813a1a52026c697092e53bc0f48343111a013205dc499008e125c03780bb00fe1414179834704a63d3a05dc4990d4e00643a38697092e01bc446850505e619ec1cc8f71256a3f3c06a846b2031026622b81251e5500f609181f2805f19ec0d74003805e056c0238199022a000c08380a505f613fc15982b7073e08ac81b825302be513c28c402f805e06640e5804700060312017c19903960264017803d04ad00be0cc81cb220600bc115409986b61e1ca7782b5034d022e12e9361231501c62b4830680a308dc15040259f76038c86b80df07f63d4a00fc5cf0baa009400f8ded0b9e01440dd80710c3e007c0128107092218842d1858f0b16067c05a90eb23aa362c7e6814f01163e82028c05100e2187c00f85d10baa009408384910b9e1884083875b03f637b42c7819f040e02d405d809923aa1e4205dc73121c50146038861f003e17442ea8025020e12442e7875b0c4201446f6858f033e02d413380992265014630f801f0ba2009403881070b9e18842d190e71dbe06ec2c58051029e022c83c40718c3e17442e785d50506009400f80710ba6) (ReplayFast.packedGroup 6 0x2ba039d543009d00ae27784c500ae02340a684c9024a049c2638aa3019e4aa40e6811505a202640398fb725fe14a48db8203219a435401585bf05a6203440b88690f3a499c0dc810b2169026606781cd01f6038c77b8d751ae214a47da8cb7085a10cc41187bf1ff2288a046c4ef20be02640be808c81330734046cf9b196e10dc21c905d0852418a02bc099008a03543ca80570119035604c8045014601cc0468255039e010c9628f50813314a40c080ed01aa052482f809920cd03560c080ed00b64ad498590351f2211ac06a8fde830341740a4903302ff016c985413d814e04f20bdc4ad0a0105e63e88cce821708bc03540658382042c0328efa82eb033436a416382c605d2095c45127c204ac0068009083d05ce20f804e823f108406c83268067016c8a68033023d054e838827720ed000612882750002458431f838926d201da095c4472c69048688186130169032e34b9640818b016c480914c805b031401680991ef900b60168099018900b601680c5055e03ac89740c5805a03140258f7d005a0314140804b223903161d48173018a0abc7b3406380d2028c938402d837600b4065812b0242028c0838179007e02a496280628153028c0bc842100d24cfc0544121805a0484095cecd1d16174c3cb4121819600b4090817b138206ec231812b0f2a47bc8918153209d05ee090809922090486065812121e605ec025910482432704065802d079e04846e9879523de413c0a29074824347bc031c0632225032e0168f5f1eea174c1dd85d32cae041a016c17f1ebe06047b781cf1ece00b47bc80a3103d00b60c08f6f039e3d9c6a581bb005a102c0518081138100b60c08f6f039e3d9c36d80a3237e3cec0c08f6f039e3d9c6a586070376414c1de879507763bf40048f230b4612e416d802d014a080c1548209199e312c9b88121019506060258f7c82ff078c0bf8183030a27040dd8180830b078c11681bb09a606140758ea7009d06163ca83bb0b4603ac142418383c608b48858099225d06060758ea70153041c027803f0782169c2d180a882ff078c303824501d643ca0adc5f7014604242108de525ae056a073c5f7014a007a00ac01502f1031e89390fd04ee4442062d0fb02e6442a05dc0bb018a449c15390fc81030204177408581de039c063808481cf01a40b8915e811b0234073828105c9039e7a58255219d037e0738fc901be3da2073c0e501c63bfa001c0e7000505e614e800282eb4604001417386c2000a0b5c2f1000505a60df800282cf088c00140fd81fa000a0b2c30d0005057e1b3800282bb092c001415b9166000a0acc18d0005055e0ba8002809f013c001415186c6000a0a5c65b0005051e16780028287165c001414195ee000a09fc18b000504de16c800282631104001412f832a000a096c15d0005012602480028257161c0014121a4da000a08fce930005046e7258002821f3a3400141099ca6000a083cddd00050416a01800282034f5400140f38b6e000a077c565000503a627e800281b3159c00140d38f0a000a067c19b000503363c5800281831e2400140b78f06000a053c19d0005029624c80028147124400140a18b2a000a04cc593000502062c5800280f7162400140718a9a000a036c54b000501a62a4800280c70954891403380064b240198529235d017e24a800280af000c2c994f11002055c9af404d8fce01349148f2e809b054c0a6902c8097164400140479562000a020d1af000500f60cf8002803f18b400f8624805f0dd439c8337057e0134adc4019832608941054015884215ac10a400ba3ba00249024003802a000c0d382b50455000e001815f002a0aac11540038006012c01e952513da04aa001c2c5007a54940c280030332029400581cb03c2151c1df91390f7e1fd4095844d0101002e01e86a700320bf400180410016068200ac03d2a4a0052012d3d12b821b5a00ac04b00060b14025803d0006068402f800b00f6057cb068015017e0efc012862302560b9ca8b8681115e1b4431f826106b50096025805f068600bc0258003007a068403d95a52c824b240318047002a00942828057130a020a031c04b00060684012800f203e140c04c402f807a012c00181a100f6057c05f801500be04ac1738681051600bc455850308ae4012017c04b00060684005803d008e16c401785b280bf00f40258003034201ec087815e80af05f44c48d3503660554050404b807a549402582c5007a1a9c00c804700960a240d08081057e0dbc01281d30246015c3da810502b1015e09187390522057c1c48164809700f4353801903320efc0e595b9025602043df87f5089a029417b4041808204fa01ec03d008e068400181788083000c18f403d807a0efc0cc800b020e010405b80c080830d040c281a1007b041c1cf815b008e002c3c6803d03a6010409180cf060a2054023800b03f20c841cc867b20c900f601e815b00c6002c38e81068083002c083878d02b6011c0e9833f063e0adc12d810903f20af46cc8306807b056c19d803d0566059c0af403d801600f419d8885024a15840ad8047004a0e5472187cd228e012c0948041025a098ca4395c701f6512c098404b8016221401e8199008e01c2020c129083100f601e8107073e0104025823101460a7ca0b82a5059621f447f404180820664489805700f2)))) (q (q (ReplayFast.packedGroup 6 0x11dc7ed40338016005485d90990d72014c2f585c105ba21d443492852116441c23b900e806308e41198203002a00b40a48033206242240be86b9006200d406e9006806b11dc14a90cb08560c42019c23900160fec03a8203005a009c00a8053006606446088477216500ce00a8053029200c42f586b91fe6084426884ef0856003c92381cd1fc900b600583f508020fec88890fd224e00b410182330472430c85586b901c617ac7f980311fa6134480e842b010d00b600583fb2222016c96f802981c63f4a013c3c5001700b40148027001600540199457006a03ac234805b256a010401b8fd302923e62020c28720a100de01b8d6d0fb221dc0209107053244c2020c5e70d62034201bd099053242aa019c029001600cc01ac03505d100ce014801501d604d40a78132805b00a4075800b00fe08fc0198015005a04d2019c00b006a0ba4014402d829e015a014c00b02fe002c03f802d047e009c00a8029026a001402d91b7256a076c0ae81d6805b002c03f8027000a005402d807926164ad401b8029018e01ec0168eb31062031411981f6805b009c005805b256a00b413b80e31f8500b6005805b256a038c7ea40298292410c076904a804f14a4005c00b01d6007e005850100de002c6ac800502ba07fa005c01f069a002c0138029222e09547bb4029845a073c7b54027869a002c1a98f728017002c07780a100d247ba005c1090015007e07380bb014a001400a804d268a010c00f824f012e05340208f771ab23e04077934d0102386c2de8f3d1f0613a4016875b034617a436d8ce719da045c32082d10df9007e0378f72802b005483880a3002a41c402f801520e2018400f9077053208b483580291e5d007e00a9071003e104c02c801501d641c200fc01520e203ac00a907100be3cbc83982af0105005600f801520d60fd479783f1009a018c0708fa2803f01c4013801f002a41ac70b8e190bee3494797825520e6215401986bb015100ce01385f7002a41ac00f8e191c2e3494797825520e6058442a847b00d204ac3694027803e0054835907703c6475c797401f802a41ac1f88108802b01cc0338069004e0ea423d8e1705023cbc2fb8033002a007a039c02707fa0424033407180e201ca01dc03b03a1009e01386b920ed009e23d815320ee019c21580891e5e009c0cb408980ce042423d83ff02a5019e033907301da01cc0718fa301ba3fb4043c047052901ce79780e11f46036c7f69283009a019e03380731e5e078c1409077010747bc835407380ce01c602d92b501c63e8a033c3ff01ca3cba031c03b1c2e38640be807303990186075907280b341cc02c807f05d214a401a906b205a0a6483b823f02aa419a02cd0731e5e0abc116906b20ee023c026404581de03a40ac40418092221200cc019019a010200cc01904061a5c20a40418032024c2fc8203082a1b4c2e783cd017242c4986814b026201c414b80070b1a0454041403f819a043a010c0a502e900762ec8086802f0c9432f8f8a801b007410192d7002e00342d4805b26550076051806904062044197801d002e028c02580ac803b080c2fb8044802f028c0348109002e05c40b788890c7e4b74031803f085e007200bc109040610bc006842100d2005c010932b07e2071c0b940218212080c217800d014601a4408804125be513200bc109001a080cacd81c7009e05ec1fe81c4801b080c033800d2656181402280210146036403481db002e178c05040178406019c006932b0c0a0114210806907e2016499f88aa801b080c03480a300ce18140228811002e018c31f8889084200340d6933f11560ffc010804b29d1005e96f80ac801b018c33885a7014601a44088061002e003401e80ae80c3080c031863f1112028c03488110c0a0114033842125be0164201804e80b303e425b82290b6901160ad90c90562173c031402180420102003c089007a029c00380b522de0a5405892832a1e03540a3803f08de26c49cb847711060114056804b2b3a247c02c8d5b1c3205140728dda80b30464128809503be57b49e24045800e00f414a80a72a1e02d42378477110604641289283017a173c3cb839f0096043418e8044800f11dc07b8455084201a4053803d01b23644030838902d20464055925d0836016400680fb0216173c3cb9291000e055c06081b5073e4a3c31c92bf11fe4684022410b80d203dc22a803d014e03642108d9102d20464055841b24ba003402c80ad0096001c3bd80a7007a0c0ca8a8d5a800f0574948800700920daa07dc3090bee1cfc0248007015902ae1c4806104e246c405540f78842029c01e80d900c6054401f80f708ee364207bc1190e56245404a80f7009d02ae1c480a70156483432f8e6d122903c606c80bd07fa056205ec0a7007a02d4008916f2a1e035406b8147241a11bcace823b017a4e5c04a88832bda077c98640658262059c1e295a52c82407c089804480bb020c032839b027a0174436830f0bca0c6c147867b0275019608880e300c9015602a81b280a308fc05392ab29fa0e2434b805081ab00f405a81432a1d033e4e080ac813353bc1d08c65068a0df40918313185101060318d7d008102360789543247200ec020402b805613bc2628057029a132c0928aa3019e05b41e3808d1a6e3d549fd804e811b00d42e385292a86005c020804f042e) (q (ReplayFast.packedGroup 5 0x542c5c5400f942e33540bb8cd72b7a2a72005d26b078a0f44270800500690026022800a8007033400983c500060024a77813c8013004c00f801908ee00241ff80a503fd00260098009014a007c0188019003a003a004c00929de000a004c0d90b4e02940098159003e006434b8009001f003c056401381b2033401b8021002600fa01bc0d90042140401f4021819a000c01e802129de029c8b780110272002a010c0a7019a000c01b802100a24b240658018806f033405281d6806b01a4042403380d20812018c34f000500b60018b328057057c0a3402980da084a012cd1719de027cae28c5280470adc5d4401f8c46000a004c0030072007c438800912bd007e052824c8033029436a4003814a006434b8003003e1b52001c04b0005007e00180a524c60ff400f4021819a008a001c0190d2e008405380d9014a000c00c8697007a033401f814307121b4c08d802d016a09ec2e788650c56091c1e2840123e21b0c02e4019814e029406c8019004a01a4210866b07464b746c88029019a5512014c68f0d824b542048108804b009423b80cd014a00a40ff402580560064052817501ae0ff405280cd0da600640ba803d023603c41e49641241a019413a839b004a0b840ea402b805600640528021019a1b4c332862a803f2254025801e805700a405283c70bee0f3c28080ce80330064015802d8d1e16b405280cd02ea1b4c30b8d950166047a015c01900520294066802b084209ac0b5802d0d1600c403480a50cc60ebc1d14031801a03642108069007a029405c8325009e484c373808d05f207f40d280df000e0152016c0cd021200f406c80a525f205d41fe80fc805700a4066803d016a008e0529510803300a4011802b00da0404069816327360294881803d0032048408a963f034a3bcc0728f928057029434785f702e9008e06c80a5020200b401585ad0b4616ac045806d01a645fc31f873f00920e6c01192170e1500ae069810100da03640828049073618fc32a802a805b034c080806d01b21a2c347810500920e6c31f802b91de008c048402980fe0ffc01480cd001d00a6acd807f078a0cc2009c4db0015003e005804700160fec007802b2222004c06c8159039a00a2015c00f0026009c00583fb002a053c86f80e31f7a05f40a7802b039a0cb401d400f80160fec02d8015005a052400792ff25be412c0718f98801f002c2008015001e01040188345022900c6023800a801f08e4119800b07ea0fec00a802d0292009c01890f7209642fc0358053042212d42779121001e4b9a018c2390466002c1fa8203005a00cc018803501c63eca01ac01500a6038c7f98c111f1a) (ReplayFast.packedGroup 4 0x290409f82b313e100060018a1729b627c41c482512286453c13d88af2b8e27ec03b8807000206ac1a2801113624b648f840158026028c00680191392005452094db13e20e248b4914303d607b40ed8217002e013c3738094802b00344e480b7071a04dc08483a129de4bec00a8a048033003400281410032006c1c4813f16760074645802f18a60d1403b401d801a04fc0128b3a803700345718c0d016e0e3409b8109074253bc97d80151795006609791450282003405f83812636061c442811d001202dc59d809d004a322a002ca3f003200340028c0b29b6345c05b838d026e04241d092fb05d600560918014800b003459c80a30712094409f95d91a2e006c8a195cf000a01bc45581eb1912002c0198079024603d200cccd5090a026c15c82b31672302c064813f1912345c00d812300de1a7c34a86812755004e106801300fa00640bb95ad0045006600c80b7004647940a08baa8037345ca6d83c5181622144f681291911006600d863f056e00645d4401b8212028c083815102ca0ce40ff4019a3ca0b040818b8a8027083403e80c101e60adc5d594db169a0064009836d17162d6c39a832b16fe00345674019800603cc5d58563070a041402485d701821efc3e09145025a481c72191d5016a19e45b38b951b2e109c00d80288027))) (q (ReplayFast.packedGroup 3 0x56f45d14005800603cc05b813f1a22301498e80bf07021efc8a28e43013a0d5c4424001807a004c00080f302be00ac1768007000a2904a6d89f0800f005c66b40058056030407982b3181a00147fc82b90f7e2b8c8a294ef298e2f2a002c10317d900060098001000a04fc1764005957a26e4ad68a9d001a293409788bd01460bb4002800b03ce1464ae580070d4206c2002cabf157a001444281e70abe0d2a002c009073e01dc002400b801a2934005809f000b29f4ae28aa28003004c0028015000256b40088cd7001e005ea6d8be28023001400085472b5a02dc1c681370e22026400280012b5a0ae458940018002) (q (ReplayFast.packedGroup 2 0x4b468887bf02be2e8c06180fe800b000c0008ccf156e00f451c80051a26001c602952b0f9a1f0439a8ce6800f000c000803d14722adc6678005000e012408285d70182344c04d8389005605e405a86790f7e365c12c92bf228a0c5c409831d004e33ea003c0030002344c6678ab7007a28e468882df1b82) (ReplayFast.packedGroup 1 0xa70006000401e8a39156e0014006802d000e344c07980b7027e3444602812f017e451404e94ef1905001e0018a390282)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38198 : (runProg 6 (evenMask 217) (s38198,get4 s38198 0) p38198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h60 h64 h72 h76 h80 h94 h96 h99 h103 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R Z7094 u64 64),(R u1 Z3 1)⟩,⟨Z988,Z5129,Z988,Z988⟩,⟨(R u99 Z1854 99),Z5579,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z6262,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3810,Z7493,(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1149 24),Z5246,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2044,Z5701,Z2044,Z2044⟩,⟨Z2787,Z6542,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z471 12),Z4247,(R Z7758 u64 64),(R u12 Z471 12)⟩,⟨Z1369,Z5362,Z1369,Z1369⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z5860 u60 60) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z2979,(R Z6730 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z712 80),(R Z4659 u106 106),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1567 29),Z5479,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6074,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u96 Z3299 96),(R Z6882 u64 64),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R Z7166 u64 64),(R u1 Z36 1)⟩,⟨Z1004,(R Z5174 u106 106),Z1004,Z1004⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5616,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2670,Z6360,Z2670,Z2670⟩⟩,⟨⟨Z281,Z3853,Z7542,Z281⟩,⟨(R Z1196 u88 88),(R Z5294 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2073,Z5775,Z2073,Z2073⟩,⟨(R u103 Z2832 103),Z6606,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z515 12),Z4335,(R Z7816 u64 64),(R u12 Z515 12)⟩,⟨Z1402,(R Z5402 u106 106),Z1402,Z1402⟩,⟨(R u109 Z2319 109),Z5958,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3041,Z6757,Z3041,Z3041⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4711 u60 60) u124 124),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5502,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R u49 Z2505 49),Z6108,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3333,Z6927,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,Z7250,(R u65 Z69 65)⟩,⟨(R Z1036 u88 88),(R (R Z5191 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1946,Z5642,Z1946,Z1946⟩,⟨Z2736,Z6408,Z2736,Z2736⟩⟩,⟨⟨(R Z326 u39 39),Z3882,Z7614,(R Z326 u39 39)⟩,⟨(R u29 Z1267 29),Z5312,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2158,(R (R Z5804 u60 60) u124 124),Z2158,Z2158⟩,⟨Z2871,Z6640,Z2871,Z2871⟩⟩,⟨⟨(R Z563 u76 76),Z4419,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1441,Z5421,Z1441,Z1441⟩,⟨(R u45 Z2336 45),Z6002,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6810,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z922,Z5079,Z922,Z922⟩,⟨(R (R Z1762 u97 97) u106 106),Z5522,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2526 49),Z6154,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3452,Z6994,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3760,Z7346,(R u99 (R u65 Z127 65) 99)⟩,⟨(R u24 Z1096 24),Z5221,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1976,Z5675,Z1976,Z1976⟩,⟨Z2771,Z6494,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z366 8),Z4175,Z7712,(R u8 Z366 8)⟩,⟨Z1335,Z5335,Z1335,Z1335⟩,⟨(R u99 Z2230 99),(R Z5841 u106 106),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u113 Z2928 113),Z6682,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4575,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1495 93),Z5445,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2395 45),Z6034,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3209 u94 94),(R Z6847 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z958,Z5101,Z958,Z958⟩,⟨Z1834,Z5555,Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z6210,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3496,Z7045,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7120,(R u65 Z19 65)⟩,⟨Z992,(R (R Z5154 u60 60) u124 124),Z992,Z992⟩,⟨Z1858,Z5583,Z1858,Z1858⟩,⟨Z2647,Z6272,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z221 65),Z3817,(R Z7500 u64 64),(R u65 Z221 65)⟩,⟨(R u24 Z1154 24),Z5254,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u8 Z2049 8),(R (R Z5705 u60 60) u124 124),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2810 u39 39),Z6550,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z478,Z4254,Z7797,Z478⟩,⟨Z1381,(R (R Z5379 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u45 Z2298 45),Z5865,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6735,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4667 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u96 (R u93 Z1581 93) 96),(R Z5490 u106 106),(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u80 Z2474 80),Z6082,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u96 Z3306 96),Z6893,(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,Z7181,(R u1 Z41 1)⟩,⟨(R u24 Z1008 24),Z5178,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5622 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2677,Z6372,Z2677,Z2677⟩⟩,⟨⟨Z291,Z3861,Z7546,Z291⟩,⟨Z1200,Z5299,Z1200,Z1200⟩,⟨Z2107,(R (R Z5783 u60 60) u124 124),Z2107,Z2107⟩,⟨Z2841,Z6614,Z2841,Z2841⟩⟩,⟨⟨Z531,Z4355,Z7823,Z531⟩,⟨Z1407,Z5407,Z1407,Z1407⟩,⟨(R u109 Z2323 109),Z5966,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3045,Z6771,Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4722 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R (R Z5506 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2510 113),Z6120,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3368,Z6951,Z3368,Z3368⟩⟩⟩,⟨⟨⟨Z88,Z3721,Z7269,Z88⟩,⟨(R Z1040 u88 88),Z5203,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1962,Z5646,Z1962,Z1962⟩,⟨Z2749,Z6420,Z2749,Z2749⟩⟩,⟨⟨Z343,Z4123,Z7625,Z343⟩,⟨(R u93 Z1292 93),(R Z5320 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2196,(R (R Z5808 u60 60) u124 124),Z2196,Z2196⟩,⟨Z2878,(R Z6652 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z569 12),Z4451,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1468 29),Z5426,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),Z6010,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3176,(R Z6817 u64 64),Z3176,Z3176⟩⟩,⟨⟨Z926,(R (R Z5085 u60 60) u124 124),Z926,Z926⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5527,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u49 Z2530 49),(R Z6168 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3458,Z7013,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7354,Z141⟩,⟨Z1114,(R Z5228 u106 106),Z1114,Z1114⟩,⟨(R u103 (R u99 Z2009 99) 103),(R Z5688 u106 106),(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨Z2775,Z6506,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z408 1),Z4187,Z7725,(R u1 Z408 1)⟩,⟨Z1343,Z5340,Z1343,Z1343⟩,⟨Z2238,(R Z5848 u106 106),Z2238,Z2238⟩,⟨Z2942,Z6696,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4587,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5452,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u109 Z2411 109),Z6046,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3232 u64 64),Z6860,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z967,(R Z5108 u106 106),Z967,Z967⟩,⟨Z1838,(R Z5567 u106 106),Z1838,Z1838⟩,⟨(R u49 Z2577 49),Z6218,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3503,Z7055,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,Z7145,(R u65 Z24 65)⟩,⟨(R u24 Z996 24),Z5159,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1862,Z5588,Z1862,Z1862⟩,⟨(R Z2652 u60 60),Z6280,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3823,(R Z7521 u64 64),(R u65 Z239 65)⟩,⟨Z1160,Z5268,Z1160,Z1160⟩,⟨(R u103 Z2058 103),Z5757,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2820,Z6560,Z2820,Z2820⟩⟩,⟨⟨(R Z506 u76 76),Z4278,(R Z7802 u64 64),(R Z506 u76 76)⟩,⟨Z1390,Z5386,Z1390,Z1390⟩,⟨(R u45 Z2306 45),(R (R Z5869 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,Z6741,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z757 80),Z4687,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1591 93),Z5494,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2480 80),Z6090,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3318,Z6906,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3679,(R Z7226 u64 64),(R u1 Z45 1)⟩,⟨Z1019,Z5183,Z1019,Z1019⟩,⟨Z1931,(R Z5634 u106 106),Z1931,Z1931⟩,⟨(R u49 Z2682 49),Z6382,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3874,Z7559,(R Z295 u72 72)⟩,⟨(R u24 Z1208 24),Z5303,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R (R Z2133 u97 97) u106 106),Z5788,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u24 Z2847 24),Z6624,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z555,Z4374,(R Z7829 u64 64),Z555⟩,⟨Z1411,Z5411,Z1411,Z1411⟩,⟨(R u109 Z2328 109),Z5978,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3049 u124 124),Z6793,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4731,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1735,Z5512,Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6132,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3403,(R Z6958 u64 64),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R Z7282 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),Z5209,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1967,(R (R Z5650 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2756,Z6428,Z2756,Z2756⟩⟩,⟨⟨(R Z347 u72 72),Z4139,Z7692,(R Z347 u72 72)⟩,⟨Z1307,Z5325,Z1307,Z1307⟩,⟨(R Z2215 u35 35),Z5812,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R Z2889 u88 88),Z6660,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u12 Z579 12),Z4466,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1476 29),Z5434,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2364 109),Z6018,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3182 u64 64),Z6833,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z930,Z5089,Z930,Z930⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5544 u106 106),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 Z2550 113),Z6184,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3464,Z7020,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3773,(R Z7376 u64 64),(R u12 Z161 12)⟩,⟨Z1131,Z5233,Z1131,Z1131⟩,⟨(R u103 (R u99 Z2016 99) 103),(R Z5692 u106 106),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2779,Z6514,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z441 65),Z4219,Z7742,(R u65 Z441 65)⟩,⟨Z1353,Z5347,Z1353,Z1353⟩,⟨(R u12 Z2249 12),(R Z5852 u106 106),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2956,Z6713,Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4603,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z5468,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6057,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3242,Z6866,Z3242,Z3242⟩⟩,⟨⟨Z971,(R (R Z5112 u60 60) u124 124),Z971,Z971⟩,⟨(R u99 Z1846 99),(R Z5571 u106 106),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u49 Z2590 49),(R Z6232 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3547,Z7084,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3653,Z7155,(R u65 Z29 65)⟩,⟨(R u24 Z1000 24),Z5163,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1871,Z5612,Z1871,Z1871⟩,⟨Z2661,(R Z6292 u64 64),Z2661,Z2661⟩⟩,⟨⟨(R u8 Z261 8),Z3843,(R Z7530 u64 64),(R u8 Z261 8)⟩,⟨Z1187,Z5279,Z1187,Z1187⟩,⟨(R u103 Z2064 103),(R Z5770 u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2827 103),(R Z6567 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z510 u106 106),Z4314,Z7808,(R Z510 u106 106)⟩,⟨Z1395,(R Z5398 u106 106),Z1395,Z1395⟩,⟨(R u109 Z2315 109),Z5902,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3021 u60 60),(R Z6747 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4702,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u93 Z1595 93),Z5498,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2491 49),(R Z6099 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3326,(R Z6916 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,Z7243,(R u65 Z65 65)⟩,⟨Z1029,(R (R Z5187 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1940,Z5638,Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z6392,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3878,(R Z7587 u64 64),(R Z299 u72 72)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5308,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2152,(R Z5800 u106 106),Z2152,Z2152⟩,⟨(R u24 Z2859 24),Z6632,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4410 u60 60) u124 124),Z7835,(R Z559 u76 76)⟩,⟨(R u12 Z1421 12),(R (R Z5415 u60 60) u124 124),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2332 45),Z5990,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6800,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z907,(R (R Z5070 u60 60) u124 124),Z907,Z907⟩,⟨Z1751,Z5517,Z1751,Z1751⟩,⟨Z2522,Z6146,Z2522,Z2522⟩,⟨Z3434,Z6985,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,Z7312,(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),Z5217,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1972,Z5667,Z1972,Z1972⟩,⟨Z2764,Z6436,Z2764,Z2764⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4163 u106 106),Z7708,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1323,Z5330,Z1323,Z1323⟩,⟨(R u99 Z2223 99),Z5816,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2893,Z6674,Z2893,Z2893⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4507,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1491 93),Z5439,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),(R Z6026 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3205,Z6840,Z3205,Z3205⟩⟩,⟨⟨Z934,Z5097,Z934,Z934⟩,⟨Z1830,Z5550,Z1830,Z1830⟩,⟨(R u113 Z2554 113),Z6202,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3489,(R Z7030 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3797,Z7389,(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5242,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u103 Z2027 103),Z5697,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2783,Z6524,Z2783,Z2783⟩⟩,⟨⟨Z455,Z4235,Z7748,Z455⟩,⟨(R Z1358 u94 94),Z5354,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u12 Z2257 12),Z5856,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2968 u60 60),Z6723,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4615,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,Z5475,Z1553,Z1553⟩,⟨(R Z2456 u64 64),Z6062,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3292,Z6875,Z3292,Z3292⟩⟩,⟨⟨Z983,Z5123,Z983,Z983⟩,⟨(R u99 Z1850 99),Z5575,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2605 113),Z6244,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3575,Z7089,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,Z7099,(R u1 Z6 1)⟩,⟨Z989,Z5133,Z989,Z989⟩,⟨Z1855,Z5580,Z1855,Z1855⟩,⟨(R u113 Z2616 113),Z6264,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,Z7494,(R u1 Z195 1)⟩,⟨(R u24 Z1151 24),Z5249,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u8 Z2045 8),(R (R Z5702 u60 60) u124 124),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2796,Z6544,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z472 12),Z4250,Z7761,(R u12 Z472 12)⟩,⟨Z1370,Z5373,Z1370,Z1370⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5861 u60 60) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z2990,Z6731,Z2990,Z2990⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4662 u60 60) u106 106) u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1568 29),Z5480,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6076,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u96 Z3300 96),(R Z6883 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R Z7172 u64 64),(R u1 Z37 1)⟩,⟨Z1005,(R (R (R Z5175 u60 60) u106 106) u124 124),Z1005,Z1005⟩,⟨(R u109 Z1905 109),(R Z5618 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2673,Z6362,Z2673,Z2673⟩⟩,⟨⟨Z282,Z3854,Z7543,Z282⟩,⟨(R Z1197 u88 88),(R (R (R Z5295 u60 60) u106 106) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2082 u72 72),(R (R Z5776 u60 60) u124 124),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u103 Z2833 103),Z6608,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4343 u106 106),Z7818,(R u12 Z518 12)⟩,⟨Z1403,Z5403,Z1403,Z1403⟩,⟨(R u109 Z2320 109),Z5960,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3042,Z6759,Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4714,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5503 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z6114,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R Z6931 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R Z7256 u64 64),(R u65 Z70 65)⟩,⟨(R Z1037 u88 88),Z5192,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1948,Z5643,Z1948,Z1948⟩,⟨Z2742,Z6410,Z2742,Z2742⟩⟩,⟨⟨Z340,Z3883,(R Z7617 u64 64),Z340⟩,⟨(R u93 Z1281 93),Z5313,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,Z5805,Z2159,Z2159⟩,⟨Z2872,Z6644,Z2872,Z2872⟩⟩,⟨⟨Z564,Z4434,Z564,Z564⟩,⟨(R u96 Z1444 96),Z5422,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u45 Z2337 45),Z6004,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6811,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z923,(R Z5081 u106 106),Z923,Z923⟩,⟨(R (R Z1763 u97 97) u106 106),Z5523,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u49 Z2527 49),Z6156,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3454,(R Z7000 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7348,(R u65 Z128 65)⟩,⟨(R u24 Z1107 24),Z5222,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5676,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2772,Z6496,Z2772,Z2772⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4178 u60 60) u124 124),(R Z7717 u64 64),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1337,(R (R Z5337 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u99 Z2232 99),(R Z5842 u106 106),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u113 Z2933 113),Z6684,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4578 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R Z5447 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2398 45),Z6036,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3211,Z6856,Z3211,Z3211⟩⟩,⟨⟨Z959,Z5102,Z959,Z959⟩,⟨Z1835,(R (R Z5556 u60 60) u124 124),Z1835,Z1835⟩,⟨Z2574,Z6212,Z2574,Z2574⟩,⟨Z3498,Z7046,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7121,(R u65 Z20 65)⟩,⟨Z993,Z5155,Z993,Z993⟩,⟨Z1859,(R (R Z5584 u60 60) u124 124),Z1859,Z1859⟩,⟨(R Z2649 u60 60),Z6274,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3818,Z7514,(R u65 Z226 65)⟩,⟨(R u24 Z1155 24),(R (R Z5255 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u8 Z2050 8),(R (R Z5706 u60 60) u124 124),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u103 Z2816 103),Z6552,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z484,Z4258,Z7798,Z484⟩,⟨Z1383,Z5380,Z1383,Z1383⟩,⟨(R u45 Z2300 45),(R (R Z5866 u60 60) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6737,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4671 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R (R Z5491 u60 60) u106 106) u124 124),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u80 Z2476 80),Z6084,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u96 Z3310 96),Z6894,(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3674,Z7183,(R u1 Z42 1)⟩,⟨Z1009,Z5179,Z1009,Z1009⟩,⟨Z1924,Z5623,Z1924,Z1924⟩,⟨(R Z2678 u124 124),Z6376,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z292,Z3866,(R Z7551 u64 64),Z292⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5300 u60 60) u124 124),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u109 Z2121 109),Z5785,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,Z6616,Z2843,Z2843⟩⟩,⟨⟨Z550,(R (R Z4358 u60 60) u124 124),Z7824,Z550⟩,⟨Z1408,Z5408,Z1408,Z1408⟩,⟨(R u109 Z2324 109),Z5968,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3046 u124 124),Z6772,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4723 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,(R (R Z5507 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2511 113),Z6126,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,Z6953,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,(R Z7271 u64 64),(R u1 Z90 1)⟩,⟨(R Z1041 u88 88),Z5204,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1963,(R (R Z5647 u60 60) u124 124),Z1963,Z1963⟩,⟨Z2750,Z6422,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z344 103),Z4130,(R Z7629 u64 64),(R u103 Z344 103)⟩,⟨(R u93 Z1293 93),Z5321,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,Z5809,Z2199,Z2199⟩,⟨Z2880,Z6654,Z2880,Z2880⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4458 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1471 29),Z5427,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2358 109),Z6012,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),Z6829,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z927,Z5086,Z927,Z927⟩,⟨(R u99 Z1799 99),(R (R Z5529 u60 60) u124 124),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2531 49),Z6172,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3460,(R Z7015 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3767,(R Z7361 u64 64),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1120,Z5229,Z1120,Z1120⟩,⟨(R u103 (R u99 Z2010 99) 103),(R Z5689 u106 106),(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2776,Z6508,Z2776,Z2776⟩⟩,⟨⟨Z429,Z4198,(R Z7726 u64 64),Z429⟩,⟨Z1347,Z5342,Z1347,Z1347⟩,⟨Z2242,(R Z5849 u106 106),Z2242,Z2242⟩,⟨Z2946,(R Z6700 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4593 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),Z5453,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6048,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3233 u64 64),(R Z6862 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z968,Z5109,Z968,Z968⟩,⟨(R Z1840 u35 35),(R Z5568 u106 106),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u49 Z2579 49),Z6224,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3506,Z7057,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,Z7146,(R u65 Z25 65)⟩,⟨Z997,Z5160,Z997,Z997⟩,⟨Z1863,Z5593,Z1863,Z1863⟩,⟨(R Z2653 u60 60),Z6284,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z244,Z3824,Z7523,Z244⟩,⟨Z1167,Z5272,Z1167,Z1167⟩,⟨(R u103 Z2059 103),(R (R Z5758 u60 60) u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2821 103),Z6562,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4297,Z7803,(R (R Z507 u76 76) u106 106)⟩,⟨Z1391,(R (R Z5387 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u45 Z2312 45),(R (R Z5870 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3011,Z6742,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z758 80),Z4691,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1592 93),Z5495,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2481 80),Z6092,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3319,Z6909,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,Z7238,(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5184 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1935,(R (R (R Z5635 u60 60) u106 106) u124 124),Z1935,Z1935⟩,⟨(R u49 Z2693 49),Z6384,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3875,(R Z7563 u64 64),(R Z296 u72 72)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R Z5304 u60 60) u124 124),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2144,(R Z5796 u106 106),Z2144,Z2144⟩,⟨(R u24 Z2850 24),(R Z6626 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z556,Z4386,(R Z7831 u64 64),Z556⟩,⟨Z1412,(R (R Z5412 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2329,Z5980,Z2329,Z2329⟩,⟨(R Z3050 u124 124),Z6795,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z883,Z5064,Z883,Z883⟩,⟨Z1736,(R Z5514 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2517 113),Z6138,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3412,(R Z6970 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,Z7285,(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z5213,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1968,(R (R Z5651 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2757,Z6430,Z2757,Z2757⟩⟩,⟨⟨(R u8 Z354 8),Z4143,Z7705,(R u8 Z354 8)⟩,⟨Z1311,Z5326,Z1311,Z1311⟩,⟨(R u99 Z2217 99),Z5813,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z2890 u88 88),Z6664,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u12 Z580 12),Z4477,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1483 29),(R Z5436 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2365 109),Z6020,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3183,Z6834,Z3183,Z3183⟩⟩,⟨⟨Z931,Z5093,Z931,Z931⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5546,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2551 113),Z6190,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3465,(R Z7021 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z177,Z3774,(R Z7382 u64 64),Z177⟩,⟨Z1140,Z5234,Z1140,Z1140⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5693,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2780,Z6516,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z446 65),(R Z4227 u106 106),Z7743,(R u65 Z446 65)⟩,⟨(R Z1354 u94 94),Z5348,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u12 Z2251 12),Z5853,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2964,Z6714,Z2964,Z2964⟩⟩,⟨⟨Z671,Z4607,Z671,Z671⟩,⟨(R u29 Z1509 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6058,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3260,(R Z6868 u64 64),Z3260,Z3260⟩⟩,⟨⟨Z979,Z5113,Z979,Z979⟩,⟨(R u99 Z1847 99),Z5572,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u113 Z2602 113),Z6238,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3566,Z7085,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3654,Z7156,(R u65 Z31 65)⟩,⟨(R u24 Z1001 24),Z5164,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u45 Z1879 45),Z5613,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2664,Z6350,Z2664,Z2664⟩⟩,⟨⟨(R u8 Z262 8),Z3847,Z7539,(R u8 Z262 8)⟩,⟨Z1190,Z5281,Z1190,Z1190⟩,⟨Z2067,(R (R (R Z5771 u60 60) u106 106) u124 124),Z2067,Z2067⟩,⟨(R u103 Z2829 103),(R Z6568 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4319,Z7810,(R (R Z511 u76 76) u106 106)⟩,⟨Z1396,(R Z5399 u106 106),Z1396,Z1396⟩,⟨(R u109 Z2316 109),Z5922,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3023 u60 60),Z6748,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z807 80),Z4703,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5499,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u49 Z2492 49),(R Z6100 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3327,Z6921,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,Z7245,(R u65 Z66 65)⟩,⟨Z1030,Z5188,Z1030,Z1030⟩,⟨Z1941,Z5639,Z1941,Z1941⟩,⟨(R u113 Z2720 113),(R Z6398 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3879,(R Z7596 u64 64),Z300⟩,⟨(R (R u24 Z1223 24) u32 32),Z5309,(R (R u24 Z1223 24) u32 32),(R (R u24 Z1223 24) u32 32)⟩,⟨Z2153,(R Z5801 u106 106),Z2153,Z2153⟩,⟨Z2867,Z6634,Z2867,Z2867⟩⟩,⟨⟨(R Z560 u76 76),Z4414,Z7844,(R Z560 u76 76)⟩,⟨(R u12 Z1427 12),(R (R Z5416 u60 60) u124 124),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2333 45),Z5992,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6801,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z908,Z5073,Z908,Z908⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z5518 u60 60) u124 124),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u49 Z2523 49),Z6148,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3437,Z6987,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3756,(R Z7331 u64 64),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u93 Z1088 93),Z5218,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1973,(R (R Z5669 u60 60) u124 124),Z1973,Z1973⟩,⟨Z2768,Z6440,Z2768,Z2768⟩⟩,⟨⟨(R u8 Z360 8),Z4167,Z7709,(R u8 Z360 8)⟩,⟨Z1327,Z5331,Z1327,Z1327⟩,⟨(R u99 Z2224 99),(R Z5838 u106 106),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u49 Z2895 49),Z6676,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4510,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2385 45),(R Z6028 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3206 u94 94),Z6841,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z936,Z5098,Z936,Z936⟩,⟨Z1831,(R Z5552 u106 106),Z1831,Z1831⟩,⟨(R u113 Z2555 113),Z6204,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3491,(R Z7033 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3799,Z7390,(R Z190 u72 72)⟩,⟨(R Z1146 u94 94),Z5243,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2030,Z5698,Z2030,Z2030⟩,⟨Z2784,Z6528,Z2784,Z2784⟩⟩,⟨⟨Z459,Z4239,Z7749,Z459⟩,⟨(R Z1359 u94 94),Z5358,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u12 Z2260 12),(R (R Z5857 u60 60) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2969 u60 60),Z6724,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4619,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1564 29),Z5476,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2457 u16 16),Z6064,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3293,Z6876,Z3293,Z3293⟩⟩,⟨⟨Z984,(R (R Z5124 u60 60) u124 124),Z984,Z984⟩,⟨(R u99 Z1851 99),Z5576,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2612 113),Z6252,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3578,Z7091,Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3595,Z7100,(R u1 Z11 1)⟩,⟨(R u24 Z990 24),(R (R Z5135 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1856,(R (R Z5581 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6268,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3813,Z7495,(R u1 Z201 1)⟩,⟨(R u24 Z1152 24),(R Z5251 u106 106),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u8 Z2046 8),Z5703,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2802,Z6546,Z2802,Z2802⟩⟩,⟨⟨(R u12 Z475 12),Z4251,(R Z7762 u64 64),(R u12 Z475 12)⟩,⟨Z1376,(R Z5375 u106 106),Z1376,Z1376⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z5863 u60 60) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R (R Z2993 u106 106) u124 124),Z6732,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z724,(R (R (R Z4663 u60 60) u106 106) u124 124),Z724,Z724⟩,⟨(R u29 Z1569 29),(R Z5488 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2468 80),Z6078,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3304,Z6887,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,Z7177,(R u1 Z38 1)⟩,⟨(R u24 Z1006 24),(R Z5176 u106 106),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 Z1906 109),Z5620,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2675 u124 124),Z6364,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z283,Z3855,Z7544,Z283⟩,⟨(R Z1198 u88 88),(R Z5296 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,(R (R Z5780 u60 60) u124 124),Z2083,Z2083⟩,⟨Z2835,Z6610,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z519 12),Z4353,Z7819,(R u12 Z519 12)⟩,⟨Z1404,Z5404,Z1404,Z1404⟩,⟨(R u109 Z2321 109),Z5962,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3043,(R Z6763 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4715,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5504,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6116,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3341,Z6946,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,Z7265,(R u65 Z71 65)⟩,⟨(R Z1038 u88 88),Z5194,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1949,(R (R Z5644 u60 60) u124 124),Z1949,Z1949⟩,⟨Z2743,Z6412,Z2743,Z2743⟩⟩,⟨⟨(R u103 Z341 103),Z3884,Z7618,(R u103 Z341 103)⟩,⟨(R u93 Z1286 93),Z5314,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2189,Z5806,Z2189,Z2189⟩,⟨Z2874,Z6648,Z2874,Z2874⟩⟩,⟨⟨(R u12 Z567 12),(R Z4442 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u96 Z1450 96),(R Z5424 u106 106),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u45 Z2338 45),Z6006,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6812,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z924,Z5082,Z924,Z924⟩,⟨(R u103 (R u99 Z1796 99) 103),(R Z5525 u106 106),(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u49 Z2528 49),Z6160,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3455,Z7009,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3762,Z7350,(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 Z1108 24),Z5225,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2006 103),(R (R Z5677 u60 60) u124 124),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2773,Z6502,Z2773,Z2773⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4179 u60 60) u124 124),(R Z7722 u64 64),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1341,Z5338,Z1341,Z1341⟩,⟨(R u99 Z2233 99),(R (R (R Z5844 u60 60) u106 106) u124 124),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u113 Z2934 113),(R Z6688 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4579 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),Z5449,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z6038,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3228,Z6857,Z3228,Z3228⟩⟩,⟨⟨Z960,Z5103,Z960,Z960⟩,⟨Z1836,Z5557,Z1836,Z1836⟩,⟨Z2575,Z6214,Z2575,Z2575⟩,⟨Z3500,(R Z7052 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z7127 u64 64),(R u65 Z21 65)⟩,⟨(R u24 Z994 24),Z5156,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1860,(R (R Z5585 u60 60) u124 124),Z1860,Z1860⟩,⟨(R Z2650 u60 60),Z6276,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3820,Z7516,(R u65 Z232 65)⟩,⟨(R u24 Z1156 24),Z5256,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R Z2051 u39 39),Z5707,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2817,Z6554,Z2817,Z2817⟩⟩,⟨⟨Z491,Z4262,Z7799,Z491⟩,⟨Z1388,Z5381,Z1388,Z1388⟩,⟨(R u45 Z2302 45),(R (R Z5867 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2997 u106 106),Z6738,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z748 u16 16),Z4679,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),(R Z5492 u106 106),(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨Z2478,Z6086,Z2478,Z2478⟩,⟨(R Z3311 u124 124),(R Z6900 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R Z7187 u64 64),(R u1 Z43 1)⟩,⟨Z1017,(R (R Z5180 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1925,(R Z5632 u106 106),Z1925,Z1925⟩,⟨(R Z2679 u124 124),Z6378,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z293,Z3868,Z7552,Z293⟩,⟨(R u24 Z1205 24),Z5301,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2122 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2844 24),Z6620,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z551,Z4367,Z7825,Z551⟩,⟨Z1409,(R (R Z5409 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u109 Z2325 109),Z5974,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3047 u124 124),Z6774,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4727 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1725,Z5508,Z1725,Z1725⟩,⟨(R u113 Z2512 113),Z6128,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3395,Z6955,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R Z7277 u64 64),(R u1 Z91 1)⟩,⟨Z1042,(R (R Z5205 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1964,Z5648,Z1964,Z1964⟩,⟨Z2754,Z6424,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z345 103),Z4134,Z7689,(R u103 Z345 103)⟩,⟨(R u93 Z1299 93),Z5322,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2211 u35 35),Z5810,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z2883,Z6656,Z2883,Z2883⟩⟩,⟨⟨(R u12 Z574 12),Z4462,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1472 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2359 109),Z6014,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3180 u64 64),Z6831,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z928,Z5087,Z928,Z928⟩,⟨(R u99 Z1800 99),Z5530,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2532 49),Z6180,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3462,Z7017,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3769,Z7370,(R u12 (R u8 Z158 8) 12)⟩,⟨Z1127,Z5230,Z1127,Z1127⟩,⟨(R u103 Z2013 103),(R (R (R Z5690 u60 60) u106 106) u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2777,Z6510,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),Z4215,(R Z7729 u64 64),(R u65 Z434 65)⟩,⟨Z1348,(R Z5345 u106 106),Z1348,Z1348⟩,⟨Z2243,(R (R (R Z5850 u60 60) u106 106) u124 124),Z2243,Z2243⟩,⟨Z2952,(R Z6708 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4595 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),Z5464,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2420 109),Z6050,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3234 u64 64),Z6863,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z969,Z5110,Z969,Z969⟩,⟨(R Z1843 u35 35),(R (R (R Z5569 u60 60) u106 106) u124 124),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u49 Z2586 49),Z6226,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3531,(R Z7067 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R Z7151 u64 64),(R u65 Z26 65)⟩,⟨Z998,Z5161,Z998,Z998⟩,⟨Z1864,Z5596,Z1864,Z1864⟩,⟨(R Z2654 u60 60),Z6288,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z247,Z3825,Z7524,Z247⟩,⟨Z1174,(R (R Z5274 u60 60) u124 124),Z1174,Z1174⟩,⟨(R u103 Z2061 103),Z5759,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2822,Z6564,Z2822,Z2822⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4302 u60 60) u124 124),Z7804,(R (R Z508 u76 76) u106 106)⟩,⟨Z1393,Z5388,Z1393,Z1393⟩,⟨(R u109 Z2313 109),Z5871,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3016,Z6743,Z3016,Z3016⟩⟩,⟨⟨Z767,(R (R Z4698 u60 60) u124 124),Z767,Z767⟩,⟨(R u93 Z1593 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2482,Z6094,Z2482,Z2482⟩,⟨Z3320,Z6910,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,Z7240,(R u65 Z63 65)⟩,⟨Z1024,Z5185,Z1024,Z1024⟩,⟨Z1936,(R Z5636 u106 106),Z1936,Z1936⟩,⟨Z2705,Z6386,Z2705,Z2705⟩⟩,⟨⟨(R Z297 u72 72),Z3876,Z7580,(R Z297 u72 72)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5305,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2150,(R Z5798 u106 106),Z2150,Z2150⟩,⟨(R u24 Z2853 24),(R Z6628 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z557,Z4399,(R Z7832 u64 64),Z557⟩,⟨Z1413,Z5413,Z1413,Z1413⟩,⟨(R u45 Z2330 45),Z5986,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3051,Z6798,Z3051,Z3051⟩⟩,⟨⟨Z904,Z5068,Z904,Z904⟩,⟨Z1737,Z5515,Z1737,Z1737⟩,⟨(R u113 Z2519 113),Z6140,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3432,Z6982,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3738,(R Z7289 u64 64),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R Z5215 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1969,Z5652,Z1969,Z1969⟩,⟨Z2762,Z6432,Z2762,Z2762⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4151,Z7706,(R u24 (R u8 Z356 8) 24)⟩,⟨Z1321,Z5327,Z1321,Z1321⟩,⟨Z2218,(R (R Z5814 u60 60) u124 124),Z2218,Z2218⟩,⟨(R Z2891 u88 88),Z6668,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u12 Z581 12),Z4478,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1489 93),Z5437,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2381 u106 106),Z6022,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3195,Z6837,Z3195,Z3195⟩⟩,⟨⟨Z932,(R Z5095 u106 106),Z932,Z932⟩,⟨Z1818,Z5547,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6192,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3467,(R Z7026 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z183,Z3793,Z7383,Z183⟩,⟨(R (R Z1142 u88 88) u94 94),Z5235,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5694,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2781,Z6518,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z447 65),Z4231,Z7745,(R u65 Z447 65)⟩,⟨(R Z1355 u94 94),(R (R Z5349 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2253,(R (R Z5854 u60 60) u124 124),Z2253,Z2253⟩,⟨Z2965,Z6715,Z2965,Z2965⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4611 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1510 29),Z5471,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2424 109),Z6059,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3261,Z6869,Z3261,Z3261⟩⟩,⟨⟨Z980,Z5114,Z980,Z980⟩,⟨(R u99 Z1848 99),Z5573,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u113 Z2603 113),Z6240,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3572,Z7087,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3656,(R Z7157 u64 64),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1002 24),(R Z5172 u106 106),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u45 Z1880 45),(R (R Z5614 u60 60) u124 124),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2666,Z6352,Z2666,Z2666⟩⟩,⟨⟨(R u8 Z263 8),Z3848,Z7540,(R u8 Z263 8)⟩,⟨Z1193,(R (R Z5282 u60 60) u124 124),Z1193,Z1193⟩,⟨Z2068,(R Z5772 u106 106),Z2068,Z2068⟩,⟨(R u103 Z2830 103),Z6602,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z512,Z4331,(R Z7811 u64 64),Z512⟩,⟨Z1400,(R (R (R Z5400 u60 60) u106 106) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2317 109),Z5954,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3037,Z6753,Z3037,Z3037⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z4706,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u96 (R u80 Z1642 80) 96),(R (R Z5500 u60 60) u124 124),(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u49 Z2496 49),Z6102,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3328,Z6924,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R Z7247 u64 64),(R u65 Z67 65)⟩,⟨Z1031,Z5189,Z1031,Z1031⟩,⟨Z1943,(R (R Z5640 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2731,(R Z6400 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u8 Z302 8),Z3880,Z7605,(R u8 Z302 8)⟩,⟨Z1254,(R (R Z5310 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2156,Z5802,Z2156,Z2156⟩,⟨Z2868,Z6636,Z2868,Z2868⟩⟩,⟨⟨(R Z561 u76 76),Z4415,Z7846,(R Z561 u76 76)⟩,⟨(R (R Z1435 u32 32) u60 60),Z5417,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u45 Z2334 45),Z5998,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6805 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z920,Z5075,Z920,Z920⟩,⟨(R (R Z1760 u97 97) u106 106),Z5519,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u49 Z2524 49),Z6150,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3439,(R Z6991 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,Z7343,(R u65 Z125 65)⟩,⟨Z1091,(R (R Z5219 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1974,(R Z5673 u106 106),Z1974,Z1974⟩,⟨Z2769,Z6444,Z2769,Z2769⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4171,Z7710,(R u24 (R u8 Z363 8) 24)⟩,⟨Z1328,(R Z5333 u106 106),Z1328,Z1328⟩,⟨Z2225,(R Z5839 u106 106),Z2225,Z2225⟩,⟨(R u113 Z2921 113),Z6678,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4555,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1493 93),Z5441,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),Z6030,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3207 u94 94),Z6842,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z941,(R (R Z5099 u60 60) u124 124),Z941,Z941⟩,⟨Z1832,Z5553,Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z6206,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3493,Z7039,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3800,(R Z7394 u64 64),(R Z191 u76 76)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5244 u60 60) u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2041,(R (R Z5699 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2785,Z6538,Z2785,Z2785⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4241 u60 60) u124 124),(R Z7753 u64 64),(R u12 Z460 12)⟩,⟨Z1360,(R (R Z5360 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2273,Z5858,Z2273,Z2273⟩,⟨(R Z2970 u60 60),Z6726,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4651 u106 106),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1565 29),Z5477,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6070,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u96 Z3294 96),(R Z6877 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z985,Z5125,Z985,Z985⟩,⟨(R u99 Z1852 99),Z5577,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6254,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3585,Z7092,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3602,(R Z7106 u64 64),(R u1 Z18 1)⟩,⟨Z991,Z5136,Z991,Z991⟩,⟨Z1857,Z5582,Z1857,Z1857⟩,⟨Z2628,Z6270,Z2628,Z2628⟩⟩,⟨⟨Z218,Z3816,Z7496,Z218⟩,⟨(R u24 Z1153 24),Z5253,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u8 Z2048 8),Z5704,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2805,Z6548,Z2805,Z2805⟩⟩,⟨⟨Z476,Z4253,(R Z7765 u64 64),Z476⟩,⟨Z1380,Z5378,Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z5864,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2994 u124 124),Z6734,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4666 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u96 (R u93 Z1580 93) 96),(R Z5489 u106 106),(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2472,Z6080,Z2472,Z2472⟩,⟨(R u96 Z3305 96),Z6890,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,Z7180,(R u1 Z39 1)⟩,⟨(R u24 Z1007 24),(R Z5177 u106 106),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5621,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2676 u124 124),Z6370,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z290,Z3857,(R Z7545 u64 64),Z290⟩,⟨(R Z1199 u88 88),(R Z5297 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2084 45),Z5782,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,Z6612,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z522 12),Z4354,(R Z7822 u64 64),(R u12 Z522 12)⟩,⟨Z1406,(R (R Z5405 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2322 109),Z5964,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3044,Z6768,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4719,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5505,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6118,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3361,Z6949,Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z87,Z3719,Z7267,Z87⟩,⟨Z1039,Z5199,Z1039,Z1039⟩,⟨Z1956,Z5645,Z1956,Z1956⟩,⟨Z2748,Z6418,Z2748,Z2748⟩⟩,⟨⟨(R u103 Z342 103),Z3885,(R Z7622 u64 64),(R u103 Z342 103)⟩,⟨(R u93 Z1287 93),Z5318,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2193,Z5807,Z2193,Z2193⟩,⟨Z2877,(R Z6651 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u12 Z568 12),Z4450,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5425,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u45 Z2339 45),Z6008,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,Z6813,Z3158,Z3158⟩⟩,⟨⟨Z925,Z5083,Z925,Z925⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5526,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u49 Z2529 49),Z6164,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3456,Z7011,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3763,(R Z7352 u64 64),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u24 Z1111 24),Z5226,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5678,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2774,Z6504,Z2774,Z2774⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4183,Z7724,(R (R u8 Z375 8) u16 16)⟩,⟨Z1342,Z5339,Z1342,Z1342⟩,⟨(R u99 Z2235 99),(R (R (R Z5847 u60 60) u106 106) u124 124),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u113 Z2939 113),Z6692,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4583,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1498 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6040,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3229,Z6858,Z3229,Z3229⟩⟩,⟨⟨Z962,Z5106,Z962,Z962⟩,⟨Z1837,(R Z5566 u106 106),Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6216,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3501,Z7054,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z7136 u64 64),(R u65 Z22 65)⟩,⟨(R u24 Z995 24),(R Z5158 u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1861,Z5586,Z1861,Z1861⟩,⟨Z2651,Z6278,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z233 65),Z3821,Z7517,(R u65 Z233 65)⟩,⟨(R u24 Z1158 24),Z5257,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u103 Z2057 103),(R Z5754 u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2819 103),Z6556,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z502,Z4277,Z7800,Z502⟩,⟨Z1389,(R Z5383 u106 106),Z1389,Z1389⟩,⟨(R u45 Z2303 45),Z5868,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6740,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4683 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1590 93),(R Z5493 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2479 80),Z6088,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3317,Z6901,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,Z7207,(R u1 Z44 1)⟩,⟨Z1018,Z5182,Z1018,Z1018⟩,⟨Z1930,(R Z5633 u106 106),Z1930,Z1930⟩,⟨(R Z2680 u124 124),Z6380,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z294 u72 72),Z3873,(R Z7556 u64 64),(R Z294 u72 72)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5302,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u109 Z2128 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2846,Z6622,Z2846,Z2846⟩⟩,⟨⟨Z554,Z4370,(R Z7826 u64 64),Z554⟩,⟨Z1410,Z5410,Z1410,Z1410⟩,⟨(R u109 Z2326 109),Z5976,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3048 u124 124),(R Z6778 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4730,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1733,Z5509,Z1733,Z1733⟩,⟨(R u113 Z2514 113),Z6130,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3401,Z6956,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3733,Z7278,(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z5207,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1966,Z5649,Z1966,Z1966⟩,⟨Z2755,Z6426,Z2755,Z2755⟩⟩,⟨⟨(R u103 Z346 103),Z4135,Z7690,(R u103 Z346 103)⟩,⟨Z1304,(R (R Z5324 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2212,(R (R Z5811 u60 60) u124 124),Z2212,Z2212⟩,⟨(R Z2888 u88 88),Z6658,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z575 12),Z4463,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1473 29),Z5429,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),Z6016,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3181 u64 64),Z6832,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z929,Z5088,Z929,Z929⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5542,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2549 113),Z6182,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3463,Z7019,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3771,Z7372,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1128,(R (R Z5232 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u103 (R u99 Z2015 99) 103),(R Z5691 u106 106),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2778,Z6512,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z4218,Z7741,(R u65 Z440 65)⟩,⟨Z1349,Z5346,Z1349,Z1349⟩,⟨(R u12 Z2246 12),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2953,(R Z6712 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4601,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1507 29),(R Z5466 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),Z6052,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3235 u64 64),Z6864,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z970,Z5111,Z970,Z970⟩,⟨(R u99 Z1845 99),(R Z5570 u106 106),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u49 Z2588 49),(R Z6230 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3540,Z7082,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,Z7152,(R u65 Z28 65)⟩,⟨Z999,(R (R Z5162 u60 60) u124 124),Z999,Z999⟩,⟨Z1870,Z5597,Z1870,Z1870⟩,⟨Z2660,(R Z6290 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u8 Z249 8),Z3830,Z7525,(R u8 Z249 8)⟩,⟨Z1186,(R Z5278 u106 106),Z1186,Z1186⟩,⟨(R u103 Z2062 103),Z5760,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2823 103),(R Z6565 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4310,(R Z7807 u64 64),(R (R Z509 u76 76) u106 106)⟩,⟨Z1394,(R Z5397 u106 106),Z1394,Z1394⟩,⟨(R u109 Z2314 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,Z6744,Z3018,Z3018⟩⟩,⟨⟨Z776,(R (R Z4699 u60 60) u124 124),Z776,Z776⟩,⟨(R u93 Z1594 93),Z5497,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2490 49),(R Z6098 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3325,Z6912,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3703,Z7241,(R u65 Z64 65)⟩,⟨Z1025,Z5186,Z1025,Z1025⟩,⟨Z1937,(R Z5637 u106 106),Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z6388,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z298,Z3877,Z7582,Z298⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z5307 u60 60) u124 124),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2151,(R (R (R Z5799 u60 60) u106 106) u124 124),Z2151,Z2151⟩,⟨(R u24 Z2856 24),Z6630,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z558,Z4402,Z7833,Z558⟩,⟨(R u12 Z1416 12),Z5414,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2331 45),Z5988,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,Z6799,Z3105,Z3105⟩⟩,⟨⟨Z906,Z5069,Z906,Z906⟩,⟨Z1750,Z5516,Z1750,Z1750⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6144,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3433,Z6984,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R Z7291 u64 64),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),Z5216,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1971,Z5666,Z1971,Z1971⟩,⟨Z2763,Z6434,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z357 8),Z4155,Z7707,(R u8 Z357 8)⟩,⟨Z1322,Z5328,Z1322,Z1322⟩,⟨(R u99 Z2220 99),(R (R Z5815 u60 60) u124 124),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R Z2892 u88 88),(R Z6672 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u12 Z585 12),Z4494,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1490 93),Z5438,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6024,Z2382,Z2382⟩,⟨Z3198,(R Z6838 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z933,Z5096,Z933,Z933⟩,⟨Z1829,(R (R Z5548 u60 60) u124 124),Z1829,Z1829⟩,⟨(R u113 Z2553 113),Z6194,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3488,Z7029,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3794,(R Z7387 u64 64),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5238,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R (R Z5695 u60 60) u124 124),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2782,Z6520,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z452 65),Z4234,(R Z7747 u64 64),(R u65 Z452 65)⟩,⟨(R Z1356 u94 94),Z5353,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u12 Z2255 12),Z5855,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2967 u60 60),Z6720,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4614,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1526 u32 32),(R Z5474 u106 106),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2435,Z6060,Z2435,Z2435⟩,⟨Z3263,(R Z6873 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z981,Z5122,Z981,Z981⟩,⟨(R u99 Z1849 99),(R (R Z5574 u60 60) u124 124),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6242,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3574,Z7088,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3660,Z7165,Z35⟩,⟨Z1003,(R Z5173 u106 106),Z1003,Z1003⟩,⟨(R Z1894 u39 39),Z5615,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2667,Z6358,Z2667,Z2667⟩⟩,⟨⟨Z267,Z3850,Z7541,Z267⟩,⟨(R Z1195 u88 88),Z5283,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2070,(R Z5773 u106 106),Z2070,Z2070⟩,⟨Z2831,Z6604,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z513 12),Z4334,(R Z7814 u64 64),(R u12 Z513 12)⟩,⟨Z1401,(R Z5401 u106 106),Z1401,Z1401⟩,⟨(R u109 Z2318 109),Z5956,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3038,Z6756,Z3038,Z3038⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z4707,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨(R u96 (R u80 Z1651 80) 96),Z5501,(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R u49 Z2499 49),Z6104,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3331,Z6925,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,Z7249,(R u65 Z68 65)⟩,⟨Z1035,(R (R Z5190 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1945,Z5641,Z1945,Z1945⟩,⟨Z2734,Z6406,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z308 8),Z3881,(R Z7611 u64 64),(R u8 Z308 8)⟩,⟨(R u29 Z1255 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,Z5803,Z2157,Z2157⟩,⟨Z2869,Z6638,Z2869,Z2869⟩⟩,⟨⟨(R Z562 u76 76),Z4418,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u96 Z1440 96),Z5418,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2335 45),Z6000,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6807,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z921,Z5078,Z921,Z921⟩,⟨(R Z1761 u97 97),Z5520,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2525 49),Z6152,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3451,Z6993,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7345,(R u65 Z126 65)⟩,⟨Z1095,Z5220,Z1095,Z1095⟩,⟨Z1975,Z5674,Z1975,Z1975⟩,⟨Z2770,(R Z6448 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4174,(R Z7711 u64 64),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1330,Z5334,Z1330,Z1330⟩,⟨(R u99 Z2229 99),(R (R (R Z5840 u60 60) u106 106) u124 124),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u113 Z2927 113),Z6680,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4563 u106 106),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1494 93),Z5442,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2394 45),Z6031,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3208 u94 94),Z6843,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z957,Z5100,Z957,Z957⟩,⟨Z1833,Z5554,Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z6208,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,Z7042,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z3808,Z7490,(R (R Z192 u72 72) u76 76)⟩,⟨Z1148,Z5245,Z1148,Z1148⟩,⟨(R u8 Z2043 8),Z5700,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2786,Z6540,Z2786,Z2786⟩⟩,⟨⟨Z465,(R (R Z4243 u60 60) u124 124),Z7754,Z465⟩,⟨Z1368,Z5361,Z1368,Z1368⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5859,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z2972 u60 60),Z6728,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4655 u106 106),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1566 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6072,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3298,(R Z6880 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z986,Z5126,Z986,Z986⟩,⟨(R u99 Z1853 99),(R (R Z5578 u60 60) u124 124),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2614 113),Z6256,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3589,Z7093,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38198 ok38198)
