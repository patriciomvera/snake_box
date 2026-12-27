import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s27933 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (node (lf 3825524745) (lf 9371900839435329765406) (lf 3825524745) (lf 3825524745)) (node (lf 1026937276964839618) (lf 792718756635082774) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 59930162339885) (lf 134151559610406) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 9597722763) (lf 1144008874291871788) (lf 9597722763) (lf 9597722763)) (node (lf 131403519221931) (lf 7822338317239982850094) (lf 131403519221931) (lf 131403519221931)) (node (lf 1071978770662473870) (lf 1130533259983028262) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192074417) (lf 9445624768634053771300) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 46732801187861) (lf 7527055291976643887128) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996881045) (lf 131954281152576) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 5534689829625983565832) (lf 2056413) (lf 2056413)) (node (lf 115457138711704186097745982) (lf 8560181070686570725444) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 101165338640520) (lf 954848888547246108) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362575901) (lf 1130511267736879112) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 129751768203276) (lf 1990887) (lf 1990887)) (lf 3326247))) (node (node (node (lf 1089541) (lf 3342711) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 95669054717996) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 13154345028) (lf 5436416071) (lf 5436416071)) (node (lf 8855504637150434525356) (lf 135252279214136) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472325) (lf 12885450816) (lf 13758472325) (lf 13758472325)) (node (lf 3288719405) (lf 7527136372163099492404) (lf 3288719405) (lf 3288719405)) (node (lf 16309182611) (lf 1130534360165761072) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 882796791798988838) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136348821) (lf 112160387203096) (lf 117110136348821) (lf 117110136348821)) (node (lf 12013854871) (lf 15033172040) (lf 12013854871) (lf 12013854871)) (node (lf 6241820749) (lf 140746616209416) (lf 6241820749) (lf 6241820749)) (node (lf 17249067233) (lf 9445831973799331790956) (lf 17249067233) (lf 17249067233))) (node (node (lf 990878240020267148) (lf 8855401011470265925660) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8523341871) (lf 1130481581190922252) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 747675608838094862) (lf 7852564517) (lf 7852564517)) (lf 3350935))) (node (node (node (lf 11074117765) (lf 10939990040) (lf 11074117765) (lf 11074117765)) (node (lf 90671650296583557193433100) (lf 11543314476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679563) (lf 17181139072) (lf 1679563) (lf 1679563)) (node (lf 16175194287) (lf 17180917840) (lf 16175194287) (lf 16175194287))) (node (node (lf 10671480967) (lf 14227767363) (lf 10671480967) (lf 10671480967)) (node (lf 132504104607917) (lf 8855392017465150701620) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653250196) (lf 1044942876092203076) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880279) (lf 7305793455477668479024) (lf 16577880279) (lf 16577880279))) (node (node (lf 118207768879251) (lf 7526983236581629083676) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515701) (lf 8265105231896812109908) (lf 1515701) (lf 1515701)) (node (lf 15101321431) (lf 8560081958509419560968) (lf 15101321431) (lf 15101321431)) (lf 3482023)) (node (node (lf 417827) (lf 783713201413275678) (lf 417827) (lf 417827)) (node (lf 11806492703664705601592) (lf 1062934733606715404) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 6493992585651732906004) (lf 7047274567) (lf 7047274567)) (lf 3293511))) (node (node (node (lf 10134560903) (lf 10603749406) (lf 10134560903) (lf 10134560903)) (node (lf 6936768500368374268044) (lf 131952938975276) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 1107975678689460260) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856716849) (lf 9445480653445977653284) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11812323468) (lf 6420169582758764707864) (lf 11812323468) (lf 11812323468)) (node (lf 31339638579221) (lf 7822338327135587500096) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167513) (lf 138004279394384) (lf 5839167513) (lf 5839167513)) (node (lf 17248985321) (lf 9445795912016963928112) (lf 17248985321) (lf 17248985321))) (node (node (lf 1677910037) (lf 7527055294175667142684) (lf 1677910037) (lf 1677910037)) (node (lf 1548443) (lf 1130480481410842632) (lf 1548443) (lf 1548443)) (node (lf 17181712606) (lf 9002902895471056437256) (lf 17181712606) (lf 17181712606)) (lf 3326229)) (node (node (lf 1026919682631049378) (lf 105563719991326) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 738675560972320788) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 101166076067876) (lf 15503777959) (lf 15503777959)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 3288637449) (lf 8855446048566051340318) (lf 3288637449) (lf 3288637449)) (node (lf 8412670172895966150788) (lf 1098963531296833558) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13429734148749316948012) (lf 107763951239216) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 42333143932939) (lf 11677491246) (lf 42333143932939) (lf 42333143932939)) (node (lf 131404458762415) (lf 8855392014166615818286) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192777) (lf 1130504673351368752) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347121) (lf 9445795905419894161444) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 117108257235091) (lf 98966247473176) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 1008918473160097864) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 82472499068936) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106334) (lf 1062957271447371844) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 253979) (lf 1144000075715379228) (lf 253979) (lf 253979)) (node (lf 12953559221) (lf 137997836746760) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 828739302619283468) (lf 1925283) (lf 1925283)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 7527082324569524437036) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 1269840) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 127556503011396) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 589859) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703087) (lf 954862082686779444) (lf 7583703087) (lf 7583703087)) (node (lf 5704818709) (lf 1130538758212337712) (lf 5704818709) (lf 5704818709)) (node (lf 1675403389523623988) (lf 1153012772662542374) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 7822230220957885309074) (lf 8265105198911463276568) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974287270054) (lf 8265096220299510841420) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101305037) (lf 7231862342004387381256) (lf 15101305037) (lf 15101305037)) (lf 17248821441)) (node (node (lf 1302559) (lf 9372026939125384740892) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 1130493675819008012) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 1071934784022380558) (lf 15638241477) (lf 15638241477)) (lf 3506497))) (node (node (node (lf 13221798021) (lf 864780749122306076) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 8855355984270085161004) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663115) (lf 1130500274499485732) (lf 1663115) (lf 1663115)) (node (lf 17114718439) (lf 140753058660456) (lf 17114718439) (lf 17114718439))) (node (node (lf 1302671) (lf 14362632278) (lf 1302671) (lf 1302671)) (node (lf 1466419) (lf 8855401024664405458996) (lf 1466419) (lf 1466419)) (node (lf 7986667543) (lf 1130534361507938372) (lf 7986667543) (lf 7986667543)) (node (lf 2089207) (lf 9445615768031868780592) (lf 2089207) (lf 2089207))) (node (node (lf 10268893319) (lf 8855148809891132719132) (lf 10268893319) (lf 10268893319)) (node (lf 106115288703129) (lf 9372026969911710318676) (lf 106115288703129) (lf 106115288703129)) (node (lf 17114587351) (lf 7305739390291907379208) (lf 17114587351) (lf 17114587351)) (lf 3227913)) (node (node (lf 1466531) (lf 8855220868584682405918) (lf 1466531) (lf 1466531)) (node (lf 106115691389105) (lf 1107970729880502284) (lf 106115691389105) (lf 106115691389105)) (node (lf 7986798663) (lf 90170020102166) (lf 7986798663) (lf 7986798663)) (lf 3457357))) (node (node (node (lf 11208351879) (lf 864785697394393132) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 864786790799114286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 1130500274633703462) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 70926084186193) (lf 9002803831672416895012) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10134659219) (lf 711652308840333336) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 112163071557696) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510256201) (lf 138005084799056) (lf 6510256201) (lf 6510256201)) (node (lf 1153056760913526968) (lf 882806687403638840) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 31337759285257) (lf 810733699665920028) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564827) (lf 698140414741495816) (lf 1564827) (lf 1564827)) (node (lf 942181) (lf 8707908112678497615880) (lf 942181) (lf 942181)) (lf 3375389)) (node (node (lf 1368103) (lf 963857187447832606) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 1130504671472320532) (lf 1630403) (lf 1630403)) (node (lf 7584161865) (lf 127554355527716) (lf 7584161865) (lf 7584161865)) (lf 3490145)))) (node (node (node (node (lf 1138823) (lf 3228021) (lf 1138823) (lf 1138823)) (node (lf 7046733833) (lf 9372026940224896368670) (lf 7046733833) (lf 7046733833)) (node (lf 98531217821732469624815622) (lf 16845668388) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057873069) (lf 134152230699056) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887797112474035109892) (lf 12080930868) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131403384938639) (lf 117659421818926) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890756684) (lf 1130512369932877872) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1085498367919587504) (lf 8560081975002093977638) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 86321931657349) (lf 8265006119719660945432) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424645268) (lf 963886874261880904) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728667) (lf 91268592222216) (lf 1728667) (lf 1728667)) (node (lf 9408965512754617893054) (lf 1062958370958999622) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269899) (lf 8855355975473992138780) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 1071941932593037320) (lf 12685058205) (lf 12685058205)) (node (lf 7315726437) (lf 90169483231246) (lf 7315726437) (lf 7315726437)) (lf 3277107))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 98967589650476) (lf 15772016811) (lf 15772016811)) (node (lf 7047028805) (lf 15838961772) (lf 7047028805) (lf 7047028805)) (node (lf 13503521126143666995246) (lf 140750642741316) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7527046286980775231620) (lf 1080976068271767587) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 12080185396) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 138001057972280) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443547829) (lf 9445831935316424818726) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 9371954879332323426328) (lf 1237015) (lf 1237015)) (node (lf 1107989973884518550) (lf 8265105227498765598796) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832738461) (lf 9002749773083725561864) (lf 14832738461) (lf 14832738461)) (lf 3195139)) (node (node (lf 10551960982613777399822) (lf 7084324430306089467934) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2089151) (lf 1130500272888872972) (lf 2089151) (lf 2089151)) (node (lf 15906676901) (lf 91269397528596) (lf 15906676901) (lf 15906676901)) (lf 3195205))) (node (node (node (lf 2617319431) (lf 10469531676) (lf 2617319431) (lf 2617319431)) (node (lf 97318390243469) (lf 8855392013067104190508) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 1130511269615927332) (lf 59928820162629) (lf 59928820162629)) (node (lf 1974385) (lf 135255903092846) (lf 1974385) (lf 1974385))) (node (node (lf 10671480967) (lf 15033720928) (lf 10671480967) (lf 10671480967)) (node (lf 1482931) (lf 139650057355316) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951430) (lf 1130538759554515012) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783987) (lf 9445624775231123537968) (lf 17114783987) (lf 17114783987))) (node (node (lf 14429642899) (lf 6641602571436743295004) (lf 14429642899) (lf 14429642899)) (node (lf 516157) (lf 9371954913417183887446) (lf 516157) (lf 516157)) (node (lf 17114587295) (lf 8781478916191355863048) (lf 17114587295) (lf 17114587295)) (lf 3195149)) (node (node (lf 3557072901) (lf 7527082316872943042590) (lf 3557072901) (lf 3557072901)) (node (lf 141300197695665) (lf 882790748645785614) (lf 141300197695665) (lf 141300197695665)) (node (lf 16577798375) (lf 6789194535126662774806) (lf 16577798375) (lf 16577798375)) (lf 3260753))) (node (node (node (lf 13356032135) (lf 918841537910636588) (lf 13356032135) (lf 13356032135)) (node (lf 26941189316623) (lf 8855301942174068244526) (lf 26941189316623) (lf 26941189316623)) (node (lf 13624729743) (lf 1130511269750145062) (lf 13624729743) (lf 13624729743)) (node (lf 111225898279995991999184944) (lf 8707691955289546227748) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1220629) (lf 9371657641756916432920) (lf 1220629) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 116561118134336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1549285556453179416) (lf 1130534363923857512) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 140753864818872) (lf 8560181064089500958776) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 84122774184073) (lf 8855247889082935050268) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056371) (lf 1130493675550572552) (lf 2056371) (lf 2056371)) (node (lf 942187) (lf 6051207673089068548108) (lf 942187) (lf 942187)) (lf 3522845)) (node (node (lf 1035923583015338118) (lf 1144001175227007006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 97926681115943860034904130) (lf 1044920335634071572) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 131957033582820) (lf 135250937036836) (lf 131957033582820) (lf 131957033582820)) (lf 3195235)))) (node (node (node (node (lf 1204363) (lf 3162487) (lf 1204363) (lf 1204363)) (node (lf 7046897673) (lf 7527055302971760164908) (lf 7046897673) (lf 7046897673)) (node (lf 44535120453701) (lf 16845766704) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507057627309) (lf 108863999754296) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13758472331) (lf 963875879145463872) (lf 13758472331) (lf 13758472331)) (node (lf 8781505959783715651726) (lf 131953073193006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309199059) (lf 1130531061630828592) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 8560118003799113007142) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108257235077) (lf 963853888912949272) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819308695) (lf 1008923970718318664) (lf 12819308695) (lf 12819308695)) (node (lf 1810525) (lf 127552476479496) (lf 1810525) (lf 1810525)) (node (lf 70927023611969) (lf 1071986461069115472) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10478164998020038606860) (lf 8265096193911231774748) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 1107970729612066824) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 135249460641806) (lf 7852630117) (lf 7852630117)) (lf 3391803))) (node (node (node (lf 10000343173) (lf 3309953) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 105564659515436) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416009) (lf 16375832692) (lf 5436416009) (lf 5436416009)) (node (lf 16175194343) (lf 15570108496) (lf 16175194343) (lf 16175194343))) (node (node (lf 1215988393071165446) (lf 963886874261880867) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12953460911) (lf 8265060178308352278580) (lf 12953460911) (lf 12953460911)) (node (lf 990909030104334484) (lf 1130537659237564472) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 8560118009296671146032) (lf 2023543) (lf 2023543))) (node (node (lf 10256777027746147745798) (lf 6420178592157042720796) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3825639449) (lf 123158993305676) (lf 3825639449) (lf 3825639449)) (node (lf 6510338079) (lf 8560036922513145774088) (lf 6510338079) (lf 6510338079)) (lf 3285391)) (node (node (lf 999903581552459918) (lf 8855211861385427648542) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 85221547048972) (lf 1581121) (lf 1581121)) (node (lf 9003074085041038983332) (lf 9932767252) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162439))) (node (node (node (lf 4764852231) (lf 86866250719262) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577741) (lf 8855401020266358947884) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 1062939679260966939) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856946225) (lf 6494001601647080685604) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11879440521) (lf 16107044931) (lf 11879440521) (lf 11879440521)) (node (lf 1990835) (lf 1008911876090298432) (lf 1990835) (lf 1990835)) (node (lf 1108007568553853078) (lf 1130533262130511942) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577896681) (lf 1098975073886928944) (lf 16577896681) (lf 16577896681))) (node (node (lf 7895918115861830975622) (lf 7895981168451274506268) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 94905178124558540946620442) (lf 131956428636256) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 140752589668572) (lf 8560172030501967134728) (lf 140752589668572) (lf 140752589668572)) (lf 3244303)) (node (node (lf 99517413499013) (lf 98966650126366) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151792) (lf 1130533258372415502) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040911047) (lf 828744800177422358) (lf 16040911047) (lf 16040911047)) (lf 3359067))) (node (node (node (lf 10268778631) (lf 1080958479508570156) (lf 10268778631) (lf 10268778631)) (node (lf 61026049777679) (lf 954858784151896110) (lf 61026049777679) (lf 61026049777679)) (node (lf 122059348295822) (lf 137999850012710) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507192107241) (lf 8560172045895129923620) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46731190542357) (lf 7822194189957278826520) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916265447589) (lf 117660629778496) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825608356753915930) (lf 1130537662727225452) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 8707908139066776682552) (lf 2056427) (lf 2056427))) (node (node (lf 828746454143238280) (lf 7527136358968959959068) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 1130500272620437512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990885) (lf 101164465455116) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 7046750245) (lf 112160789856286) (lf 7046750245) (lf 7046750245)) (node (lf 97926681115943859833552900) (lf 1107970730417373204) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906726091) (lf 11140726822) (lf 15906726091) (lf 15906726091)) (lf 3228009))))) (node (node (node (node (node (lf 90117) (lf 3342701) (lf 90117) (lf 90117)) (node (lf 7046897703) (lf 8265105202209998159902) (lf 7046897703) (lf 7046897703)) (node (lf 954875284410613892) (lf 882790749182656534) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13429734148749317144652) (lf 135251071254566) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7453250302387237781643) (lf 864786796906020910) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105015240155303) (lf 7896125293534955274286) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750395977) (lf 1130534359494672422) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363505) (lf 8707908128071660404772) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 83418980840614172431630340) (lf 95667712540696) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702859460757) (lf 139650862661696) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810587) (lf 81372987424776) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 8707755023276515573828) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 101165338624136) (lf 963856087936204828) (lf 101165338624136) (lf 101165338624136)) (node (lf 4094074925) (lf 891797947497889800) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 135249326424076) (lf 1892515) (lf 1892515)) (lf 3457321))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 3154485291) (lf 9371729710346070769708) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 16845930564) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080994218401956012) (lf 140749837434936) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 11611119757) (lf 112155286896675) (lf 11611119757) (lf 11611119757)) (node (lf 35737416622125) (lf 8265006135112823734324) (lf 35737416622125) (lf 35737416622125)) (node (lf 8929188018558074372242) (lf 1098975076504469552) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1675403390463279188) (lf 8707745999584586399782) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 117110136283269) (lf 7896161310237346398232) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577355943) (lf 16107044936) (lf 16577355943) (lf 16577355943)) (node (lf 6241820701) (lf 6125057697579801018376) (lf 6241820701) (lf 6241820701)) (lf 17249067201)) (node (node (lf 990895282651873428) (lf 117658213859356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341855) (lf 698139315498287116) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 792711605111881742) (lf 6778560549) (lf 6778560549)) (lf 3375425))) (node (node (node (lf 13221601413) (lf 10201096216) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 1144008871808401452) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772262603) (lf 17181925504) (lf 15772262603) (lf 15772262603)) (node (lf 17114718443) (lf 129757942218856) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745222791) (lf 1144030862041055267) (lf 11745222791) (lf 11745222791)) (node (lf 16174686381) (lf 116560312827956) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 1130531062973005892) (lf 1761367) (lf 1761367)) (node (lf 2023667) (lf 882802289357127728) (lf 2023667) (lf 2023667))) (node (node (lf 87421443301511) (lf 7822131141761518780444) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526425) (lf 117661971955796) (lf 12953526425) (lf 12953526425)) (node (lf 1843423) (lf 8707655911099364409352) (lf 1843423) (lf 1843423)) (lf 3547567)) (node (node (lf 1351843) (lf 7527055295275178770462) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601584) (lf 1130533258238197772) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7047274535) (lf 6789194534027151147028) (lf 7047274535) (lf 7047274535)) (lf 3342663))) (node (node (node (lf 11208302727) (lf 1144003926154002462) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486564) (lf 9372026947921477763116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062970472097464516) (lf 1153011674963247140) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 70926084186217) (lf 6789194542823244169252) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11812323464) (lf 85772107743256) (lf 11812323464) (lf 11812323464)) (node (lf 64325255864371) (lf 7896125303430559924288) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510272585) (lf 129752774836304) (lf 6510272585) (lf 6510272585)) (node (lf 17248985273) (lf 9445831940813982957616) (lf 17248985273) (lf 17248985273))) (node (node (lf 31337759301641) (lf 7895990175650529263644) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056381) (lf 698136016694919176) (lf 2056381) (lf 2056381)) (node (lf 17181712604) (lf 9445624753240890982408) (lf 17181712604) (lf 17181712604)) (lf 3162391)) (node (node (lf 1026915284114751620) (lf 9371810767442782191646) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614467) (lf 1130493676355878932) (lf 614467) (lf 614467)) (node (lf 1908841) (lf 107763145932836) (lf 1908841) (lf 1908841)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 7046832165) (lf 123155906297886) (lf 7046832165) (lf 7046832165)) (node (lf 1630279) (lf 1107970730551590934) (lf 1630279) (lf 1630279)) (node (lf 13429720636300764741676) (lf 11811815472) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 24740957888517) (lf 98960878764067) (lf 24740957888517) (lf 24740957888517)) (node (lf 131403519221903) (lf 116559910174766) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716473473078755400) (lf 882802294390292528) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419314353) (lf 9445831934216913190948) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 99516339626131) (lf 864774696171208728) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 1080976068271767624) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826971) (lf 6789077433839769534472) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106302) (lf 1153029265336959044) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1286299) (lf 7822338307344378200092) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 1044920334828765192) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 882782498147827724) (lf 1990819) (lf 1990819)) (lf 3359023))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 11611234443) (lf 7822230229749414133804) (lf 11611234443) (lf 11611234443)) (node (lf 5436416069) (lf 2056272) (lf 5436416069) (lf 5436416069)) (node (lf 69826572574767) (lf 129755526299716) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112710479093893) (lf 1335368) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446959) (lf 963869282075738164) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433429) (lf 1153018272033013808) (lf 7852433429) (lf 7852433429)) (node (lf 16443662549) (lf 8707908129171172032550) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822230218758660702340) (lf 117657945423896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974287270038) (lf 8855392030659290234956) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101304989) (lf 7305649318299359805448) (lf 15101304989) (lf 15101304989)) (lf 1157564758318907584)) (node (node (lf 34636696838159) (lf 139648446742556) (lf 34636696838159) (lf 34636696838159)) (node (lf 17114341567) (lf 747682759690207244) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 82473304375316) (lf 15638241445) (lf 15638241445)) (lf 3522881))) (node (node (node (lf 7231862348606289805445) (lf 918823944650850332) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304007577771) (lf 112161729380396) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 828752501791981604) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 130857722298476) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433743) (lf 14362001475) (lf 1433743) (lf 1433743)) (node (lf 3557187603) (lf 117659824472116) (lf 3557187603) (lf 3557187603)) (node (lf 65426780905495) (lf 1098986071620747332) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577781975) (lf 8560181059691454447664) (lf 16577781975) (lf 16577781975))) (node (node (lf 118207768879239) (lf 86871887822876) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526453) (lf 139652204838996) (lf 12953526453) (lf 12953526453)) (node (lf 14967038111) (lf 828737103596027912) (lf 14967038111) (lf 14967038111)) (lf 3260681)) (node (node (lf 1351717) (lf 95668115193886) (lf 1351717) (lf 1351717)) (node (lf 141300197744817) (lf 698139315632504846) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986798631) (lf 101165136543766) (lf 7986798631) (lf 7986798631)) (lf 3178833))) (node (node (node (lf 13355835527) (lf 864785690951942188) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488437388) (lf 7527136368864564609070) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 828753601303609382) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722499121) (lf 9445525689442251440164) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161191059) (lf 7822131139562495524888) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864357) (lf 9371864829330008408128) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510256153) (lf 138005219033168) (lf 6510256153) (lf 6510256153)) (node (lf 140753999134904) (lf 8560172056890246201400) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1677893641) (lf 7527082315773431414812) (lf 1677893641) (lf 1677893641)) (node (lf 2056383) (lf 10402988040) (lf 2056383) (lf 2056383)) (node (lf 827427) (lf 9445777875628221857800) (lf 827427) (lf 827427)) (lf 3391773)) (node (node (lf 10847144907794593103878) (lf 1008893184392626206) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728707) (lf 882790749048438804) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 129753378816036) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 3825606665) (lf 139648580960286) (lf 3825606665) (lf 3825606665)) (node (lf 15503909063) (lf 11141341222) (lf 15503909063) (lf 15503909063)) (node (lf 130307900154029) (lf 135251742343216) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887797121270128132100) (lf 12080144436) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7010555477762724118670) (lf 8855446057362144362542) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1513271053890756680) (lf 96767425773616) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1153054011731837104) (lf 8707655927592038826022) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516339658901) (lf 8855301930079440338968) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416606375) (lf 1080980466318344264) (lf 12416606375) (lf 12416606375)) (node (lf 2056395) (lf 96766150443016) (lf 2056395) (lf 2056395)) (node (lf 2105473) (lf 1153030364848586822) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 112160655638556) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1130534357481406472) (lf 12684992669) (lf 12684992669)) (node (lf 7852597349) (lf 91268994875406) (lf 7852597349) (lf 7852597349)) (lf 3391797))) (node (node (node (lf 4630683653) (lf 3473791) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 7822284272944942678060) (lf 1417261) (lf 1417261)) (node (lf 4899512329) (lf 16846258284) (lf 4899512329) (lf 4899512329)) (node (lf 140203907735787) (lf 13288210502) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171471) (lf 1080976073842098252) (lf 1171471) (lf 1171471)) (node (lf 7583834161) (lf 1144013269854912564) (lf 7583834161) (lf 7583834161)) (node (lf 121510330671253) (lf 1044936279022436408) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 7231952435987167510576) (lf 16443416757) (lf 16443416757))) (node (node (lf 17044108140563) (lf 131951596797976) (lf 17044108140563) (lf 17044108140563)) (node (lf 1515577) (lf 8855401037858544992332) (lf 1515577) (lf 1515577)) (node (lf 1008927826794610844) (lf 9445471630853560107016) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3219847)) (node (node (lf 855771350710796430) (lf 774706002158518302) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 882790748511567884) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 96766955749396) (lf 16443547845) (lf 16443547845)) (lf 3227973))) (node (node (node (lf 4764803079) (lf 774708756708950046) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577765) (lf 116559775957036) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 891802896575283236) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946281) (lf 140753461313646) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745353871) (lf 15033172035) (lf 11745353871) (lf 11745353871)) (node (lf 12148170899) (lf 918839882200711232) (lf 12148170899) (lf 12148170899)) (node (lf 999917328870719638) (lf 138001997496390) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310323415) (lf 1044931877553176624) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671546503) (lf 774704902646890524) (lf 10671546503) (lf 10671546503)) (node (lf 516147) (lf 131955757547606) (lf 516147) (lf 516147)) (node (lf 1843297) (lf 9445561702846107680776) (lf 1843297) (lf 1843297)) (lf 3293453)) (node (node (lf 6778429477) (lf 7822230222052832739358) (lf 6778429477) (lf 6778429477)) (node (lf 869299194305118384) (lf 1130511268139532302) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638257863) (lf 7305703369191469744150) (lf 15638257863) (lf 15638257863)) (lf 3293521))) (node (node (node (lf 1122313) (lf 954857684640038947) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 105564793733166) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966907023) (lf 891803996086911014) (lf 14966907023) (lf 14966907023)) (node (lf 111225898279995991998988336) (lf 8781478931584518651940) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 29139004465171) (lf 6641602569237720039448) (lf 29139004465171) (lf 29139004465171)) (node (lf 93091568025198314593337364) (lf 9371900858127027437632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1549291054011318296) (lf 1130537662458789992) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 1040507) (lf 1062950674377605176) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462613) (lf 98966515908636) (lf 101715094462613) (lf 101715094462613)) (node (lf 1400987) (lf 747682759421771784) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 90169349013516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359007)) (node (node (lf 3288653861) (lf 7822338308443889827870) (lf 3288653861) (lf 3288653861)) (node (lf 97926090784102505085681668) (lf 1130531059751780372) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925227) (lf 140748495257636) (lf 1925227) (lf 1925227)) (lf 3309923)))) (node (node (node (node (lf 1335435) (lf 3211639) (lf 1335435) (lf 1335435)) (node (lf 10920724719606016802824) (lf 7822203208151649861676) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 4899528773) (lf 12349300792) (lf 4899528773) (lf 4899528773)) (node (lf 130307497500845) (lf 12348686392) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835723) (lf 1008911880586788928) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715618958) (lf 9372026949020989390894) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295916691) (lf 1062946279485440048) (lf 14295916691) (lf 14295916691)) (node (lf 7986896947) (lf 8707691956389057855526) (lf 7986896947) (lf 7986896947))) (node (node (lf 117110136316053) (lf 1080947480969412632) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416508055) (lf 1080981565829988424) (lf 12416508055) (lf 12416508055)) (node (lf 6510321749) (lf 129751499767816) (lf 6510321749) (lf 6510321749)) (node (lf 70926084087873) (lf 1153051255569743952) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 85837127663780156267462668) (lf 8855392004271011168284) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 1130538755527983112) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 140747018862606) (lf 7315693637) (lf 7315693637)) (lf 3440955))) (node (node (node (lf 11074084997) (lf 783709901133471768) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 918828887084433452) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874249) (lf 16846323828) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192058031) (lf 15838576720) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1215997189164187654) (lf 963886881576763476) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 132504104607919) (lf 8855355988668131672116) (lf 132504104607919) (lf 132504104607919)) (node (lf 1098999269653364884) (lf 1130512371275055172) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086116386390102) (lf 8707691961886615994416) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10256777031044682629126) (lf 6641539521041959993372) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362543129) (lf 131955086458956) (lf 4362543129) (lf 4362543129)) (node (lf 8523604055) (lf 8707610875103090622472) (lf 8523604055) (lf 8523604055)) (lf 3293443)) (node (node (lf 303139) (lf 94568603549726) (lf 303139) (lf 303139)) (node (lf 70922862534705) (lf 137998105182220) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892455) (lf 134150351650836) (lf 1892455) (lf 1892455)) (lf 3211591))) (node (node (node (lf 4764917767) (lf 86866250981406) (lf 4764917767) (lf 4764917767)) (node (lf 103915460010125) (lf 117659287601196) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947084) (lf 1062939682415673380) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856913489) (lf 6789149506826970382372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879424137) (lf 17046683683) (lf 11879424137) (lf 11879424137)) (node (lf 16308920467) (lf 1080969471201968192) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 1130534361642156102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249001705) (lf 1153018270220681264) (lf 17249001705) (lf 17249001705))) (node (node (lf 1253401) (lf 8855211860285916020764) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 139653010145376) (lf 1564861) (lf 1564861)) (node (lf 15101313244) (lf 9002893888271801679880) (lf 15101313244) (lf 15101313244)) (lf 3326223)) (node (node (lf 125906229502117) (lf 864777994706092062) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119024) (lf 1098963530759962638) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911015) (lf 9445795897723312766998) (lf 16040911015) (lf 16040911015)) (lf 3391835))) (node (node (node (lf 10268778629) (lf 11544059948) (lf 10268778629) (lf 10268778629)) (node (lf 91277957943850287122169894) (lf 1008901980485648430) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130855441318030) (lf 1044926383417786406) (lf 130855441318030) (lf 130855441318030)) (node (lf 141303419363565) (lf 8707745998485074772004) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 46732801155093) (lf 8264916047727113371672) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 8855446067257749012544) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827037) (lf 6051171642093026263048) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 8781695115361749106744) (lf 2089087) (lf 2089087))) (node (node (lf 84122707067016) (lf 7822284264148849655836) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548349) (lf 828747552714588168) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 107761535320076) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 3825606695) (lf 9371864810638310735902) (lf 3825606695) (lf 3825606695)) (node (lf 125908377247941) (lf 10403102742) (lf 125908377247941) (lf 125908377247941)) (node (lf 9224444023324234301610) (lf 127554489745446) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309929))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 7046750217) (lf 117658348077086) (lf 7046750217) (lf 7046750217)) (node (lf 1026932878448541828) (lf 1130511268676403222) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429734148749317144620) (lf 140748629475366) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1155085) (lf 918829992434565166) (lf 1155085) (lf 1155085)) (node (lf 97318524477583) (lf 8855355985369596788782) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843418185) (lf 1130537658029604902) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347177) (lf 9445777891021384646692) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86321931657363) (lf 9371729699350954491928) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322458773) (lf 954875276826345544) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 6051198663690790535176) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 9445624786226239815748) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1269787) (lf 1080949679992668188) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 1130512367248523272) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 140746884644876) (lf 1990891) (lf 1990891)) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 3020251147) (lf 7084360466799689891884) (lf 3020251147) (lf 3020251147)) (node (lf 7047028807) (lf 13288824902) (lf 7047028807) (lf 7047028807)) (node (lf 1067481769849749676) (lf 108864805060676) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13758603405) (lf 112163272884296) (lf 13758603405) (lf 13758603405)) (node (lf 62125695688749) (lf 105565196386356) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 1130537658700693552) (lf 1744981) (lf 1744981)) (node (lf 1675403390463148084) (lf 1062940778772955174) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 6641530511650192507012) (lf 8855392002071987912728) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16577257623) (lf 1144046255204073544) (lf 16577257623) (lf 16577257623)) (node (lf 6241755165) (lf 6493992579054663139336) (lf 6241755165) (lf 6241755165)) (lf 17248952545)) (node (node (lf 990895282651873420) (lf 123155772080156) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581247) (lf 10403020812) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 828740402130911246) (lf 15906709733) (lf 15906709733)) (lf 3408193))) (node (node (node (lf 11074183301) (lf 1143997876692082712) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 7822338316140471222316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 747687708499165220) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485231) (lf 130857453863016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171591) (lf 1008923970718318627) (lf 1171591) (lf 1171591)) (node (lf 16174817457) (lf 9371900851529957670964) (lf 16174817457) (lf 16174817457)) (node (lf 7986667591) (lf 1062957274601717828) (lf 7986667591) (lf 7986667591)) (node (lf 17114783975) (lf 8560172052492199690288) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671562903) (lf 7895918118056491204636) (lf 10671562903) (lf 10671562903)) (node (lf 1581241) (lf 123159530176596) (lf 1581241) (lf 1581241)) (node (lf 15101321375) (lf 9445525674049088651272) (lf 15101321375) (lf 15101321375)) (lf 3178761)) (node (node (lf 1368227) (lf 7822203200455068467230) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705568816) (lf 1098963530625744908) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7986864231) (lf 9445525680646158417940) (lf 7986864231) (lf 7986864231)) (lf 3424585))) (node (node (node (lf 13355786375) (lf 783720904101576748) (lf 13355786375) (lf 13355786375)) (node (lf 8707655931444491223180) (lf 139649520484396) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990904631520952460) (lf 1153059504323035172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722695761) (lf 8560081973902582349860) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11812307080) (lf 6420178589958019465240) (lf 11812307080) (lf 11812307080)) (node (lf 29140480991253) (lf 8265060184905422045248) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510272537) (lf 138004547862608) (lf 6510272537) (lf 6510272537)) (node (lf 16443580601) (lf 9445840948013237714992) (lf 16443580601) (lf 16443580601))) (node (node (lf 1677910025) (lf 95667980976156) (lf 1677910025) (lf 1677910025)) (node (lf 1564851) (lf 1130481580922486792) (lf 1564851) (lf 1564851)) (node (lf 843877) (lf 1044909887320621064) (lf 843877) (lf 843877)) (lf 3277079)) (node (node (lf 1026919682161262724) (lf 918821190503039006) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680003) (lf 747682760227078164) (lf 680003) (lf 680003)) (node (lf 7047274569) (lf 108862657576996) (lf 7047274569) (lf 7047274569)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 3825508361) (lf 9371954882630858309662) (lf 3825508361) (lf 3825508361)) (node (lf 12027664485213765386246) (lf 11007123492) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 13429734148748914294828) (lf 127555160834096) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 42333143932933) (lf 918833285130780707) (lf 42333143932933) (lf 42333143932933)) (node (lf 131403384971431) (lf 9371900848231422787630) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513262256791060552) (lf 1130511270421233712) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1153054011731837160) (lf 6789194543922755797030) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108525670547) (lf 7527136356769936703512) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 13690830920) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 675614716265152520) (lf 1728715) (lf 1728715)) (node (lf 9445881521099733975230) (lf 8781713136357328388164) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1302683) (lf 7896125283639350624284) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 1130531058946473992) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 1044912086343876620) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408175))) (node (node (node (lf 2483134469) (lf 3383707) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 7896017206044386557996) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 15570526312) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324271) (lf 134153572876356) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552835717) (lf 589891) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 1008905279020531764) (lf 4362477613) (lf 4362477613)) (node (lf 64327135043605) (lf 1153059505128341552) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662517) (lf 9445777892120896274470) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230220957683957892) (lf 8855446045267516456984) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986675349635222) (lf 116561923440716) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14832804045) (lf 8560027915313891016712) (lf 14832804045) (lf 14832804045)) (lf 3162371)) (node (node (lf 10551816850382935736334) (lf 6420241643651337650206) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564847) (lf 1130494775330652172) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 6789077440436839301140) (lf 16443613413) (lf 16443613413)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 963856087935901724) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 9371864818334892130348) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388921869) (lf 1130504672546062372) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718383) (lf 135255768875116) (lf 17114718383) (lf 17114718383))) (node (node (lf 10671480971) (lf 1144031961552699427) (lf 10671480971) (lf 10671480971)) (node (lf 7717953587) (lf 123157382692916) (lf 7717953587) (lf 7717953587)) (node (lf 135804116164807) (lf 1130537660042870852) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023655) (lf 8707755012281399296048) (lf 2023655) (lf 2023655))) (node (node (lf 14429659287) (lf 9371657643955939688476) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 8855446079352376918102) (lf 12416622745) (lf 12416622745)) (node (lf 2089183) (lf 8560117987306438590472) (lf 2089183) (lf 2089183)) (lf 3326217)) (node (node (lf 3557138469) (lf 9371729702649489375262) (lf 3557138469) (lf 3557138469)) (node (lf 141300197728441) (lf 738675560569667598) (lf 141300197728441) (lf 141300197728441)) (node (lf 6912794663) (lf 108861718052886) (lf 6912794663) (lf 6912794663)) (lf 3211601))) (node (node (node (lf 11208417415) (lf 94562832187427) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 7896071250339426730030) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 1130504672680280102) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 70926084153425) (lf 7305739405685070168100) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14161207443) (lf 8855148807692109463576) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 8265096213702441074752) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704851481) (lf 140754333728848) (lf 5704851481) (lf 5704851481)) (node (lf 135256306679992) (lf 8707746009480191049784) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 3825410069) (lf 7822230220953321111580) (lf 3825410069) (lf 3825410069)) (node (lf 1466539) (lf 16845438984) (lf 1466539) (lf 1466539)) (node (lf 876647) (lf 9445795890026731372552) (lf 876647) (lf 876647)) (lf 3440925)) (node (node (lf 11745419399) (lf 1080950779504295966) (lf 11745419399) (lf 11745419399)) (node (lf 1613893) (lf 85222083919892) (lf 1613893) (lf 1613893)) (node (lf 16175145191) (lf 130852890460196) (lf 16175145191) (lf 16175145191)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 7046897713) (lf 7084333445201925619756) (lf 7046897713) (lf 7046897713)) (node (lf 14430036103) (lf 16845684774) (lf 14430036103) (lf 14430036103)) (node (lf 132507057823949) (lf 140749300564016) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10537246859) (lf 105557948653632) (lf 10537246859) (lf 10537246859)) (node (lf 8781505959783715651750) (lf 123156980039726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 138000521101360) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731804336) (lf 9002803832771928522790) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 117108525703317) (lf 105563317338136) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416606359) (lf 14227767368) (lf 12416606359) (lf 12416606359)) (node (lf 1663131) (lf 101164197019656) (lf 1663131) (lf 1663131)) (node (lf 70927023743073) (lf 1062977062656868432) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10478020865789331144716) (lf 9371864809538799108124) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864795044384964764) (lf 1098963530357309448) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7047258181) (lf 127552879132686) (lf 7047258181) (lf 7047258181)) (lf 3424565))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 8265006130714777223212) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 15973179502) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194347) (lf 127556637229126) (lf 16175194347) (lf 16175194347))) (node (node (lf 25840603750411) (lf 13691543628) (lf 25840603750411) (lf 25840603750411)) (node (lf 106114751783085) (lf 7822338320538517733428) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704470204565) (lf 1130531062167699512) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 7305739412282139934768) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 47830433718291) (lf 139648178307096) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362543157) (lf 117661435084876) (lf 4362543157) (lf 4362543157)) (node (lf 6510338135) (lf 6494001586253917896712) (lf 6510338135) (lf 6510338135)) (lf 3227907)) (node (node (lf 999886538786652302) (lf 7822194193255813709854) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325167) (lf 1130511268005314572) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 101165002326036) (lf 16443547813) (lf 16443547813)) (lf 3260741))) (node (node (node (lf 1543626759) (lf 783715955963707422) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511117) (lf 9371900847131911159852) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 1044925283906158628) (lf 59928820162573) (lf 59928820162573)) (node (lf 70926084202605) (lf 135256305746036) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 9597722761) (lf 16107044899) (lf 9597722761) (lf 9597722761)) (node (lf 16308936883) (lf 954868679756546112) (lf 16308936883) (lf 16308936883)) (node (lf 1108007568553951382) (lf 1044943975603830854) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783959) (lf 1062946276331094064) (lf 17114783959) (lf 17114783959))) (node (node (lf 14429708439) (lf 7527046286976412385308) (lf 14429708439) (lf 14429708439)) (node (lf 516139) (lf 9372026971011221946454) (lf 516139) (lf 516139)) (node (lf 8657838161) (lf 7305793433487435923464) (lf 8657838161) (lf 8657838161)) (lf 3162383)) (node (node (lf 29140078338053) (lf 7896017198347805163550) (lf 29140078338053) (lf 29140078338053)) (node (lf 9445602264933595545776) (lf 1044920335231418382) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15638257831) (lf 9076590800270807924758) (lf 15638257831) (lf 15638257831)) (lf 3211609))) (node (node (node (lf 4899151881) (lf 963864884028997667) (lf 4899151881) (lf 4899151881)) (node (lf 61026184060943) (lf 9371810776238875213870) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040648847) (lf 1130512369261789222) (lf 16040648847) (lf 16040648847)) (node (lf 111225898279995991730552880) (lf 9445561718239270469668) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 46731190509587) (lf 7084324427007554584600) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716973740197) (lf 8265105220901695832128) (lf 101716973740197) (lf 101716973740197)) (node (lf 1007709) (lf 1108013062084804712) (lf 1007709) (lf 1007709)) (node (lf 2089211) (lf 1098979471933440056) (lf 2089211) (lf 2089211))) (node (node (lf 101715094462601) (lf 9371756723147742019612) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056363) (lf 1130494775062216712) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 91268860657676) (lf 1892581) (lf 1892581)) (lf 3408159)) (node (node (lf 3825524773) (lf 7896125284738862252062) (lf 3825524773) (lf 3825524773)) (node (lf 97926681079912863791333380) (lf 1098963531162615828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 96768163708966) (lf 7449976939) (lf 7449976939)) (lf 3178857)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 10920940896786848202788) (lf 7895990184446622285868) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57729259987013) (lf 16845832248) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080994218402152652) (lf 127555697705016) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10537246853) (lf 1080969474624847936) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 139649654702126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 1130533260654116912) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 8781478932684030279718) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516339626117) (lf 10201137176) (lf 99516339626117) (lf 99516339626117)) (node (lf 16577405095) (lf 14362001480) (lf 16577405095) (lf 16577405095)) (node (lf 6510321741) (lf 134149546344456) (lf 6510321741) (lf 6510321741)) (node (lf 1729453183866896480) (lf 1153055653616320592) (lf 1729453183866896480) (lf 1729453183866896480))) (node (node (lf 103914386137229) (lf 116558702215196) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523358271) (lf 1153006725885853704) (lf 8523358271) (lf 8523358271)) (node (lf 7315693605) (lf 6789140487533087719438) (lf 7315693605) (lf 7315693605)) (lf 3506491))) (node (node (node (lf 13221568645) (lf 864774695835664408) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 963864884029227052) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047028745) (lf 16510050422) (lf 7047028745) (lf 7047028745)) (node (lf 17114734831) (lf 16375513168) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745222795) (lf 1080980466318344227) (lf 11745222795) (lf 11745222795)) (node (lf 16174686383) (lf 112162266251316) (lf 16174686383) (lf 16174686383)) (node (lf 1098995421161226388) (lf 107762542051396) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1684411689229664342) (lf 9076626843361478115376) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 87421443301523) (lf 7084261378811794538524) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526453) (lf 9372026965513663807564) (lf 12953526453) (lf 12953526453)) (node (lf 6376054815) (lf 9445480638052814864392) (lf 6376054815) (lf 6376054815)) (lf 3318163)) (node (node (lf 319523) (lf 9371720695450234617886) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 1044920335097200652) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449944167) (lf 135249863294996) (lf 7449944167) (lf 7449944167)) (lf 3227975))) (node (node (node (lf 4765048839) (lf 963857187447529502) (lf 4765048839) (lf 4765048839)) (node (lf 130304812884133) (lf 8855446056262632734764) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306960629957) (lf 1130533259848810532) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856913457) (lf 8560036937906308562980) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 96766553849992) (lf 17046986878) (lf 96766553849992) (lf 96766553849992)) (node (lf 1482805) (lf 12885491776) (lf 1482805) (lf 1482805)) (node (lf 6510272597) (lf 1130538759688732742) (lf 6510272597) (lf 6510272597)) (node (lf 17249001657) (lf 8707908134668730171440) (lf 17249001657) (lf 17249001657))) (node (node (lf 13745439023113) (lf 94568469331996) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 139654083887216) (lf 1548467) (lf 1548467)) (node (lf 140752589668572) (lf 9445615746041636225032) (lf 140752589668572) (lf 140752589668572)) (lf 3178773)) (node (node (lf 125906229436549) (lf 7527136360068471586846) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620096901296) (lf 698140415546802196) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577781959) (lf 91270471270436) (lf 16577781959) (lf 16577781959)) (lf 3490139))) (node (node (node (lf 83572078723204) (lf 11543273516) (lf 83572078723204) (lf 83572078723204)) (node (lf 91277957943850287122169870) (lf 1080959575597318190) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130856783528078) (lf 1130531060959739942) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192107185) (lf 9445615761434799013924) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 29139004465157) (lf 8855211858086892765208) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702591025317) (lf 123158187999296) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 6789041405042750504968) (lf 1810643) (lf 1810643)) (node (lf 70927023792239) (lf 9445795916415010439224) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 101165338640532) (lf 105563585773596) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362575925) (lf 1130504670667014152) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 9395896332) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 3288653833) (lf 8855392005370522796062) (lf 3288653833) (lf 3288653833)) (node (lf 117111747289221) (lf 738675561106538518) (lf 117111747289221) (lf 117111747289221)) (node (lf 1941613) (lf 129753513033766) (lf 1941613) (lf 1941613)) (lf 3195245))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606693) (lf 9371909846634584522782) (lf 3825606693) (lf 3825606693)) (node (lf 1026937276495052932) (lf 1044920335768289302) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110016382146554406048989228) (lf 101166881374256) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957888523) (lf 11678277678) (lf 24740957888523) (lf 24740957888523)) (node (lf 131403519221927) (lf 112161863598126) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192781) (lf 828759098861748272) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856689) (lf 9003074047650059616292) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99516071190675) (lf 8264952076524132401176) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 963882476215304264) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 6493920521460625080328) (lf 1827019) (lf 1827019)) (node (lf 141304358887615) (lf 1044942872669454404) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 237595) (lf 10469572636) (lf 237595) (lf 237595)) (node (lf 4094009373) (lf 85221278613512) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 6789140486433576091660) (lf 1925315) (lf 1925315)) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 7181017131) (lf 810742495758942252) (lf 7181017131) (lf 7181017131)) (node (lf 4899528713) (lf 16845946950) (lf 4899528713) (lf 4899528713)) (node (lf 1080994217999302828) (lf 13153992772) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 13758734477) (lf 117653516124227) (lf 13758734477) (lf 13758734477)) (node (lf 4362477615) (lf 918833285130944564) (lf 4362477615) (lf 4362477615)) (node (lf 7852433477) (lf 1107982275759226928) (lf 7852433477) (lf 7852433477)) (node (lf 13724904574675183108148) (lf 1071947978161913894) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822122132367603810436) (lf 116558433779736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855785096216887446) (lf 17046683720) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 15101305045) (lf 6789140484234552836104) (lf 15101305045) (lf 15101305045)) (lf 17248952513)) (node (node (lf 8117414155484147122316) (lf 131951865233436) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575599) (lf 738675560435449868) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 8560117990604973473806) (lf 16443580645) (lf 16443580645)) (lf 3473729))) (node (node (node (lf 13221666949) (lf 783715955829489692) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 7896125292435443646508) (lf 97318390292645) (lf 97318390292645)) (node (lf 1925323) (lf 792723704772952100) (lf 1925323) (lf 1925323)) (node (lf 16040943791) (lf 135255500439656) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745353871) (lf 14362001443) (lf 11745353871) (lf 11745353871)) (node (lf 1080969475564880044) (lf 8265105214304626065460) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 5839052823) (lf 1130533261996294212) (lf 5839052823) (lf 5839052823)) (node (lf 17114783959) (lf 8707746005082144538672) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171548823) (lf 8264852999531353325596) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515673) (lf 131955623329876) (lf 1515673) (lf 1515673)) (node (lf 1827031) (lf 7231952413996934955016) (lf 1827031) (lf 1827031)) (lf 3211529)) (node (node (lf 1400995) (lf 8264925058224903012382) (lf 1400995) (lf 1400995)) (node (lf 11806492703664571351088) (lf 1130537656284774412) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7449927751) (lf 9445795896623801139220) (lf 7449927751) (lf 7449927751)) (lf 3375437))) (node (node (node (lf 10134610055) (lf 810742501865848876) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486540) (lf 98967723868206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 792724804284579878) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722695729) (lf 8707655926492527198244) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1543675923) (lf 7084261376612771282968) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 8855355995265201438784) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839069209) (lf 138004682096720) (lf 5839069209) (lf 5839069209)) (node (lf 17248886969) (lf 7305793459875714990136) (lf 17248886969) (lf 17248886969))) (node (node (lf 3825410071) (lf 9371729701549977747484) (lf 3825410071) (lf 3825410071)) (node (lf 1564843) (lf 698139315229851656) (lf 1564843) (lf 1564843)) (node (lf 876645) (lf 1152996279988125704) (lf 876645) (lf 876645)) (lf 3326231)) (node (node (lf 8412526040113556504708) (lf 954849988058873886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 792718756500865044) (lf 1614019) (lf 1614019)) (node (lf 7047258185) (lf 11006509092) (lf 7047258185) (lf 7047258185)) (lf 3473761)))) (node (node (node (node (lf 1597573) (lf 3195253) (lf 1597573) (lf 1597573)) (node (lf 7046897701) (lf 131951999451166) (lf 7046897701) (lf 7046897701)) (node (lf 12027736542807803314182) (lf 11006861348) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057873101) (lf 129754184122416) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42334217805837) (lf 963869287243235380) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458746023) (lf 8855401021365870575662) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513271052884082760) (lf 891809493645049904) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9445818464107210014896) (lf 792724799251415078) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 117110136283283) (lf 7822284261949826400280) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 1144026463994478664) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 90169080578056) (lf 2056403) (lf 2056403)) (node (lf 9445881521099197104318) (lf 9445795923012080205892) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1269907) (lf 8265060165114212745244) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 1130533257969762312) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 1152998479011381260) (lf 1876069) (lf 1876069)) (lf 3457327))) (node (node (node (lf 4630618117) (lf 3408255) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 8855247897879028072492) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 16846225512) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 135253084520516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 112711552966797) (lf 1597512) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703085) (lf 1080962874132201524) (lf 7583703085) (lf 7583703085)) (node (lf 134704470319301) (lf 1130511270958104632) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443547861) (lf 9445795906519405789222) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957885309060) (lf 123155503644696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974287171734) (lf 9371900864724097204300) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 14832803997) (lf 8707601867903835865096) (lf 14832803997) (lf 14832803997)) (lf 3187075)) (node (node (lf 10551960982613777399830) (lf 6641602572536254922782) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564831) (lf 792718755963994124) (lf 1564831) (lf 1564831)) (node (lf 15906676933) (lf 90169885884436) (lf 15906676933) (lf 15906676933)) (lf 3178821))) (node (node (node (lf 1543577607) (lf 10940022812) (lf 1543577607) (lf 1543577607)) (node (lf 103915728511141) (lf 7896161321232462676012) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928551710733) (lf 882795697320525860) (lf 59928551710733) (lf 59928551710733)) (node (lf 9372026984762366017710) (lf 140753327095916) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11745222795) (lf 1144031966183538774) (lf 11745222795) (lf 11745222795)) (node (lf 11289920812058490978322) (lf 131953475846196) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 135804116066455) (lf 1107993270875504708) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023639) (lf 9076689893756261417008) (lf 2023639) (lf 2023639))) (node (node (lf 10671546515) (lf 6420241642551826022428) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 123159664394326) (lf 12953526425) (lf 12953526425)) (node (lf 1826975) (lf 8707691939896383438856) (lf 1826975) (lf 1826975)) (lf 3178765)) (node (node (lf 3020201989) (lf 810734799177547806) (lf 3020201989) (lf 3020201989)) (node (lf 141300197728433) (lf 1130494775464869902) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040927463) (lf 135249997512726) (lf 16040927463) (lf 16040927463)) (lf 3244369))) (node (node (node (lf 13355901063) (lf 918828892922937388) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060971) (lf 8265006131814288850990) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040681671) (lf 882796796832153638) (lf 16040681671) (lf 16040681671)) (node (lf 62129454063665) (lf 8560118002699601379364) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 86871619387416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 8855392024062220468288) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510157849) (lf 1130533264412213352) (lf 6510157849) (lf 6510157849)) (node (lf 140753999036600) (lf 9445615772429915291704) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 3825410057) (lf 7896017197248293535772) (lf 3825410057) (lf 3825410057)) (node (lf 1466523) (lf 738675560167014408) (lf 1466523) (lf 1466523)) (node (lf 942183) (lf 9445831918823750402056) (lf 942183) (lf 942183)) (lf 3473693)) (node (node (lf 15503581351) (lf 10603790366) (lf 15503581351) (lf 15503581351)) (node (lf 46734412161093) (lf 137998642053140) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145189) (lf 134151425392676) (lf 16175145189) (lf 16175145189)) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 3342709) (lf 1597575) (lf 1597575)) (node (lf 7046832137) (lf 783720897994670124) (lf 7046832137) (lf 7046832137)) (node (lf 1035945575395639430) (lf 11812429872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057823917) (lf 107764488110136) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988683) (lf 918839888039215168) (lf 11610988683) (lf 11610988683)) (node (lf 8781442908838841073806) (lf 9371954891426951331886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430150867) (lf 1044931880975925296) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011597586608) (lf 9445525690541763067942) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 99516071190661) (lf 9371810764144247308312) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819308711) (lf 1144030862041055304) (lf 12819308711) (lf 12819308711)) (node (lf 9224371956932425629850) (lf 107761266884616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023743041) (lf 1071984262045827152) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10478164998020038606868) (lf 7896161312436369653788) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 1130537656016338952) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 129751902421006) (lf 7047258149) (lf 7047258149)) (lf 3359035))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 8855301941074556616748) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047094345) (lf 16846274670) (lf 7047094345) (lf 7047094345)) (node (lf 132507192090799) (lf 135253218738246) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 25840603750407) (lf 13690830915) (lf 25840603750407) (lf 25840603750407)) (node (lf 11879702701) (lf 7896125296833490157620) (lf 11879702701) (lf 11879702701)) (node (lf 1098999269653364932) (lf 1130533261190987832) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1103514964915290292) (lf 828759093828583472) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47830836387863) (lf 6346391615862070296604) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953542169) (lf 8855446073854818779212) (lf 35737953542169) (lf 35737953542169)) (node (lf 8523620447) (lf 6789149491433807593480) (lf 8523620447) (lf 8523620447)) (lf 3260675)) (node (node (lf 999903581552459926) (lf 7895981169550786134046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 1130512367516958732) (lf 17114325151) (lf 17114325151)) (node (lf 15369543845) (lf 107762072190996) (lf 15369543845) (lf 15369543845)) (lf 3293509))) (node (node (node (lf 2617368583) (lf 864777994370547742) (lf 2617368583) (lf 2617368583)) (node (lf 130304812916909) (lf 8265105209906579554348) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551661581) (lf 1130531060825522212) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946257) (lf 140753998184566) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11879440525) (lf 16107462768) (lf 11879440525) (lf 11879440525)) (node (lf 1466515) (lf 963875879145504832) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 1130531063107223622) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249001717) (lf 1071953475720052784) (lf 17249001717) (lf 17249001717))) (node (node (lf 14429642887) (lf 7822194192156302082076) (lf 14429642887) (lf 14429642887)) (node (lf 417835) (lf 139652339056726) (lf 417835) (lf 417835)) (node (lf 12987084341976450695248) (lf 882780299124572168) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3211535)) (node (node (lf 88255274414894044026257412) (lf 8855247890182446678046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 1130531059349127182) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577847527) (lf 9445525681745670045718) (lf 16577847527) (lf 16577847527)) (lf 3277145))) (node (node (node (lf 9740205143286557491204) (lf 963864889196724268) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026049810447) (lf 918829986596061230) (lf 61026049810447) (lf 61026049810447)) (node (lf 130856783528134) (lf 91269867634726) (lf 130856783528134) (lf 130856783528134)) (node (lf 111225898279994892218925104) (lf 7305793448880598712356) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 29139004497941) (lf 7527046284777389129752) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 8855401031261475225664) (lf 99517816152213) (lf 99517816152213)) (node (lf 778315) (lf 1153059508886437992) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 1153022668267192376) (lf 2056435) (lf 2056435))) (node (node (lf 101715094446217) (lf 864776895194464284) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056347) (lf 792718755695558664) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 96766418878476) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 2617548809) (lf 8265060166213724373022) (lf 2617548809) (lf 2617548809)) (node (lf 97926681115941660810297348) (lf 1130537656821645332) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040960235) (lf 101166210285606) (lf 16040960235) (lf 16040960235)) (lf 3211625)))) (node (node (node (node (lf 7158066364012550996100) (lf 3277175) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10920940896786848186376) (lf 8264925065921484406828) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 40136939708425) (lf 13154607172) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994218402152620) (lf 129754720993336) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11610988677) (lf 12886237248) (lf 11610988677) (lf 11610988677)) (node (lf 1450033) (lf 864790089333997620) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1071953478740197424) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 9445561719338782097446) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670533) (lf 7896125281440327368728) (lf 117108525670533) (lf 117108525670533)) (node (lf 16577405079) (lf 1080987063388209224) (lf 16577405079) (lf 16577405079)) (node (lf 6510321693) (lf 135249057988616) (lf 6510321693) (lf 6510321693)) (node (lf 17249067249) (lf 9445795942803289505896) (lf 17249067249) (lf 17249067249))) (node (node (lf 846763051944411276) (lf 9371900838335818137628) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 1153059502443986952) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 8560027918612425900046) (lf 7852564549) (lf 7852564549)) (lf 3522875))) (node (node (node (lf 10000375941) (lf 83567716098072) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 1080958476085690412) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754491495030974873608) (lf 16846340214) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 140203907735727) (lf 16509747280) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171595) (lf 14228414548) (lf 1171595) (lf 1171595)) (node (lf 12953460909) (lf 9371864822732938641460) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 138001863278660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 9445561724836340236336) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268893331) (lf 711654507863588892) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 139651667968076) (lf 12416622745) (lf 12416622745)) (node (lf 8523603999) (lf 6789194527430081380360) (lf 8523603999) (lf 8523603999)) (lf 3350935)) (node (node (lf 352291) (lf 7084333437505344225310) (lf 352291) (lf 352291)) (node (lf 96718788228421268288241712) (lf 1130531059214909452) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986815079) (lf 6125057704176870785044) (lf 7986815079) (lf 7986815079)) (lf 3260743))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 123156845821996) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1130537657895387172) (lf 130305886822541) (lf 130305886822541)) (node (lf 70926084202577) (lf 8707610890496253411364) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 9530605704) (lf 17046683715) (lf 9530605704) (lf 9530605704)) (node (lf 31339638579237) (lf 1144019866924679232) (lf 31339638579237) (lf 31339638579237)) (node (lf 5839167561) (lf 1153059506604736582) (lf 5839167561) (lf 5839167561)) (node (lf 16577798329) (lf 9445777897618454413360) (lf 16577798329) (lf 16577798329))) (node (node (lf 31337759301653) (lf 9371720694350722990108) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 698134917183275016) (lf 1548459) (lf 1548459)) (node (lf 140752589668572) (lf 891787498379329544) (lf 140752589668572) (lf 140752589668572)) (lf 3277077)) (node (node (lf 810742502000967812) (lf 8855301933377975222302) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 10403086356) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 96768029491236) (lf 16577781927) (lf 16577781927)) (lf 3539291))) (node (node (node (lf 1006739467) (lf 13087637548) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510375) (lf 11677532206) (lf 97318524510375) (lf 97318524510375)) (node (lf 130856783495310) (lf 1062940781927301158) (lf 130856783495310) (lf 130856783495310)) (node (lf 141303419363561) (lf 8560181053094384680996) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 46731190509573) (lf 94568200896536) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025301) (lf 9371954901322555981888) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810635) (lf 8559928836122088685576) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186634616894) (lf 9445831945212029468728) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 828746454143238280) (lf 918820090991411228) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575917) (lf 882790748243132424) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 127552744914956) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 7046832167) (lf 116558836432926) (lf 7046832167) (lf 7046832167)) (node (lf 125907840311429) (lf 747682760361295894) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129722466349) (lf 130853024677926) (lf 62129722466349) (lf 62129722466349)) (lf 3244397))))))
set_option maxRecDepth 524288 in
private def p27933 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1af43db8766a0a7018c03e50518a1a136a827c44108ed41360e281f106263de27ffc3df0b2a3ffa824cf4d077912ce1f09048896312cc25843f787be0fda825c5c1081d41262638410a08f17dc30e50458c9a3e5a821c0e702c204e2816c177205941062398516a07f0fa403784cf082d40f629684baa077001405d4f9d8a6e3e7281cc6810be11ff641387fc88ff110428b447b88f6141c23f50378b3e12b43534755904a1d52810c23d0b36115c8104797905a1e5c1ac503581ce05842548033020540ce0b584ab09e140c681880768c4316942fb86790c4115962b2840ea0631d343d087c3081b0f84206502f8d9e0cb2260c17100f912f625e84fd098140b601c807ca0571b3c26b50298a5e068280dc50d0a0e13423d8c7b1104e017480d5027806612a407383f702721ebc3b1c8250ec5409628684d088bf0f9c22f5023888211f2810c5f50c0d3cb62fa8f2ca03f0a147c5445f8086117c20245c78b8e103a80ec6bf0b19172602985c89043153438847b78f42208239ec73d0f6d206641288189f873f0c03b501b8f763f2a808d01100ed40663b58774a02f08c41bc4fc39f861ec280ac19d0259404e01484d8a0231d343d087c31f9517261f085c9098a1042807c2871f1540361db8551036d402e34c86bca0133d943dd50038f82400c2f550078a0e118a802c5850c9d400e3f087fa89b30f7c2cf84a707ed101e1f4840689af135c28284d8a003125c26a469d8d3a16cc2c64fff89520fda3f7c3e70fdd3ff62e484cb08210cbe2ee8065082d0cb61968365065d1d6640e87588ecb00240ac4311900a1d92186c31106ba0c327fdc1890de614dc1d186ff0eee06ba7fcc5271fef15042ad481b822a14bc25d47f18a86157a35dc5730d761fc4413881a9feb153431e87089edb0ed47b64ff386fa0dfc5184ff18a0213ec1d8870c9fdf05bc0b58db49fdb1b247c74feb9fd63fb46f4820d1c393fb610882191bc13fae68c8d15041e343a7f4c1c30082077a7f3c44108f1189e07481248c47189c2bb86228f1320343c441e78b6e079a258c4b10a2d0336066801e9fcb0eb41934fe381d205627f0c5750aee193a7efc7290ac13f6e28484789e7b09f43798f3c8f0f3f6c3c34fdd8b5e3d5a76ac5470a2d3b4e76a8ed70ca63b4a7edc829105d3f5e27d8fd69fb3150c2ad8fd789fe11da2b1c3e70a4e14a420445618ac613ec2b0479f906e0d643d6879e81a70ecc06941a5831606927eac3a70c9d3f4e24c86a0901f209c4074fd1838e08ac00f47058e0a193a7e7c3a707a53f3606280e29f971734207c3e1081d1c1e14487070c9d3f261f0805d08211dee3bd8813900a204a7e3c1c50bb616327e2c5db00c607c27e1c8270e8d1f4e3f087d297ef3ee43e547b98f7220943a242e999720ba45fb4fc180be11e27dfc3e7080f00f4203469f8b1a1bdc34f85169ebb06ec7ae81d69f7b0e641df4fbb87020f021fac3df07e93ee641287b89f6f3edc7dc8dfb03e637a27dcc20b03fe37727dbcddf1c1a07e46fa4fb58a0614542324fb380be3ec603284789f5f01c423c4fad87be165421683f49f57150c2ad4fa981d2049a7d3c551076e1c3a79fc3af1e7d3e9637a85490daa1c327d1c3ab0dea1afc391870c9f43155c1e187e90fd61ea20dbc18d036d1cce57e8b590e2e2d6a097c4470df21534321870f06ce17ea094c129001604ba1eec1c3007616d417e81e487b70f741ad83da8e63001c39987309f3f1bd435f870d0a0a1a827cec5570e023e6e79887e29f330ad47aa4f97876a1c427cac5ab0be11d2e7bb874a9f2707140f84f91838a17840f84f8f87621c2a7c6c32b09aa0b4424b812c9f1707142ea81f09f130b641bc4f878a5a11a27c2c6b30dd93e0e1f485d3082d1f5e16883288e731ce43eb84f09eeb062c7ba47118dea1c427c0c3e7080d3dfe1f381c30092007a7bec5af08ba102240ac52d0a2d1cf639e88149ef716dc02484048eff1f843db473f8e7e1dfa3b0c73f0ec1020e0c880829ef30a0c13f83789eef20143eb4f758a2e0d8c0d34f738a523dc622084648ee70d7c14c411f823e1dca7b7c629053106e61c981a2823f20b43f1410d823e043400f41198212046400f41a38a5e068a069c54f031a034c0dc4f5f83163d7a7b6c6f50a9a19343874f6b871a0f627b4c5fd04853d9e3da875f900a1d7a3ffc81d0ffd3d9641387b09ec71ffc40e87b29ec320a43c34f5f8a620e340d24f5d8f6e1f843be4f5b8f62209c3ea43c78a620f1a796c5731e5a1eba385c6f50e153d663d888270fed3d5e2fb861e8ce72024339482b84520a52404c82b105a2022405c12307fa13023a0c74110153d561c583d29ea70d247974f51838e07241bc4f4f8452099a7a6c7a50ed720a43b54f4b86fe29023c9c8290f253d261688f449e8f0e044c34f4584520e3c1bc4f438722044c1e24f41834a06841c8812a9e7f06340a281b68fdf16cc20347ab9e520d423a1c7430f551cbe39787ef0ae53cf638088330f1f20343c7478b905a1e2a79dc0e9003d3ce60c681b89e6f125c25d4f358f463cce41687728eef20d43f587769e6320b44154f2f87120f4a796c8250fdd3cae1e18f29905620b43d143c7831602bc1c981a48347062c08a81a2878b062c0d14351878e0d441e24f27830e147c1c081969e4b062429c839b035d3c8e2fd83730a2d) (q (ReplayFast.packedGroup 6 0x1f84340857703d609b4327854d0d920ec438686e7065900166c88fb71bba09ac2068e79026a209406d8de5107e015402e87bd0f7e1d641889079082202e4002807f15ae04ea208ce791bce01743df87d90f7a1f3c3dd8e7f07c201541358de9026e35cc8488411007211ec6f184b51bde19b42478b1b08aa19f46f5466d8cda37cc36e900b1be120fe2638918904b09ac6e441359cf210341358de700ca41ec03e8021007a00dc01c90831b92015441f885913d2216c09a882500fe35ca42cc0551bd2377409981371ae6378c0de88a700fe216241fc055107e37746b98ded212201fc13c875701751cd639a80baa10b00f4810c5a9080939fe2e185cd1cfd3d06032807c8f5b19047c9440d881a421473c87ad04d601e406d8f410baa3e4c6f28dc91bce131c23d8641163617c46ef866b0b4a37aa7a0c7ad04d639e484280db081a40840bb8de51b92131c82c8f4116221b946d79075895637ba810cddd1bc207ec6ef440d9b2240841358e79210a1eb406d907502ee11ec7e286410686372402a840d1bc941d66f090751bd14216032880b1f0640863d680db1bd237740ff8dde9cf3379c73c9020a0fb0b5c0774f41a0721b9425d4e799bce01947c190769ae33d047378e5b03fe398a42cd07d20e1209605c88590e6b1d6439a47ad8f5a3642208c02f0b8241c480484108fa3141c2ad47ad9bce1eb484687d1104a09ac82c90392116169c25b8de51bc637bc84284a716211eb63d681771cf235c23d6c7d11cf209ac23d87ad01c2424e1438fc4a11f1f3c3d94e798fa209ac032880b0f5a05dc83c47ad9b9201546f48daf1bc635cc6ee87ad01ce00ac1ef807f037a41f2412c82500ca3e0c73c47d19b221f442d4908ba11a11ec3f080e09ae311ec03c80e1105241e256bc4c71ae11036263840d15ae2c6c3df82b30622410c6e047d18fa2423c0bb908b04d601e4070847b212620a46ee50939bca0f8402e87bb2123015c0de8daf1ae63724073802b00fe1cc2847c7d120f2018c416c82d01c142162638dc8a0f337746f082031bd11fbe2d78f96896b12d43f747d19bce09ac8458065065e202c83d84170aea15fc01e840508823e04296846908fa1414070803d1f021014296844b210a40b425d84a502b61b8c6ee90790ca2123c3e88f771be6155427950798c3e0adc6f490791bd942360328f82a117422c03290211bcd422e07090871f0642262d487e108f5421e83b8de6a10b05f425a86eca107153c0da480d88a60fd22b2c56507e909ae135880ca103169483fc6790be109ae03d826aa0fb1cb43d7480d80c209ac005880c9cf310dc2158e78a0f7176420b50798cb609e453e505797ee124a135d05700c209ac6f05077886e37a211ac23505c21cda838c4531f59415e19980611bce01f40b890571f0611ec82c9021207220142e790710fc217c46ef867f1be60f6c2aa83bb15b141c66d783330b52169c6f184b9061a37bc25482ed1551415e6f4907108f6415c4149075842a377a181c303096d41ce2d78404a0e3202c6f490578406377281cc5050a1a11e2813c3ad065140862108de48c071ff43014fff812a007a7fec5451e713d067a08e6503f639727a0c203042a3962791cfab0a86419a416c47b10530a1c413c5db1f25209621584211ced208e39383da903f153c1db8f38903b1d7c003480d82b20ebc2a78f389017178420b48059f56150c82b47f382c2409a3f5c18b1e811fa637c8f228fc3173c81c47df8cb2408234ec3e70d391f761f08ffc8e0f1a0c38347db8a5a202a0cbc187032d06b60c481ac836306240d841d78376075a0ccc1870331066e0c3819a832b061c0ca43f187be0fc21f9c3df07e50fe61ef83f8835f06240d741eb837a07aa208c3e108211c0e37987028dff1bcc37f47018de61c023d6c4311ffd1de63d687788ee31eb43b8479b8fd61e6a3d0c7eb0fd11d6e3d0875a8e9b1e843a6473b8fc21cea3e0c7e10f811d4e3f087528f9320343e44783901a1e0a3e2c8230f891e5641187948f3320a43cc473790521cda3cec82d0f390b3e40282ce8fb3201440f47cf903a1f3a3a8c8270ea11cb6412872c8ae71fcc2b944f98fbe13e23cec7d909f11e6e3ee84f88f331f6c27c43598f3a0d623c8c79b06b11cde3cc8358859f1e4416740078e6e001a39ac735000d1cb639680068e771cec00350298b0a187a7fac18b2051171e02c85c6865f0fa419745c9884e17220f3c1c303cd3f160e28fc49fa71bdc7e94fcb8dea3fd202ec05d1f953e661d38f989efb0f9c7be470f8baa3e52077c18f01dd1a8637b86a08e131bd4384470d8dea1c322fdc6f50e1d067e0c5819e8343062c0d041a78316069a0f2c1c303c907860e181e083c7070c0f1440387ce100a204c3e70811128e37c85fa882f0fa420b43eb87d6128a0efc1c303bd06d60c681b4836706340d9440587ce1012200c3e7080141162a69044a07f177481f501f80d2407a837c3b11f493e9e37a8fa69ef70f9c7bd506d86da0d9c194506b827a007a834c06104d705d403e41f180c6071414281f084cb09941af826aa0cf13fc23e50658c821a42831c0f102f9418626c8f5b09e5417e32985eaa0bb1b3c26a4fff80663ffa82dc0cb01c1416627d905789fe11e222fc5af08bd3d261d68f488f031e843c0505586260de27cbc44108d11ede2a48f968ecf) (ReplayFast.packedGroup 6 0x21fc64d8baf174e11a4623823f031e06444388457235e322a5d3c36106e6099c2bdc18f032215ea43fcc7f06c20dcc133887f0a2a140c23491b3175607cc0ff8ba7213e2ef28d9c18f032208f44388bb908aa3dfc63b81f31bcd46be1f3801f0afa10122bdc1e3038615ec00f4cbd87360f02438c18f032221bc438801e97732ee422a845117652ee65dc84571979338e67181f304122dca671cc4503fa2dba662ccc5041607fc6224cc598aa07cc63d4c7f86c20dcc133887f031e064463f8ce3003e070c6624ce386c20dcc133887f18fe46bc662c1f318b521fe28a818f0a0606440e2801f07ce15ec235887f178233140f18c5a998b0f9c662823910e2114c671487f8a0614541f3846b236608ec43f51b38af60f9c8d9823d10e2115c0f18c4ea367078c5d351b184762e9a8d7c57b03c542562f08071212946b617e81e0a357023c0cc51a98c1e18542c651a78b5e16b425b51a58a3e43d23ccc5370de6061c28f8798a34708bc14c454b875e152c0aa81b6a3430ebc0a281b2836b152c0a381b482a70ebc0a981b2a33f16cc25a8f81233b02ac0d3519b8a1a141c26a51999e623ccc1d19169036218a40598480a0a3151c8288480a32f1ae40988ffa93c714dc29c89e2a32b031420a847aa327021405980e0a3231b241d8918f8a9a1c328c6c1130619462e1af9182a2fb0dfc151917ca313161435b429b876a3e9214bc29b06ce0a5a8c3c547028213528c2c1151fe945861c89160a307032c32082bd0531460638f86c71f9545fe3639044a2fb088c12251798c7e45e28b5c6d522d545ee08a84b8a2f30ed42fd4f438a563d0a8bbc3bf1e521bfa8bac0a5034145ce24f80eea2970d3c8a5517187120d241eb516f854a088c2ff808f048945b63159168a2d705341955169874614fc38051678892020a8b2c3a705720f4a8b1c08504814586089819ea2bf121c339515d8b62078a802c5812009456e2958faaa1ff0a9487f4f6f81663dba8acc7970f0a090a8abc34b07ad45562d881e0a2a71b243865151871a43e28a7c52b0fe145363918f6ca2970e341eb4f5f814a3d7a8a4c223054a09128a3c44108c5451638f863f1fd9450e32080cb08f944962249124a28307a435c832ca27f07b47f2513d8c2e18442c6513b873a1bfa89cc3351f7939e61d28e78a26f1c9c87e513585820f6a886c3930146067c082811121c213fc03c801f1fa2443406c8082a0c704c483151338a52156a894c09f225144c611482b7019619341da8298a25f1c4c2b0512d866a0acc1df512b8c561c02894c097003d449e3908560a24b02fc041512385a20c2a890c50708d1447e2d78f80a23b1ae4098832ca2371c942b05119823612ea88bc5b30809443e1c9910ea22b126c077511383ee3a42888c1ed01860a4a887c52b21c14436051819f04ce0984088910b8b620792884c49709a5441e209858ca20b1c9c881c34f07b5440608d830aa1ff18ac33950fd86960f6a339c6730e0143ee2a28f3ea1f30e941a283d69ffb0ecc7fe50f78eee06c287ac0f7032d43ce1b68262a1e3125c25b50ef86ce098a876c121078943ae3cd8834a1d315042ae50e785720e9c1ec50e5874e0a62871c3830a42023c0cdc10103353ff60638ffc8f93149c2ae445b88b61f243b750e18146069286fc261045a187286ec3a51e5f0cf479750db808a077a86cc1310d720caa86bc5ab03c143560f081df0aea00247c950d3874a0d0c1eb50d1875a415414e50cf82e23f8a866c5ab0076078a865d08d029a01f279dc0671e7507ae25681ea904f01a44135015807e40540968f511ffd432601284332131431e02081e2a18b16d40f050c38b5217c285bc5b7216d42d602290b4a02b00fc80a50958b6e012484a50c1808a16d418281e4a17f010c20150bd8b6e012420450bb874a3d4a1f5c0eb07d542e617e81e4a16f01247c050418092425a25ac047096911c62389040a16b16ac859c2fb03c920362d1880c8887110c25150b18ba617c2857c2d1065509ae1358744a09b01c482650ada15a41342ba81e503c60bd4123831706f142b612782f903bd42ae02685c70f7201da12dc2f904b542a616883ad0655429e27d84d4a14b029c23350a3828203ba850c03b00c6425a84fc5ab03c53b5624b8ed4a13b14b47cb509b8a0a156a84cc4a907ed096e12d81dea12f17542d590959f2607947a481e2a12316dc0f2508f86ce099a845c5b703c541e612881e28f7f058439cc4b3098e1ce43df50718076077a40ec03307be039c40e9034a017151c8114f5b82260e44236c5310789119e23384ff08d939fe07480cd1fc5209e14888268967016c25947d98d32136435e87d90f6939e61a183d29bcb00bc2298565891e1f343e58f651f72159258dc2d1060d2b5e2ef8f9293d308c42c649198a0a143423e48a78fee17aa42dc50b0a2a11e242cc5a5208d20fe205847a905b15fc30e467b8cf6188a412cf590bd51f8635984b68f03149c7d5475988a23eb2336d08f091d13ce2798f5b07e510462948558881b164433285ea85ff0bfc25b426b9f720172002c00500c6103403e8037101620b209dc10f01dd04d60179070800b36446ee80051cf204d402e87c30f02173402c813a83d7167c1fb413b83d609c46ef4005800a42346f241359bba09ac73c8005211a379402c85cd00ba1f0c3c0847b0b9e))) (q (q (ReplayFast.packedGroup 6 0x2fec62a802702ca013c2858511063a33d426a85c90e8a01dc213880b19a917262648165009e3ee43aa87630b9233547c8826d050a2f345ffd03b02712fee1088c0c97cb0cbc5ff8bfb17ca313a5fdcb7b17f62e2a5ffc32f18de2ffc004882918712ffe5ff8b8b16e6080c5bd4c45988a2dbc5b981f516f5322e06580de9873142c28a8bab08f9306e61c8c1b171531ee36a833098e700fc06f4c6b8e7a40da5e6cbd504222f32629cc0704222ff2625c32f16d530a6129861e97ff2ffc6144c45989608341008c44989731ac0fb8c4a989f32cc1088c4a97cb08645f24c39987231ec0fb8c54987308141088c44985332cc1028c6a98372dcc0fc8b6e97ff08641008c7a97f7083c10c8b6e97cb2e2c1068c54974705340be46218d0e18823bec5b104be078a310c5d510fd0cbe5d1877d18261754197857b8d0e21fa197c77d1826018c1978c170b3a15ec310477d865e306c0fd81f50ef92f7e5f384a919152e8e1978c1b185a083c10a877d981a1dfc60b432f868e1454285832f0efa2f7c02f806300ca01845ff8c0103fe2e8a5efc77d0b3a2e9601b807c8af7097c2bd4ba3980e220c240477d8efe0cbc0c7818d17f601840ac831f063630343be8c528eff00ec637477d8a16144449184d0865f313c010803d007600dc01c832f0b0a15dc2bf8ba3046618445d28c0d183e168c6148bdf03ae1df43bf81350be230b25efcbdf0a06144416e82ef187212e435b4ba3989e00dc5d1432f989e00dc1978ba39746145401e8503006e119431149238d0e1694858432f989e002401b859d007a145428182b70586119419785750c390cbe6278039007600f4004813106d20dbc7c9887f06621b3c197892317c9161e0c781910b0e162400f4c53982607e46164c4f80fa14542858fb297c315fc30f49238a22140c25c850b0262134c5f08c4f124633540fc8c52989f313c0fc8cc097c32fc40fc8be098df094c8ae4be58a22140c25c850b0262134c6398c6f17ca248e26384a902c2248a85cc5b5217146be0c78191038a01c400f507f816611e25d5c28500d220a45d54c258a7e06c25d5c5150a1646ba5d1c5150a162eac6128ba320fe0a148d7cf9108ed41fe5d18c250d0e036483f4f598bd63d6409a507f96d63fde616820518252e8e6128bab17453ec679a83c0974716740358ba29f5f325c2148c8e9f2301c47c84f7f8f4a0ef2662c7890f4d30966128bab975619e433e859d0a2a142c6628b6b1f5e30d2662c5150a163ec25d5c67d0cf21674034805f175530d661a8c67042e31ea61ac1fd040a325a612c5150a1611f2534c21318d5220e00a80170b9e326a3efc5a50b9e41fa2cec59d0fbe209c07047df8b3a0dcc1b48ba30fbe3e42401c347029a46ba310cc0d040e306a2cec0e5182e16741b9836106d2140c6148f7f04c230d43108295174633142d28803211a17c48c08ff70d0a0f6444182ad1446287c38c8c4091071454281888314d229bc8de848308ca29aa310c6212376309261acf7f182e33148dc8c17182609cc61a4c2588ea3092310cc1706e60d847bf82610b3a145428586210afa162423e91b3198918860728621237b063c0c883e7007a007a310cc1706e60d847bf82610b3a1454285850308ca3314310847ca377102c7bf8c17174633148dcc59d0bee0d841b98f7f04c216948d951b78b1218927bfcc290322063c7bf85150a0611940e180e50076007c8db8ba50322063c0e1803b003e3dfc60f8453083222928dbc3e9184915ee01d857aa36b198424751b38cf2187a1f9cf650e6203d41f951b184c2188a8d7c6cf0655326e2d2836f0a2217dc2c686e50dbe1a8263fc6790c392eae5d58c17171607f463d4c77842632ca62dc5a5105a17c25f6c5150a1612025e0c2090426312a5dcc61f0afe17c25d5cc17042e2daa5d1c5150a1611da587c5f71f8d0bfe0c7818b0a06144409382ff02492926028804f18ce0c6c60048f78432084464390b3188d22ee1f48c8f07ce322c28585030a221b9436f8ca3096e329c26884a7098a22ea43fc5a50be121c637e8b0e9007145428585cf0ba611da2cecc170b3a30c23d6c07f012516761b0837304ce21c42ce880316d621fc01e8c1f0a06145401e846b007200ec11e845711ee2f845f6866b149207cc5f285db0f5923de01e803b00722e8c0c5895500f623dc07b80f914521acc5224ba3831625541b0850306de144418784bf14520404522487f8a2a140c5af803d007600e4235887f17722e8c5d985030a2212e42548a44974f082462a480380e603922cec37306d216743efc0cb05311cfe39f8049007a2dba39fcb7f0076313a2cec7df0b3a1cfc5b78ce3042e3e4c2ea8c548e7f16743ef8ce30412082c7c985d5171516765d285030a2a21c401e846b06c20dcc13387df186a21fc01e86590b3a313c22b8a19149209cc5e08c448b3b00f410581f30b3a115c6608f8b18dd16760f9859d007219642fa8021031625543038a4910061cfc03d8bc103ae23dc07b8be48fbf30d428185150322063c7bf846b10e200ec010836106e6099c3ef8b5f03fa2eac7c985d5042e2ef23efc659047a2e9c22b859b0fbe2864524880104e61dfc1fa8bc116e610bc63b4bc19f2617543484ba796fe07f46378f930baa085c660487f90fe46c45e0487f847208f462d487186c20dcc13385150a06) (ReplayFast.packedGroup 6 0x6c24e3c3990736271a627c36d06be0dcc4f44c4b820e007a16ac2d50d41311e63581ea988b0c24185804503c530e616a86ad1f3d1ede36387b6986b111c2514c2985a6007a60dc531034d304e6bf81f91ae9302e71c8de703f237e2604cd931b2207e46ca49e99ea227a41bc4c078082427a601cf4d06a10c3e5e8830e98030de47a8822d0b192ff679a83bc97f31c4c7b642f585ea0de25fac121034d2fc6116844297db1b248224beb8e860f025f3c64508852f961d7837897c304c40be4bdf808241e25bfc39116fd2f7629e81ae97b7046c25e4bd586760d42366c58d0d9a07bc1944bd186da09a25e6c2f704d11b3636186cd0b192f2e07882c9061518d631a86390b192f261c883c48c77151c23e46378c6e18ec2c64bc5874243fa5e0c8cd22192ef620c8de48b971bcc7ce45518e2e1542018c0310b952ee62f0904c91ef16cc47b4b77874244aa3f7c4410fdd15ee2de857a8a232ddc2884bb3876245aa5d7c49f230d2eae24b917a901b0e1487a402d805a20325d3c03321310b3e0e082ce973b0e1c5b34a698a7e29a25ccc54320451cfe2a6873e972b14a47cb4b918ba6430a5c5c433202507ae01981ea970f01848674b83872643825bfc52f21d91f762d581e484b7010412d405b80b61f725bdc38d03452dde1f491ae96e70124845480b80e2202a0f3c04903cd2dbe1d18f331e6214fc53481af0d7204c426a4b698a3a121c2ab4b678a4a46aa5b1c525209246aa5afc52507823d348d54a6987461bfa524c6c30d9a46a247bc4010a62467a467c5dd099a105a3f7c7ef08c923360519160917702948c248b98d920caa441c391034521d629e8137035d217606480de909b02cc0d8481d8a9e1f660648f388ce73e6c37f4551873a18ac1558672876f15441db870c8f8713ec282877d8d6644623afc145075e0c9a3a6c63d1f4d1d2e1c790f306111cfe32486c50e1112c602384b1223d1cbe29881a48dfb190c2c646bb8bfa1a4a308c3b50c7e1c2a2f9c6c52039172e25582ef020515ee2c8905e8a2b42342a385a9080e4214296849708fd14462d4840500e23e047c183e18a5a110476a4023814e1872010c5a51771005e618802107c2312c61a802309b2167403883e11896008c26c859d186a01a400b40238046325c1088c468047085c5d340179896145428584810bee0f841b78511186a15ec18d8023042e082462a85b109b2167400b80091f8e079417e831d0d41008e1f0857b1f5e30046478c97149208442e08c47081e16c426c87c30b3a2ebc3a68009004601dc47b815d17cd15ee2bd8219042e321a2bdcc77192d0f862bd85d121020f8426c859d065e2dac2f985cb00d201c45f645f38dbe15ee2bd832f07c213645b5859d00da172c441859d00de14542858067090115ee2bd836f06d21754198457b87c213642ce8009213e16940f2801703860dbc28885f305fa15ea2f9c36906de0caa2e5c5cb14d2319a2e5c1fd0402321a2bdc6a10b1a184443f44d980821df21f0c32f030a17541f08b7716de081c5bd831b065e081c5bd86e7173a2da428583690a06144436f84d517321c34264887f0cf22e1c2ac8b910aaa1bf45a843e1865e0614285851107c2311c5e0831b17fa1b9c36f84d518c21324631850b0a06379c2ac84390aaa2c621f0c20d0412321c18e86e706d2142c2e585fb1956327c18d8c01037617540e285a506de144465384d90dca171437e8c8f09b6328c35083e109961a642d0857a8b9717540e288bb193515ee35d88cf0be6163226cccab0a161b94653831b1802140c28883e900e246bc2ce84d5008600fc6498bdf099215542ac84b7168106166718c67188e07dc5bb4021986200840c2862109b230340fb8c1289b31694129868717c215ea0c2c62103090bfe2538ac2830b0da41b78185064e0da41b786df066106161978b7309b20614622804518dd0616197818f031a1b7c85a817317322dbc2e5872f16fe0bfc0c280350012056426186e50fb22e52397c18f0316011c1a0812489b30cbc1b0850306de14445b384d90b9231145b786e5061e2e5425d84ab05de2b0a2e4c04918dd13661978b7f09b21b9436c836906de0ca226cc185065e2d9c01983df16e606f434385a5172a167c26c87af0f6a204c2e486df1732172c34c90370e5e0bbc2f98c2916dd1726197836106de311418581ab84a6435a0c2c32f0836248c5c1402198620cbc5f285c9039616c46378253008a46b401081e105ba06147fb873f17162d9c5ca8595086242643da875f102640d481b8b690d320c7c5cc4185986217242d8825303c20b745f291ad18de012402284bd0042002402081cb053e0cbc28583690a220c6c5d5831d10521c4426a88b90e9606145ea8bcb17b62f4421e81ab20251d2e6038c0317ba302c40e8c08830b06142648cf5199e2fe42ca90c903573d9c81a4185830a062c0c6874b037e070443a884d10ba23341c381ab0de645623a5cb5f17f21d2c5e44b5f96be2fc45fa8beb087a16fc3ec4b5f8e962ef45e28bb3103b10f4809869918d51d2e0b2804d00fe20746608ccb087a40cc3a580769173142c28884d500421cfc5b38b5f16d22d8c5cc83df206a12a4073807f00aa13243ae88b90e5917266258be5065e306c18d8c5317f617240388cd5098e109c62a802702ca013c81845c997ca0cbc60d831b18a6)) (q (ReplayFast.packedGroup 6 0xa7c15c8b5916b6282c29f83a3152a43cc52f862b066607343c692111d3a379c334866516ee3a14417883323f21e3c17191ef0db23a2a3c6c223048645647b0878c9d3b2dcc8aa8e739fd2119a6d3c1190305367e3c88339125d1e463c88999868a0f6a325c1ef0c960a5a3c8cb5b057e0ae43c8834316b226647114b67839a297a4ccca9514be18ac0e6899903c2435c0ef85750aee002403d8f930c9e354474e82051df526667398f571ce21f663348de68f232d6c4d2892f07520a7c15f82b916b2282c29f83a3074a251c1a28385152a297c111862b039a367c3c8880d13322d9c3c68519010a2ce47b08f691f2d0ea62a783a90fb1367e1d086f30ed21dac3c687968b5b16b48c4861c86470c8c7bc4bab8a5e2eaa088c0a90222067a37ec6fd0432367a6cecd9d1b4e084437e43318392007400a815906610cbe197826883370e14291819a928f061c0c48946815714c408880aaa44f1acc8804c1b8726306a912c33515f9488e1c590f881f703dc07d51db875a476a910c1cd1be5487e3678158a43b07346ef43d5874a0f5290dc54716dd486626481ae815702ac0d052178d821b2c89e469f8bba1a7a3c6c82f0f1a1c0c35c91eea3f3088c1c1873685cf3d8439b82e704853d5e7ab85f723f1485636786eaa427188c72792119672297c2ff8b58a41f16c430e409b813609a2906c3b10a9a48243218710a4171b243884cb3876232ca3c8c0f7070a061c3b682f109ea1e423b6c38501ee1db440652098a9a16342f986490e21481e36a9000a40b0d74133520385b20ca2833c4fb20cd2fae1ce8beaa4033ccc7988cd493330e140ca80f7125d03ee07d8998a3ff0f0c7a691cca3fb0cdc72c880ca3f71b3c37743d5868a0f528f7c357059247ba8fcc5750c9d47de16b832a853b3ccc7988c2522d202cc14e51f58a7a2d4214ec629053947ce2e9858c98ef0d741954795a29231dc5b347918f2a1e428f8c2e50481463e1d886c90e46463a8f7c32923db07a413d51eb84c247a62d891dca3cf07b414951e586420a4a8f1c0410fb9478616c8fd38d563f4a8efc27f20d9477601d81e4a3b73ccc7988d7506da33528ecc6cf029a40bc7c884d6a3af16ac13251d58bfa119a6cfc20d1b3d474e0a685472001474630c909ca39f1abc37851cd870a148c080819699ab0e8c66a51cb8ed6065a848c04921211db63b6879505e10aee15d83a707a947261d382b507a94436357858ca19f433c70e46a9808200fc18346a5a21a1e8a2b4c6a90ad21a928e3c37f048509161bf8244a38b002409351c38616011418451c18a7e0e8c0d74c25874630928dfc52d08d6143425f50c78722431a8ded1ad00760c1a863c113218e45828ddc64120452bd62738af49f3b151c7ce51b98c5202cc14b41dd823a07741864beb97d61c028b3c22f22cd46ce3a08670a35f111c76a50f7a2d20e8c29f90f6a35b0c1c8ae81e2a3570b4435886ad0d99405e37c90168c8f191c325858ca33f18a48b4519d8a5a3cda8c3c03f00820c328becd191a2207e46874d959b2a45aa647c5310722323a8bdc49f0a2d45ae1bf83c2a20f11f423d8447220d0486359852f0241431e8ae90c7060d35d629f83a31e663cc46ba51538762454a8aec3070b6a0c2a895c6231c1d448635c84daa2330ebc1944be585a22f92090c1211e6d444e18485b1188944367988a68a1ff31dc12250f584460902879c6f316b53cfe29684629d23153c79f4d3998ee090269bc20f1d21348e69b8d23041e34e2876d07921b32b5c19550378a1e140425c4e65a06e34546fb82051c3939667a683c09a83148c86c4d259a4a39948898d409a4b349410282111cb14386291838121b303e40cb50cf83f237da861d0ef07a934d66a28e9703ee39aa692cd2503f234d27fbc38f03b23fda84cc5db0c9d0b5624e86c10d5a0b52845d13d186a1632840c64d05391dde1d1853f0eee45a2426c53d109941e61688326a0d737140ae8dd6a0bf41345be8215171941365bc8c89043232626b5cc8918d208045bc4cff8a8e11da67ec36d04c133ee6b58d3c8dfb33ec67e820f19fd17ee2a6873f0dfa17ea81dd03b041a08046ee503b9a2207d46875037a06e080c1008d18a06f37ec10c8d108ebf0bdc1bc41b3828a06cc3af50359d3e34f41068e608bbf083c6ee41b38656177c7c98069036540ce1c781d9023a0c1a80ec2d120271b241944ff7806e09823a5c1db0e950ede36483b69f67129c7774faf8a762dda5fac52f17e93e9e31e80d09f3f14c47cb4f9da072134a6b5cd3303f235aa6bfc71f193d18361688ccb1e921bdc7ce46098c5235fa2b3c60d0ace18227cec2d11e920eb437c86cc9edf151c4054f678d66046c1864f63a16e119a6fcc38f17a20c1a6f2c61904c918163fe86049b2b33148be4d938dea2d6a64fc63d193d36462a690229aff02cc8114beb97d620da3bbc777035d35d653490d9035d33d63d283c299c70724614482b83de20aa66ad1691ede3092667c4fb2241332e1c781db0d620c22660c14320d532ce38986c9231d306e0578c1a994f076c358830c81a31c7c7f640cd81a20332651cf35035d327e2a685fa9037125c40d4c9b873e06c264bc18f05a63d12649c1d9022e0c32647c11d2339321e8be8c778f121dba635c06d1f25319e7b1860698c3042c08e801e98ab3d341e14c539e6a) (ReplayFast.packedGroup 6 0x430e18682d1123a2c7459380f1199646347b3853b18a6261c58a913b0a46472c4174c5598aa3c9a81fc2d119953ece7d98efe9f370d6c1ae903f10160c9a6a8c6db0db21b7c2f785a91a522c046a88b230b563e6c5a384df25713e6e7b38acf200e0cd45ac84e316a6388c3638f5d8e322d726a8cb23126613bc27384ed16b22d4c9568b469a5316a42d285ef0b561b7c36c86db0bc634a232acd531a9e19546a84d499a8e106c6a44efb96421c545934d618a721c542ab8f9b14d134a67ae8d29164629046b092af1562073477d891d258217fc5868559257a2c84367928e9df70ce477d4e63839a0ce47314d618ac22c841ed8f5d1482036c23392af161a2ac424392a09a5334a49614d5b8912121459c4d299a5215847ae83db255e036c2338d5b0912138c6f38e3b258a28c452d92b70d8e1c545324d5b94be2b3459c81cd090a379a694cf5d1a52356c6b083db0572430c95f80751a1d4afe95f892f0ab2401c49089270bfe0fbc73d52bf89c61c5449586c7126935860e692af12124b1495f4d5b91fe48ac2768a5f200e294a694cf5d255e4b040c0903f1cee34a49628a311ab6106c6b082eb1a91356e6ad82eb1a8d4b162ff81cd157a156495e8acd09d22b0a694cd29083634aa961c56116b2138c95cc6cf16a54ac695c8d5c9cef10cc2138ee7041a39da790d2b11e414b060c083251cbf397c6978d4f03ea34ea72fd2c1041a080472f52c19ce207dc74d52bf9a3605bc70f4925924a24b4274891a9ccf084c1068e668ce714dc33952bd8a5a12dc2868f3ea57714b425b50c3a18610cc95cce7d041a3bba861cd5d1a66354c20d81f51ac63e4469e4f5d857e430a78ecde71e163c7495b8035094e3d741fc52b79bce3c741758ef6a56b018c7c952b38d9e202a830c4a720c1471600991c4a1870e2c86152b1894e3c3a957c38924e20f5a956c52721e1401e29392ac8ab314a48038558a55b12dc282855ca5570e941a283d2a03340640d752a9901a406443a52a7856245aa880c2d1067e4402952c2b1077d4a8e1da870aa54307346f3479f8de6088c3cf8b76a4fb01a47c54d9da4fa11ea37ec6fd1b394a4e22f84bea03b0d0480e51a587024a4a5f3c23117cd459e1c291a4819f033c8b3529f86e6005c2fe836104cd0fce1ef83f2a33314fc8cc45658832159273fc0671cfd1fce1ef87f296c70e1c5b1528b931a13744c5490f921e2b54275890a921f13bc274890e8e970e0494545a78b4e1d2a812c54720494a7656e84ef12294a6e2a780c920454a6618484b5060d4a5e23e844901614a561c38198a5270e1c51c529188ce09948a490b6a51f4a3c58e84dd16294a3e27184e916853d9e1a68f66a51b004400480b0a51739640cc50a3820e428a944c39b10e93eee1cd8fbaa50f202c23d52858a12144c23e44d38a8e134a941c06f082d4a062f0858ca4ff1374548527d8c76105a778cd47083a3522775ceeb083e3bc2845c6b121150c3e1878402a117076c2dc422d8b1a08b4845527b8a6e3e8293cc3811f4149de2ba8416a4eb143427f84baa4e70e1c0cb46738ce6155a938c36506b60c226bec4571af9499e0e1926685eb349417a8c9916f20814634505f873a172a826d05f209949be284851308ed3f3e1c48fce97eb0e445fa413b893604ea5f2c18d17c92d7e1c38b5ea4db42dc1288466a0bf417c1098217196949ae29b8556a4d30e040cc5267838e098a932c51d0a362b82931c5b10c4949867038d13040237d292fcd131c1a08146fa50a3893e428a92ec5a70b560c2292dc5a91f01496692c892709ca2d0a92cc4eb09ba24aa92bc93509d62d2a92ac51f0a3a146c4c5430f80920c3a929c387055a2d8a928c39119c60c2c18481c318c1493e6298cbca49b1014006858ca49727744d88b9d12790286050801e85a70ec4193413b85a604ea924ce0d1bea080c70351b78afa46da851c2d32145491e1cd83c2a48b147c28e8992a40701a490150cfa19e3782600c38f1801490e09f8178a483147c28d899ca47f00dc070523d8ed62e7291dc39f14d548be24189eea407153456b83b10e2140968128476a2b300340584e5d8b5e1002625c039189601f272dd159245d1b461d886d12405012e08b804a98a70e041bf895c85f30e6c62942f585f20bd2691ce5d2476396c0fc82111a4548ee72e82190406348a72dcd27040a396a72ece5d247607d41068d22a4773a640fb8d4c9cbb39bc72e82011a590c3e1c78043008e0c3a91cc2d3247113362668470a473041c077523780ce01a483c523583ea377a919c51d13f148c628e8ae898530e440c58f5118520de2397c0a50e5d48be4df82a1136148ae9158a40a45b29fc2778902a45713bc47f52298a720e6c08fc557023e06c28d9c51d0a362cb28c4c0a301c9456615382ad1359370e69f816b1b8533567988f3304520adc1d68cd4836b03240da510d8d5644328a4c441014e3e1a8a0cb9d1e9a45aa3c3d1490f0e2dda16fc3990a7e1c5c37982b106fa088c5bb882f106e3d848fc8743238e0b7c1df50f38a7e3ccc798878b035e1c0c13d813122813de61d7881c9ed30e741cd8a0c903f032440f4795811e17fc3ca4f57873e21d277dcde121ae38723c8c2a10f211e368c8878c9b3f46cc419478da2a21e323c8c22304f51e3656683a50752251c3c883331b3e434c1ed837b0716)))) (q (q (q (ReplayFast.packedGroup 6 0xa2c23c48b391662ed6205926e916730142fe805b198616ac65f8de30df20dd437b83630386173c2c6800f03c633445da826708aa1a044594cd180b6330c2d5882718e22f7c64681fd01aa2e02602c40b17a7144c7ed405b997e378c5b685c100b62f4c76187c10ff630146468ccd081a331a666c6f90b62094c3124c0596da085410b866f195e2e041ee8ccd0bd5016e2e08cbf16da3b1c6468215042e07fc3378caf170231c41ee831d199a33442f587f51f72016c18d8c049d8f102c06c8b81040a31c4413926e9d8701648254eb7904e11e2754c5cf24dd3a067e3926e9a9300bc6a44e7d8c3a19e49374e7785fa40dc35b473982ce1ce2734cccd0b82400a733c7b103d538f637c86f5050e42626c7c045216534ce6b586e719592db66c78d33184e109c5b64de38a26140423284d908c5363e6c7805f0a1234cc28984788c17182c7bd4d8f807601f469985010a1e350c848877d216d350e6a1842b0836334a6a1ccbb084232fa699cd431846378c6c7803b00ca01f41f486f90a260ddc28485010a1e070c2db9091080e357434f811b09760f746994de39a86359c6f18cc31ef6182c708cd67038616dc6ae8e0998fa07f464c460b8a2614042e4860b08d1378e6a1843b040a32fc0e185b71aba31e26c7cd67171a10dc5c44d8b96ea07fc5bc4d439ade0fb46a14d899962080c63c4d6f985e359e0e185ab1aa1358e01487589abb1be437b83e92501356e3378b889aa31be437b83e923e5352622b83f49a8710c421b8cbe9a670dac1b883289a631b2c2684d298df21bdc0e183e70b6e16322ccc599094e11441f84ccd8b2a164c6664cab8e3244ea15dc72706960aea000c41908a2166c207800107e931ce2e7867f0be1318e32b85f5047e181a603d17d042208146ee4b9f807231ca524c36d23c9205631585ca901f0e6c29c8fa083a307442e885f08fab110440a477b8e72131c2b784f10d4e203c3ea44c180c200e4260473d8ef62e7c6b146558db6195439e803d180e4acc5244c078db60fe432a873d007a1b7c02489229493292421384391e2529266b384211ac5248e81a820118c5195636d8655124629225cfc4331e0929265248d5d0856359a524c43908663c2a491c6db0caa2924491843907f21b6c7898ced0a2208047544923839e3e04202852d07f21b6c5cf8d630a2234f460389231f2e182c631c1f51a65301e36d8b9f0a2234f41fc81fb1a89292621084271acd1dee20d84271ab9195632a873d8db638c42158e408cab073c2e885f107f21b6c7c084050a5a1cf432a8ad7219a1dec7cb8687040e292256bc6192291195639e865494933b446558cad0a2919560e7840507ce17442f883f90db6036c0538655219a1dec10387d983ea3a5a3bdcc6518c61454740473d8db610847204655838a018c56b86c3149218dc349460b84a22dca2b8c251180d15662e68fc887f31b6c36f8e2283af17fc71d41cf839e074469485a90db21b6c3678af909be138c578900715f9073e0e88d510b4a16ac36f86db0566073c0eb855907f20cd419d8a3111fe3d9c3678a5309be296a2acc1d71aa207442d485a50dbe1b6c15983f90d921cf438b8ec908563b6a1fccebf1d7619a475b41d7839e07446a885a90b4a16ac2c786df0db21b6c30583f903ae1f6432a877b090a15648528b388ab315648038b2d056e15c47c88e5e8ef73ba42198d4a8ae31dec33485708fb30cd46a190070fb21dec38b86c90e791f6681f8ac283af1c6c27481d687f31b6c36c86df0b5616942d48d5103a2073c305858f214a036c1fc85610fb20cd46988d43a07e2b32698c4890e36363c78584571e391f663ec8b39090a3ba422b8d888fb3122438d8ef68ef73ecc6c5820d1c111cf619a903f15a11a8e81d8de11bee07dc68a46559cee35220ebd2b1086634cc6a98d6f006a0cd42b4877b03ad182e3058a5309d2158452f460ba00e297c244871b256e48ac7b38a30839f354415981d11a5216a42d285ef0b561b7c36c86db04661a8c3ec81cf058e182c2ff823f1a621cf4244871b1dee08346b380db1b1d182e1fc8e5f050e350c30586549a87083468d4d318ab2401c596473d968a4af459c43f981b615842338d5b1c75073e0e88d510b5216942d5858f0dbe1b6436d81cf1d8e3aec733841b1a863b34367908c839f073c0e685ff07f219a42158ec887f33b6476183f90e7a15a23eccde30fb234c473d4de39cfa34c62158de68d4735440e885a90b4a17bc2d586d90db61a8c6f182b30866129c6988e871c2239a26c5ce7d094e3a2a351cd51056607442d485a50bde16ac36f86d90db61a8c1068d8b1e4238247088ee3094e3b22708c23301b6158423384e92421382695884a71add362e36d86d90dbe16942d48d5103a20acc351820d1b1638242538e109b17362c21584a71c79362e715823f0cd2362c06d8d568d473ecc2b8866908563bb2305c4331dd915c677a84a71dd107466948add0db61b6436f85ab0b5235447a5833503a2430c38b8fb283a31b6c36c86df0b5635447a5833503a245dc73a41d18db21b7c2d58d511e960cd4861871703a207342d485a50b56163c36f86d90db63bfc7778efd07ee1ecc3da87ff10261a8c2b8860b08a24ada7a5cf4b22ef1c5c861c6c9164d3d2e55882b30d721b3c36482d1163a430c5938ccb0a760cec1ce8f4b22ed) (ReplayFast.packedGroup 6 0x2db40078cc318fa00a42cd845107ea1ecc3e78201196a1bd4246848f0aa619443348cf707a21caa007c001001e0814638400f8082000c0008de308a2081410c8c6d0c0a0162001c56f1ace00046f1851300063334677820519023e442f0807110520a146ce4003800615bc6b380010386326464e82050b62357463440038ade359c1f480011bc61bdc0e1821703fa33bc63e828b00b6178489e40018082378c0008b6d0386003c2d58d671976000c66c845124de1be437b85cf114a1632001c0011ace32ec2d580411bc62db437c86f70dea070c26c828b00062edc3428cdb08a6337c452858d0ba221c466e400f8002309c007840d07e115b60ff8b74881b103461983e91bc61be437b81c30b6233346ae858d0bb215ea206cde30386103466385b1199a357464681ff18e110365b685bd0082196c2ca85eb0fee3d9409a8de3038630cc26c85b1199a35745d643f1801e0fa40208de316da1be41ba86f706d6070c6778cc309b216c46668bbf1aba163464c845318fa1764678829504e629da007c00f081a30bc611806507e23e442b685999052164614292848adb0fc42b681c31aba16d461d456d83860fc46ae85b50a1e140425b804108a219942fe8de30ada1a44329456d894e3e443208b2a87e3010422886650b2217f41f48de316da1be437b85010a1e070c1f8857b0bb216342da85f518d2321425b8599094e078c3d98b2b0ada1ffc34b87270c0e0ab457045f58b8607fc65281e383c616622bdcc8303fe32821f8cc3700821144332859107e2305202cc05919090fc62e181c30dee1be41f485d90b1a16d40208b6d07e220947d643f196da00bc4128b6d07e2129c06d8bc6881b003c0208b6d171a2e4c5c0866508a215ec20687f90f9e123a2bdcb8d0b8616fc5ba8b9b00e220a418e904c801f01045b6800f171a2e042de857b16f217d45b081e3026917d631480d7250915ee020800f1702114432b86290bfa198a007cc23001e15ec02041e39eca078a2bdc4510b22195c2fa8b6d0af6180c3fb41e38fee1032007c03b0082195c2fa85fd16da330c2cd84510d3e32643d881e317be08cc0078bbe8f6316d46798041198611446f180598a02143c02c469f8c52198e6f18b6d053e1a445854653894e2caa302c6f70b6a430473b456f8002309a2b2c217192112b60ff8c14808300040e18de319a6359c670804119ca16c46668d5d192a07fc63c4041808208cc65f800119a6359c670859516da194c2b28cb10002334c6b384ad19c115960008cd31ace33842b28ce9008208cc65f859516da15bc63c8071063a33ac34c85bf0c0a339c4148c950cce17ac3fa88190d7a130c83d46058b2a18122b7c00119a6359c670856519d201041198cbf0b2a2db42b785750cc6194e67386058bea194c2bd86050fed198e6b38ce10b2a2db433187f71eca35245dd825103fe3252331c5c30df21bd42f586510cce193c15b8c948adf359c67085c3037a16541ef83e916da1be428986f706ee142428081c30d3e363c2c68ceb17de176434c81eb1e5a339a2b2c00119a6359c67086f7038616d48608d5d1cee3622020cde316da01045dd805b19ca32fc22b8b0c895b085410c8203192a2e248498c7880b71be49314059896e129c59640418002334c6b38ce1197e2db426c80411fd233940f182dd0b6a33a402c82fb17de311c02d86990cc633ac36e8cec80b300046698d6700b2338202dc59503d6311c7b2856f114d01666588219042a2e2406d8c94801f319c6a440019856016c6f1840b16da1be428986f70a121bd40e18bb5000216ac2e7858d001e427c00180590c9e032c23c405986ea0d8c340826700b2114445240598d0232746028827190207f406a8b8e80071be463f400180b600042288453000633bc26c8bbe8007000c5da805b0002114c5f94003976a016c000845108a6000c3288de316da33346778bc317be035c2da8bd91cd23b0a001cde30816144c284828b19de2f0c5de8bf280032ed402d8de300020a2c0018cef00b232643358b3a80b30a2c677859b16da38f463e8c0501ae1ec45df40038002378c5b68b0b176a00040018e3d1bc60a2c20585130a1219946408205171e036423c40039bc600041458bb500b6102c5b68bd3104e2f3c09a87af0f663ee43e7805d091e19946404001976a378c256800109b233345df8cc9179e2e82000c4ad0ca22ed402d8b6d16ca1a0c6688cef19322efc0008bd7104e31f40fe80d5171900062cd8059091e15943e687cb00061ff47b28fb90eaa000405d856d0542181a668cbb516ca1a0c2568bf38816144c2848479179f209c5d68bcf18d2085c06a8b74979f08140ff80d516f12eb65d881ff17592d962568bb50816144c28486971d6e2fcc6648b6501ae2eb410280d916c12d965e78ba1040a036c5b24cc98816144c284907e97e7102c2898509177e2ef606b8478895b19445da805b08162db42898509095a3adc5de8cef18fa166c3d8c7b11a912ef602d8b6d177912b602d865111662ed46f18b6d0b6233345de8c99095a2f5c4138c7c895b016c6f185010a1e07f40fd8b8d196a0f746c78cf3097e2fcc2568b2c977b17042ca8f58916701645de428b8df2483a02dcde308161be402d8cc30b560a2c73e8cc68517016c6618cbf08161be428985090dea22cc32886570cd6332464685cf0c9e)) (q (ReplayFast.packedGroup 6 0x310c131868b0b2200041b1850106e2143c3428b7d16e21b841848b9705d6219c2ea85f10b5212dc17f8b8090cf00045b88b7d03ea2dd2342c591000230441068c1c84c730bc1318c430b221a1437085010a1e219c2d484b7175232945f48b79191a129c2198aa8975300045d48b7d040e2dc2433c00110ce07145f18c2317522dc25f1c1c51ad5219e6a888669753000410482131899219e639926e8d0b00041b183710d09098e6178591188600041b1837104c61a16370830884c7310c2c88c2f17c61b841b185010a1e098c2d4803d210a3e0425d81710e5e189a131c3e706d60d8c1e986f71876000437c83750a26140437a8c470e561a142f785ed04c6118c43384c10b1a2ea41e2801b22b1311e2808faa97c7310c2c8836b06c60f4c28485010dea1b6c5f14c3b85ba1b84174803906c6140428786db187605c4074862702561cbc84284b698770dac1b183d30a12140437a8be397c6156c3954c2b85d630ea5f4c001191231241758ca497c7143c28484d5211a144c33f847685d300041748c4d18be0bb45f14867944e219c6a88d4285d30ba417582ef17d12ec62d28c14975300045d48c49176208fc64e4c23840e07cc6364c158d0a187a2c8cc230b22000460a81f91821308e6118c2e983331240fc8c688b2330ac621859118321a0c71e45919856306493785911f2130de10581f318f92ea60008c371752317261bc23b04722f0a22fc00106ea0d8c130845f0ff930ae6118c2b185d30ce00083750a260d8c2808465236130ae1058c2780023042611c6e718852ea611e8ba8980b0cdc3fa44b188d212c47b846a987ce0eb411482d11e92325c0c8929f0d52007c91b91e697fb104c8284bf586da0d7c18345d18ba22fce0e785f081430f9c04c80a0813b0f9c04e8ffe97df372c68a815d1b692e7e1f38b9f003e02540924b0f87ce16c4587476580161d925edd25f17b634640fe8dfa97b7085c0ff8d1097b30cd4156835097af0cfc8544bd3853e2f3e19991da978f0df48964bc5818e46825dfc229056e0a625dec37d066e0f025ddc3411ae912361c0848c8abf1404284855e976f187413248158e2a20525c7c3a5171d2ed619e87d6975b14dc5bb481587422052160c2c10e4e2e861c583d4973703c40cb4b93870e35025c7c33d215d2e361d18874971333ec0fb82111d59181e3038df296c335c45b08207041607cc74c4b6196c207d469b479f87421e7a491c9231c452e16065829696db17fc5e24b65800231442538c5e8ffb0dd43fe43bb8776387a5b0ce8d03f23ae2585c0d9000922e638c905e915f2ff494448a79cd63a140ff8e60914b02cc87b487188a611446c0482587364a9a403ce271afa38ea3fec00104c51e561c387948ff30e341e947f5a5123cd465e47cd8a3e0e0440747bd87561c8c8a547b3855a45aa3d8d23d0fc91d6e7458ee303e63ac234fc39f255119de2a6864f08f519be3598bda8cdb17a433b442988523bac6a64669858a44da331c0a517e9194e1c486528cbf14c48ba443585a20ec445c44299de210a421a8ee68caf3d340cb465385a20cf4185460b85a20cf41d283268c0f34840fb8e048c0b0ec480e46038a6e32aa2fac5291f550f9e1f388ae8b930d9c1e945bf858a44122ddc8070eb602ea2aec54507d314ac2ae43e787ce0fa420d842b1c650f9e1f483e71c4e108471245b5884e10f42198f008b33106c2128d588b1f150c28b457b8856106c6af456f837e070439b42bb87120aea2b6c2b921b915961c483d8891b0e741e0440f88aa38aa09ac135085a209218bc31720a91036031902c87e30fc46e684c91c6d0fc626384c51b9d0a2e1458db7094e36ea145c4ab095238b2142c5270ab5016602c8e0d041e381a02cc20b040e3872007c03507ed00060008c2a8007424435990b68003000469480030bba0a2a001c0590006003c2f180011f0a424202dc3411f09000e00085b71f7e000a007c0031ade00048488049216e0164289850900b6046c007405b86c60dc4359830a80b3000485b8f7b000616dc287804187ba0102007cfc100f9000e001800100b2016c00782851ace38442e48cee850b00046948cd919ae17242ea8c9103fa31d2007c05b00020164001800f19b217242b2400f8002182c000909100b6070c2db8d5d0bc6003a02dc00100b2000c2db81c3171e2e142e48d6707e1016602d840b0df200041f386f70b6e3a040008d29081a01645bc8d5b0cc22e342e78b9280b31034207866f0cc20a1400080591a51103e20680011a524244207800f1931103e2e78ca10cbe34ca206c00116da1034634805d0f7a1f3c2b6848e881b0004694840d091a103c02cc5cf00b1103e02980011a5216ec5b681fd1906103c3de87cf236a15b62258f7a891b102c7548b8c881b178c0009091001e362a1f8cb79171a35742b642f596e6029c7bd428b8bae49ba142cca103fa320a02dc60b000101066c7903c801f01cc1ba837706d6413410b82f4800717f40008b730a2614047bd80a708d100062b7800f1f2201c42cc81c30ade003c6ae858f0006359c000804116da016c6618c99005211441fa866b0cd9016e0e1856f001e35742c780031ace0004039804116da19946118d631eca1fdc10b904d063a32a42df85ea801f00042b78d67001e38241028c1480b307f463e400f800615bc6b380010082) (ReplayFast.packedGroup 6 0xe0462a48c9873a1c6493d425986b6071c0e1825904d2036c431436b838a070c6ff8ded03f2391212cc259119216242c1870706d60da42be847b20ce037c287848a98f305d426a4c2f868e4762606c3810a4a065a5d8c62b0eed051e8418583002a037c23d8417001a00540a3807c91930364431c1c50386218a448cd9f22d1218e60386e70d4521061da8bb086630cc41a3832885a70b4c4278381038a218c28f88bf112247343b587a509ba232460691fd078221041998c9085a708f44688c2f0e26213c3ec871b119222fc44888d705a61d3442f42d3a39a1da479981c503924a24792884102620d1c1694c2f8e26218c3ec871b0d8e3f2c46b486391a208f66178863047a14ac641835b18f130361cd839d10be303446e4c2f868214aa455c5890b0615f42c58527185e43c2431c23d038a14ac1a68c90847b449c11e886306762102431c1c30a563d9c46488bf09be22aa11ec84f047a43ec43181c30a563d9c1a683811192237445f885f0a76148c63d8c990262070c1a681c51c4241e493886d70ac1326663887172236235a63dc53b038a07240e186b9065a0ca4098835b035e0c1c3ba80f1239508f629581c503920d04641835b064e007400a81590a56320c1c7887b109e14ac63d8c83071e003400d823d016235e263dc08f047a22d262bc1c5068232ac196423d8a8a44ca11dc76b22cd08e611c8d81047a35cc11d8d76986f0a8c1de4c19870239648704c17984a46e48b44c0d875e07140e4815518f52ec631f8294876709e413a8e8e818f07140e383b3018d1f6638c88dc895b07140e18e6b0fb23afa137cf310f2e09bc3804185874a06121ecc53f0f3d06160c2836307b22ec40c286e709592ec60c2836307a512b60e281c3095a306464c44ad838a070c2568c3718ad0f36658887a830b06141e6800d002a01f21e6ccb517620f348814bb190f62ec40e381c906f2070c606823b182d32e6006801d02ee04923adc1c503861d6a65ac3db0e4e070c0e28ca516c132c646b85ff116906160c28cb1071a0e2465a91031122213c07b8840996b003400e9103024a21ec0e281c3112207346e08dbf03fa3412658c3d9030b07140e381c9038632c40c2837899630f340e281c30d45031e0638292914f07140e188a6976307140068015176232c46fa8c7503ee0d3c03e8d1299630714006801503e6081c1048d111bee0d3c03e4bb1838607147db8589001a00546ee8deb1bbe07f45d88d0f220601f235bc57d0b161adc65881c320ea07142558e0103ee3472658c1c5038636c46d781f71a0532be29487f09957071400a801d039244640ac4c95992a2372654c1c50386301a652c5830afa17c2603cc0722fa37ec0fb8de8994307140e490268a5715f4006801d0b163eac2b185270a561adc45f812d051532765f091c0992f15048994c958e2e235a431c39b073a218a648c14d205d323639b8f7e99130e148fe4c858a92481a641c00d003a07240e18309060e1acc0934c7d838a005400e81c918f931e60e281c90d9e0ca263acc7518f10a7614e87a298ff0be41a84c7d864e487c1944239847a37ac11c8e0e847b08fc11e8dde98f307140e18de11bee07cc7034c75838a070c91a8df4911f17cc7c746d38da6223a2dac37d05660cd41de459980ce01bc82c457b8b6a15ec2cc8d5498e33ec40d74c6d8cde3dec7b34c6985a244fa633c39905464502630c0c92105317e314847a98a31cac70a4c4f96de1e8a0d6c131035930ae00c80131855313638c8bbc8c6308a43184b0f84522efc15b863185263d3c58782608b7716ec31846578702195c2464c4b826231267998f24911f1524384425d8c92190c2c6424d849a09741bc487790ee07344474bf78a9a3e8a245c61d0c3e09647b8441d8d9e053426b43f78b82165420e85ea805f00bc1fb43e78846122c5fb904a8103020401f83e68d9b15fc1a082d10b0215d4366400f8b4612a400745f78bee17642c64b998a7e0e8c7998f31184a1c0405986291731311e09f8149014130ee2a684470c8611f21f3c3e71e7530be1f3924c98570f9c9284c0187ce3002116c3e7045930a61f38ce2984f0f9c6d34c2387ce30a260ec3e7189530561f38c6098230f9c8864be987ce33025f1c3e724112f0e1f3921697830f9c9064ba987ce46aa323c3e70c8d2e5e1f391068c6b0f9c31a45fb87ce17ea066c3e7019927a61f389e897030f9c627460d87ce18322f9c3e70be52df61f3913c8d9b0f9c366463787ce18da08cc3e702312de61f391a8821b0f9c0864b7587ce40525b8c3e722512d961f38bc095530f9c73f486787ce3f422c6c3e70b19007e1f3801e8b230af414b45138846415c761450f807a019420b84070a130f842024371808a425a17fc03d0805098e1318591184e083c60e42e98cb604d2131c591188630bc3708263184e30ac60e4263985e098c62182ff0a261404174908506e2036c23443718a12140434585a90df21bd460a855b057e1caa174cc2f1886098c34582ff0db6164437082e910ce143c28084b700020dc41b183091585219e5b28867094e32e40fa8c8490cf32bc0fa8c7085d300041b8836306120dd4289850906d6140428785d501b618842f88269065616a426084b708d60ba47ba8685198e2f0c43384a719f1219e515896d011e2ad2342cabd146217fc56742ff985e))) (q (q (ReplayFast.packedGroup 6 0xc6c6e7826b0f6a3ddc3728e550866059425384f084d7009471786e517163952034c40d1a3d01263728e54806b0094717842f006a0c6c6e786e71cae1b942aa8e5502ca4182013c5d51c42009c68f80691b3238fc02480251c5e10bc02680291f2231ac71b8dcf02c640c2104c0491c4101a60138d1f1c4249f4024cc3d187e08341098df11c26011484f87dd05060bdc7a240278982018c7c583ad21520cac01c81c500c60b5c00f836d1f160eb461e8cdd1be200947178c3f00fa02f458780271c6e42348e98b752249009e205841b09ae2aac0e68a3c804b30f40128047004e347c0348e370092391c25a8e550412380c2ea8cdd081a018c7c98df11c7e388403e84c117ae1074175842107e22aaa104c0491c8e009c68f82091c2603642494209804a012472381f31be242d46824069804e347c61e8c3f0a2a01247234027804a012472380271be242d47108c3d0402380c1b8806904d6019e1098e12804f009402380491c8e30fc0138e370a223382013c0270092391c213820903ee08347098e031c42407c18d8d991b9e05943dc8cf880bf085c4148e12809300940248e2100be37c410881f91a3e1034701405f8b6e363a024c025008e086410782031a3e37c47018cf10b6e42dc08d81e4808317040248e36804b00947238c3d00be347c0208e3700ce37c467282051c05019e0128e4700be084468f40498b8616f47018e5100e220a2020c05f1a3e0094723804104323882020c0251c8e17046de805f1a3e10f40208e13187a08446f880492172395425587bf040a373c701806d19a1017e02f8df105ea38dc0128e470b82019c2cb80411c26083c71084af0f821fec2f581f91c06424c728865b1c7d12be0128e470b8200f425990691b9d0bd602f8df1004a391c0208e13007a0bd41078e2085eb019406c807d03f2380c8498f6f1016246463c4067804a391c21b8e3e80bf0104709877f0b6e2f7c85b909d1ef5010601280670f9e37c42db8049216e3dec02f80411f0a079202fc7cf1be242dc25285671c6e0094723842505ea3664033805f0b6e01242578e550b261bb483481e500fa373c16e815b0ef5159e03387cf1be216dc0128e47187a30fc28785e10acd019e0338d1e8fbf082c6f842f585ea37c43e7c0250416391a17ac0b3053e0bd4070456783fe380a033c025042e391a012cc3d187e009470980671c6e145468f8d11187e30f428a8d1f00e2344c1048df080cf019c0128e130b5220fc2e78cf7007a42147c0844b094a1f3c70181f31be2433466d85f10fbe08cc16e86b30ca2393472a85690ace1ffc40847cfa10a00f43e74cf780ce0094071483f80ce20fa3e7c0e100c6071403e8347188e05f23a4c2011c05009603380251a3e124e61f8c3d0a2a4222012c0671b7a00940b58cf71b32013471f843900ee1d243e78cf91c6e2e44328868b0926155472b4cf9809a01dc3a28fb900ba42ac701900f1ca133de6de816b004a019c6cc804d19ee373c037806d1c6e380c213901099ef36f40b5802500ce04c41358df10f7233860fb8e028f73366402680711c6e0fc4213903084d701cc2b880de80cf36f4135806700be01ac0348dcf1a3e38dc701815d004a33dc2138d190f721562135cc3f187a33e46f88d131c6e33847018dbd1a1e347c012816b084e09ac68cc05100ed344e0248f8320420f8485b4d1183fa380a687cc3d19c2380c02480d900fa336c709834d1a0b07ec7104cf999f2380c065927c99f307cc70980d903ee347a67bc06700d60fc23eac4990fa9073e0e791ce8cab1bac32a86f099e7039c0af813899e300ec829431386360c4c0774cef831e2dc494f4ced8e322452675d09108cd2c3e1d6835d05ae0b645b88b0e99c715246714ce98d9e474a673c3810f461e94799876b1e4a05840cb4ba986822ea266bc2a319ad0936000824c980b0df46024ce5800242521b8c00106e129261b28a4899c705349034ce180024102063c2c3018d2eb638a8bac99230d1c6484cdf87164722615c00b18552ed61d28bb4886b0d0421a4b8186ce2e0266ec0012141336e2d591dc8ffb0d8c3fe4bf18c262fc262ec00118b931960008c6499b30e8487942e787060b9a1a9c35323dd0fce01983f285bf062416f4ba9875a2ea25cbc547172d335e1cc8d94861f3974187422d8c6a08b2669c25324d92f8e1d88be28c1b0d043064cd1800242b22d3c5a50b4d33361a6922699930d1c8fd4b8186ea2e02663c3e110b606440c784150142007c1fe8fb499870b643504cc1a3b61e8a452c3ab0e463e92440c26307c121e67b38b730cdd0cc60e481c506610a5616b813f1fc9031e0538de480470a5401180c690bf071c0e486f507560de2011c29f0716008c429c72707a9031e0638293913e0a9c44340c7852a0a7c063885f2262237414f8292852b0a7c0c2886905660a9c43c8865018e2104429888105270eb40e281c7052a0a4c31488a4997f309413a91689977071470281c31be609cc13c8e151b3603640fb8d20996b08f444f4cb187563f5264acc95113d008e2c4857d038e070c130802324cd32ae2c48583038a38143838dfe8d6f003400e86b6914f07144538cab1d2e07e476f4cab83e6082c7564c99838a070c3738fb68d6f04b435b47ab85561eac8b64c558702040462a4841838a071c4204c83838a070c6098d7298f7) (ReplayFast.packedGroup 6 0x7140e49012834307ac06d80d902d2017c2c1857d038a00342c581c903860f4437381ab03e21bd40b1854d03420b1c0fb8f511802095c65c86e30a56302c0f9850f20b240e47f384bb081107ce85284bd05a607ca0fbc1c703860d8419741f180be05a40f580d903560f440f841f3913a226c243889683e332d439541ab87a206ac37a8163034203ac16341a1879606820f5c86302d106ae8ad872a83430964163416980be07140e18ca51be639240fc8e04828f034c1d482c680bf0af4443805f038a070c7028df3197607e472986811c91017e0a381ab058a0b0c15e829f038a070c34186890d16419c942891908f605a406d8f9719060dac6058c09034207ac0f881f303ee017c13c84551bba08fc43741f790ca450444241f387320e6c42a41f1857a212c423845500bd07ae4348849011e225a0d0c5830afa003400e818b034a0684287835b03d61fac25b86e318f907ae0e281c902e205dc19341698d1632a20a3c81d0356070c0b480db028e18a43418681195637cc0fc8e4883c72e2467d8e61040a3a120d5c0d902d307140e186070d16301a0b1c1c5038e0ed48404135913e1c6c46b40eb83160e4c7a8404d809a2342067c8dd0e2a235a049c5010a063d42048c63d1b2101467988f330a7e01440d7407183160e3442f406982624482033cc5d190207d465b405f838a070c6f58dfd1b2e07e413c8e430d02392a02ecf331e624704028d11d14d101363ec889e80670af40194029982200a2022c6cf200100d65b98045097900ce32080490a8e00cc06582970d9e0eb48008299063629241af837306ea00d2024c4970a8e104c698404197b61b9c70a8d2103fa381201ac2311fa627a460885ef0dd900ce32081c5170900a6297810d1e6d009e07380550e59009602a807f0e69003e0128e2f001e391c013842d1c7d009e0138d1f1c7e003c72382111be2081470182171c2600a432d86651ca2393402f800918dd00a60208e37001e391c10b8e130066009471780290b2a04d41fb8d830fee00d47b287591c9901060078e470432388410b8e13006608446f882051c0600947178595187a30fc0388bb900be096c72882e91b0500d60078e47042213646f84033801e01047234027806638dc0138e03001e391c0128e2f009237c410580351c2501260198e37004e380c0078e47004a00ec0248e13042a38841ee9069081a0fc425e828b09ae2c42024c00f1c8e00947178035a126036c06c8e511b06366471f865b116500ce0198e13006a009c701880b09863dbc03181c5004a38bc0078e470b2a30f461f8f91075a01f40a691d317ae032c6e784d51b32015424f87f3003e36f45ba80ce806b003c723803b0fbd00ce0138e031016130c2f08f6f00c607140128e2f001e391c2ca80db03e23e446cc80cf005a36f4019803b1be2083c710831b1b9e01543f9403380c60714829801f029a00be16b9172805b00e4260801f01d61352013c00f1c8e009471785c3004e37c410181ff1c42384c1ee877f1caa39340f18e3e804f003c0fc8e46801f009471780271c0600d468f804d005e37c40f98e13001e36f4019902d00ca036c71f8e371b060174804802c806700bc0248df0801f009c701802f1be2003c0fa8e20801f01340178df1004a38bc00787b5102612a43728e5505de15a2017c0351a3e013c71b90cd038601340138e03004a38bc0198dbd216a43040288e550986135c2cf84a70ab2018407487bb16e23d94017403380ce00cc01a8d1f00ce03c48668cdb071e448a033c0351a3e013c71b804d004e380c0128e2f07ba019a017c02f1b05019e7338e54806738840b68e3f004e380c01981fb1c2500ce0128e2f095200cc01a8d1f009a15c43bf887109e615543708e5680a338840138e03006a347c0278e370b9a433466d838f009a00947178c3f2182395425387391b9e2e1c8368be4809f336c86685ab038642342e985f105aa08b2026c0251c5e10ac71f40499c42009c0fa8e02806b00947178433004e380c01a8e21009242d40fb8df08093009c70180251c5e0124726859b1b7a4324028802902d63f0a024c0351c42009c7018051004a38bc01481f703fa37c470990b5035636f417e816b1caa3f0c0f540358e92009e01a8d1f1c7e01247108067004e36f40128e2f006a347c71f842f009238841068df100d200cc80f85711b32360c026807f08a601dc3a38f650ea20fd4048856b07e5012601a8d1f0636373c02780251c5e10bc03480271b7a00cc03b87471eca07ac0244069806a347c0138dbd02d20574710831b1b9d00d60128e2f004e36f40198c3d19ba37c401a8d8300d2366403f8e3f08a6058c70990931ca209ac049823f041109ae22985a30ea6200463182098c4239320b1c29f01c101a603180cb1f1500d606a8d99006e018c0138e3f006a01f41a3817c806b00dc0128e2f187a33746f885a300c6009c6de831b1c42432c71b8419174e1ebc1038fb91c26171c8498e50804f07140128c3d187e009c26180351a3e018c01c908d1f160eb41f880e902e22e1c190801f15523ce4117850509f6141c1bc8083033a2e7c1818fa8806b38fc0128e2f005210bc0348dcf009e00d46f890b52182388472a81630b3e01dc3a38f6507ea11442298e4d09b2360a01ace3f041a00d471040698baa0c6c1048c6a804f009c03480251c5e)) (q (ReplayFast.packedGroup 6 0xe8c19841138226428c8b0809d029601e40bd43cd91962294450419187c2096c0c8818f183e03141e644078196096a202c0cb2015054e09f814901390306060815288071c6446f43f786d2234a1fac06524ee101a1f9c71907810fc61a090ae87d30b147b543dd826231da1b4cfdf06d222821e7c4411daa125c0c8818f079e052c20a9108879f01c400d83fd09710f361fe801a86d317d41b4433186620f262648a68876f1b3c17b436986d222da1bac33320c501ce039843e86d3446c1b488d886e303640c0436986e2112c8ad836886e321841d7881d10c10da689788b70f020da429f912711bd0da61b488510a4a0e041cd83df11820dc41ba8f33035e04c41db87a50ed6065c87080f1108630840bd807b08050ede1c0839b104a0f0c43e82ab226222221bac38106e71e8c15983c286e30e041cd818907ca0f8c3cd879d06621ea43b48131197a065c870833301e205f4421436991be2144379852507020e6c0c483e507c61e6c3ce8331106a1ea43b487c7026232f41e1819706660da4078815f22d205f4422436b85a20cfc5d9436987be0f8c32c866108b10cc60c483e507c613e43bc81ae865f0c741438710864341ac6a2431f873a1bcc111837f19190c0e7998f31197d0bf6155871b0f990036024852f0316003217bc0490a8e14bc0c5849709a2003620a82631daa111c224800c85eb0df407b8e5903290bbe33a880922d107ce0358f8283e307c40f942e980ca40b2169c37f25490a6629b853914010a4e1bf88c8850735141008e9684d708bc041402987260692006c00d005100b6006802c84bb0034677425b801a331a040c00d01010966006888e847b0034623422d801a17da10bc00d04b9085600686cc84170034354409d801a0272050c00d01410826006822c83ef003461341c9801a30720e3c00d182907160068c10838700345f441ab801a2f8a0c2c00d178505ce0068bc082c700345d44159801a191a0aac00d172d04d60068634824f00342fd40cd801a033208cc00d0c19043600685f281d700345be4093801a18da038c00d0231017e0068b78809b00340864031801a2dc2011c00d16c9007e006869c803b00342c6401b803e003602f800d1932017c00e801b18e90076650805f038a070c5b086db0019006e006871300be008c14982330309005619d9252801b017c0068ba10309003644f8031003a0ab4011804d0a5608f40b1800d038e005400d86f5076a308a026c05f026a0132018c293003b01c40aa80eb0062017c0e280150386056407580930062017c0e2800d002a00740e186e5205a34d40268541082222ac1f4812681d7017c0e281c3095a2d84075805f038a070c5b080930b0615f48c085f082b340b46924093812600c402f81c5002a00740e1807102e605640d5852b009a072425641ab80be07140e1834118ae2d8483c86d924e105ce038815580be07140e18347095a2d84075c04d0b0615f488d85f08127017c07584ad035600c4006801d0a8a024c3e4855d024d03ae01880eb03ee403464a911b009903ae018805f038a003400e81c302e60edc1a08319063e0554092852b009a32b473588a71a6a3b94075908d10ee131476841f780be071400a81c3039340b469a4031806207dc29583410a56017c0e281c903862d84183830d06b61b64194403180be071400680150386371473588a7095a34d437286df0eb63b9417784ab0b421a6435388170ec201f4834815b1bae039c01841ff86fa23220f5c3a11e7904d642081348127024c44f41ab809a1d3409a4071876201c20b1c5610099033e1c8872e812714ac7a1823c80e341bc36483b70661017e2c4857d00be01c4049861f057e06aa049c0710cfa0b14161816300be1c4c2c4857d0c4a117404987f10099024e22080150dea153464f8fcb012211dc1b488cf08e101c60b1805f0afa00340ff8071058a024c0268f810122035c84e409382c615f4006840480e307fc02f8135019e0ae415f807110f6024c0f588d68127017c0ff8135019e0ae42c1801504123e5c06b8093114a105a104c1630afa00342968f8083ff058c02f87130afa00342b187f082c7017c3898163058a07fc8a78cb483ff058c162805f0e2607de8c8804c83e721c46bd41a1866a494a0b1c16300be1c4c0d08441195e019c8a38f3f08ce06ac067850301b6217c1c486b7117d06860b1805f0e2606ac0d083890a56464406741eb916a221c3ca884e83571c4c2b081348343017c38985890b0607140e182b9057e0f34618885f0c9e033c2af87f11ea2419c1e480d91cbd033e06788d0826b04d4468416382c60b0c15f805f0b1215f40d5861d026a14a4468416382c6036c0e281c3236e11840d081ab8b1215f424541638b1215f40d580d902c618920d5c5890afa07140e1861f03431a1c6034169811e321c5ce41638b1215f47b890670cfa187a049c5890b0619dc7f34067814a3e7a02fc05f0b1215f40e2816903d6036c0d08163057e0f3c1e5861f01263e5c1e68c3100ce3d420b1c1eb01b606ac0fb81628357017c0b481eb034206ac0b141f1900e21c4207416383d6036402f82c702c605a40d080db0b12160c2be81c50c3e1cac2958b95079a019c0f887071e4507c600681c7002a006c6118cb4835703642c485830afa162c0e48259056e06ac327872b250a300429541ab84b2) (ReplayFast.packedGroup 6 0x4c48c084351266168c48447718a961dc447747798fda1d0c3a9477189de27ba3afc75f14e51d8609884348ebf48c42a589e1073e14e42ab87e31e6606bc0988c85121d1d6e2a589e082570b54095475981f231ea3a9c2a717a91d461cc82a322d504761c8811d033d1d3616a86b100391d267f0822c8b631b7426b42838dba1352109c03b00722fd47fb41fd84263afc74f81fd1aa5084e14182130b611d1e7c8831d0636135a39dc5471f220c7418d84da8e73151c0248738881300f420446338a3a18ca39ccc6b00891cd624488148e631be48d7472f8912047a396c6f701d61ff2386c5a523ad03be1b680ef10cd1c1e41392028e0b08ac04146d9807a00e425c43cf8a8e0f3a017c151005d1b4e2a3847b08f2406c22385d70e091b362a98efb16451b063658bf28bbf433c36082030bbd1b066f481f51bf51ade7f78d0302da345235acdc302de05b468346a98aea20b2353c4eb1625199e27489ee8cbb3f8463946599da6196478a865d1e31196632c86671e2d1a7686f82648bf317e431d46998a3a2482341c4eb09de2c5233bd11f1ee116c60fd8d3c84cf099c2d882608053125c014466f83da055c81746558a3a2a1a329cf910baa31ac815464f89de2b7221ec43d0862355a2f9c5f3169504ae187812a8c6f18dc38d8f5c8c8f1924369463796061c545804635892e1f82319c487102918c634a86930bda03aa185c2d10d9e0eb41a0840d215e0c2c8e18fa88b6704d4209904e88031ac42f786f0861f10042d9830e8a8b1ad42a24621892e134403790008c1b310c62083e08c132eb450945fb928613a449f451b8a3e146c4bd45f795aa25dc8e68a9e8be713a459345eb9e663cc42e6cc250c1245a22e3c9e709d623a22e1c93507ff13bc593409b8282052c1e28867013502b62c980ad08ea119c5f883ff003917060c7917a825b011c09645bd956626240808b168b6f23b427589fc8b470df41f140af815e306a08fc539023d168681c84da815f062c29880af09631104258459f82ae054400d45978b2e2eaa2cdc4fd214d128e251801c8b2f445c40d459586da2f322c9c61b0c260072127d10b049d16361ce8c4c8b170e4c47b830e8b131b5c36e830a8b0700043af457d89d229fa238c47109a515ce20986cb09ad15161fd92ba893b1274350440d829a2f5a006c497001a134a1e2c14b0a89082616a812b0d9618e45fe412b81d608242f7908a8153125c2064029872613f424f8029078a02a4095456b8aae11443f1456989d22c322b3cac309d22ac22b1caf10abf13a456e455d892e14b43be45598c7e1eda2a2c141003514ae5098715141d145649a87151265144604986928a1f043495145099ec20df41cc822323e247e2280c13906230c4400344f9868242a2279c5f5166913c62bc902883a31bac32a81d10de1136631582ee82230e4c08844c1895612b2127d09108d5091e123824f06f112f62ff8cd6896b3db454844b38dee3e22257c0ef00350cc61ce839b140d009e1988026804b0cc401240078662001a256c3310ae512ae198873a89530cc439841f183e2201a253c6ad0d6204d2245c51f13450f7e38f83de88bb0eac3919156849b3d3c130863105b20932213c4ef1639106638a8b5288231c8c88141278a9a1c3435f812687ef1ca465743e5873a0aac7958b7687c70aac1cc8fa087bf3f2c31e86bf0e7e03ac10483cd8bde1a3201ac1df218a00d21c2c7e316d10da63d88b68856b0ad41a58fce86b31dd44178a6923821ae40988b8e86630cc446f881f10c20d6421383f686b30e1446583690dea0fdc29c835907be32141e6813108ba3c9479987e303222da445b438588320fda1b4c8df06630fdc213833108220d3c1c2848b0ee20da41fb851f032e03c41f283e310c10f96208814502f90f8e245877106d20fdc28f819701e210441f283e30f321dd464e438588220da41bd83851126124e35991008823210c20883f686630fdc1988493107a13bc44a449387ee0d641b483e507c61e6424587710f4a0e041ce83c11e4e05b442143318926129c1fb853706b20da428f83e507c61e643798775105e215c8b48331184a47045348629113202cc09886b9085d129e1fb836907ca0f8c3cc8775094e04c47928860894f0f941f183f706d21e641ac839d09161dc479380f10f4a0e041e0833302f9124e1fb853706b20da428f83e507c61e642458771105e153c63080c9103a0e5c380862908fa11240e1807b10ba021404f9269252a21aa1acccb306b2237a201c6b30ca50d661fb84931182100c389871511b216fc245877106d2061c1f183e507ee147c37985370f36210c8b3889307120d2c35982bb11120e8489a887d070e088c0cb8bcb06b1124e1fb849309d6210a249c3f709261c5446c85bf0805124e65988de89170da41fb851f030e0f941f186f30a6e13e2201c4031141073e2a68bf7024e073c38644038e260fdc8c8840288c30d343378f670d6616dc375810d18da18cc5f88b7288bb460446c44598d961b0400e4453810a17f47cb4451892e486a21fc6cf171d103e1a28822879f14b41e7436986d2234c2078850885f466c31d440f881e109e46084e91159106627188ac881f103c421841189de22b2207c18b034646141b188ad09c6232c5d5881b0b66010c284440d85ee00348cb84d286630f941f1818921d6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x468c0f6804c82bf057c11d83f088b7278438c8a1287e301143ef8713053618da0afc23b008a0fc40af858d0fd645fc3f9845b0a6e253222dc51d0fe613dc29b89bd1422143404785ff090e116a3f9cb6909de27b23f5c7e50ed6252c5ce89ba8b1b011411d83f10fee057e29c87d50fe6057c5b484ef0e9226120afc39b0fc61f943f68f330ed61d0c7928bbd0262057c3f586cf0b1a42a23f9c5390fe62da42778ada8fe725f43f287f18ed62e7451c458d86660d0465e837f12a10fc602287df07e216348bf8a130a6e2da4507458d808a45fc3f883f10fbe011415b823b0fda1d0c3f285530e56284c3f98c430b1a082c49d47f187e21f6611d89e084170d0410543f18fbe08ec022917f0a720adc11483f116d213bc1d68adb0fb21d261c087f10e9232f43b4816718911f663ec89a887e31b3c1f847f789d613bc01989e68fe71dac28e880d24d2021494f811913b11fc679383810e9205b465e43f1875a1f8c3f287ed1e6633543b5874316060e6c7928bbd0262057c1f889748fd70e6c5de8951104a25c23efc0450fab0af4065864101c603848ca8ba48477011415c823b04e70e34955423b808a229411d86ef0a56229413985b793561c544d3427385720e9c3898565114a09cc5ae8ad1068a485466f90c514ca0abc73142738e26159438a8acf22ce1da47998273238108ee452804505721bbc3ea8a1305721f544a5853704750ad65b485b68477283c3ef8b69056a1f9411d89d88fab22943ea89ab0a7214745ae836916d229943f282b50ed6203456847d5874e1fac3ec836d0a72269c5b487d50fc51fae1d387eb24020db43ea47eb8a7214743b487e3101a2e745b48acf056a2982377c6ef00891f7e507836913751f6629c92010fc62da427789848fab0d146ba46ef85720e9c8c5885287d319048d180b181c2038c01b80b087bb0e9c114918287672a7438a8a98808b011491641ff8bfe269a022c6ef03fe0f740ff88a5008a0ecc377871307d22d74532879522a226aa3e7cb9d011e43fa1f4c71324450ece1f481ff0dde0eca3e4c2a124390fa60ff88a50dde01143898935073e1f2429c82c5114a0e94367834510a60fa41ae832b026206bc27787750ed62e744c447c9914a0b0453246ef8dde011438a89330e2a13bc59147bf874a0fa2377c04503fe1efc37787c7924e1f06274891c8f7f1a0c0ff80450ddf1c4c2a382c5074a1b3c1a288530dde18841ae8f8b06511eee1c582bf25551ec62448b0c87bb229459f4273868a0f5436783dc808b01143d7892080d3100409a404584e601140ff82c500d21c9c1508e14808b01142418a7e80d301a4139c771008901a60ff804509060b04520404580d207fc02283a9139501a60ff8045114a2a7428e85390aae1f8c1d181ff068a01a2022c1ff114a147413980450f620ea43dd47b1902a0ea43d840458a3a14e41cf85570fc63ccc0d781310f7e495c2a380448f7f14e42ab87e3102a114435347bb91e213bc4f843b3914a0ea450942738e4e3902034c0511f2201a2138c2710766368c1398da08bb7176c63547b98bfe23fa3dac5ff13751a9e2a9892509de1a9a3d8c9ed09de23b2286c9bd173a2532034cf311e66151c8cc91c114d2143403442719dae3a9c1388da88f3b1c6c59d41ff83fe1e743d7c4ef16191eae4c8848912fd1e760ff89208cbb19fc32e43f3873a0fca1f2c71707c91e6638b87aa85eb0cdc17a432f876a0cba3a4c51f19cd07fe22581fe8b0740143a443018602160a2cac38f0b29118638f84608eff1bdc3ea47338c6e1cca22ec38908b908561d682148efb0e6c638420b871e082a2d0c3990736270a0ffc1ff090e120c2d0877d0e322c8c8c08b268efb07fc24185a10a961dc43bc877f0efa29fc91784510f461d4a3bec1ff0ef2120c3be477fa3021dea3bec4eb16291dee2418b268ef3120c48e4771890e1d7e2418b228cab0e641ce839b1399170e1cc839b1391168e1c08992885f20bc3ba8a6922d2470461286b90c5210ba2d0cae903fe162e2418adc8413151c2d041ff83fe4a7438c85c30e2641ba0ffc54b0986168c0ff82090caa162c48189cb0a720e6c2ab87ed0e862ef4533812109d62a2a2c5c6550b16272c29c839b0aae1f8c3f287ed1e661dac3a181af02be25922c5c9050b1623923adc2b317a9162e1cd8539120220ec470851d0aae48a43f187e50fda3ccc3b58743035e3c9c934848d01ce0154679802b01120c42104ca7303ff168c2a581ff0a3a48cc92291b301522cfa0ffc20903fe162c29b87788b1708240ff85a30a96284c29c877882bf0e04793815f197908262d1854b0412147c28e926513ba2bac05489788413152c2d189e30aae1f8c79982090742172c33986290d721d6c08f91c1085f02cc098842e8413168c58141ff8b46152c3af8699073223bc29c92290aae02cc3f187ed1e661d0c0d78751026224d447f8815060624cc0ff87cd1212238c090858b04111d7e2d1854b13c6243448b88e70a8e14741d085cb0aae047c31487e3016624645b745a38ebe1dc429c839b0b4619542ab87e30fda3ccc3a181af0262240c5de843514cd168e3b8875f0b462484363877b248a0bdc8d9477b873614e42ab87e30fda3ccc3a181af177a04c421a8abc8b471d7c3b885a30a7214743bcc7790aad168e1cd85390a3a155c3f18f33035e) (ReplayFast.packedGroup 6 0x1bec3958733059e0adc1598e14859f1bec3958733242509de007804516b214fc37d8733059e09dc4668355873a2a54566916d1e522f1a177c0c500350b3e37d872b0e66188c908835484ef26941c083e515290886226844f0aa104f640e8c6106ce04f40a181c300624492044c189011108760a6818084373184064813d028600c406e41d38bd20bba046c2ad228102261c08717073a1bcc24687a50ade088203bc3811019001e15383810a7e0e7437983c306061e8c3d287a7100230347998f310f06022404691c1036245a453480e700aa009c317862d04ee09e425580070e8a1cdc34d84ad059e074c19a821d0436179c03b42218a7e0e04292839d091a1d2c3be86570f4602340738f33004a06c2007c00f15f9054e06b90668223461408a815302f9003e02285db001e2d6c5ac913119662a5415583990bfa04444d2838107861e943d3876b0e82200422a854d105a18a441e867482230aac1cc8b830726233405184fb159a067c1be8bc7066a03c43d187a50f161e4c1d886c9068e20b4314835305e2072c134822123da41b2007cb5b16b244c43c48cb3001d04161c980230222028c0cf81050edf08ac00d84cb818a037a007c3470d92003c19a876f1599003e6178b4f0a7a1b241a38a9507360acc41d87a70e8221044d283810efa003c09884cb065a3e4470c4841970613ec4168629107f19c441ec5e9164120ee7de8bc707022b3446689a4905b0ec490545db96b6176c5ac43bb8776383a411c0790035176e5f685da8faf0b448634789903e282a2edd211104648443118045068e0b1c1598ebb066a176a3b7c54d05a5176e4d28acd22c2054c21a4355858e0acc77042d387621f5c85785db0e210916158876f0ed61e243d2824506aa0b4a0d6c0b3035a05ea415c107022e006a411c82314ba05a4549482394be1e5454a422b845644920e0c1bf03821e5a40dc53d19460f0a2cccc6101921664833907b20b10b7e2ff82de902f023c3c348138e461e32097c12f0219204611483ad2305185e2f786170d2d18c609a863086070e743b4876b060633d20d2cb9d0ed20e745e78b5e82170e445e4810b013a0692022c92f22360112406d1cd066a4122404c08f1a722e721f4c2bd07d1201e7c880b318bd200629292688f733c1c2198d64808b24bc02287291266248491187b8808b0114893892e8fff3de44774045808a24cc4978921221e1ee631187b9123a121471d4045926a1ffc4998921122a238c497839d0702011447f880711de3ff42a58903100224aa403c39d0a7e0f94481837399aa0dca400c53b07c91ffe49a89330e2e24523cec79d15d104768708b2c819b047406647fba51248ec43a47f7866e0df41de47f386fe0e6461b47f18e2643e23f5c38d21cd18167f686050bb610d22b2c2b90ac91f7e1c490f8883310645ab47d987561b2487c834518ed069e0e381a68f5f0a8487a47798066139421347658ea2272a3abca5b0ea22a42377c37f0ce7121c158880e8cdf272415889ac86270c4c04e466d8fe225f21eac38b057e1c8c1ea46259ef226ea2c8cb8f176a1d940368fe3235912a625487568b1b13945a9455985724aaa297c62920cd13e61c68852881f139457c4301858a103a105c4e516ad046608c83770415077636783ad03160e441a0821505a20b5427c866f202e00740a8816322ba077400d8309045e0c02286c22f06be14bc0d383f10186013227bc4510f4512ce2448ad287bb0dfc1c08954806700cc49080330f5d099e38a8b3a826704cc045802484770abc90e415f84762992054c5ff056202a2022c2b1228100ce02280d3006502a61bf914106aa1f3a019c0a9006623ba054c04501522fe401980a902be229425982670a3a14e42ab87ed0e862454499882511fd099e05491310089057e0228559015300cc49a815f006614540af8033008a099c38980a900890ad647f8b9d11c5099e1ee8cec82bf00cc49a815f006612cc019815f056a1f8c7988a690d723ccc8e081310fda1d0c3f387410746099c02284f70a1a13e42c685ff254e0abc336890a8b1b23d45e388f28a1b1fb43a183a311fa1ecc48944f78066057c15a87e319aa0112133c15f006624d413384b38906121c48d4267856a1f8c1338044888f03f4079802484cf0e9c15c9201045214e413383450ff1099e13388fe856b14e414dc51d0aae2da4241891a82bf1bbc019893500661de41d18045057a14e428e85570ce61f8c3f686b90e863ccc8e0813119aa13e48ed89151fe6057a133c51d0aae1f9491e88e284771c6451c415f86660fca019c04500661c4c14d80330476154c399803302be011438980eb01530af42a3864122861a5434984470bde1892019c0a902be011413386cf006645fc17b82b509d60a62019c51d0ab212cc24180330b8d12ce2ab84ef0a6e27c2133c7ed0e8613dc3ad84f70fda1d0c054815f008a099c1bf8a0f0ab2284c19d83f284cf283c4dd80eb857a0eb40c583930452028c7a78267096603ac049882a89ef1f64054c4f70a72057c0548b690d9e0bdc35340a981520e6c27b853902be01143f187ed1e661d0c79281b1177a04c4059824d0d9e13e43d9875b145d09361d6818b072608a405182b7049a2efa054c23b008a02a48bf8b028153057c11d80a915ba13b457844f7808a13ac277803316290fc61d682bd0b22)) (q (ReplayFast.packedGroup 6 0x260298009057e297a004c05300120adc52f40098012003c2ef80291ef22d6c5ac8afd14161e6454a405380a6002401482330c46484403a82b9033a2b3415c82332422188c0e68c591d1205741e88339008a01b43708e8705c607848d0814506e107861c181df96b62d6450583d9152901b60368c2f1615067683890d50f1a435c1e8812e82bb3a241e88e7080eb08cc9088623001e1cac2ef8efd00ea3a240e68acc80eb436c86b90711b8e3c7c6b6815d040a376c18d8eae80a7002401487130f1a1cca004cf790586002486b819d058a2b3452f81cd244a3782004c2c500a6002406d82c320e2080c0ce8acd16ce39d46c3868904ee2ce2004c2c50012014e57e8335159900260ce82c3057a080c5668b6700a6079c0f081df0aea00241088045164201d46a58d4d085a351a108cc2f082e0842029c2bd1a463e443288e751cde349c6f3824b1cda1a2437e805301ae361c13b83e68407067416282c30e262b3452f81cd244a080c83880d923f60012101c2c30e26067410181e722aa43140ef868d0dd20024367821e84070b0c15e819d049201146918f91040509265668a5f039a1c4c617820f03ce45540ef868d0012087e83d821188522c82107ce6f1a4e379c21d8b20833b0b141618029053e083c0ce82c320e22b3452f81cd1bce2b3452f81cd20ee2c820cec2c5058600a414f819d041f178c1998347008a2bf4106cacd1ed23fcc52f8b21039a0ef403a821f0f4d080e161820315990676161819d03ce03ec590419d85862b345908b671bce10e40ce420394be2c840e680751bce34b42118d2a833b10dc6964029903e00a2092c2c5102500a60148723024904be12b812f0406086469d412f9d5608046b4406d80da04bc106820f1ad104be6a782111df1049601482c50f1901b67388e83043234ba014c12f001e177c0ce8029056e188c9088e1f0dce1b9436f91531fda41bc7f885050b9e1914661801d164216a425b84a2805300a40ce8571025e003c2ef815b01b61bd416380a304aa027c12482691f16004c036812517de1b9c18b850b22a509a614186a2833b04bc00785df0052036c37a8269056e188c9088fe91862301c70f82b701ae1bd413f828703da0cbc8688505072a0674189426981b60b1c12a824904a2301c13483171fd509a66168bfb16d505ce38f8c3b021a3f2a07dc0fb087a1ee207dc42b086e10e46ac40638c7a018a014c12f001e00a42ef82d901f60adc9088e1e81f70b6407d812f00520b1c0b98f8b0baa31ac00483b10fba1b24195835d17a105ce09782c705b203ec01483b10d921b44836832906ba09a42d5817285b303ec141c6e7232103ee07d812f001e177c0148e1f1af2387470d866508aa2cda12bcef91a9e081474d41f99b56059468140fb85060adc07d825701f603640fc8283025e0adc01491910dc6141c38986c9001e056c1bc86d300ca01f401e85b902e60b6424e4379981600146098455157227dc5728c05166103ee0978283001e177c15b829f0a263e4418d84a90e2616c41bc80750d4203ec1a88acd0f121e8c2428f3308a51a866b284251abd144e0148c070a0f42440f88b38894713b42738b4086f32c644f58ad9180a2ab20fcc4a300520a0c15b8e4306f237ac0fc8dfd04af3f1412b4379805242441bc81f11611128e141812f001e0a7c15b85df09463e4418d84a90e2616c412b86290e8912a67f6882701bd128e01484a285072fb414144a39a36390c1028dfc86f338ec721842d1c550a0e163812f85061a2c01485ef025e3f2a141c0290c7a1c7c34642579f221c1c23d424b8a26379a031c71f0d1a1b9436f85ed0bde1c2c384836506ce141428386a1094500a637a85fd00c61d2c12b824b04a6005c1d8831706f20c548c886e70a9a20b431482c3056e0a7c60580fb00522b3207dcae515f6121456c40298e26003c0ad833306a21e943b587930506321401484a901f630344d247458e8a2b343c9c3510f4e1d0441f8789941230145a64783818a105a031c74b05861aa443f874b05861aa403145df86720cec5514063856e094c2ef8f9300c63faa2efc2530bbd144e73785131cd91d2e311867d01a2188a3a2caf515b10c9e86c83268e6f0e041f246a58e6e1a92254c4a9131d1cde15982a715251a9653782a915f512a657285a10d4902e6004812480af015c25480b88d4b3064594469b8a4a322226dc547078a136a326c2ab04f5180615f8e78838701ec0e145e78ea2148c1c387a30f4a3ccc3b58c25238249a40cb80550116021c11f43e9875a0fa22edd1bd02f1154615e8641170914260f38e7287d3032c1f444c185ae042488a41d5a0e22c2a05ac22307061f3c4048c250c02075405b80b509811406352848c89eb3fa483880dc89630d1c10e44ad858e0382235c38722dd0b9e389878c843f1e0c10f413390ea0b9c5a88ac7118a06c40d7871702660bd2232c3fd08c9114e4fb87fb16610bce0f3915508d509068e3845304810bc61df8fbd073a2a5a116c2d504590b9e29f91f4832b1dac94a819509ea142211fc0f50a0108de3c9876b032e065417882f309ea08fc11b82e6889f1534065844e8957151c052818b0961113e3269022889b088c3a88cc5238d086e09e807b04350e4e66083c0859f0ebc0d942779bce1154738400f96722bf40078f791415003e007827716b2) (ReplayFast.packedGroup 6 0x15741e382a3079729442748a3e878f11042a3853907320cbc3d18f331e6206c479280b3026218ec23c8629082a45a405083c716b90efe2a983710d4d0cbe1cc83c30702269a0edc2551ef2076c1978033077e044c63683e107b20f2c24385a287c30dac01943d9a48a0aac40783d1890e1ec21e5d25505561f3440a899f09d226221dfc03318da0d52089c11300650d5e7988608865f0aac16a832f0a720d5c851855d022649041e5809b077e13a41bc43cb8a72151c155839918a6203c1e183e509121e8c79981b11e4a02cc098900b1fce10540508b27078f1b1c10b859b0fdd0d5e19782ab0aa60dc412c8357077f2c5424487cd13390de67a383e5164d0dc644082f30e5631021abc4eb0f810cbe197855d06ab27bc27489fe865f0aac1cc832f04b20c4c18b8282865f0bcc12c89ff05560e6418bc8ef0eb2252a0edc2551ef227840ed9231062e2c0c14c8814862f48c4019834d21460e7c29c86c70532155c3f187e71e661d040d781310ae6135c20a8317006208ac415831f803601ec0bf43178d8e0d3431183170c52190c3a686ed0bc60aa433a43178d8e151c1a682d50e220d941ad8367186a1d3400e925d0dd9076e12a81db0626243c089851b0abe2bcc39a8ad486271acc24b852d096e098c13ec3ed032109661c8827d08d9076e1b5831281370b541a690a305e60e3c05686490c86085c3a6859303b6324c04d8258815b029c11584412016465467f801b082602b2189c90f05e71b1c37a854705aa1acc24b804907c21f6c31085450b0e0072178c62b11210b9e053826485b3098c1e742d3817e11e214cc48709650a0e4a18a0105321cda13fca5b097a2cd213ec53104c612aa13dc27b05560a8c4dc427b93be0a944d8425584aa299a13bcc070dce181a134c055047d01a61a682d500d2402a12cc34d0d8e1bb48cd859b08d2118c8c3925a84ab0954916838f09262a2c617927e84af0acc3e64255a45a21e4125c57d151508fe1c39295010e065c015823e849312244e04237959e1c54568421f855217a433a421186821b24169420d854a08320f5cb9314c906360c6854f03d64a6a107cab718ce28b20e1c81d06ce318442e91250385083629b862b0bfe457a101c0a70c323d8c063413b920603e4545410f8276043c076903c83d718e4220877f026a017c1fd8f3e80af021c02b41b3875e0b4419f81b283c31c6c49941df85460aac53041d586fe0a8c87a419d869a0c1a0a1c779126903260da80c90a9e31840a18fe720f6408a0c5c26304b5015e13d827d037a015a0bbc6c323c1057638c8ad0828b138c59141338d664672092c0a70c3233ac063403f8c4e00fc01c80dc81a30e6c45740b58a7e1bcc1cf822307062e743b48f331e621e5c8e08c2505920b34165813106561ae4381862f0c5a09d405a4077847a13040504075873601da00bc07b02ee12ba007d15521ae1a3a004cacd001e0ea400782bf14be003c162800900ea0344092878d07960f447af894705720afc14f8383152a282c5ad81df0446073429f862b22da07ac417883301663d843c787af06a602143678016824b003c1628b5881a304940074075801e0b14173400f801e2bf2036d1490efe164a031c4410a5a3e1c7ee8f70809b04fc8fb401783aa037a007cacd066a3de40078b5906fa018c004829f14160e6c1df87a30f4a1e9c799876b0e82013415b835516b6364c2a68017168a47341e389a4802f1104053852d22923dc459085fd07da17a400b81910ce2145c5a78629109a2462026c29f00c60df4505839b077e1e8c798800f16b2002452f806d014a14c40268a95039a01d43958b5b22d218a422080cb1ee211ec1798b911bce196c74240758012003c0318a0b07360a7c1be83bf0f463cc40368075009b14c4052818b16b245b45ad8d930882019c2a68f7109e2145c7ee9023018a02fc32f804d09560faa036ca5f053e018c1be8a0b07360efc3d28f610ed61e8c7998189001e2d6400489a5239a2d14296806d152a0734068872b16b631948e08131080e09040ea813306ae24bc11b80f1068e05fa068c29f0012003c0318a0b134a01b403ac44f152901b61be839b077e1e943b591cd168a14b452f818916b21e640ca8b5b1b2602142208f971ee21fbc2a683ed1fba187c23b8191204615fc3c14063801e014e6598732805314c4255400f959a3de457e82c31fe600a415e8009053e0cd400782f10f461e947998f311ec22d6c52f8a9514160734111824109f61732007c33500523da41618ff3057a0024328844b053e1c4c52f81cd16b62a5450581890a7e003c2848de700a618a4340806309863324497831f077a124416687a30f963cc4590820d10321c0c2f286bc80c70024161802914be0a7c15e8a95001e14245058f691fe62d3c0ea806d068e083a029c009058600a452f829f057a2a5400785091bce1c4c34685e3164208344978c2f068e075421c8d26801f088c7f9829f0bfa003a014cacd15fa1c7c02982c314be073419a802900120b0c28480631ce9014e004867d0d121854307825880530b0c52f81cd00521bec029406d915e24ba029c009058617f42848de70ca2112c38e88390fa61242014c2bd00120b0c01483330bbe0cd40688911146a1a0433e81cd0a1201b2014c2bd05860a7c57e8a5f152a3fcc0e68223001f090c7b087a50fe5))) (q (q (ReplayFast.packedGroup 6 0x4ce09984ef09d6139400e81590e9226041ec898282b313bc23189ee8267193c00e82dd0576109a00ec463003a04cc0a8c77903ae11b429a8699126623bc47f891512420dfc158839b090e3e82099c01d0ef224cc16e8427003a1de4099914d0a2904ce00e846308da054429a82dd084e0e9c3bc892102660e120a8c77911dd0076067801c82670d2c168918f08a5007616e8427003a1c4c2228f6d0c6d00760998933026600740a889a70e922c020a8c463141d04ce099801d08c623bc48a88e311fe0ac43e68489123904ce0a88133003a05640ef897d08fe268a0efc749081d0546099846304f904ce099815103be0efc3a4882513561e8c625843483bf007448782f316050546099801d05ba109c0a8897d12ba20943d183ad05a22eea0a8c133003a154c3a48371121d04ce16e8427026645fc2404133803a118c4f089bb0562154c37d839d0e560c5c30689fe803b0074499801d0b1a007422e8b5d08c6007450783a30a72269c53084290eea1dac5c9846502662d1a00ec46308ba00740a888ef126a0b74213846306960e2447188ff05a20d640f7876b08ca1114078858882a3117400e846311de24d421f8539123a13a4244856b124d007600e815102b3139452d4151803a082c00e81590696118c92c8359080607bc3b580f10d7211947fd81371345007616a82dd084e085436781df003a1be40a8415988c6056413ec4e51409056616e842702b2077e36782d106960e24358925d1f0a0c2a0acc46302b21be40ef852d04fa18d2240c4631425056616a801d05ba109c22084130a8e0564065848088ff4a2423bcf35104911b63bc8033125511161d68564845f08bc05e84450132020a0f7c2d1071216420a8c2d105720e9c1c48bb5171e07bc0f6815113d202842ce444395ba1c6459343fd8e322d2a0b1cced1269024e10a86b10d5a058c5c0805f0126110a091c52d07fa048c23684bf0932017a236c3fd0246461c8df4469a4ba3112232c3870a3e065a231c2dd01a6109a230c3870f9d114e6ba8934887f147c471443d8a5a110406280bf0142119400d443b8dea153423f442d89c22bc2213c06909ca0f1e271891c859332cc31b41e195ba122458041d783c22452034c0690cd20954034804903ae0b241c482bf1ea60d94666928e85930b24225825885932d4c1e38f5f091611745ab881509122c720ebc0490592112c3118b5314b6121c0eb42c99ef209540348049140a109c164871322e20eac20c42c9966a2d4c52d8f5f06920e2422e89a316ae0e1c28f8539031218ac5d6879f0eee20bc16481310ed62e6c2ed44278092109c495440189d229021ffc7150f2a29921f6c937129a25241d0820c84cf099c59f431f81c6038403c80a0809330bc02443138912261a024c03300d20124162834b05aa1c9c20081eb826a0c7a0c8cb4b03d626aa024c033062622941ff84970a5a0b543f080490a8a0fb400e86f9032110a60d78131087d0ffe28a83ff0e2a1a9a189c03306261f1c01983130d05108e2f686810d0e110c00e43fb857e029c072822b07d701ec41143e7941e284c39a89ee87c302040c0431f8d261a542f6805e826703c4099409b8a921bd4220852d0322096c44085c107da03140508fb480d309547bc809b00d20c7c57c83e7140a09641f583e108461c641fd442387c2056c0c488c71346001c1fdc3df16ad0f8652d83e10e261c643028b5687d70964441928e87cf01a418f8b3487c3319c4d143c78ef2247a18fc069063d0cbe581866d085d0c7e617803280d3026c12a831f00d22be4197871902422d5a197c32f15f1048638f8120865f4a3c331848b13461d241c0892b0f8611845ab83030bd606643d1808523a21d5a090c441012218f42a68fcb0e7e031423b86bf1f060f1a034c31f01360954197871302420b54034871923020f644d58b4b07020f84059900b026a0d0420043e1873e14e40d887750ed63504617893480d304844be83d915e2080c03443d98882151c16a84970a5a01242a2805f003a04d43f44069a3021c4c56e8b0307b202cc03484ed19d90f668d2839f0a7206c43ba876b1a8230bc48a43c780be1a32090c121191e02962988067014a19da197c09b04aa0c7c19783130406151c8c085f30bd61e8c3a88a4109d2294a1dfc8ff0e922572197c3130ac50c7e04d8f79063e28148c0845a863f3de4502831304ff3de41aa41df8b8e13a427788ea8227147c4a5409b8136077c0898b5283bf1c6c57c81138e2641bc31b409b81362d4c04d82551ef2044c502827f15f2077c4d1427f95f209644669161010a09fa12cc7791255077e17e848709122c1a0edc48705f9044e04d82551ef228141cf8af90556044c0ed834d13460e0463d83c301e21e8c7998be11e49076e4d187491255044e3318f5b24b1026e12a8f7903b62c0404d8a0f0226077c15380330a720d348518399065e1e8c79981b11e4a02cc0988f9d18da1054056803118f608ac078831e83bf3de412a81db01362c040898a0f03be314c922853900660d348518399065e1e8c3d28f330ed606c479280b302623e746368415015a31ec0cc80f1010a05fc03d801b224a0db41af91ac815b266c274898481373de412a81db16020b545078259077e0f1c851809b015a18a41ec82a7065d0f663d18f3122d22d721e3c3130d4d0efe16a83bf2146) (ReplayFast.packedGroup 6 0x255a07ac99d08760dfc07a839b0a7206240ad82270ea2088c3d18f331e6213a426e8f250362015411f89890de61c0437f81390f2e18bc112423f86fe4954151880f047e09ee0e681d58546075422a844c847f460494542278876089c7998214844f10ec10a89651e4a14e41cd81b108760dfc328815b09ba13a40ac914513110566798805503121bcc38086ff0b8a05643cb8139044b0b343b34159844a089c2dd40f592ba490407a8159042a0e6c29c8f331e623c94048899f0dfe17342648547132d056607a8159042b1e8c5ec40ff873614e479280ff0361056629c815909d2112c3288557091e1f2c3b184dd01ea0dfc1cd815b1e663c940d88055042a088c09c8091131104e60c486f30f2e0b2c09c4215889619440ad80fe82b309ec07ac39b041625b40ef8f331e6202444ba84dd0b9a151c4b740ad80ae03d492a80ad02b208541e583810a7210a4522887316d2121c3f187e524520bf4799876b047e3c92214c39b02020acc63d421580ae03d492a80ad02b20e6c10a842903422caa214c39b015a49540ac83c182020ab463d421582b20e6c05482b10f9a31ec2448101160905661c0820b02b228a451784870616203a0acc53904160f042ab8acf0152122455340ada4aa05641be80ad12aa256c24381bd8566203a056d25502b209ec05692550a72155c5b487aa82b3082c4b8896b0dde254207ac05702b203d40de821514a50b961cd85391e663cc479286030e021324314900b149d08561c091cd0ed61e9420241bd80ae056407a815b037a08545a383810a3e20943d2876b0332021422784ac842b056c02b815901ea06f41c0839b0a72062410a8b490de610a41728a88885322f41c0851f073614e41368bd90f461e94799876b1e4a06c411fc197088e066210ac15b00ae056407a81bd0702147c1cd85390312082c41282b10f461e943e68c7b1e661dac24480fd01e63c940d88199042a10a40124215842a230a0dec51f08960e6c29c91cd0202137427487690ed631ec79987e505460ac479281b10aae03fe02a848f0f961d543b18bfe81eb082c07a8a2b09d2289a07ac20b01fe2b0c0ad84e9155e13a426e851f073614e441280f50f461e941118f330f161dac79281b100aa153481186290c9a06f411f40ff870214e40ad820b01fe2b1456083e5017503fe29c83810736082c27480ff056203d463d842987ca16f207fc4e904162aba07ac3810a3e0e6c29c882505621e8c3d28c7b1e661dac07a80ff1e4a06c40cc888b00490f061cd820b0fda1d0c8b5830b855a0acc517415982b2267213dc7ed0e862f6202bcf7900ae0c2c2168429078227fc26e827a878310a47bc83c1136a27cc500839d03410f067bc866684f747343b5827b0f4a272c3a89181136d0c2e02b830b1ef226ec4fc80a9141d0c2e7bc85fa8507275c4d789d1015224ea02bcf790416015c04885fb030e0e042318a130de614dc1ce8283136a0c2c4e282e58ea20a8c11187a30f4a31ec3cb8f311ec20b94380852f04810c2e8dd85510c82151c9434283873a14dc8e684dd0ed23cc438086292016281213dc30b0a92281202bcf7908da0df41e0827b0bf6061c141854d204618a422d89b5138a1d4411183990f461e9463d878b032a03f407980568507195463d810113fa0a0c4e243c19ef211b422785fb13fe0df47bc91cd09d21dac3d283c1073a27c2236c20b08c7274c27489ce88b7040463d84538732272a13dc27b0cdd11162228a33239a2892222cb9d08ca2b840808aa0887f082c518443b841625ca216cf79129510a67bc842384162762207d1cd15e110363b591cd13fd101619a8cbc88072f6419a924f07e626f21fec4e314810e0e2718986846b0e0c379839d052608d41f943d987ca290a1dfcaf9077e2cd21e6c399073a259a1e0c33507810efe5488a5b074216fc1068b52876b283c24389f8870b458c2334371831e126c21d43598fca1fb43b587430ea2492a105c2dd041601a400e84c310f24a3a18bc7230c0907563a88cc503a9082e00e887904150c2e38f917885e70cfc3eb42bb97a61f8a081c5390aae2da42448a3a8177147c1cd853905624a9c63d87a30f4a3ccc3b58f2503624a5402a80e70116021c08180bb0eaa1d7215acf6f228509f646d82158de615ba105c01d02464a3a0f7c6410809077e3d187b2832313a44a9415989d2261a0a1c42f15bd048e367840c823347040128c248127375c2648ee4803b007416e8427056e046200ec2dd084e00748a28123003a024c3bc82dd084e0aec0b14123803a0b7421391450126050c049812316fe118c3bc88ef06820b4416e8427075a04ce6ba8769056a2482091c09300664962049c09302460f1c4954123803a0f6404987c6821f0ff45784093803a04cc38982dd084e024c5bf815903ba043c38c8b4b09c2082a087c2dd084e0aec5bf81dd15e2138457c4093803a0b7421380930d660d0410a8123045e0af4087801b018631a403080e28127077c00e81330e260b74213809303de1c6410592890eea1dac8a28190841705645ab41ef85ba109c00e813301260aec21682dd084e0aec57c40938e260b541a0821501261b3c02f830b0dd20d7c2f784230a21077e231801d05ba109c15d81330e26116c0acc3b50c7e184461c86c500be2f9c1e6850e82670b7421384e509d604cc5bf81dd1685)) (q (ReplayFast.packedGroup 6 0x2e743b48f331e62083c54e40b192ca02c405b80b106fa14744af89530906039e914880f04ea22e205bc37d0a3a0a8c13d880e81631474105896912a2120c1bf82a3101d01461ee805101623de41058abd167e02dc51d84e3148e11443d18402816329dc67484e3150501467bc865512aa25844ca87510f463cc430191690d7218a48e9847b10160d1c028407781223de432a806300aa050c07380fd070202c463389bd136614dc2418076816309544e689ad138214dc24180b081fb050c49f893712722534241835924d5039e7bc89e509c633a44fa40b18aae1f943f687430ed649a47938187173a08d44fd4091804a018c008c2bd0aa21904058847b002211242f08d9c80c70094048805500c6039c07e82d9020604640a2818b016e296a0c5c20b1595051629c84e301e60cd41058ab082330b6459384e316ad040e16c8a9109c629fa07ec05505b20e0c4d140e79ef20154043c2d913de138c50240779ef2396c7d04063804a015415e80e301c201e403b4025804a2c0407e8063004a039c04340fd804a0154056c263079e02b2073ca390a720da457440bb827e006a056caf909c62b7204dca37173a2b9a045c7e31e6647043f2876b0a3e0e1c23292950116039c79981890de60e8c0e08118810f00944be40639ef22784012c09b14c2015411280250136269c10580ad00c6021c05d8c670ea22ccc0dd87a28177338c547408787020e6c29c81890416138c54c82a318ce1d443e68c7b157622c43d187a5091e03f479981950f963c940d88087004d018e37a83810312082c05d854d04b6408c5478ac905461d443d28195010a018a05dc4410a9a11e423e864909864a0c40583470d920cb2056c0ad01762a6c5428b9d0ed23ccc79884511e4a180c2648a8e8177319c59e80b7157502b6056818b151e2b2405b8b54815b138c5678b25016e29f204dc025044a015405680bb0136040c0d281450a3e14e424482fd0aae28743f181bb989632120d2c4e3028b28ec0ed8a1682070e0428f85390206121c5b482fd0fc6288c7998d6108a23c942648a1c820728641f28a4c8137040c1fe8145013628f20a2c48905fa2882081c145070214e4131810309120bf412d8a1c828b0e0429c84e302070f6450b40bb80aa089401280ad056202a43e68489161a147c41287a50ed649a404282b10f9a12240ad81bb0a720de403183b10d922082056c539041602ec4a8894f06fa02b41f28b6912be255404d895909c6254a05dc8250f463ccc792813106fe14e41c180bb190a268a05dc0bb07ca26aa05dc96708a2258a012c22500aa009408180bb028a069452c81bf19c6298a0dfc20b145e0cd427b8fba834b138c51f4145828a2fb4674839b166606945aa414597da082c0a28539073606fc19a80f3870203ca0dfc1a1167906968a0829f034905161cd8abb06164502081c02500aa098c0a2840716a502ee4d38025844a01540df822717da1294012851f0176296c08187e308a2299205dc4e3017503ce3be84c90a0102ee13685391476290c2438b6901120aec3e640258a3e09b41cd853902b602ec15880a9104a1f3463d87a30f4a122407e80f31e661dac79281b124d2228c01242278a72082c113895512a202b45b442278a7220943d487a116d2264a0dfc26d044a01540ad8553044e06ec227872b0c1a296c0ad83fd03770e0428f852d073614e425280bb0562209463d87a30f4a03f40798f330ed63d8479281b124d200940df81bb0481089e112805512ba20943d18f331e623c9422789ab08a2180c26489a2844b01547bc8225141e3de41138269137602a44fc426984163de4141837d0286250449c848707da0f8c29a8ce31289089e7bc842d1376147c113854d2046018c04292690ed608fe3d28764844f195495387a306ae272a112cf79141e0894216862501523de44fc42259ef210b4312851f089e0ac45098293091227ba0efc9cf09c627520a1c51f0a3a2502056c39b0fda1d0c5e3405580aa2bc402a80ad01fe13a426e81df02862ba457c9181065d050e1058a9f239a1dac048814315f1077e274805512ed03fe7bc89e081eb24f44d889df13ba1e544df40ad80aa3de457884e913b614e428d820b0bee1dac3f281e10aad015e7998f310792470202ac15b00ae062405680f50702015421f80ff027221cc0ef8a1b066a001c1f98a4505ca1e8a09cc51f02020cd432b40ff88023e9c52a405581ea015407f8139044e02dc112420f9e4a06c410786fe844f089c7d38b2f18ce2a32113d1450736068459741398272089c05bc6f30702147c1cd853903121d4415183030f4631ec0cc8f331e62070407e80f3010e3c940d886ff099202dc1889042844f04e407f82259516077e1c081de841f13240ac41df857a0e6c0c8c347066a0e4a09cc0ff01222d2a07fc39b0781015607a820b00aa2b0c0ad820b09d2137407f813918ce22342f3413984aa0af40d28aa681ff082c07f825518ce083c8c08abe81ff0e6c1058191011a2afa02ac0f504162b0c2258651073614e427484dd01fe1d4415187a30f9a31ec2478f330f963c940d8876300aa410a07fc20b09ba13a4225851f0ca20e6c29c815b04aa064409c82250aae077c79980fe844b1bcc1c0851f073614e40c487e30fca3ccc0e0876b1e4a09a40d841918c7e1edc565413984162b4207ac0f50322) (ReplayFast.packedGroup 6 0x31ec034810113b10686006821b07be284c32a89cb13f214dc4f780030a3e120c1539278828b000c006821b028a272c1da81950a6a33a45024145800600341ef8a13139614dc4fc83810a3e061c4f78c6d090627642ab88c90fc61f943f681450ed61d0c79382e1091906561c0851f00a2283a0c5cad309c62b8a09ec13d013e070a056c48905f9000e00680ad0586000c0b9c0232311056630c9149040505161d086f304dd046e1be82a72271000e00680ad07be02b42df800312f9031e636830e800702b400682c30436204400189ab079a031c4c3896509060a9c70540c792c2168c4bf8941054e0f0c27184e90f462634228898a8007186406381110406029c8528f870006046c93a4105812e0bba056c00d01ea02b4082800c815b25f44d380ad06fa00342168539028a14649209245014e05644b283e5135645243f78613021a47840d54159801a02b42168145028649120a2c31306fa06f2056c9a7085a02b428e848712e6051412a817302b1051629c8b690fc60034898800d19aa26aa056c973028a01240564173873614e42ab87e31e661d840d740ad801a0e3c24980ac82b320544d54145801a264c0a1c0a7024f0adc82d412187360ef208cc39b034104561c38808822700041234111824a3a72081c52d06e103fe46682f28093130c02440fd978a06ca07ac38b0c01039e34c8044811708cc04540b785ba109a034c2dd00d102c62258778812f025c115409582b61de2028c71b07c5003600685bf00a20034073808b0162292c530808b1ef200340288b7b016226ec53283a3016e18cc24385cb023e18a40598095144102de28f851d12a902c6028808b04c60f3c52084e314b502561d382b90ee60252045c00d0b7e0034028808b07560d3c39181d10d5e049a045c20b00a202dc07a808b1562003401a8b23039a0d3c11d8b27074602c406c8ce90009022e07a80b7070e147c0068539031201445bd815b04160d3c01a808b039a303c6f08df309c603f407f83a30162421c3708def05da0b8c6d7819702e21da46e48f330f2e3094111815881ff02945aa40fd839a12246f3408b959e147c29c84890aae022c56840f5801a01445bd8987001a01445bd80a509c6268a05bc0f501fa00347bc820b069e229439180b72442077a07ec0fd1ef2283a07ec00d00a22dec7bc820b069e02dc08989d904760ae41f389ca81cf0eac1a78723039d014602880e714a503d62df800c81cf0144200409b8136459205bd0db20e2060a028c00d0b7e0142055c3e103050146055800d071a0d3c8b287bd1ebe3de405b8b471ef2003405587bd1ebe0e341a79165016e01442f983a3165a083454540b789d22c8c05b85f3074629fc1068b0c816f27944f88633138102c629c8183030203c4098901908c902ae055827f251e00344529241133a2d1c58a853909122d2c2ab808b902a022a04dc35f013502ae13f928f0156003445284e9164e261c8e6876b085d02b64ce84dd134502ae105856680a327e4509853700a102961a784b1029a1b3c648841d074a2e8c03d804d1ede3e3204dc0cb21c902561a79164812314d450240518896284c1da8a0f16da272a008c3d706ba1b247f687d906520524414400d801a0144008809101362bc42af800d8156029404a800d148214741058ff30a72120c2ab87ed0e861012055c20b001a28c2052c00d00a2292a04acf791376003605280910022082c00680ab06fe14e405680950a3a0dfc339839b0a72130c0ad82ad039a0cd45ec880f03aa1df463f87a302b2120c53f917f0be502b609883350ef902ae28e837f01560ab440740ab89062ac204ac115092e068c7fa817d02f60d7404a8079002d003600880911ef202ac00683548157053404840a581220144008809b00a215a4596409b822a2eac7fa80430b2d024694780550021021e26e8b2c80ab0d1c08840518022009605588bb0149004604380110166014402a809b004a02c429c871f193e0e5c0d8877514721dac5ce8ae8810f0044059805100aa026c01280cb0162024429c820b088a1da479981b1072e35fc043402581360154028801101620094031843c804b02b40128b02815b02cc1058c250eea1dac2078aa481370154028801101663de405680cb01ea14e405b839f03621dd43b5809b00223de40288055015a032c07a8539016602dc1cf851f0532047a05bca6b142a0da453840ad80a22c040588f790022014402a80ad0a5a147c05980cb087a0dc4043872f15b902c67bc805113c102b610589e10166032c29c8aa515e247343b48a731e66326a043c3a3073e29d203bcf151e0e115c6c6405592fa0146028801100aa14e4059839b03623ccc3d18fbb0702032c19a839b1e661e8c1e182a704a901563128f7900a2015400880cb1396319c4fc40559ef226ec7bc805100aa108c043840d047d018e09f84c080ab032c0084051802210b429c80b3073606c479987a3019625743a88964804b4604090401180aa0094031805500a201dc00880ff12fa02465818a3915d22e743b48f331e6211448e08a6909920efa008c0770022009203bc055015a0146012805500a2018e31e906712321c7c0b985ef234e1a32028c0250122018c02a807700a202c405b80fd18ce0e0428e818902b6039c241886d000d03f66338a64816f288412a83810a723de432a865102b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1dc7af89a3002224ac8b387690f16122c1d5871306720a840e6876d068a3fb4364862906a50046008807080ef01c4452803504b201c41d588a5006a1c4c2df87bd220645c414f82bf0572268c5488b3514b6088c23086850446073408a4071859201c4659803500ee022c01a8cb300ee01c4648814d083a1b3c8cd82b4811707bc0194071812a32cc0488033006a01a4092815f011615540384095985e024601a8cb300ef2be438c8b56806b1c4c01a80770572266201accb3012a02dc0488237012200d465985b70a3e025428a83b300ee1a7c1d4852a812b01dc04880350e2602b438a809501ea1f7c1d985b715a229941ff81cd04ce3a746f384890d9902b63898077012200d404a80f521a60e941a187df06ba0b3c1d985b70a562b3c0c380ad11aa29840e680b504ce3a742aa8de6815b02445ae809580ee00461d5871322060d3c008409189ca01dc2df83c6811705745524087839642dc8ea824280ef32cc271844280e304449504035806a01c47af82c880e300d40388077071a1fc403bc79d0162075a038c0350e2632cc31b838d21a500d6659803500e23d7c272816280e332cc04a80350e261efc0b14035804a03fc0458055196600d42df807102be1c6459f8443021e0fbc568848300ed00d601280ff0b7e32cc574844309062a9404381b902be00d49504087810e022e01182c32311021e2df8cb315d2110c08783ef154a120c038815f00ef01dc85f8e2680ef07346f381e721aa41c48aa90d700ee3a841028d5680e31c4c7b6807080ff04fc83e40718e261fac261863700af15440658641250d0126272804880a30d1475f404980060f1a015c049231e00aa024c095000624d4015805705720144139802b0572012404a8003124214e403888e311fe0da44994071874e14e411492010fc60a6a02bc095000624d4001809500a2240c001809500e22482028c02b058a13e404a8003126a00ac1628049012a000c1d282c110a60d141ae81328057000c04a891500a22fb40154051812a000c028801d1211014602b8003012a012448189210a720df404a80e700a224ca02bcfa70057000c04a89350006025448a8003003a02544848057000600ac02481a902a20df40248cd50f46101202bc003012a00744848003012a00cc495802b00fe021c0248003012a1374019808b00ae0852045c3ad230608c432080cb123215440f682bd0c9611ec83388f91f0607141f8850d25264192043c07f07d200aa03fc8110057000c04a802b126901c631989328057000c04a8915000600cc04a892b0006025400e8909009200ac02b87a3023500ae001802a80a3121c02840638bde1a5a024c003012a1ffa015c0951205009e05380e4801b14b415f838b069e0f4c1b281a106ce029c13083fb0882002c1274003800603d4006400782fa060403c8070800700340138143001a009c4089131000e024429c80030a3e01242ab8b0319aa1f8a013c063001a009c00380030122098c1e7815902062c0c28f834703c200aa02ecf331e620174612880722d1009e0138063800e158a024c29915ce120c56d40278006024400380490532009c04885390006147c2ab87e70e82001c5398add160615344168629043d009e29c851f0aae1f8c7998451004e4702024c00700922c04003800d07be2c0a024c0030122001c28f834719d200ac2c5818a80570e8c29c8557023e172c3f180b30c524a1c02e40278a72147c2ab87e31e6245b46b084c914d9001e00680070122050c0068811004e0f440a24027821a1d7c59d4007804e024400180070736092c15580ad18f62c54947810100922ac2003c027001a001c0ac8b2309d22d1a013c00d000e056422580910a72000c0c9855302061cac3068027005612241bc8a7e80572c8c2718b52804f000c0458026800f0244003802b0ee21ec459d4007801a0f7c015817f00c600ac001807f0272001c0ca808700d1065655a84e9154d001e001802b00c6001c03f4139800604e40038b2c80ff095409c8a7909062a02031c00d07be00ac031807f02ff1dec59f407f800e2c342718ce91669001e2418003030e056c454800680c729fc2418a868057003404b80030a72147c3e685570056000c29c851f0aae1fb43a18fbb06661f943b58f2701e21f8c7998f25026205fc03c807b00c6006a015c2a70fca1dac793825502022a2a013c39b070214e428f81872452155c3f187e51e661dac79292691e4e01fc01587ad0e9e09f4013414584ae000a086c5390006147c2ab87e30fca1fb4799876b0e863c9479383751f7502460ca89e1032a00340a282b705860a7c00181a3034a00340018103185e0ed404841038a9a029c296914902061fbc309843d021a408c324821700da0dbc7e9409188a6147c04892788347000c0a2829f001a0b0c15b81950356147c1f381a283570e0428f88c91425065609e800c828b0514006821b13c105160068145028600340a2881104360ed400180cb2262147c509839d0b9618a41d68bbe828b003410d89e1028a003410d81950406000c0d2c9ff034a137403441a59396283c4ff89d907320aac62a4195800600340a280a7253e086c4408159012206520d1c249139106564e589ef141e12240ca4145801a086c0a289e083430e3c66641458006003410d81450342272c1da8a0f13fe0e640ca82ab0a6a) (ReplayFast.packedGroup 6 0xf1403c825d0046003400091e323d2424416b9173021214cc269851708de012c924806d011e19ac330842b1e1901b603b82a901e5012e13886590221005e04b83eb093e01ec1e2807904ba008c00680e1002e012c00091e9004e45cc0779204804f127c013404b812e0fac24f807b078a01e412e8023001a09940d585af22e630cc013c109005a14cc26684d2802f07945db400d812e029c013807900f60fac00685790b0a0b6c0368017078a45cc22c802c802f110404b802707d6003425086f7014e012c94f8159033a01b428b807905b6005c2c28581004a105c7eb8071071632c41e9406d87d612842bc807b09f63dc47c081090d5612ea006c04b014e00342c98ccf00d90036013807b033a012c05380250aea06847b8845f1f020f3c006807083570d7467e401782ea005a0d0c0970882009c03d84fd0342029c025819d0aea07940128071071609841a785c88343104c26d85d719fd009e025802680db029c94f806d0b26029c0d88466833b012c05380e5012e0fac851819d020b05440828162833b025c053804b01c2031403d8c290341041626f808a8097029c04b80090096045c08383eb0edd012e004804b071e029c168833f060e094c0ec8f9720b2036492181048097012c12981aa809706cc004838f014e025c0dc80df036a0314025882b185206720dcc07900f603641f581c91852246491c9069060d06d61618b91014e0adc15f81b31f22037c239882d0e661cac0f141b38012029c04b847501be01e41f590a320f506ae0d580a7012e45242338ccf1fce037c07083eb07ea428c00441ab8356029c94841b1a16e0b9a0d5c0c5012e00244159149014e334c1a68df8835301e47c941a5981a062a001c003138d068e00186a48013000c0044045800601120cdc0031ed1065600192108327000c47d41918006287a0c5c0031671061e00189a482ff000c576416380062d120afc00314ad05760018a0282a3000c5a7414580062d420a1c003122104f600189068273000c563413380062a8a092c0031251047e00189308237000c4964119800624ba08ac003146904460018a92821f000c537410d80062bfa081c003141904060018a9681e7000c58f409180062c2203bc00314f501ce0018afd0a86156c001807315f22bf4293807680e7000c57e856100062bf488d800315fa15042ad871315ba44cc57480f315e22c0424284ed122a1c840da8b0313c214fc0398a730c562ddc4198741043d01ce00189e116062ba456e8b01090a0fbc57e80cb1e464164314840b0bd245a40488831053e1f1403980e281e7000c3c08afc81cf0e0482490e081930d6c84740b780062a52047c00316b101c6015804980060124038808f016e2d3c5058003073614f45668009068e1b2419a82b30b6a3af43d18f33243102de40f808f800601c4328804900121ccc5668b4f134a2d6c1be839d0a76023c50583e503222a52047c003169e2d6c29d837d0ca2032410d80d31672484452f8817152901c6024800300122b345ac8057152a0cd415383471c0d0126893808f00923a445094049809201c40478ad10bea046459f408f809201c4073808f0e2e0ac41ce914109e5023e38b837f223614ec05b85430bea3eac142851901e604047fe89f913fe023c2ff90e3066a0912080ce91021d03ce11989d901e61a147fe808f0f0e299a05bc717104a1e8c7998f31184a45a405980b681e717d455e40e7a2362d4c88d80e71d22283a073d11b159e44bc0794071935601c4748894a80e31584389839d223625cc4d380e70bea259416f8992809301240388b570202040c52d813d1409040e38b83810a7e0f9454880cb02063c8c15b8629145a0cd45f54101a2362d4a038c07114ca01240808071027a043456883810caa150c2b082850e262a745a582ab23fd01c6080804900e202262cc8faa80e317d404489bb0e2e14ec1ce83810222032c0818f23053e0a24140828700e104461c083e514410226086808913b21e047d58519021f27e438b853b0de6061c4e589ff1f5e125441788350f361dac110819a811314ec087810d07020f94543838107ca0cd4044410f8a760e041f28a67021b0adc081cfab0196416479180e300f241ea080d0fb22362d74024912f0202446c50780f3866a14ec0794101a2362b3a024d0fb1346252c88d897300920e6c4d389ab0e2e039e5e387a31e62032c8b480b78c523c8a024d11b12e6269c4d589650e2e01247d740b5858600c407240b18006282a057c00316b502b60018a5e812b000c51a81cd154502465808add13c2074c581408b80062c8203bcadd09be2bc2038c29d078501a60018acc809320dc3a1811a8057000c57e40118f1a000e008802b0006139427584ef162a00d458e40038092004400187c680930044024802b000624ac01ac881031e0ddc21e825a80671c7c302401d8dea1534057401180e21c4c03b83db00e200cc00e8011006a01a203bc07100660074008834b046d01a615c8069046d00ce16e801d002201c40198f5f0b6e022c28a833901ee01c403b8345074a1b3c0198f5f0e260f6c87c8db505720d7409487390651022e038807700663d7c052403380ee01c4389803322060ae46174077802200d420c801d860201c2008c01100e2229401a8713003a2b2c0458a5b00ee12d2045c3d500e101de01a8071114a)) (q (ReplayFast.packedGroup 6 0x1d639482b922ca0e2c33d8727032a15b41d6835d06520a4427a8deb1c1e081c70f4053875a444200ec28d20d9005e015801702a2023c159833b00a602c4068837f015a0e6c00e88751e661e8c3ad91310e65014e083808e803b023c05b801d020e02c200ec02b0732005c0a8808f10ea3ccc3d180530eb5005e00b802b0676152c058808f021202dc3cc80af0566014c090906f0316024401a8069003a058c03a81868243152c058802b0676023c08480b70f3202bc1cd906f0daa0244034869b030e0bdc0b04017821200ac04782b302420b1c00b41098056152c058808f05660cec8bf80af0e660d443d18cd50212048601580ad06fe023c159833b020e02c409087a31e6203440a88547088205ac0348175019645fc23e80af0e66467a0bac08f005602dc3cc809120de02ba0b5c0ad05ba002474e823a82c3058c276808a82bb375c0b08dc4821b057408783a1021905761ce83990201054e1ce80ae80bf18542d9805e828f06340b1413b8c2e18c208ec3350279041e0698107075200ac328811d02b21c5c37d8c50823b007c32881468227007c7aa4107903e02ba03bc1370eed00b66ec81651a95008e27e909a803f0afc039802d01b2007c79186290ac21c4c2a182850bea443c01182c3056e0a7c7bc80770b462cec2d083c30f461e94798876b020e25040d08960820f047402240778ac21c4c2fa80450a860a1403b833b06a21e943b590e10e260d443d2876b181a04ec5a389ff0f321c845a5407786761c4c1a887a70e8225944d38153130d007e7bc82c3057e014c15b80b7057e00ac011802d01b60364004811300ee1d4c3d18f31020e007c0ae806502a2402c03e803d08ce186c116415d9fce11ec2a685470c5205748b48144803f1d4c3d387410f4a1dac3d18f31056e000c19d80d90586061c0588c19034a03c40b5847b10b6416481c862922d2058c0a880af097612e42a386d309a2191c398801e82d7008c0b5806502c6054424b86d900f905ae16180d920ce18a4047818b0116054e242821e82270e3c04b8b83033e071c0329058820f0cec0c383810fea02c203bc023023100b6011802d009701142fa8118805b012c2b0872100963eac2b085f5005a0b0c15b80770dce197462d8fd702a642c203bc2b700963eac083816b0046150c14291c500ee00b473282fb180d01de7c888291fad012e0168107057e0adc161802302d60d0403b872b0e6605d43598305238a012c7c5811282eb1bac2e886f082d7041c01680970146132c0e341138e561ccc49141078d6e0d04016c0230012443c2a18fab0ac20a14281871302521adc016831506320c6c089808984ee1a8a016c1f902d605846844023804612c40ba82c3005a0afc0448aef15b6137c57b408982ea00b41618b47000e067404481ab056e008c0ba80070bea06141618b3b053e041a0d5c19d02ea0b0c003910f1342137c4c2419d804612c2083c5c3141e0e04290810682eb001c15f8073033a3eac28c85610e2605d48878023056e0a7c1cd81ab0702041e1e187a30f4a3ccc3b5810683571c4c2fa899312ca12142f4872109b226aa0d0d16d0e4226520cecf7902ea00b401189ff09be12c45024175a21e008c15f829f1ef215847d587130a3227bc039839b1e8e0f0c3d187a51e661dac4c38107873649a40cb808501e206b406f402d805a149c003402d9f56001a011c00701b2036c0c7870507d605d40838023056e0afc617802c82eb0364003807901b605d40be807b031e1c141e2819c831f13fc3e841758ac201e436e8175031e0676402907b1e45063e2cd8faa830b44bc00341539fc2329c66585a702a616520bdcf43019e01120b9c2b3055e0452018c0310e19052e0a58115055606420acc02b055602da0a5c2a50562043a0a0c08307d5044637092708213188c39581951c9d03d60c7829506460132079c2b9016d03be1a58010818f031c0b7816d1a01031e685816b1b5902d65328b5d0bfe2cfa04fc7b513f1009e4ad81ff1321005e0ca912a801b068c75f400781ea001c006817300e200340138017012e038c07280c5006220ac921400d858603d40298009058603d400682b701231cac03bc54d0421003615b82c3004e005c025800d04a2035c4918f910baa11ec2f891911fc1012e7248e2304323482006c00d0012031c15b82c3004e005c62d8e231a4236147188e4f0402115c70280911f221cf2016c04900e5009e04b83eb004601e400380f5002e01c40e4813f02f9001e00b80970a8e009c03d83eb2146127c004800708261b2c26d4027843a005e00b8027069a0d3c0b98070802f005c0a58175028200c401380e4802f005c013c34d0011005e00b80e3018a009c05a849f04ba0394051800d02f6134c01684130e59009e00b800d012e0394071809f0146031400d825d004e1ff40bd802d893e04242998470804f005c07180cb01ca097c04f8097018a006c24f873b00da301a00bc09700f20fac816802e800f025c03d83c502fa025c1f5807b078a003401180070a66005c24f807904ba00b426981850ffa145c23786930db61a4200bc09700f60f141f5849f09a61354959800d012e01ec1e2800707d6127c269817d004614cc036807904ba2d8400081e50a2e009c2bb846f052e06a404b83eb00da005c0258b6080db1b045d7404b81aa025c1f5849f00f6) (ReplayFast.packedGroup 6 0xd048ed405d816e1d443d18f3301ae0cfc02e40859ef203f404240f3815e01a408c853f066e03ca07ec0b1030e0e040018007014e049c05b80af023214fc18183e51a82023c56b8162810b021405b80f9875a08a40039183002d02160588003030e0e040c580af0a4a14fc18192690012001c042811901c202cc19d80f280eb0a9c05b4071832a188c0a58ee0800700ac6598fa717da023c03a818d020e01c421a81310006061c1c080b102a2056440d40f385f23eea078c0b10fea054203ac075031a06ac0a840d7816e04647ab815080bf188c0ca8ee08033048c02f8019017e0c7a02fc82b00be04fc11e83eb01c9017e19f82d10bb60d6c193405380be014a066cec91da206846a240c182d6046203ac1190e4201d2054c1b5036206ca03bc1bd1c5101862ec8475082e016e94680de806b3f7c004403396ae2be438b8b52803b283c4d3839b22810056788819f1e1100260048015003a00cc1dc805b031600d415e80cd011e03fc03b4035803a062c01983b9002a002400f8061018200d2030c033016e0e6402d801d03160054004829f016245043a881870f4603fc7998f31008a4a240a8818d0a8e02bc61291c114d245a405981310d7218a448c84d48067007c056801f003a02a40ca8623011e041c00482d1002a0a7c0c580b100e60ae41c480f3067a0e7c019818701fe1f7c8c780af0c5645b417888330bc61e3c3c881e90c162ed4097858900c205ba019c46b062e00ca054c2c500e501de054818680b7007c05640338f0a3cc48b680ae803b0054004801f053e016c01980f3058a02b41a4838901fa02c47ad8187070e0e94869845d05a2023c0568223015e007405040338012016c07e80b11eb6061c00f80ad070e005414f8073248e00cc1cd87a3016e3ccc16883ad067e35d4057818d02a21d845ee4033803e02b4004805b1eb6061c019852300e600543a887a50ed60e1c0cb80f10f463ccc1cc807702a22f74098800900b60cfc0be407780e6005400f80ad0012016c3a887a30a8e17ac1b580ae80b7002408c8077019e016a066c2bd002d016e03981190066005414f81870676016a03bc01f015a00cc00a80f3058a3d7c0478187020e148c07c80b124e61da47998f311eae45b40a8818d015d016e60190e0806b01cc05b80ad18ce061a019c009003e00cc01a83890696058c35982d10d9e11a402d40358066002400f80d702c6152c0c680af0162005414f84510f4600d40228bd5005500ce004801f00660334004845d01e60024019808f020e005400f816310f2054405780b1023218ac03b40cd82c621e400b4033802a002400f829f058a0af40668f7900e600cc06bc87902c500ce6298033021a0f0c3d18f3301ae05440588b8d0231035e0a2810302023d5c08f40cd80122dfc0b1401581de0af416287130012007c14f8073016e0e64302810501fa046419d80c1030e039c0a3801481830ebc060810b09f606dc79c814f01ae0332082c00901de007c162807303820cec08c811d10f20412043c1630a46088c1a08629094e33643b48785173a49cc0cc818b01e20214043830c838302c400480ef057a1c4c30280af016e007c056822306820b14039839906fe0a7c1de87a31e663364612862904f202cc23d8f911bed03261b391eb0191069e0d38e35033e38a20dfc1b1033a389a0dec1911c71069e0d381b11c4906ee2fa8b3a8373150c16941b59d8a067c76541b3834e3b02045c433011506c6218808a835b10e404541ab89ce022a0d3c42501150696210808a8343107c045419f8836022a0cec4370115017e2a3805e8063007c01840498772012205cc67910b1004e00980b8832310ac045418da24e45fc61788a52302005a090c2ad054e064200bc017023100b6090802c8313007c163418589da022a077c0ef011d05e626384c51ba905d66e984c91d9d05be3678fe282d70fdc022408181021ada0b3c1830d6e0112063cbef02ce031a005c00b002601f2090c16f0241050e2f085d501d902ae05580e481f703ec0454133890a022a091c0791f9904860b38d0c823b048c617411b8ca21cac0d1913102e504262f4808a81df194438980ef23221cca077c6510e2603bc38983db0e261f7c0044015815e00ac056818b073a0052031c063023a050a076c57b011503761f7808a814314fc0c4862b22da1e7c15288330f1e0d4a04dc391034d02460e68068811702447ef808a81232b7404891270115024659380a1148203b406e809b0702024438b839d06e503b6048809b0702037429f83e514fd03767bc89ee814302840488717013602a458640a181223de41ce8717254e1e8c0458b9913dd026e045915b130d0246591911b011501d6657804480c70cec19c813280b342dc94c405380c607aa01fd00102c5007638986b90dae29a41849113105e072c5b98f610709001615c80050e522662002c56d00d20e9c15c855906be0e2c05680050476460c04740058ab20e2c2b68069000a0ae486b90db20e22f6c192831d02f2046419c8bee800b0d1415c809b05720f6c15c801d00a60eb43fc856d22ca0d741b0836307160ca4195829109ea01d41178091014200fc002805900d20ce46f08db5039a03dc4ae4059827a064c11d811a800b13d433f80e301c200dc2cf80590009028611e804d07d60372048c0e1014203b429484410b1d))) (q (q (ReplayFast.packedGroup 6 0x10486680091bbe0ccc010803501de07d474b86e11d2a0bac034838924e20f4a02ac00904e5003e077800e804300d401380ef0042000c395800e8043015403380350041015602090cd001200d40138ddf01de06543118ee11d261b9c0fa8eba80a7000c0004049806a03bc0478f79016202bc5d880b6808700d404780ad054a02da020c03501de0224004804103fa498404782a90012010c0248fcf016d012686b8f99016d010e01a811b011d00fe00480e2806b3e9c18080008033002403487c90159003e0048e1480030004034807300120064021800f000e00940c5805f00ae04841a3805502c6037401783351d65003e08c80350086003c1db8160801f01cc0578153000201a400c8043006a00fc004871300ea1904075800f00c100fe36785471ef202c429f87f70f463ccc0d78131030a00fa01ac00100d201cc19b8019006a3de4058800902a203c403584e10e26058c02b817702760482021c019000201a403981531ef202c40c3804302320cdc03887130092054402b807500d501260348187023203dc19b80090faa012409481770276014c056812116c6062a024c00900ea36ca021c059009100660398009011e03bc3958043010a0062021c72b000202bc077808f00d200d47bc80b10a7e01cc00483e5016e032c1268019815a0ac470a40018032005c00c811900e6010c389805d00022dfc0a884e102c5010e00c800900ee04ec021407786821b0c35686ea8087010c0564019815e01cc07f8007030e01748d2871301de016402b8121000e02b402c8057016e002400c8c6d031603fc0c38f79016200240b480870d7501c608c80691ef202c40a9800901e6464c17a404380e604641a08009055a0cec703403d801200f402140658b5e102202cc05f029a01647d5405f89620024032805f185e0eb4401405f800e06342a3836d05ae0fac22480bf224a026423c805f22863e44648405f81de1cac013805e80cb00241d2834707a60d74401404380860392030c0ad055a02446ef405b827a07340c9404d809a1b7401b404d9d6a131c6e8403782f205d201ac37d0055005600a806508ea00d401b804d068e01f2026c015009e018423a8035006e019484685cf186201c403b87130cfe098c02d8f93051e01f43608ba3023a33a40268b7480ef0054027806108ea00d401b8065211a00242b083db00ee03bc1dd85ef00fa04d400382d5012901de78d81911e1d01c677981911dd9018673d81911bcd016e0fa8ea503223a8a01ac00901c1005600a8191034a3c0a019c00901c9009e0b9808e803f36940fa8da0803b0d6c87740098012150c14280710012446c004912700c200745a1801d00ee0184198801f0116016c01a829f18a600cc1e187a50ed635044d1401d8012446c0048fab003e02043118009003a016c29380271c7604cc0c28b2c804f063427e80810012456c03f801d0a8201dc01a801f053e027c0138071016a0e6c8d28c4f0785020664b800880ff44bc004401d806a01cc004915b134e01dc00e8a0f0e26020402d839b053e01fc5a3401d803e01dc004829f003a06ea040c0090a4e43a203fc33b01cd01ae1be80d080c306ac02dc0090bea011402d80090ac21c4c0c78061011600d400f911b068e06241ca806b00fe036405e80c303ee020203fc3ad01be09ac1f5826301e901ae00480db0f020202030c08b00c2036c258804900e1018601a80090ac21a2c0c483ad0012063c2b083470db6477c0268c8b01b2050202dc04500b601e406d80d90012007c011818f00c20fac415807e80c30cfc168808304d60d9c1af91bd02e243b202dc045001205ec19f8009030205240b3882b031e06e419f818102ce045c0a6880b0012007c02d84170a8601842ee80bf01760cb202dc06b00b5007600e8a60811b1b9c07d408ba2b60022030c0df00c24a5a040c18102ce03ec074812c80ef002488d803501a60622013c02712ba17fc4c94071806a01ca01dc03b1c61016627d84fd20b900ee0458d20805f42fc17f80e480530354040401b806a42ea006c1bf00ed0006000818d01fe0e441688b7f068207740678059001a006c18491c318560234678814302563e44076401b831a00041a081dd001a0b5435884a7232a055405f801b038e00ba00dc2d5031a00041a081dd001a1ac42538155017e465404e801a801b002486e80ef0e56003200dc0ff019e01140ee834116fe002486e839105a200a420a81c700362c6c819803b0d6a04840c2817e80531b3c2a3802902ae031410440298d9e026c27e84d0800301c407f800921ba07743678b7f066606341c882d10612448c8e18c2b0002023401490bd012e33c40a1812b1f2203f204bc72b0e1e1ba2038c0ff019e011400490dd03ba0ccc0c6839105a21ac408080ef0e5601c4051809720661a740d1859f21820c84678902e80e303bc038808e8203002486e86b103ba0b54199839105a2129c8ca8155017e071c0178b1b003640cc01d86b50242043c150811481fb1b3c19980ed094e4092076c39116fe0b4402c80ff0612470c615808d19e2427c076408d8d9e40bc83681570b3e0274892405d80063de40cd8085030e02b405880af00ba151c04680b70ea2319c3d185eb0315023602e800907020eb406582ad011a0f0c0c587a320163ccc7989201051a305a02ec0090702017415683c30f46) (ReplayFast.packedGroup 5 0x5400e800f18b500d600e800f0022005462d8021003a003c01a8065001900d600e800f0042397401a40378dce004201ac183011a0042018c0471ef900ae00c800680033f6400040279ee60002011c02300010096899800080433fe4000401d9f56000200dc541000100662a18000802f149c00040158e4a0002009c721000100462b08000801f14a400040078002001c899800100120a14017800b801638cc0cf8e26801706940c88e24800f000488d8001000e15843898023031e42347fc90fb0ba644cc03d902100f201b4360887f0dc217c439083eb09aa00c405f813102e236741458629002a27fc3bb80b4800f00048998009050a00bc0064005a2360002001c2850003000c3dd80008007000c0ad80168003001c00080050055001e0008073016e00d404780ad054a000c07780091c2a01543918187070e002c0578049074a0d1409b80a10d9e0542000c00700020634056800302b600d4077808f1ef202c423b80d6800f2fb4000c3b90001000e08c800f004a001c0088003006a023c00481950c46009c0848edc8023003c7af8045071a002473c400f8232014c00480a5082202bc0048e7906f6006c0038005074a0d1c001803501de023c7bc80b1015a010c05b80a11f3602a40f3801880173de40584003804200742ea80350012000c1d28005068a3e4c63587f9001e004c00885d518d64ad400580c0801f43f436d8b8e80171b9c06340038042000c031800b001e00d40778e22801f00d407780210006018c1fc800f208a1caa007c0210006018c005801d0baa00d40778009256a3e4463581a31a7e374475f8653009a0142001c01d0baa00d400192b51f2231ac21a872b0081000e07c800f0dc2002c1688003072211a2007c03501f2009c007400b868200742ea831b0dce008401a80ef00120c7401d800b256a3e440d187471a8a00dc6eb805182ca049201dc021003a0c7418d86e7006a03bc004802721ae377c6eb809300b60594028815d1a8a0ba4815400b803a07b43738021003a175401a80ef0be216a4018800b0075010600e85d5006a03bc00481a30be216a406640218042032c010927d0039008600e85d5001200840d480e2804300145f68000803b015c020801d19b6002486e401d806a015c02c801d0dce004200ec0590042015c1c58041006a002408980c9003a029c62d405980ae0024797834b02220f6a02bc021000e005e01a801680a300d4047800902be08ec09c4003806a000c3954021806a03bc010805707f201443738723000a0cb4098804880a3002402c803501de015c028802080b300d404782af0159015e02b8207008243340fd8ddc80af)) (q (ReplayFast.packedGroup 3 0x8e40f88a44802b02cc00480e30026005400b802b009636e40b680371c35005e0098e27002606c471c401380260056005803900563d02009c19d032238a4015804b002606440b68db68027064401b8e16800f00fc0158009247e414a000c0150002001c00c8031001a008c36d84d5002d001e00986a9000200c4941800d0dce169400380cb0035001e3548009003a160c83386230032000c9418007008a133c037802901ca00842d68c5b0dd900060188001034d00c601e9072800302e40004021842601f200dc61d208e17e200bc009211a07cc071400f802e0072003c01d004200d4018801b001e001c07d400f8022) (ReplayFast.packedGroup 2 0xc80010012000c012802e8003003400085d30015000600280110026012c0c2800f001a005437380171f2a379c0058001000e007a00bc0110026012c007803f006600a40164013801a0024015803f0dce02aa007c191035a004c68b4001802203540138001001a0024027800f04ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27933 : (runProg 6 (evenMask 217) (s27933,get4 s27933 0) p27933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h72 h80 h84 h91 h100 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27933 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z997 20),Z5297,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1759 u100 100),Z6246,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2753,(R (R Z7420 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z221 65),Z4366,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1178,Z5552,Z1178,Z1178⟩,⟨(R u103 Z2029 103),Z6432,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2873,Z7538,Z2873,Z2873⟩⟩,⟨⟨Z478,Z4970,Z478,Z478⟩,⟨Z1350,(R (R Z5748 u62 62) u126 126),Z1350,Z1350⟩,⟨(R u109 Z2316 109),Z6748,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3235,Z7735,Z3235,Z3235⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5150 u100 100),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1503 29),Z5992,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3506⟩⟩,⟨⟨⟨Z35,Z3857,Z35,Z35⟩,⟨Z1042,(R (R Z5429 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u44 Z1823 44),(R (R Z6311 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2783,(R (R Z7442 u16 16) u80 80),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4547 u62 62) u126 126),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u20 Z1202 20),Z5599,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2128 109),Z6480,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,(R Z7589 u104 104),Z2942,Z2942⟩⟩,⟨⟨Z504,(R (R Z5027 u62 62) u126 126),Z504,Z504⟩,⟨(R u91 Z1400 91),(R (R (R Z5781 u62 62) u100 100) u126 126),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2334 45),(R (R Z6792 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3296 124),Z7847,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z719 u80 80),Z5179,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1568 29),Z6032,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),(R Z7099 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4114 u62 62) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1116,(R (R (R Z5471 u62 62) u100 100) u126 126),Z1116,Z1116⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6346 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2823 103),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4667 u62 62) u126 126),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1242,Z5634,Z1242,Z1242⟩,⟨(R Z2188 u108 108),Z6546,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3028 124),Z7643,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z542,Z5064,Z542,Z542⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5838,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u109 Z2409 109),Z6823,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5225 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1629 u16 16),Z6082,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2578 49),Z7203,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4247 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1142,(R (R Z5504 u62 62) u126 126),Z1142,Z1142⟩,⟨Z1970,Z6394,Z1970,Z1970⟩,⟨Z2850,Z7500,Z2850,Z2850⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z4907,(R (R (R u72 Z403 72) u80 80) u104 104),(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1310,Z5718,Z1310,Z1310⟩,⟨(R u44 Z2246 44),(R Z6608 u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3089 124),Z7681,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u44 Z569 44),Z5106,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1487 93),Z5956,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6853,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3420⟩,⟨⟨(R Z931 u84 84),(R (R Z5266 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6178,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1001 20),Z5303,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1763,Z6282,Z1763,Z1763⟩,⟨(R Z2758 u62 62),(R (R Z7424 u16 16) u80 80),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z256,(R (R Z4415 u62 62) u126 126),Z256,Z256⟩,⟨Z1183,Z5568,Z1183,Z1183⟩,⟨Z2047,Z6452,Z2047,Z2047⟩,⟨Z2881,Z7560,Z2881,Z2881⟩⟩,⟨⟨Z489,(R (R Z4989 u62 62) u126 126),Z489,Z489⟩,⟨Z1355,(R Z5756 u100 100),Z1355,Z1355⟩,⟨(R u109 Z2320 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3258,(R Z7743 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5156 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1527 93),(R Z6000 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),(R Z6984 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1070 93),Z5434,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1828,Z1828⟩,⟨Z2787,(R (R Z7447 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z290,(R (R (R Z4581 u62 62) u100 100) u126 126),Z290,Z290⟩,⟨(R u20 Z1208 20),(R Z5610 u100 100),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u44 Z2151 44),Z6488,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z2972 u60 60) u62 62),(R Z7611 u104 104),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z508,Z5042,Z508,Z508⟩,⟨(R u91 Z1408 91),Z5797,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u109 Z2357 109),Z6796,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u124 Z3309 124)⟩,⟨⟨Z724,Z5189,Z724,Z724⟩,⟨(R u93 Z1582 93),Z6048,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),(R Z7148 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4146,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1124,Z5477,Z1124,Z1124⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6356,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2830 103),(R (R Z7478 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R (R Z4686 u62 62) u126 126),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1254,Z5639,Z1254,Z1254⟩,⟨(R u44 Z2199 44),Z6556,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 (R u91 Z3032 91) 124),Z7651,(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨(R u91 Z546 91),Z5069,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1451,Z5849,Z1451,Z1451⟩,⟨(R u109 Z2420 109),Z6830,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3353⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5231,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1637,Z6094,Z1637,Z1637⟩,⟨(R u49 Z2589 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4326,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,(R Z5532 u100 100),Z1146,Z1146⟩,⟨(R Z1974 u104 104),Z6404,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2854,Z7509,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z434 65),(R Z4927 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,(R (R Z5723 u62 62) u126 126),Z1321,Z1321⟩,⟨(R u44 Z2253 44),(R Z6620 u104 104),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3100 124),(R Z7689 u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z579,(R Z5117 u100 100),Z579,Z579⟩,⟨(R u93 Z1491 93),Z5966,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2492 49),Z6869,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3451⟩,⟨⟨Z936,(R Z5271 u100 100),Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6192,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u20 Z2647 20),(R (R Z7405 u16 16) u80 80),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3845,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1005 20),Z5309,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1789,(R (R Z6296 u16 16) u80 80),Z1789,Z1789⟩,⟨Z2764,(R (R Z7431 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4462 u62 62) u126 126),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1193,(R (R Z5575 u62 62) u126 126),Z1193,Z1193⟩,⟨(R (R Z2054 u8 8) u39 39),Z6460,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2889 u104 104),Z7572,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z496,Z5007,Z496,Z496⟩,⟨Z1359,(R Z5768 u100 100),Z1359,Z1359⟩,⟨(R u109 Z2324 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3263,(R Z7771 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5161,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),Z6014,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2523 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1083 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1832 44),(R (R Z6330 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2810 u39 39),(R (R Z7452 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z298,Z4605,Z298,Z298⟩,⟨Z1216,(R (R (R Z5615 u62 62) u100 100) u126 126),Z1216,Z1216⟩,⟨Z2171,(R Z6504 u104 104),Z2171,Z2171⟩,⟨(R u124 Z2987 124),Z7631,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z512,Z5050,Z512,Z512⟩,⟨(R u91 Z1412 91),Z5802,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2364 109),Z6803,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3319⟩,⟨⟨(R Z748 u16 16),Z5211,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z6056,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u113 Z2555 113),(R (R Z7189 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4183 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1133,Z5490,Z1133,Z1133⟩,⟨Z1936,Z6364,Z1936,Z1936⟩,⟨Z2840,(R (R Z7484 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4702 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 (R u91 Z1281 91) 93),(R (R Z5652 u62 62) u126 126),(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R Z2236 u108 108),Z6564,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u91 Z3038 91),Z7659,(R u91 Z3038 91),(R u91 Z3038 91)⟩⟩,⟨⟨(R u91 Z554 91),Z5089,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u29 Z1468 29),Z5856,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2424 109),Z6835,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3373⟩,⟨⟨(R u20 Z897 20),Z5238,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1650,Z6130,Z1650,Z1650⟩,⟨(R u113 Z2603 113),Z7332,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4336,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,Z5538,Z1154,Z1154⟩,⟨(R u103 Z2016 103),Z6412,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2862,Z7517,Z2862,Z2862⟩⟩,⟨⟨Z459,Z4936,Z459,Z459⟩,⟨Z1328,(R (R Z5736 u62 62) u126 126),Z1328,Z1328⟩,⟨(R (R u44 Z2266 44) u60 60),Z6660,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7699,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z593,Z5123,Z593,Z593⟩,⟨(R u93 Z1495 93),Z5976,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2499 49),Z6918,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3458⟩,⟨⟨(R Z985 u84 84),(R Z5276 u100 100),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1733,Z6210,Z1733,Z1733⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z7409 u16 16) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3850,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1009 20),Z5422,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1819,(R (R Z6304 u16 16) u80 80),Z1819,Z1819⟩,⟨Z2776,(R (R Z7435 u16 16) u80 80),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z277 72),Z4531,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1198,(R (R Z5582 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u109 Z2115 109),Z6472,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),Z7582,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z500,(R Z5015 u100 100),Z500,Z500⟩,⟨(R u91 Z1392 91),(R Z5774 u100 100),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2329,(R (R Z6787 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3274,(R Z7808 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R Z695 u16 16),Z5173,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),Z6022,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3891,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,(R (R Z5462 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u44 Z1836 44),(R (R Z6338 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u103 Z2819 103),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4649,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u72 Z1235 72),Z5620,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2184 u108 108),Z6524,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2999,Z7637,Z2999,Z2999⟩⟩,⟨⟨(R Z536 u27 27),Z5059,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u20 Z1427 20),(R (R Z5809 u62 62) u126 126),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2386 45),Z6812,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3324⟩,⟨⟨(R Z774 u80 80),Z5218,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,(R Z6070 u104 104),Z1606,Z1606⟩,⟨Z2574,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2574,Z2574⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4213 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1137,Z5495,Z1137,Z1137⟩,⟨Z1945,Z6381,Z1945,Z1945⟩,⟨Z2844,Z7489,Z2844,Z2844⟩⟩,⟨⟨(R u72 Z385 72),(R (R Z4715 u62 62) u126 126),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R Z5712 u100 100),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨(R Z2240 u108 108),Z6584,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3080 124),(R Z7664 u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z560,Z5096,Z560,Z560⟩,⟨(R u29 Z1483 29),(R (R Z5864 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6842,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3385⟩,⟨⟨Z926,(R (R Z5245 u62 62) u126 126),Z926,Z926⟩,⟨(R Z1656 u80 80),Z6152,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2613 113),(R Z7345 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4354,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1167,(R Z5544 u100 100),Z1167,Z1167⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6420 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2867,Z7525,Z2867,Z2867⟩⟩,⟨⟨Z472,Z4959,Z472,Z472⟩,⟨Z1344,(R (R Z5741 u62 62) u126 126),Z1344,Z1344⟩,⟨(R u45 Z2312 45),Z6680,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7718,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z612 u80 80),Z5139,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1499 93),Z5984,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3467⟩,⟨⟨(R u20 Z993 20),(R (R Z5283 u62 62) u126 126),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1737,Z6226,Z1737,Z1737⟩,⟨(R u113 Z2713 113),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3817,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z998 20),Z5298,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1760 u100 100),Z6254,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2755 u62 62),(R (R Z7421 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z244,Z4378,Z244,Z244⟩,⟨Z1179,Z5553,Z1179,Z1179⟩,⟨Z2041,Z6436,Z2041,Z2041⟩,⟨Z2875,Z7552,Z2875,Z2875⟩⟩,⟨⟨Z483,(R (R Z4977 u62 62) u126 126),Z483,Z483⟩,⟨Z1352,(R (R Z5752 u62 62) u126 126),Z1352,Z1352⟩,⟨(R u109 Z2317 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,Z7736,Z3237,Z3237⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5151 u100 100),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1505 29),Z5994,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1044 29),Z5430,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R (R Z6312 u16 16) u80 80),Z1824,Z1824⟩,⟨(R Z2784 u126 126),(R (R Z7443 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4553 u100 100),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1203,Z5603,Z1203,Z1203⟩,⟨Z2133,Z6482,Z2133,Z2133⟩,⟨(R (R Z2967 u60 60) u62 62),Z7592,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z505,Z5036,Z505,Z505⟩,⟨(R u91 Z1401 91),(R (R (R Z5784 u62 62) u100 100) u126 126),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u45 Z2336 45),Z6793,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z720 u80 80),(R (R Z5181 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1569 29),Z6034,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2532 49),(R Z7110 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4115 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1117,(R Z5472 u100 100),Z1117,Z1117⟩,⟨(R u109 Z1905 109),(R (R Z6348 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2827 103),(R (R Z7474 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 Z332 72),Z4669,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u72 Z1243 72),(R (R Z5636 u62 62) u126 126),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2189,Z6548,Z2189,Z2189⟩,⟨(R u124 (R u91 Z3029 91) 124),(R Z7644 u104 104),(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨Z543,Z5066,Z543,Z543⟩,⟨(R u91 Z1445 91),(R (R Z5841 u62 62) u126 126),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6824,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5226,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1630 u16 16),Z6084,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2579 49),Z7227,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4250,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1143,Z5505,Z1143,Z1143⟩,⟨(R Z1971 u104 104),Z6398,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2851,Z7501,Z2851,Z2851⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u104 104),(R (R Z4919 u62 62) u126 126),(R (R (R u72 Z404 72) u80 80) u104 104),(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨Z1311,Z5719,Z1311,Z1311⟩,⟨(R u44 Z2247 44),(R Z6610 u104 104),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z3091 124),Z7686,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z573,Z5109,Z573,Z573⟩,⟨(R u93 Z1488 93),Z5958,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6855,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3422⟩,⟨⟨(R Z932 u84 84),Z5267,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6180,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2628,(R (R Z7401 u16 16) u80 80),Z2628,Z2628⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1002 20),(R (R Z5305 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1765,Z6286,Z1765,Z1765⟩,⟨(R Z2759 u62 62),(R (R (R Z7426 u16 16) u80 80) u104 104),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z264,(R Z4429 u100 100),Z264,Z264⟩,⟨Z1184,(R (R Z5570 u62 62) u126 126),Z1184,Z1184⟩,⟨(R Z2051 u39 39),Z6454,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2884,Z7565,Z2884,Z2884⟩⟩,⟨⟨Z491,(R Z5002 u100 100),Z491,Z491⟩,⟨Z1356,(R Z5757 u100 100),Z1356,Z1356⟩,⟨(R u109 Z2321 109),Z6768,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3259,(R Z7747 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5158,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),Z6006,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),(R Z6993 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1076 93),Z5436,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1829 44),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2796,(R (R Z7448 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z291,(R (R (R Z4582 u62 62) u100 100) u126 126),Z291,Z291⟩,⟨Z1210,(R Z5611 u100 100),Z1210,Z1210⟩,⟨(R u44 Z2152 44),Z6490,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2975 124),Z7618,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z509,(R (R Z5045 u62 62) u126 126),Z509,Z509⟩,⟨(R u91 Z1409 91),Z5798,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u109 Z2359 109),Z6797,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3314 u126 126)⟩,⟨⟨Z741,(R (R Z5192 u62 62) u126 126),Z741,Z741⟩,⟨(R u93 Z1583 93),Z6050,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3619⟩⟩,⟨⟨⟨Z87,Z4154,Z87,Z87⟩,⟨Z1125,(R (R Z5479 u62 62) u126 126),Z1125,Z1125⟩,⟨Z1924,Z6358,Z1924,Z1924⟩,⟨(R u103 Z2832 103),(R (R Z7479 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z4687 u62 62) u126 126),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1260 29),(R (R Z5641 u62 62) u126 126),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2209,Z6558,Z2209,Z2209⟩,⟨(R u124 Z3033 124),Z7654,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z547,(R (R Z5071 u62 62) u126 126),Z547,Z547⟩,⟨(R u124 Z1452 124),(R (R Z5852 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2421 109),(R Z6831 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3355⟩,⟨⟨Z883,(R (R Z5233 u62 62) u126 126),Z883,Z883⟩,⟨Z1641,Z6102,Z1641,Z1641⟩,⟨(R u49 Z2590 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4327,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1147,Z5533,Z1147,Z1147⟩,⟨Z1975,Z6406,Z1975,Z1975⟩,⟨Z2856,Z7511,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z441 65),Z4930,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1322,Z5724,Z1322,Z1322⟩,⟨(R u44 Z2255 44),(R Z6624 u104 104),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7691,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u44 Z580 44),Z5118,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1492 93),(R (R Z5970 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2494 49),Z6873,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3452⟩,⟨⟨(R Z962 u27 27),(R Z5272 u100 100),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6194,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2649 u60 60),(R (R Z7406 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1006 20),(R (R Z5312 u62 62) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u103 Z1808 103),(R (R Z6298 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2770,(R (R Z7432 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4463 u62 62) u126 126),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1195,Z5577,Z1195,Z1195⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6462 u104 104),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2890 u104 104),Z7573,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z497,Z5008,Z497,Z497⟩,⟨(R u91 Z1388 91),(R Z5770 u100 100),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u109 Z2325 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3264,(R Z7775 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z671,(R (R Z5163 u62 62) u126 126),Z671,Z671⟩,⟨(R u93 Z1534 93),Z6016,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2524 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3884,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,Z5457,Z1095,Z1095⟩,⟨(R u44 Z1833 44),(R (R Z6332 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2815,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2815,Z2815⟩⟩,⟨⟨Z300,Z4608,Z300,Z300⟩,⟨(R u20 Z1219 20),(R Z5616 u100 100),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2180,Z6510,Z2180,Z2180⟩,⟨(R u124 Z2988 124),Z7633,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z513,(R (R Z5052 u62 62) u126 126),Z513,Z513⟩,⟨Z1413,Z5803,Z1413,Z1413⟩,⟨(R Z2381 u126 126),Z6805,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3320⟩,⟨⟨(R Z771 u80 80),(R Z5212 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1593 93),Z6062,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),(R (R Z7190 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4194,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1134,(R (R Z5492 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1937,Z6366,Z1937,Z1937⟩,⟨Z2841,(R (R Z7485 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4703 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1286 93),(R Z5708 u100 100),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2237 u108 108),(R Z6572 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3042,(R Z7661 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u91 Z555 91),(R Z5092 u100 100),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u29 Z1473 29),(R (R Z5858 u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2435,Z6838,Z2435,Z2435⟩,Z3378⟩,⟨⟨(R u20 Z898 20),Z5240,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R Z1653 u80 80),Z6132,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2604 113),Z7334,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3694⟩⟩,⟨⟨⟨Z141,Z4341,Z141,Z141⟩,⟨Z1155,(R (R Z5540 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u103 Z2021 103),Z6414,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2864,Z7518,Z2864,Z2864⟩⟩,⟨⟨Z465,Z4953,Z465,Z465⟩,⟨Z1330,Z5737,Z1330,Z1330⟩,⟨(R (R u44 Z2268 44) u60 60),Z6664,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7707 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z594,(R (R Z5125 u62 62) u126 126),Z594,Z594⟩,⟨(R u93 Z1496 93),Z5978,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3460⟩,⟨⟨(R u20 Z990 20),Z5278,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1734,Z6212,Z1734,Z1734⟩,⟨Z2681,(R (R Z7410 u16 16) u80 80),Z2681,Z2681⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3852,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z1010 20),Z5424,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u44 Z1820 44),(R (R Z6306 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2779,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2779,Z2779⟩⟩,⟨⟨Z283,Z4534,Z283,Z283⟩,⟨Z1199,Z5583,Z1199,Z1199⟩,⟨(R u109 Z2116 109),Z6474,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2908 49),Z7583,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z501,(R Z5017 u100 100),Z501,Z501⟩,⟨(R u91 Z1394 91),(R Z5775 u100 100),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u45 Z2330 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3284,(R Z7811 u104 104),Z3284,Z3284⟩⟩,⟨⟨Z696,Z5174,Z696,Z696⟩,⟨(R u29 Z1556 29),Z6024,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4065,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,(R Z5464 u100 100),Z1108,Z1108⟩,⟨Z1837,(R (R Z6340 u16 16) u80 80),Z1837,Z1837⟩,⟨Z2820,(R (R (R Z7463 u16 16) u80 80) u104 104),Z2820,Z2820⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4652,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1236,Z5621,Z1236,Z1236⟩,⟨(R Z2185 u108 108),Z6536,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3020 u60 60),Z7638,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z538 u27 27),Z5060,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u20 Z1430 20),(R (R Z5812 u62 62) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2394 45),Z6813,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5220 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1624,(R Z6072 u104 104),Z1624,Z1624⟩,⟨Z2575,(R (R Z7199 u16 16) u80 80),Z2575,Z2575⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4215 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1138,(R (R Z5497 u62 62) u126 126),Z1138,Z1138⟩,⟨Z1948,Z6382,Z1948,Z1948⟩,⟨Z2846,Z7490,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z391 72),(R (R Z4729 u62 62) u126 126),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1299 93),(R Z5713 u100 100),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2241,Z6588,Z2241,Z2241⟩,⟨(R u124 Z3083 124),(R Z7666 u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z565,Z5098,Z565,Z565⟩,⟨(R u93 Z1484 93),(R (R Z5868 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6845,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3390⟩,⟨⟨Z927,(R Z5258 u100 100),Z927,Z927⟩,⟨(R Z1657 u80 80),Z6158,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2614 113),Z7391,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z4362 u62 62) u126 126),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1170,(R Z5546 u100 100),Z1170,Z1170⟩,⟨(R (R u103 Z2026 103) u104 104),Z6426,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2868,Z7526,Z2868,Z2868⟩⟩,⟨⟨Z475,Z4961,Z475,Z475⟩,⟨Z1347,Z5743,Z1347,Z1347⟩,⟨(R u109 Z2313 109),Z6734,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,Z7719,Z3211,Z3211⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5141,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1500,Z5986,Z1500,Z1500⟩,⟨(R u113 Z2509 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3493⟩,⟨⟨(R u20 Z994 20),Z5284,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1755,(R (R Z6234 u16 16) u80 80),Z1755,Z1755⟩,⟨Z2731,(R (R Z7417 u16 16) u80 80),Z2731,Z2731⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z999 20),(R (R Z5301 u62 62) u126 126),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1761 u100 100),Z6256,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2756 u62 62),(R (R Z7422 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z247,Z4386,Z247,Z247⟩,⟨Z1180,Z5555,Z1180,Z1180⟩,⟨Z2042,Z6440,Z2042,Z2042⟩,⟨Z2877,Z7556,Z2877,Z2877⟩⟩,⟨⟨Z486,Z4978,Z486,Z486⟩,⟨Z1353,(R Z5754 u100 100),Z1353,Z1353⟩,⟨(R u109 Z2318 109),Z6750,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,Z7740,Z3242,Z3242⟩⟩,⟨⟨Z618,(R Z5153 u100 100),Z618,Z618⟩,⟨(R u29 Z1506 29),Z5996,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2515 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1050 29),Z5432,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u44 Z1826 44),(R (R Z6314 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2785 u126 126),(R (R Z7444 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4556 u100 100),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1205,(R (R Z5606 u62 62) u126 126),Z1205,Z1205⟩,⟨Z2136,Z6484,Z2136,Z2136⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z7607 u104 104),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z506,Z5038,Z506,Z506⟩,⟨(R u91 Z1406 91),(R Z5785 u100 100),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u45 Z2338 45),Z6794,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z721 u80 80),(R (R Z5185 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z6042 u16 16) u80 80),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u113 Z2549 113),(R Z7120 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4119,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,Z5474,Z1119,Z1119⟩,⟨(R u109 Z1906 109),Z6350,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2828,(R (R Z7475 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4673,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u72 Z1247 72),Z5637,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u44 Z2197 44),Z6550,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3030 124),Z7646,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u91 Z544 91),Z5067,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u124 (R u91 Z1446 91) 124),(R (R Z5845 u62 62) u126 126),(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u109 Z2412 109),Z6828,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5228,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1631 u16 16),Z6090,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2586 49),Z7237,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4314,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1144,(R (R Z5508 u62 62) u126 126),Z1144,Z1144⟩,⟨(R Z1972 u104 104),Z6400,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2852,Z7506,Z2852,Z2852⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u104 104),Z4923,(R (R (R u72 Z405 72) u80 80) u104 104),(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨Z1315,Z5720,Z1315,Z1315⟩,⟨(R u44 Z2249 44),(R Z6612 u104 104),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3093 124),Z7687,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z5113 u62 62) u126 126),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1489 93),Z5960,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2490 49),(R Z6857 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3427⟩,⟨⟨(R Z933 u84 84),(R Z5268 u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6182,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u20 Z2638 20),(R (R Z7402 u16 16) u80 80),(R u20 Z2638 20),(R u20 Z2638 20)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1003 20),Z5306,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1787 u39 39),(R (R Z6294 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2760 u62 62),(R (R Z7428 u16 16) u80 80),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z265,Z4433,Z265,Z265⟩,⟨Z1187,Z5571,Z1187,Z1187⟩,⟨(R (R Z2052 u8 8) u39 39),Z6456,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R Z2887 u104 104),Z7567,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z492,Z5003,Z492,Z492⟩,⟨Z1357,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1357,Z1357⟩,⟨(R u109 Z2322 109),(R Z6771 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3260,Z7759,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5159,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),Z6008,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2521 113),(R Z7010 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3881,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),Z5437,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,(R (R Z6326 u16 16) u80 80),Z1830,Z1830⟩,⟨Z2802,(R (R Z7450 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z292,(R (R (R Z4583 u62 62) u100 100) u126 126),Z292,Z292⟩,⟨(R u20 Z1212 20),(R Z5612 u100 100),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2156,Z6492,Z2156,Z2156⟩,⟨(R u124 Z2976 124),Z7622,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z510,Z5047,Z510,Z510⟩,⟨(R u91 Z1410 91),(R (R Z5800 u62 62) u126 126),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u109 Z2360 109),Z6800,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3317⟩,⟨⟨(R Z745 u16 16),Z5208,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6052,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2553 113),Z7177,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4165,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,Z5480,Z1128,Z1128⟩,⟨Z1928,Z6360,Z1928,Z1928⟩,⟨(R u103 Z2833 103),(R (R Z7481 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u103 Z341 103),Z4689,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1261 29),(R (R Z5645 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2229,Z6560,Z2229,Z2229⟩,⟨(R u124 (R u91 Z3034 91) 124),Z7655,(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨(R u91 Z548 91),Z5072,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u124 Z1455 124),Z5853,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6833,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3359⟩,⟨⟨(R u20 Z894 20),Z5234,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1645,Z6114,Z1645,Z1645⟩,⟨(R u49 Z2591 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4329 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,Z5536,Z1148,Z1148⟩,⟨(R Z1976 u104 104),Z6408,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2857,Z7513,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z447 65),Z4933,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1323,Z5733,Z1323,Z1323⟩,⟨(R u44 Z2257 44),(R Z6628 u104 104),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7692,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u44 Z581 44),Z5120,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1493 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2495 49),Z6877,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3454⟩,⟨⟨(R u91 Z979 91),(R Z5273 u100 100),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1712,(R Z6202 u104 104),Z1712,Z1712⟩,⟨(R u124 Z2659 124),(R (R Z7407 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1007 20),Z5420,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u103 Z1809 103),(R (R Z6300 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2772,(R (R Z7433 u16 16) u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z275 72),(R Z4515 u100 100),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1196,(R (R Z5579 u62 62) u126 126),Z1196,Z1196⟩,⟨(R u45 Z2084 45),(R Z6464 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2891 u104 104),Z7575,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z498,(R (R Z5010 u62 62) u126 126),Z498,Z498⟩,⟨(R u91 Z1389 91),(R (R (R Z5772 u62 62) u100 100) u126 126),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u109 Z2326 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3272,(R Z7803 u104 104),Z3272,Z3272⟩⟩,⟨⟨(R Z692 u16 16),Z5164,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1552 u126 126),Z6018,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2525 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1098,Z5459,Z1098,Z1098⟩,⟨Z1834,(R (R Z6334 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u103 Z2816 103),(R (R Z7455 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z314,(R (R Z4614 u62 62) u126 126),Z314,Z314⟩,⟨Z1229,Z5618,Z1229,Z1229⟩,⟨Z2182,Z6512,Z2182,Z2182⟩,⟨Z2992,Z7634,Z2992,Z2992⟩⟩,⟨⟨Z516,(R (R Z5056 u62 62) u126 126),Z516,Z516⟩,⟨(R u20 Z1424 20),(R (R Z5805 u62 62) u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2383 45),Z6806,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3321⟩,⟨⟨(R Z772 u80 80),Z5215,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1594 93),Z6064,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2557 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4198,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1135,Z5493,Z1135,Z1135⟩,⟨Z1940,Z6378,Z1940,Z1940⟩,⟨Z2842,(R (R Z7486 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4713 u62 62) u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1287 93),(R Z5710 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2238 u108 108),Z6578,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u91 Z3044 91),(R Z7662 u104 104),(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨(R u91 Z557 91),Z5093,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u29 Z1474 29),Z5859,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2452 44),Z6839,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3382⟩,⟨⟨Z900,Z5241,Z900,Z900⟩,⟨Z1654,Z6146,Z1654,Z1654⟩,⟨(R u113 Z2605 113),Z7341,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4345,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1158,Z5541,Z1158,Z1158⟩,⟨(R u103 Z2022 103),Z6416,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2865,Z7521,Z2865,Z2865⟩⟩,⟨⟨Z466,Z4955,Z466,Z466⟩,⟨Z1335,Z5738,Z1335,Z1335⟩,⟨(R u45 Z2300 45),Z6666,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7709 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z599,Z5126,Z599,Z599⟩,⟨(R u93 Z1497 93),Z5980,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3462⟩,⟨⟨(R u20 Z991 20),Z5279,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1735,Z6222,Z1735,Z1735⟩,⟨(R u49 Z2682 49),(R (R Z7411 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z1011 20),Z5425,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1821,(R (R Z6308 u16 16) u80 80),Z1821,Z1821⟩,⟨(R Z2781 u126 126),(R (R Z7438 u16 16) u80 80),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u72 Z284 72),Z4538,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1200,(R (R Z5586 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z6476,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),Z7584,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z502,(R (R (R Z5019 u62 62) u100 100) u126 126),Z502,Z502⟩,⟨(R u91 Z1395 91),(R (R (R Z5777 u62 62) u100 100) u126 126),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u45 Z2331 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3285 u60 60) u62 62),(R Z7816 u104 104),(R (R Z3285 u60 60) u62 62),(R (R Z3285 u60 60) u62 62)⟩⟩,⟨⟨Z714,(R (R Z5176 u62 62) u126 126),Z714,Z714⟩,⟨(R u29 Z1557 29),Z6026,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2529 49),Z7084,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4079,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,(R Z5467 u100 100),Z1111,Z1111⟩,⟨(R u44 Z1838 44),(R (R Z6342 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u103 Z2821 103),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u72 Z329 72),Z4657,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u72 Z1237 72),(R (R Z5623 u62 62) u126 126),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2186 u108 108),(R Z6538 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3023 u27 27) u60 60),Z7641,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z539,Z5062,Z539,Z539⟩,⟨(R u91 Z1440 91),Z5813,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u45 Z2395 45),Z6817,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5221,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u16 16),Z6078,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2576 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4229,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1139,Z5499,Z1139,Z1139⟩,⟨Z1967,Z6384,Z1967,Z1967⟩,⟨Z2847,Z7495,Z2847,Z2847⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R Z4730 u62 62) u126 126),(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1307,(R (R (R Z5715 u62 62) u100 100) u126 126),Z1307,Z1307⟩,⟨(R u44 Z2243 44),Z6596,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3085 124),Z7673,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z567,(R (R Z5100 u62 62) u126 126),Z567,Z567⟩,⟨(R u93 Z1485 93),(R (R Z5871 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6847,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3412⟩,⟨⟨Z929,Z5259,Z929,Z929⟩,⟨(R Z1658 u80 80),Z6170,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2615 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4363 u62 62) u126 126),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1172,(R Z5547 u100 100),Z1172,Z1172⟩,⟨(R (R u103 Z2027 103) u104 104),Z6428,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2870,Z7530,Z2870,Z2870⟩⟩,⟨⟨Z476,Z4962,Z476,Z476⟩,⟨Z1348,(R (R Z5745 u62 62) u126 126),Z1348,Z1348⟩,⟨(R u109 Z2314 109),Z6737,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3216,Z7726,Z3216,Z3216⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5146 u62 62) u126 126),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z5988,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3495⟩,⟨⟨(R u20 Z995 20),Z5294,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1756,Z6238,Z1756,Z1756⟩,⟨Z2734,(R (R Z7418 u16 16) u80 80),Z2734,Z2734⟩,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1000 20),Z5302,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R Z1762 u100 100),Z6270,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2757,(R (R Z7423 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z255,(R (R Z4414 u62 62) u126 126),Z255,Z255⟩,⟨Z1181,(R (R Z5557 u62 62) u126 126),Z1181,Z1181⟩,⟨Z2044,Z6450,Z2044,Z2044⟩,⟨Z2879,Z7558,Z2879,Z2879⟩⟩,⟨⟨Z488,Z4986,Z488,Z488⟩,⟨Z1354,(R Z5755 u100 100),Z1354,Z1354⟩,⟨(R u109 Z2319 109),Z6752,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3246,(R Z7742 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5155 u62 62) u100 100) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1508 29),(R Z5998 u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2516 113),Z6948,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1051 29),(R Z5433 u100 100),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z1827 44),(R (R Z6316 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2786 u126 126),(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4567 u100 100),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u20 Z1206 20),(R Z5608 u100 100),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u44 Z2150 44),Z6486,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2970 u60 60),(R Z7608 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z507,(R (R Z5040 u62 62) u126 126),Z507,Z507⟩,⟨(R u91 Z1407 91),(R (R (R Z5788 u62 62) u100 100) u126 126),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u109 Z2356 109),Z6795,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u124 Z3308 124)⟩,⟨⟨Z722,(R (R Z5188 u62 62) u126 126),Z722,Z722⟩,⟨(R u93 Z1581 93),Z6046,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),Z7122,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4134,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1122,Z5475,Z1122,Z1122⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6354,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2829 103),(R (R Z7477 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4685 u62 62) u126 126),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1249 u84 84),Z5638,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u44 Z2198 44),Z6552,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3031 124),Z7647,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z545,Z5068,Z545,Z545⟩,⟨(R u124 (R u91 Z1449 91) 124),(R (R Z5848 u62 62) u126 126),(R u124 (R u91 Z1449 91) 124),(R u124 (R u91 Z1449 91) 124)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6829,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5230,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1632 u16 16),Z6092,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2587 49),Z7286,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4318,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1145,(R (R Z5519 u62 62) u126 126),Z1145,Z1145⟩,⟨(R Z1973 u104 104),Z6402,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2853,Z7507,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z408 1),Z4926,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1316,Z5721,Z1316,Z1316⟩,⟨(R u44 Z2251 44),(R Z6616 u104 104),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3096 124),Z7688,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u44 Z575 44),Z5114,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1490 93),Z5962,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2491 49),(R Z6862 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3430⟩,⟨⟨Z934,(R Z5270 u100 100),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6186,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u20 Z2644 20),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3843,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1004 20),(R (R Z5308 u62 62) u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1788 u39 39),(R (R Z6295 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2763,(R (R Z7429 u16 16) u80 80),Z2763,Z2763⟩⟩,⟨⟨Z267,Z4446,Z267,Z267⟩,⟨Z1192,Z5573,Z1192,Z1192⟩,⟨(R (R Z2053 u8 8) u39 39),Z6458,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2888,(R Z7570 u104 104),Z2888,Z2888⟩⟩,⟨⟨Z495,Z5005,Z495,Z495⟩,⟨Z1358,(R Z5760 u100 100),Z1358,Z1358⟩,⟨(R u109 Z2323 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3261,Z7762,Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5160,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z6012,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,(R Z7015 u104 104),Z2522,Z2522⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3882,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1082 93),Z5439,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,(R (R Z6328 u16 16) u80 80),Z1831,Z1831⟩,⟨Z2805,(R (R Z7451 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z293,(R (R (R Z4584 u62 62) u100 100) u126 126),Z293,Z293⟩,⟨(R u20 Z1214 20),(R Z5613 u100 100),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2170,Z6496,Z2170,Z2170⟩,⟨(R u124 Z2986 124),Z7626,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z511,(R (R Z5049 u62 62) u126 126),Z511,Z511⟩,⟨(R u91 Z1411 91),Z5801,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u109 Z2362 109),Z6801,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3318⟩,⟨⟨(R Z747 u16 16),Z5209,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6054,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2554 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4182 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1132,Z5488,Z1132,Z1132⟩,⟨Z1934,Z6362,Z1934,Z1934⟩,⟨Z2835,(R (R Z7482 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨(R u103 Z342 103),Z4692,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1278 u27 27),(R (R Z5648 u62 62) u126 126),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2235,Z6562,Z2235,Z2235⟩,⟨(R u124 (R u91 Z3035 91) 124),Z7658,(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨(R u91 Z550 91),Z5088,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u124 Z1458 124),(R (R Z5855 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6834,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3372⟩,⟨⟨(R u20 Z895 20),(R Z5237 u100 100),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1647,Z6120,Z1647,Z1647⟩,⟨(R u113 Z2602 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4334,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1152,Z5537,Z1152,Z1152⟩,⟨(R u103 Z2015 103),Z6410,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2859,Z7516,Z2859,Z2859⟩⟩,⟨⟨Z455,(R (R Z4935 u62 62) u126 126),Z455,Z455⟩,⟨Z1327,Z5734,Z1327,Z1327⟩,⟨(R u44 Z2260 44),Z6656,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7696,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u44 Z585 44),Z5121,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1494 93),Z5974,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2496 49),Z6882,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3455⟩,⟨⟨(R u91 Z980 91),(R (R (R Z5275 u62 62) u100 100) u126 126),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1723,(R Z6204 u104 104),Z1723,Z1723⟩,⟨(R u124 Z2665 124),(R (R Z7408 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3849,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1008 20),(R Z5421 u100 100),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1815 u100 100),(R (R Z6302 u16 16) u80 80),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2773,(R (R Z7434 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z276 72),Z4518,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1197,Z5580,Z1197,Z1197⟩,⟨(R u109 Z2110 109),Z6470,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2892 u104 104),Z7577,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z499,Z5011,Z499,Z499⟩,⟨(R u91 Z1391 91),(R Z5773 u100 100),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u109 Z2328 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3273,(R Z7804 u104 104),Z3273,Z3273⟩⟩,⟨⟨(R Z694 u16 16),Z5172,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,Z6020,Z1553,Z1553⟩,⟨(R u49 Z2526 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,Z5460,Z1101,Z1101⟩,⟨(R u44 Z1835 44),(R (R Z6336 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2817,(R (R Z7459 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z317,(R (R Z4615 u62 62) u126 126),Z317,Z317⟩,⟨(R u72 Z1230 72),Z5619,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R Z2183 u108 108),Z6516,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2997 u126 126),(R Z7635 u104 104),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z519,Z5058,Z519,Z519⟩,⟨Z1425,Z5807,Z1425,Z1425⟩,⟨(R u45 Z2385 45),Z6807,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3323⟩,⟨⟨(R Z773 u80 80),Z5216,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1595 93),Z6068,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2558 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4211,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1136,Z5494,Z1136,Z1136⟩,⟨Z1943,Z6380,Z1943,Z1943⟩,⟨Z2843,(R (R Z7488 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z382 72),(R (R Z4714 u62 62) u126 126),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R Z5711 u100 100),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨(R Z2239 u108 108),Z6580,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3079 124),(R Z7663 u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u91 Z558 91),Z5095,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u29 Z1477 29),(R (R Z5862 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2459 u16 16),(R Z6840 u104 104),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3384⟩,⟨⟨Z908,Z5243,Z908,Z908⟩,⟨(R Z1655 u80 80),Z6148,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2612 113),Z7342,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3729⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4346,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1164,(R Z5542 u100 100),Z1164,Z1164⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6418 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2866,Z7522,Z2866,Z2866⟩⟩,⟨⟨Z471,Z4957,Z471,Z471⟩,⟨Z1341,Z5739,Z1341,Z1341⟩,⟨(R u45 Z2303 45),Z6672,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7711 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z605,(R Z5138 u100 100),Z605,Z605⟩,⟨(R u93 Z1498 93),Z5982,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),(R (R Z6934 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩,⟨⟨(R u20 Z992 20),Z5280,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1736,Z6224,Z1736,Z1736⟩,⟨(R u113 Z2708 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3855,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1015 20),Z5426,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1822,(R (R Z6310 u16 16) u80 80),Z1822,Z1822⟩,⟨(R Z2782 u126 126),(R (R Z7439 u16 16) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4546 u62 62) u126 126),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1201,(R Z5598 u100 100),Z1201,Z1201⟩,⟨(R u109 Z2122 109),Z6478,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z7587,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z503,Z5023,Z503,Z503⟩,⟨(R u91 Z1396 91),(R Z5779 u100 100),(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u45 Z2333 45),(R (R Z6791 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3295 124),Z7836,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z718 u80 80),Z5177,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),Z6028,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),Z7089,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4083 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R Z5469 u100 100),Z1114,Z1114⟩,⟨Z1841,(R (R Z6344 u16 16) u80 80),Z1841,Z1841⟩,⟨Z2822,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z4666 u62 62) u126 126),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u72 Z1241 72),Z5624,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2187,(R Z6540 u104 104),Z2187,Z2187⟩,⟨(R u124 Z3026 124),Z7642,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u91 Z541 91),(R Z5063 u100 100),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1442 91),(R (R Z5816 u62 62) u126 126),(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u45 Z2398 45),Z6818,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5224,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1628,Z6080,Z1628,Z1628⟩,⟨(R u49 Z2577 49),Z7202,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4246 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R (R Z5501 u62 62) u126 126),Z1140,Z1140⟩,⟨Z1969,Z6392,Z1969,Z1969⟩,⟨Z2848,Z7496,Z2848,Z2848⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R (R Z4731 u62 62) u126 126),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1309,(R Z5716 u100 100),Z1309,Z1309⟩,⟨(R u44 Z2244 44),Z6600,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3087 124),Z7677,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z568,Z5101,Z568,Z568⟩,⟨(R u93 Z1486 93),Z5954,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6848 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3417⟩,⟨⟨(R Z930 u84 84),Z5264,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6174 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z7399 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4364 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1175,(R (R (R Z5549 u62 62) u100 100) u126 126),Z1175,Z1175⟩,⟨(R (R u103 Z2028 103) u104 104),Z6430,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2871,Z7533,Z2871,Z2871⟩⟩,⟨⟨Z477,(R (R Z4964 u62 62) u126 126),Z477,Z477⟩,⟨Z1349,Z5746,Z1349,Z1349⟩,⟨(R u109 Z2315 109),Z6742,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3234,Z7731,Z3234,Z3234⟩⟩,⟨⟨(R Z615 u108 108),(R Z5148 u100 100),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1502 29),Z5990,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3496⟩,⟨⟨(R u20 Z996 20),(R (R Z5296 u62 62) u126 126),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1757,Z6242,Z1757,Z1757⟩,⟨Z2750,(R (R Z7419 u16 16) u80 80),Z2750,Z2750⟩,Z3813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27933 ok27933)
