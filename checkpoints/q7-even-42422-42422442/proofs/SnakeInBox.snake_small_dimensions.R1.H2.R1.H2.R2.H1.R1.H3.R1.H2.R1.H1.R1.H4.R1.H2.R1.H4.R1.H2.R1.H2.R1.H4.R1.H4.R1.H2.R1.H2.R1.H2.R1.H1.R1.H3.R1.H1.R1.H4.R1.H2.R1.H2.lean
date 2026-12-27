import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s29561 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810737553593761820) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 112161729380396) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906480331) (lf 828752501791981604) (lf 15906480331) (lf 15906480331)) (node (lf 9298240007368015970476) (lf 8707754996888236507156) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 95117487743115) (lf 7526974222785304559632) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369155862459154448) (lf 123157516910646) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 119311441748119) (lf 118757658394704) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041811574325428) (lf 8560118002699601379364) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12013707411) (lf 6420178592157042720796) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 138554572243056) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 8707538817509052563464) (lf 14832804045) (lf 14832804045)) (node (lf 141304358904033) (lf 8707908146763358076998) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1946329101) (lf 98966650126366) (lf 1946329101) (lf 1946329101)) (node (lf 141300197744825) (lf 1130485979371716622) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676901) (lf 9003056020057410568204) (lf 15906676901) (lf 15906676901)) (lf 3391821))) (node (node (node (lf 2483134469) (lf 1144003926154002462) (lf 2483134469) (lf 2483134469)) (node (lf 127555698196616) (lf 7822284274044454305838) (lf 127555698196616) (lf 127555698196616)) (node (lf 130856783528078) (lf 1107975678689460260) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114718443) (lf 9003083046053221351444) (lf 17114718443) (lf 17114718443))) (node (node (lf 9961376916589078724614) (lf 9297870661063897497616) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93091568025198314593337364) (lf 116561118134336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 1130534362850115672) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 8707908128071660404772) (lf 1040507) (lf 1040507))) (node (node (lf 116560313360530) (lf 6715425576528734748700) (lf 116560313360530) (lf 116560313360530)) (node (lf 2056371) (lf 828747552714588168) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 8781478916191355863048) (lf 17114587351) (lf 17114587351)) (node (lf 3424519) (lf 1099008059235991632) (lf 3424519) (lf 3424519))) (node (node (lf 999886538786652302) (lf 9371810767442782191646) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15302557900) (lf 1071941932995690510) (lf 15302557900) (lf 15302557900)) (node (lf 15638257863) (lf 8560027918612425900046) (lf 15638257863) (lf 15638257863)) (lf 3490145))) (node (node (node (lf 11208302727) (lf 1008901984982138926) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 8855256909476329340980) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430150867) (lf 1130537658029604902) (lf 14430150867) (lf 14430150867)) (node (lf 8657969233) (lf 9445561710542689075222) (lf 8657969233) (lf 8657969233))) (node (node (lf 10671480967) (lf 7379517363785671557136) (lf 10671480967) (lf 10671480967)) (node (lf 65424767508519) (lf 9298077857433082495048) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 1108015261108060268) (lf 761931) (lf 761931)) (node (lf 9445872513900345131196) (lf 9076843010646034153510) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 963857191810515078) (lf 109961632350236) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559197) (lf 1130538755527983112) (lf 12953559197) (lf 12953559197)) (node (lf 140752589668572) (lf 8560262102494514708488) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359007) (lf 9076870070726705397868) (lf 3359007) (lf 3359007))) (node (node (lf 6509797393) (lf 9298167906335885885470) (lf 6509797393) (lf 6509797393)) (node (lf 57729796874311) (lf 137998642053140) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257865) (lf 9076842997451894620174) (lf 15638257865) (lf 15638257865)) (lf 3342709))) (node (node (node (lf 1006739467) (lf 1144019869408149568) (lf 1006739467) (lf 1006739467)) (node (lf 855780147877691534) (lf 117659824472116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510599237781) (lf 1153059505665212472) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007157) (lf 8781713111068560949270) (lf 2007157) (lf 2007157))) (node (node (lf 5435957261) (lf 7822338300747308433424) (lf 5435957261) (lf 5435957261)) (node (lf 105015642742935) (lf 9298167931624653324364) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056395) (lf 639585919246123016) (lf 2056395) (lf 2056395)) (node (lf 9445881521099197104318) (lf 9003056044246666379320) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 466965) (lf 6420241643651337650206) (lf 466965) (lf 466965)) (node (lf 8523341855) (lf 85221547048972) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 6789140486433576091660) (lf 1990891) (lf 1990891)) (lf 3375413)) (node (node (lf 15369347237) (lf 9297978762848117375020) (lf 15369347237) (lf 15369347237)) (node (lf 14564270217) (lf 1130512368188047382) (lf 14564270217) (lf 14564270217)) (node (lf 62129722466349) (lf 8707601874500905631764) (lf 62129722466349) (lf 62129722466349)) (lf 3408255)))) (node (node (node (node (lf 90119) (lf 1008895937198424092) (lf 90119) (lf 90119)) (node (lf 15637733541) (lf 9298167914032467279916) (lf 15637733541) (lf 15637733541)) (node (lf 14832738445) (lf 90170356006948) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574767) (lf 1062930883168305172) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552835723) (lf 85771570872336) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282405043) (lf 138550679928886) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 129752774836304) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798700558169410289718) (lf 8560181053094384680996) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7748434236364146507923) (lf 7526983236581629083676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558540946620442) (lf 698134917183275016) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14832738461) (lf 9445408580458776805384) (lf 14832738461) (lf 14832738461)) (node (lf 141304224686273) (lf 9076897071433748742214) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 121508719730837) (lf 7822239229252087496734) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231151800) (lf 1130494775464869902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 6051198666989325418510) (lf 1892455) (lf 1892455)) (lf 3244369))) (node (node (node (lf 1543577607) (lf 900814488306286627) (lf 1543577607) (lf 1543577607)) (node (lf 11611234443) (lf 9371810776238875213870) (lf 11611234443) (lf 11611234443)) (node (lf 44535388905489) (lf 891803996086911014) (lf 44535388905489) (lf 44535388905489)) (node (lf 1974385) (lf 7305649325995941199894) (lf 1974385) (lf 1974385))) (node (node (lf 96216999387275) (lf 8855211853688846254096) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702591025317) (lf 117660629778496) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401673) (lf 1062977065811017832) (lf 5973401673) (lf 5973401673)) (node (lf 2056427) (lf 9445831934216913190948) (lf 2056427) (lf 2056427))) (node (node (lf 3691241495) (lf 7084369465202851627036) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150015983770) (lf 137997836746760) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587295) (lf 7969885227341442498568) (lf 17114587295) (lf 17114587295)) (node (lf 3293449) (lf 1108019656671526992) (lf 3293449) (lf 3293449))) (node (node (lf 253981) (lf 7822338308443889827870) (lf 253981) (lf 253981)) (node (lf 12027664485213765386246) (lf 1130538755930636302) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911015) (lf 828740402130911246) (lf 16040911015) (lf 16040911015)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 918833290969448500) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877763674252) (lf 105565196386356) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430134419) (lf 1153059504457252902) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 972859988790345750) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1187857) (lf 7379562399781945344016) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855638) (lf 123158724870216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827037) (lf 1130538762373087342) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 8707755016679445807160) (lf 2089087) (lf 2089087))) (node (node (lf 7896026205551422750854) (lf 9298077833243826683932) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091061) (lf 698139315498287116) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 9003056017858387312648) (lf 876645) (lf 876645)) (lf 3227941)) (node (node (lf 6510092305) (lf 139648580960286) (lf 6510092305) (lf 6510092305)) (node (lf 57729259986953) (lf 1062934734143586324) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 7305586274501646270484) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3449251))) (node (node (node (lf 11476787339) (lf 15033720928) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 138550545711156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482325) (lf 1130522267014070342) (lf 16443482325) (lf 16443482325)) (node (lf 13724904574675183108148) (lf 9003083047152732979222) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5435957257) (lf 8265096187314162008080) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925142) (lf 139651667968076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 6051198663690790535176) (lf 6510321741) (lf 6510321741)) (node (lf 70927023841377) (lf 9076861034940148318264) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 5973155861) (lf 8264916051025648255006) (lf 5973155861) (lf 5973155861)) (node (lf 17114341567) (lf 1044920335097200652) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 9002758782482003574796) (lf 1876069) (lf 1876069)) (lf 3408183)) (node (node (lf 1368103) (lf 8855301941074556616748) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1044920335768289302) (lf 1663051) (lf 1663051)) (node (lf 132507057873101) (lf 747678907372978196) (lf 132507057873101) (lf 132507057873101)) (lf 734172510832263184)))) (node (node (node (node (lf 1335431) (lf 1144003926019784732) (lf 1335431) (lf 1335431)) (node (lf 12416491657) (lf 98967723868206) (lf 12416491657) (lf 12416491657)) (node (lf 13624729743) (lf 1044925283906158628) (lf 13624729743) (lf 13624729743)) (node (lf 13503584177088541540398) (lf 8707836061681529323540) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 112711552966797) (lf 6420178585559972954128) (lf 112711552966797) (lf 112711552966797)) (node (lf 16308953267) (lf 7896125303430559924288) (lf 16308953267) (lf 16308953267)) (node (lf 122609976533143) (lf 138005084799056) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050111280365782) (lf 1044925280483409956) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5704687637) (lf 86871887822876) (lf 5704687637) (lf 5704687637)) (node (lf 1548443) (lf 698139315229851656) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 9002749773083725561864) (lf 8523604055) (lf 8523604055)) (node (lf 1157564759124345024) (lf 1098997064119550032) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 990895282651873428) (lf 7379562407478526738462) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 581699) (lf 85221681266702) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 9002677718788222386190) (lf 7047274535) (lf 7047274535)) (lf 3490133))) (node (node (node (lf 2617368583) (lf 954857689941966892) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 116559910174766) (lf 1417261) (lf 1417261)) (node (lf 62127843385361) (lf 972868789379727398) (lf 62127843385361) (lf 62127843385361)) (node (lf 8657969263) (lf 8781388851895389683734) (lf 8657969263) (lf 8657969263))) (node (node (lf 9731956871) (lf 8264925050528321617936) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424759972) (lf 9371954901322555981888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509781) (lf 1099005862830047336) (lf 123709622509781) (lf 123709622509781)) (node (lf 114852675792889672658288700) (lf 9076689888258703278118) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100615985488019) (lf 9297978754052024352796) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094074925) (lf 1130531058946473992) (lf 4094074925) (lf 4094074925)) (node (lf 8657838169) (lf 9076689871766028861448) (lf 8657838169) (lf 8657838169)) (node (lf 3162383) (lf 9445831962804215513176) (lf 3162383) (lf 3162383))) (node (node (lf 532511) (lf 9298077834343338311710) (lf 532511) (lf 532511)) (node (lf 14430052551) (lf 1130485979774369812) (lf 14430052551) (lf 14430052551)) (node (lf 9076870068535266164902) (lf 972855590743834638) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195245))) (node (node (node (lf 1122313) (lf 12080930868) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 109963242962996) (lf 7449468971) (lf 7449468971)) (node (lf 64327403610133) (lf 1130522266074546232) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913395) (lf 1153003976569520150) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973577) (lf 8855301925681393827856) (lf 1140973577) (lf 1140973577)) (node (lf 101717107957927) (lf 138551887888456) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810587) (lf 1153059509825962102) (lf 1810587) (lf 1810587)) (node (lf 115457138711704186097745982) (lf 972878680488017976) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 5972877333) (lf 117658213859356) (lf 5972877333) (lf 5972877333)) (node (lf 1564735) (lf 738675560435449868) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 9076861008551869251592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559)) (node (node (lf 1368227) (lf 95669054717996) (lf 1368227) (lf 1368227)) (node (lf 57730333745161) (lf 1130538756333289492) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 8707538824106122330132) (lf 16040943819) (lf 16040943819)) (lf 3391869))) (node (node (node (lf 24740957888523) (lf 1135039058432458864) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362461201) (lf 9371810780636921724982) (lf 4362461201) (lf 4362461201)) (node (lf 1761367) (lf 1130533262130511942) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 6789149506826970382372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 79724123619464) (lf 117657408552976) (lf 79724123619464) (lf 79724123619464)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 7969660047360073564168) (lf 6241820701) (lf 6241820701)) (node (lf 70927023611969) (lf 972886377069412422) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 5973155849) (lf 7084333437505344225310) (lf 5973155849) (lf 5973155849)) (node (lf 12819226783) (lf 1071941932861472780) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 9002902897670079692812) (lf 7315693605) (lf 7315693605)) (lf 3440955)) (node (node (lf 10847144907794593103878) (lf 7896107278036934131756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1925323) (lf 1071941933532561430) (lf 1925323) (lf 1925323)) (node (lf 139104396091597) (lf 828743700665794580) (lf 139104396091597) (lf 139104396091597)) (lf 864780748316999696)))) (node (node (node (node (lf 89070240874630) (lf 864780749256523806) (lf 89070240874630) (lf 89070240874630)) (node (lf 101166211170440) (lf 8264961095818015064110) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040845455) (lf 1071946881670430756) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 9076843000750429503508) (lf 16175194343) (lf 16175194343))) (node (node (lf 918828892453707914) (lf 7379409277394614468624) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339638464533) (lf 9298077853035035983936) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 1130531064315183192) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050110474928310) (lf 1107975676206120996) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 117108525670547) (lf 94568469331996) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564827) (lf 738675560167014408) (lf 1564827) (lf 1564827)) (node (lf 1843423) (lf 9002758780282980319240) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 1099005860212703312) (lf 3162371) (lf 3162371))) (node (node (lf 2080563215) (lf 8265006123018195828766) (lf 2080563215) (lf 2080563215)) (node (lf 125358554317000) (lf 1044920335231418382) (lf 125358554317000) (lf 125358554317000)) (node (lf 7986798631) (lf 6789140487533087719438) (lf 7986798631) (lf 7986798631)) (lf 3391835))) (node (node (node (lf 4765048839) (lf 1135001675037114412) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 131953073193006) (lf 59926403915789) (lf 59926403915789)) (node (lf 12396716473473078755344) (lf 1062940781927301158) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8657969261) (lf 7969822184643240591382) (lf 8657969261) (lf 8657969261))) (node (node (lf 96217938911371) (lf 7822230214356251344912) (lf 96217938911371) (lf 96217938911371)) (node (lf 9002857885867424645268) (lf 138551351017536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687700) (lf 1153059508886437992) (lf 123159866687700) (lf 123159866687700)) (node (lf 141304224719037) (lf 1098969576328790054) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 118208171532423) (lf 8265006121918684200988) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107757) (lf 1130534357481406472) (lf 8389107757) (lf 8389107757)) (node (lf 141302345474265) (lf 1071931485487497224) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375389) (lf 9076861061328427384936) (lf 3375389) (lf 3375389))) (node (node (lf 237585) (lf 8855401012569777553438) (lf 237585) (lf 237585)) (node (lf 14430036103) (lf 1130494775867523092) (lf 14430036103) (lf 14430036103)) (node (lf 1621353597059760200) (lf 1107963581578215438) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3342703))) (node (node (node (lf 110510650499207) (lf 1008911880586788928) (lf 110510650499207) (lf 110510650499207)) (node (lf 61026049777679) (lf 112162266251316) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307530389) (lf 1130534360702631992) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 9445705825730765193238) (lf 16577880275) (lf 16577880275))) (node (node (lf 5435957263) (lf 8265042144118633463824) (lf 5435957263) (lf 5435957263)) (node (lf 101717107859607) (lf 116561923440716) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826971) (lf 8559919828922833928200) (lf 1826971) (lf 1826971)) (node (lf 141304358887615) (lf 1153022668267192376) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3825393673) (lf 131951865233436) (lf 3825393673) (lf 3825393673)) (node (lf 4228309039) (lf 828747552983023628) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 666609716033650700) (lf 1876131) (lf 1876131)) (lf 3326247)) (node (node (lf 10773348927599370608674) (lf 8855247897879028072492) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 128107668906183) (lf 747682760361295894) (lf 128107668906183) (lf 128107668906183)) (node (lf 1941613) (lf 7305649324896429572116) (lf 1941613) (lf 1941613)) (lf 3506557))) (node (node (node (lf 42334217805837) (lf 5829873768000938803216) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583834157) (lf 8265105215404137693238) (lf 7583834157) (lf 7583834157)) (node (lf 65426780905495) (lf 1107994370387132486) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 8560036937906308562980) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731932296) (lf 9298239956233342550032) (lf 9731932296) (lf 9731932296)) (node (lf 4362543157) (lf 131956428636256) (lf 4362543157) (lf 4362543157)) (node (lf 15101305045) (lf 9445399573259522048008) (lf 15101305045) (lf 15101305045)) (node (lf 70926084087873) (lf 1107994367903793222) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1302683) (lf 95668115193886) (lf 1302683) (lf 1302683)) (node (lf 4362575929) (lf 1107970729880502284) (lf 4362575929) (lf 4362575929)) (node (lf 1908965) (lf 1062926485121794060) (lf 1908965) (lf 1908965)) (lf 3162439)) (node (node (lf 15503581351) (lf 9298059827641410191404) (lf 15503581351) (lf 15503581351)) (node (lf 12249052440094493458444) (lf 1130538756467507222) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104127393965) (lf 9002839851673342902292) (lf 139104127393965) (lf 139104127393965)) (lf 10939924496))))) (node (node (node (node (node (lf 90117) (lf 864780749122306076) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 117659287601196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980237) (lf 1130504672546062372) (lf 13758980237) (lf 13758980237)) (node (lf 9298226494919463764140) (lf 9002902902068126203924) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112709673787531) (lf 7822122127965194256400) (lf 112709673787531) (lf 112709673787531)) (node (lf 1369155863667130384) (lf 9371954895824997842998) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 122610110881991) (lf 138003205521488) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 8707691955289546227748) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 6641539521041959993372) (lf 14161191059) (lf 14161191059)) (node (lf 105565532897460) (lf 139654083887216) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353237) (lf 8781325793804024987656) (lf 16980353237) (lf 16980353237)) (node (lf 141304358904001) (lf 9003056051943247773766) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 85837127663780156267462668) (lf 7084369466302363254814) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 141300197728441) (lf 738675560569667598) (lf 141300197728441) (lf 141300197728441)) (node (lf 2007269) (lf 9003074034455920082956) (lf 2007269) (lf 2007269)) (lf 3457357))) (node (node (node (lf 2483200005) (lf 783720904101576748) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 7896071250339426730030) (lf 1400875) (lf 1400875)) (node (lf 130856783495310) (lf 1130538757407031332) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718439) (lf 9445831925420820168724) (lf 17114718439) (lf 17114718439))) (node (node (lf 9961448974183116652550) (lf 7379472327789397770256) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593222676) (lf 9371900858127027437632) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 53332287348821) (lf 1130537661385048152) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072827) (lf 8781695104366632828964) (lf 2072827) (lf 2072827))) (node (node (lf 116560313417877) (lf 7527082315773431414812) (lf 116560313417877) (lf 116560313417877)) (node (lf 1400987) (lf 891797947497889800) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 9002839845076273135624) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 1108015258624950352) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459926) (lf 7896107270340352737310) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 1130534357884059662) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 8781388847497343172622) (lf 15638257831) (lf 15638257831)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 1080959579020197934) (lf 13355786375) (lf 13355786375)) (node (lf 846771849111306380) (lf 100067638165556) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309199059) (lf 1107976778201088038) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107241) (lf 891795194960723990) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222791) (lf 7527091316375616405520) (lf 11745222791) (lf 11745222791)) (node (lf 65424767508503) (lf 116561655005256) (lf 65424767508503) (lf 65424767508503)) (node (lf 680011) (lf 1130538762238869612) (lf 680011) (lf 680011)) (node (lf 9445872513900345000124) (lf 9076861025044543668262) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 963870386419851410) (lf 7822338307344378200092) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980123837) (lf 1153006725885853704) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668568) (lf 8707836055084459556872) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408159) (lf 9076897092324469669996) (lf 3408159) (lf 3408159))) (node (node (lf 532497) (lf 131951999451166) (lf 532497) (lf 532497)) (node (lf 44535120453641) (lf 1130522263658627092) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175145189) (lf 9076861011850404134926) (lf 16175145189) (lf 16175145189)) (lf 3252619))) (node (node (node (lf 9597722763) (lf 13423108168) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 123157382692916) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443449557) (lf 108862053679174) (lf 16443449557) (lf 16443449557)) (node (lf 68727329415221) (lf 9003074039953478221846) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5435957261) (lf 8855355968876922372112) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 131955086458956) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 7969633025762309292040) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 9076843020541638803512) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 729109) (lf 6641602572536254922782) (lf 729109) (lf 729109)) (node (lf 12953575607) (lf 137998105182220) (lf 12953575607) (lf 12953575607)) (node (lf 1925283) (lf 738667310071709708) (lf 1925283) (lf 1925283)) (lf 3424565)) (node (node (lf 15369412773) (lf 7527136367765052981292) (lf 15369412773) (lf 15369412773)) (node (lf 15638012041) (lf 85222218137622) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 9002749779680795328532) (lf 68726792233005) (lf 68726792233005)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080953531236483100) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 131952938975276) (lf 12416508041) (lf 12416508041)) (node (lf 15906480269) (lf 137999715794980) (lf 15906480269) (lf 15906480269)) (node (lf 13503584177088541573222) (lf 1071938082557263892) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 95118293082253) (lf 9297861653864642740240) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148170899) (lf 139650191573046) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 138004547862608) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421719) (lf 8707755005684329529380) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1220629) (lf 7895918118056491204636) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 1130480481410842632) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 738665111048454152) (lf 16980353181) (lf 16980353181)) (node (lf 141304224555201) (lf 9445831952908610863174) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 121508719730829) (lf 8264961087021922041886) (lf 121508719730829) (lf 121508719730829)) (node (lf 140750441922748) (lf 1130504671069667342) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 7305577264003856629774) (lf 7449944167) (lf 7449944167)) (lf 3293521))) (node (node (node (lf 2617319431) (lf 900814494413422636) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 8855337970971087274030) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192781) (lf 1130512369261789222) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211053) (lf 738672807629848598) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731956875) (lf 94567664025616) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025301) (lf 9371909865326282195008) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288981) (lf 1130533264412213352) (lf 6510288981) (lf 6510288981)) (node (lf 2072701) (lf 9002839861568947552294) (lf 2072701) (lf 2072701))) (node (node (lf 5838725143) (lf 7822239228152575868956) (lf 5838725143) (lf 5838725143)) (node (lf 4362575925) (lf 972862740790706184) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 8560181037701221892104) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 8707908156658962727000) (lf 3326217) (lf 3326217))) (node (node (lf 2080612369) (lf 7896125284738862252062) (lf 2080612369) (lf 2080612369)) (node (lf 12027736542807803314182) (lf 1153006726288506894) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 8560181040999756775438) (lf 16577781959) (lf 16577781959)) (lf 3228009))) (node (node (node (lf 11208417415) (lf 954862087988478004) (lf 11208417415) (lf 11208417415)) (node (lf 8707709974640019669132) (lf 9298023803242437673012) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16309182611) (lf 891813891691561016) (lf 16309182611) (lf 16309182611)) (node (lf 132507124990184) (lf 1044917583902015510) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9346855575561) (lf 7527136352371890192400) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104703966975552176150) (lf 9298167929425630068808) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810643) (lf 1153059509289091182) (lf 1810643) (lf 1810643)) (node (lf 70927023792239) (lf 9002902921859335503928) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 188437) (lf 8265096193911231774748) (lf 188437) (lf 188437)) (node (lf 12684992669) (lf 1130484879725854732) (lf 12684992669) (lf 12684992669)) (node (lf 876647) (lf 9076842994153359736840) (lf 876647) (lf 876647)) (lf 3260709)) (node (node (lf 303139) (lf 7822203208151649861676) (lf 303139) (lf 303139)) (node (lf 57730333810761) (lf 1071941933398343700) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 675621313334919188) (lf 16040960235) (lf 16040960235)) (lf 3187075))) (node (node (node (lf 13624270987) (lf 1135030262339436640) (lf 13624270987) (lf 13624270987)) (node (lf 4362461229) (lf 139650057355316) (lf 4362461229) (lf 4362461229)) (node (lf 14832803989) (lf 1044943975603830854) (lf 14832803989) (lf 14832803989)) (node (lf 139104664576213) (lf 9076870023447705403414) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 663569) (lf 8855391997673941401616) (lf 663569) (lf 663569)) (node (lf 9076626847213796245654) (lf 117661971955796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 6789068426640514777096) (lf 8389402717) (lf 8389402717)) (node (lf 70927023841345) (lf 9445795916415010439224) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 466953) (lf 8855211861385427648542) (lf 466953) (lf 466953)) (node (lf 12819292335) (lf 1130531059214909452) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 8707691942095406694412) (lf 7315726437) (lf 7315726437)) (lf 3424567)) (node (node (lf 30239724199943) (lf 105564659515436) (lf 30239724199943) (lf 30239724199943)) (node (lf 1679563) (lf 1130531059885998102) (lf 1679563) (lf 1679563)) (node (lf 139104396091621) (lf 8560036929110215540756) (lf 139104396091621) (lf 139104396091621)) (lf 774708755769425936)))) (node (node (node (node (lf 1204363) (lf 774708756708950046) (lf 1204363) (lf 1204363)) (node (lf 15637880997) (lf 7084369475098456277038) (lf 15637880997) (lf 15637880997)) (node (lf 16040681615) (lf 1130531060825522212) (lf 16040681615) (lf 16040681615)) (node (lf 140203907735787) (lf 9002983966861419020308) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 774704907479523466) (lf 6641539514444890226704) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16308920467) (lf 8265060184905422045248) (lf 16308920467) (lf 16308920467)) (node (lf 135804116066455) (lf 138005219033168) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280365750) (lf 1062939679261327396) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 46732801187861) (lf 9297870667660967264284) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056381) (lf 1130484879457419272) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 9445471630853560107016) (lf 6376054815) (lf 6376054815)) (node (lf 1157564759124213952) (lf 1108004263508508752) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 990895282651873420) (lf 7527136360068471586846) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 14295867593) (lf 137998239399950) (lf 14295867593) (lf 14295867593)) (node (lf 7449927751) (lf 6051207674188580175886) (lf 7449927751) (lf 7449927751)) (lf 3359063))) (node (node (node (lf 4764852231) (lf 1008900885470511148) (lf 4764852231) (lf 4764852231)) (node (lf 3020201997) (lf 117659421818926) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192721) (lf 1130522264866586662) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211025) (lf 9445471638550141501462) (lf 7584211025) (lf 7584211025))) (node (node (lf 96217938927759) (lf 95667175669776) (lf 96217938927759) (lf 96217938927759)) (node (lf 9002857885867424759956) (lf 131954281152576) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764553) (lf 1108013062084804712) (lf 119311441764553) (lf 119311441764553)) (node (lf 114852675792889672121417788) (lf 972868784883367974) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118208171532435) (lf 7379562406379015110684) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074909) (lf 1062934733338279944) (lf 4094074909) (lf 4094074909)) (node (lf 8657838161) (lf 972852292208951304) (lf 8657838161) (lf 8657838161)) (node (lf 3244303) (lf 9445840970003470270552) (lf 3244303) (lf 3244303))) (node (node (lf 794655) (lf 8855392005370522796062) (lf 794655) (lf 794655)) (node (lf 13490512007) (lf 738675560972320788) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 1044913185855504398) (lf 1908841) (lf 1908841)) (lf 3162479))) (node (node (node (lf 4899086345) (lf 1135006073083625524) (lf 4899086345) (lf 4899086345)) (node (lf 3154436111) (lf 9371846808334429126708) (lf 3154436111) (lf 3154436111)) (node (lf 12544200349672429731860) (lf 1130531062167699512) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16577896691) (lf 8707836062781040951318) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898505) (lf 105562780467216) (lf 44531361898505) (lf 44531361898505)) (node (lf 101717107957911) (lf 139651399532616) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 5239505895649074839560) (lf 1827027) (lf 1827027)) (node (lf 115457101795695841518534718) (lf 1044936275599687736) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 188425) (lf 8855446047466539712540) (lf 188425) (lf 188425)) (node (lf 4362592311) (lf 1130493675819008012) (lf 4362592311) (lf 4362592311)) (node (lf 1892581) (lf 9445795890026731372552) (lf 1892581) (lf 1892581)) (lf 3227943)) (node (node (lf 1400995) (lf 7084360466799689891884) (lf 1400995) (lf 1400995)) (node (lf 14564270279) (lf 1153059503249293332) (lf 14564270279) (lf 14564270279)) (node (lf 16040943787) (lf 9445408587055846572052) (lf 16040943787) (lf 16040943787)) (lf 3416479))) (node (node (node (lf 24740957921293) (lf 16912769148) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583834159) (lf 8265042165009354391606) (lf 7583834159) (lf 7583834159)) (node (lf 65426915254343) (lf 1071965573368102982) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 7305658340891777351716) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 79724123619464) (lf 123154966773776) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558581) (lf 131955757547606) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369933) (lf 8559955857719852957704) (lf 8389369933) (lf 8389369933)) (node (lf 70926889525345) (lf 1044943972181082182) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 237595) (lf 7527055295275178770462) (lf 237595) (lf 237595)) (node (lf 17114325167) (lf 1130534357749841932) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 9076689873965052117004) (lf 7852564517) (lf 7852564517)) (lf 3522875)) (node (node (lf 10847144912192639614982) (lf 8265042159511796252716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663115) (lf 1130534358420930582) (lf 1663115) (lf 1663115)) (node (lf 139104396091565) (lf 7969822183543728963604) (lf 139104396091565) (lf 139104396091565)) (lf 1008895936393117712)))) (node (node (node (node (lf 872488965) (lf 1008895937332641822) (lf 872488965) (lf 872488965)) (node (lf 127555698213028) (lf 8855256906177794457646) (lf 127555698213028) (lf 127555698213028)) (node (lf 130856783528134) (lf 1130534359360454692) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114734831) (lf 9003074038853966594068) (lf 17114734831) (lf 17114734831))) (node (node (lf 918828892453732493) (lf 7526983229984559317008) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 64325255864357) (lf 9371864829330008408128) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076770979996205891734) (lf 1062968269717995608) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372058511608756486326) (lf 1153011673150914596) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117110136348821) (lf 7822203199355556839452) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056383) (lf 1130493675550572552) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 828737103596027912) (lf 17114603743) (lf 17114603743)) (node (lf 3187075) (lf 1108013059601662032) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572064459407374) (lf 8855301933377975222302) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14228750536) (lf 1130531059349127182) (lf 14228750536) (lf 14228750536)) (node (lf 6912794663) (lf 7305649321597894688782) (lf 6912794663) (lf 6912794663)) (lf 3318163))) (node (node (node (lf 79187223900077411688054791) (lf 1144008874291871788) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 130303739125925) (lf 139649654702126) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716473473078722576) (lf 1130533259983028262) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584194641) (lf 8707691947592964833302) (lf 7584194641) (lf 7584194641))) (node (node (lf 10671480971) (lf 8264952072126085890064) (lf 10671480971) (lf 10671480971)) (node (lf 1499191) (lf 139650862661696) (lf 1499191) (lf 1499191)) (node (lf 119311374647496) (lf 1071986464089030764) (lf 119311374647496) (lf 119311374647496)) (node (lf 141304224653533) (lf 1107976775717748774) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118209782210711) (lf 8855301932278463594524) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107741) (lf 1098963530357309448) (lf 8389107741) (lf 8389107741)) (node (lf 1153045214564942040) (lf 1098953083654373384) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440925) (lf 9445795942803289505896) (lf 3440925) (lf 3440925))) (node (node (lf 532509) (lf 117658348077086) (lf 532509) (lf 532509)) (node (lf 1035945575462789254) (lf 1130504671472320532) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1621357445551800392) (lf 1152999578523009038) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3482023))) (node (node (node (lf 13490004103) (lf 1080969474624847936) (lf 13490004103) (lf 13490004103)) (node (lf 131403384971407) (lf 9298077846437966217268) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416787) (lf 1130537659237564472) (lf 16443416787) (lf 16443416787)) (node (lf 16577880243) (lf 8707908120375079010326) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140957193) (lf 8855337954478412857360) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 117661435084876) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728715) (lf 5460875831733246869512) (lf 1728715) (lf 1728715)) (node (lf 140204310388927) (lf 9002983986652628320312) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5972877321) (lf 9298239962830412316700) (lf 5972877321) (lf 5972877321)) (node (lf 4228309023) (lf 1130504670935449612) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 8707529812508821061644) (lf 1925351) (lf 1925351)) (lf 3178801)) (node (node (lf 10773348923200854310916) (lf 98967589650476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502125705) (lf 1130494776001740822) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792478797) (lf 738671708118220820) (lf 68726792478797) (lf 68726792478797)) (lf 3539325))) (node (node (node (lf 81000834017446539126980612) (lf 6346382602065745772560) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583670289) (lf 8855401025763917086774) (lf 7583670289) (lf 7583670289)) (node (lf 103367511432038939215151126) (lf 1130538759688732742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513849524) (lf 7305739405685070168100) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1204243) (lf 138548129792016) (lf 1204243) (lf 1204243)) (node (lf 106115288719541) (lf 9298240000213807661152) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 6789077433839769534472) (lf 15101305037) (lf 15101305037)) (node (lf 141304359002353) (lf 8560262136579375169606) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1269907) (lf 7084360459103108497438) (lf 1269907) (lf 1269907)) (node (lf 532537) (lf 1130538755796418572) (lf 532537) (lf 532537)) (node (lf 15638241445) (lf 1098955282677628940) (lf 15638241445) (lf 15638241445)) (lf 3227975)) (node (node (lf 12282290311) (lf 9371846803936382615596) (lf 12282290311) (lf 12282290311)) (node (lf 12249124497688531386380) (lf 1153059503383511062) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9298240007368016167116) (lf 9445561709443177447444) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 734173611149213724))))) (node (node (node (node (node (lf 286725) (lf 900809546141335580) (lf 286725) (lf 286725)) (node (lf 12416508069) (lf 8855446056262632734764) (lf 12416508069) (lf 12416508069)) (node (lf 130305886871693) (lf 891802896575283236) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007367613317292) (lf 9076689878363098628116) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 95118293049483) (lf 8264843985735028801552) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369155863667114000) (lf 131953610063926) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 122610110881943) (lf 127553751547984) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826975260759) (lf 891802891542118436) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12013723795) (lf 7084261378811794538524) (lf 12013723795) (lf 12013723795)) (node (lf 499739) (lf 139654889193596) (lf 499739) (lf 499739)) (node (lf 14832803997) (lf 9002686722688942260232) (lf 14832803997) (lf 14832803997)) (node (lf 141304358772929) (lf 9076843028238220197958) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 103914386137229) (lf 7379517371482252951582) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624304824) (lf 1130493675953225742) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 9076861010750892507148) (lf 16443547813) (lf 16443547813)) (lf 3490125))) (node (node (node (lf 1105927) (lf 810742501865848876) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 8265006131814288850990) (lf 3154485291) (lf 3154485291)) (node (lf 53331750395977) (lf 1153059504323035172) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718383) (lf 6125057705276382412822) (lf 17114718383) (lf 17114718383))) (node (node (lf 9961448981879765196806) (lf 7527046280379342618640) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 134702322573461) (lf 8265105220901695832128) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973401685) (lf 1130538760896692312) (lf 5973401685) (lf 5973401685)) (node (lf 2089211) (lf 9076843009546522525732) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 8264952078723155656732) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 1130512367248523272) (lf 2056363) (lf 2056363)) (node (lf 2089183) (lf 9445561702846107680776) (lf 2089183) (lf 2089183)) (node (lf 3211529) (lf 1153051255569743952) (lf 3211529) (lf 3211529))) (node (node (lf 999903581552459918) (lf 8855337962174994251806) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 47833655336967) (lf 1098963530759962638) (lf 47833655336967) (lf 47833655336967)) (node (lf 16577847527) (lf 9002749776382260445198) (lf 16577847527) (lf 16577847527)) (lf 3195235))) (node (node (node (lf 10134610055) (lf 11678277678) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877763674276) (lf 7527136372163099492404) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14295916691) (lf 1130538757541249062) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363565) (lf 9076689879462610255894) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 11745353871) (lf 8264961079325340647440) (lf 11745353871) (lf 11745353871)) (node (lf 65424633159703) (lf 8265105225299742343240) (lf 65424633159703) (lf 65424633159703)) (node (lf 679963) (lf 1130537662861443182) (lf 679963) (lf 679963)) (node (lf 9445872513899808129212) (lf 9076897053841562697766) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 963870385950048390) (lf 8855355975473992138780) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058221) (lf 1153059502443986952) (lf 12685058221) (lf 12685058221)) (node (lf 140752589652184) (lf 9002983960264349253640) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178789) (lf 9076897093423981297774) (lf 3178789) (lf 3178789))) (node (node (lf 794641) (lf 9298239963929923944478) (lf 794641) (lf 794641)) (node (lf 57730333745223) (lf 1044920335634071572) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241481) (lf 6051207677487115059220) (lf 15638241481) (lf 15638241481)) (lf 3277175))) (node (node (node (lf 11476770955) (lf 14228414548) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 131953475846196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564368533) (lf 138001997496390) (lf 14564368533) (lf 14564368533)) (node (lf 68727329169461) (lf 9076861016248450646038) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 139273) (lf 112159850332176) (lf 139273) (lf 139273)) (node (lf 7010591510958326464662) (lf 9298239989218691383372) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956932425629850) (lf 8707502788712033533960) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2105473) (lf 9445777902016500924472) (lf 2105473) (lf 2105473))) (node (node (lf 3825377289) (lf 7084324430306089467934) (lf 3825377289) (lf 3825377289)) (node (lf 12953575599) (lf 972862741059141644) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 8707601870102859120652) (lf 1990819) (lf 1990819)) (lf 3506485)) (node (node (lf 125906229502117) (lf 7896071249239915102252) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906121) (lf 137998776270870) (lf 128107668906121) (lf 128107668906121)) (node (lf 110016382146554406048989228) (lf 9445471637450629873684) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 10940022812) (lf 1138823) (lf 1138823)) (node (lf 15637880999) (lf 138550008840236) (lf 15637880999) (lf 15637880999)) (node (lf 1062970472097464460) (lf 972867689868099620) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13503521126143666995246) (lf 1098959680724140052) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 112710479126669) (lf 9371648630159615164432) (lf 112710479126669) (lf 112710479126669)) (node (lf 16308936883) (lf 109964048269376) (lf 16308936883) (lf 16308936883)) (node (lf 135804116164807) (lf 130852286480464) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 9076689887159191650340) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3557007381) (lf 8264852999531353325596) (lf 3557007381) (lf 3557007381)) (node (lf 1548467) (lf 698136016694919176) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 8560027915313891016712) (lf 6510338135) (lf 6510338135)) (node (lf 141303419248833) (lf 1044953867785797712) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 846763051944411276) (lf 8855256897381701435422) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 140750441922744) (lf 891797947900542990) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986815079) (lf 666610815545278478) (lf 7986815079) (lf 7986815079)) (lf 3391829))) (node (node (node (lf 4764803079) (lf 900814488306475052) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 109962840309806) (lf 11745452171) (lf 11745452171)) (node (lf 53331750395921) (lf 91269867634726) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913489) (lf 7969732112650693017622) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 87420906365063) (lf 9297933711458680799248) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322458773) (lf 8855446067257749012544) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 1071984265065775208) (lf 5973385289) (lf 5973385289)) (node (lf 70926889558125) (lf 8560181054193896308774) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838921751) (lf 7896026204447548293148) (lf 5838921751) (lf 5838921751)) (node (lf 4362575917) (lf 1130522262853320712) (lf 4362575917) (lf 4362575917)) (node (lf 70925010280529) (lf 8707754990291166740488) (lf 70925010280529) (lf 70925010280529)) (node (lf 3195149) (lf 9076843038133824847960) (lf 3195149) (lf 3195149))) (node (node (lf 4362330141) (lf 8855355976573503766558) (lf 4362330141) (lf 4362330141)) (node (lf 98531217821732469624815622) (lf 1153059502846640142) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 9002902898769591320590) (lf 16577781927) (lf 16577781927)) (lf 3309929))) (node (node (node (lf 13355901063) (lf 1008905283517022260) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 9371810779537410097204) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1089988771796639890) (lf 1130512370469748792) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 140753663541480) (lf 1062931982679932950) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1140973581) (lf 7822284257551779889168) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 9371954905720602493000) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810635) (lf 1130538762775740532) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186634747998) (lf 9076689898154307928120) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1543675913) (lf 8855392004271011168284) (lf 1543675913) (lf 1543675913)) (node (lf 16980091053) (lf 698140415009931276) (lf 16980091053) (lf 16980091053)) (node (lf 942183) (lf 8781713103371979554824) (lf 942183) (lf 942183)) (lf 3309861)) (node (node (lf 319523) (lf 8264925065921484406828) (lf 319523) (lf 319523)) (node (lf 48933703852041) (lf 1130534358286712852) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 7969669061156398088212) (lf 15906726091) (lf 15906726091)) (lf 3219847))) (node (node (node (lf 7453250302387237781643) (lf 1144037461594194016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154485265) (lf 7527136373262611120182) (lf 3154485265) (lf 3154485265)) (node (lf 16443416725) (lf 1130531063107223622) (lf 16443416725) (lf 16443416725)) (node (lf 139104664576181) (lf 9076897045045469675542) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 79724190736521) (lf 116557896908816) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 123159530176596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 7305577260705321746440) (lf 6241820749) (lf 6241820749)) (node (lf 70927023743073) (lf 9003083065844430651448) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 729097) (lf 94568603549726) (lf 729097) (lf 729097)) (node (lf 12819292319) (lf 1062934733606715404) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 891789697402585100) (lf 7852597349) (lf 7852597349)) (lf 3359035)) (node (node (lf 10846928735012479320070) (lf 9371810775139363586092) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15772262603) (lf 1062934734277804054) (lf 15772262603) (lf 15772262603)) (node (lf 132507057823949) (lf 9002758786880050085908) (lf 132507057823949) (lf 132507057823949)) (lf 774698305241579536)))) (node (node (node (node (lf 1335435) (lf 783715955963707422) (lf 1335435) (lf 1335435)) (node (lf 15637717129) (lf 7379517380278345973806) (lf 15637717129) (lf 15637717129)) (node (lf 14966907023) (lf 1062939682415673380) (lf 14966907023) (lf 14966907023)) (node (lf 16175194347) (lf 8707908119275567382548) (lf 16175194347) (lf 16175194347))) (node (node (lf 918820095555379338) (lf 6715326490739862650896) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8929043885775664726162) (lf 8855355995265201438784) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571270) (lf 140754333728848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280234678) (lf 1071946878650286116) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 83418980840616371454885892) (lf 7527046286976412385308) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564851) (lf 698140414741495816) (lf 1564851) (lf 1564851)) (node (lf 8523603999) (lf 747672310303211528) (lf 8523603999) (lf 8523603999)) (node (lf 1157564758318907584) (lf 1062977062656868432) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 8117414155484147122316) (lf 7822284265248361283614) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15369609417) (lf 972862741193359374) (lf 15369609417) (lf 15369609417)) (node (lf 7449927719) (lf 675618014800035854) (lf 7449927719) (lf 7449927719)) (lf 3424599))) (node (node (node (lf 2617434119) (lf 1080958479508570156) (lf 2617434119) (lf 2617434119)) (node (lf 7315234853) (lf 123156980039726) (lf 7315234853) (lf 7315234853)) (node (lf 12396644407632368042000) (lf 1044926383417786406) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129722695761) (lf 747680006884605974) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10671497359) (lf 7084360451406527102992) (lf 10671497359) (lf 10671497359)) (node (lf 9002839869819446395028) (lf 9298239982621621616704) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 1130538761970434152) (lf 123709622509769) (lf 123709622509769)) (node (lf 114852565098911132447113276) (lf 1044926379995037734) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118209782145171) (lf 7527136358968959959068) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 1130533257969762312) (lf 8389107765) (lf 8389107765)) (node (lf 106390194929471084095537232) (lf 1044909887320621064) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3293455) (lf 8781713156148537688168) (lf 3293455) (lf 3293455))) (node (node (lf 4362330129) (lf 116558836432926) (lf 4362330129) (lf 4362330129)) (node (lf 127008023060679) (lf 1130493676355878932) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621357445551800420) (lf 1062927584633421838) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3244399))) (node (node (node (lf 9740205138888510980100) (lf 864791194952532022) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 7822338320538517733428) (lf 7449468967) (lf 7449468967)) (node (lf 102762974726248130400632852) (lf 1062950677531951160) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662547) (lf 8781623039076013375510) (lf 16443662547) (lf 16443662547))) (node (node (lf 139279) (lf 9298023783451228373008) (lf 139279) (lf 139279)) (node (lf 105015777091751) (lf 9372081006510169096264) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827019) (lf 7305541231908302716936) (lf 1827019) (lf 1827019)) (node (lf 141304358953199) (lf 1098979471933440056) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 466967) (lf 123155772080156) (lf 466967) (lf 466967)) (node (lf 4362592303) (lf 747682759690207244) (lf 4362592303) (lf 4362592303)) (node (lf 1925349) (lf 639588118269378572) (lf 1925349) (lf 1925349)) (lf 3260711)) (node (node (lf 1466531) (lf 7379508371979579588652) (lf 1466531) (lf 1466531)) (node (lf 15638012103) (lf 738675561106538518) (lf 15638012103) (lf 15638012103)) (node (lf 15772246187) (lf 6125057704176870785044) (lf 15772246187) (lf 15772246187)) (lf 3441021))) (node (node (node (lf 42333143965709) (lf 17046986878) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583686673) (lf 109963377180726) (lf 7583686673) (lf 7583686673)) (node (lf 48934106488855) (lf 1130534361642156102) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664330421) (lf 747687703466000420) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731948684) (lf 9298167898639304491024) (lf 9731948684) (lf 9731948684)) (node (lf 3825655861) (lf 138552827412566) (lf 3825655861) (lf 3825655861)) (node (lf 6241755165) (lf 8707529810309797806088) (lf 6241755165) (lf 6241755165)) (node (lf 70926889525313) (lf 1062958370958999622) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 253979) (lf 8264925058224903012382) (lf 253979) (lf 253979)) (node (lf 17114325151) (lf 1098963530625744908) (lf 17114325151) (lf 17114325151)) (node (lf 15906709733) (lf 972854491232206860) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 12282355879) (lf 8855337969871575646252) (lf 12282355879) (lf 12282355879)) (node (lf 1679437) (lf 1130537656955863062) (lf 1679437) (lf 1679437)) (node (lf 132507057627309) (lf 8560117993903508357140) (lf 132507057627309) (lf 132507057627309)) (lf 1080943082922598416)))) (node (node (node (node (lf 1409359877) (lf 10940039198) (lf 1409359877) (lf 1409359877)) (node (lf 127554490237064) (lf 100067235512366) (lf 127554490237064) (lf 127554490237064)) (node (lf 122059348295822) (lf 1098968479434702884) (lf 122059348295822) (lf 122059348295822)) (node (lf 140203907735727) (lf 9076861015148939018260) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1171471) (lf 8855148803294062952464) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 8265096213702441074752) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798002144061472918) (lf 1130533263338471512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 8560262117887677497380) (lf 2056315) (lf 2056315))) (node (node (lf 98966516703378) (lf 8264925057125391384604) (lf 98966516703378) (lf 98966516703378)) (node (lf 1466539) (lf 747682759421771784) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 7969822176946659196936) (lf 15101321375) (lf 15101321375)) (node (lf 3449251) (lf 1153049056546455632) (lf 3449251) (lf 3449251))) (node (node (lf 105014031999119) (lf 105563719991326) (lf 105014031999119) (lf 105014031999119)) (node (lf 15302492360) (lf 1062934733740933134) (lf 15302492360) (lf 15302492360)) (node (lf 16040927463) (lf 738668409583337486) (lf 16040927463) (lf 16040927463)) (lf 3375457))) (node (node (node (lf 9597689991) (lf 864786796906020910) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 7379517383576880857140) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901350691461164236816) (lf 1071947981182058534) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8657969257) (lf 8781478923887937257494) (lf 8657969257) (lf 8657969257))) (node (node (lf 11745222795) (lf 8855247882485865283600) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508531) (lf 9372081002112122585152) (lf 65424767508531) (lf 65424767508531)) (node (lf 123159866687688) (lf 1130534364192292972) (lf 123159866687688) (lf 123159866687688)) (node (lf 141304224653501) (lf 8707908129171172032550) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 118209782145159) (lf 105563585773596) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559221) (lf 1130537656016338952) (lf 12953559221) (lf 12953559221)) (node (lf 123709958095064) (lf 1107960283043332104) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490077) (lf 9076897090125446414440) (lf 3490077) (lf 3490077))) (node (node (lf 794653) (lf 8855446048566051340318) (lf 794653) (lf 794653)) (node (lf 1646665) (lf 1130512368053829652) (lf 1646665) (lf 1646665)) (node (lf 1621357445551784008) (lf 8707908115977032499214) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3195253))) (node (node (node (lf 13490069641) (lf 12886237248) (lf 13490069641) (lf 13490069641)) (node (lf 131403384938639) (lf 8265096207105371308084) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 1107986671322202139) (lf 14295916693) (lf 14295916693)) (node (lf 16309182643) (lf 9076843001849941131286) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361882121) (lf 109960827043856) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669463) (lf 8855446073854818779212) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056403) (lf 5534662808028219293704) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 9076770962947600744504) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5973155863) (lf 138548935098396) (lf 5973155863) (lf 5973155863)) (node (lf 8523341879) (lf 891797947766325260) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 9002677717688710758412) (lf 1990887) (lf 1990887)) (lf 3211569)) (node (node (lf 10773348927598900822020) (lf 9297969755648862617644) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128106595147913) (lf 1130504671606538262) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 7969732111551181389844) (lf 68727060930637) (lf 68727060930637)) (lf 3359103))) (node (node (node (lf 81000834017453136398098436) (lf 6641530507245635469328) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7583834129) (lf 117659958689846) (lf 7583834129) (lf 7583834129)) (node (lf 119311441748167) (lf 1153030366660919366) (lf 119311441748167) (lf 119311441748167)) (node (lf 1103514964915290292) (lf 828752496758816804) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1543675923) (lf 139647641436176) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 138553498501216) (lf 12416639157) (lf 12416639157)) (node (lf 16980386013) (lf 675614716265152520) (lf 16980386013) (lf 16980386013)) (node (lf 141304359002337) (lf 8707836089169320017990) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1269899) (lf 7527082316872943042590) (lf 1269899) (lf 1269899)) (node (lf 8657575993) (lf 1153059502712422412) (lf 8657575993) (lf 8657575993)) (node (lf 16443613413) (lf 1107962482066587660) (lf 16443613413) (lf 16443613413)) (lf 3293511)) (node (node (lf 15503646887) (lf 8265060173910305767468) (lf 15503646887) (lf 15503646887)) (node (lf 12249124504285601153036) (lf 747687708499165220) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298240007368016167084) (lf 891794095449096212) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 774708756574732316))))) (node (node (node (node (node (lf 548869) (lf 954852741669879836) (lf 548869) (lf 548869)) (node (lf 11208532105) (lf 123156845821996) (lf 11208532105) (lf 11208532105)) (node (lf 15906611405) (lf 1130512369127571492) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 1044916484390387732) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093899) (lf 8855139796094808195088) (lf 112710479093899) (lf 112710479093899)) (node (lf 3691421747) (lf 9372026953419035902006) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 138004279394384) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 7969885242734605287460) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161207443) (lf 7379409283991684235292) (lf 14161207443) (lf 14161207443)) (node (lf 516147) (lf 137999849668635) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 9076473698983914684424) (lf 16980353229) (lf 16980353229)) (node (lf 141304224686305) (lf 9076861042636729712710) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 121506572181645) (lf 7527091324072197799966) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151800) (lf 747682759824424974) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876133) (lf 9445831921022773657612) (lf 1876133) (lf 1876133)) (lf 3178833))) (node (node (node (lf 1006706695) (lf 864785697394393132) (lf 1006706695) (lf 1006706695)) (node (lf 11745468587) (lf 105564793733166) (lf 11745468587) (lf 11745468587)) (node (lf 62127843418185) (lf 1130504672680280102) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 6789140491931134230550) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 87420906365067) (lf 8264916043329066860560) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973625493) (lf 8855401031261475225664) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288983) (lf 1153059507812696152) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 9076861023945032040484) (lf 2056435) (lf 2056435))) (node (node (lf 2080563219) (lf 98966515908636) (lf 2080563219) (lf 2080563219)) (node (lf 2056347) (lf 85221278613512) (lf 2056347) (lf 2056347)) (node (lf 1826975) (lf 891787498379329544) (lf 1826975) (lf 1826975)) (node (lf 3227913) (lf 1108016358136594512) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140077751713934) (lf 109961766567966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12027736550504451858498) (lf 1107970730014720014) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911047) (lf 9076536752677232869390) (lf 16040911047) (lf 16040911047)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 900818892459933748) (lf 11208351879) (lf 11208351879)) (node (lf 1062944631225090188) (lf 8855301945472603127860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 1153012774474874918) (lf 16309215443) (lf 16309215443)) (node (lf 141303419363561) (lf 9445624760937472376854) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6420178585566483398790) (lf 100065222246416) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93694038668630720082395158) (lf 117661166649416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608356753915930) (lf 1108016360619688046) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 9445831935316424818726) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 963870386419851398) (lf 112160655638556) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685058205) (lf 698136016963354636) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 8707908112678497615880) (lf 843877) (lf 843877)) (lf 3195173)) (node (node (lf 794689) (lf 138549069316126) (lf 794689) (lf 794689)) (node (lf 48933166964745) (lf 1130531059751780372) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145161) (lf 6789077440436839301140) (lf 16175145161) (lf 16175145161)) (lf 3342711))) (node (node (node (lf 13624254603) (lf 1080987066810892384) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 9298239976024551850036) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771093) (lf 972886381565771846) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724936101522781798484) (lf 9445795897723312766998) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5435957257) (lf 9298077826646756917264) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 138552156323916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 5534689829625983565832) (lf 1810525) (lf 1810525)) (node (lf 70927023841393) (lf 9003074058645175894072) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 5972860937) (lf 7527046288075924013086) (lf 5972860937) (lf 5972860937)) (node (lf 12953575583) (lf 1130522263121756172) (lf 12953575583) (lf 12953575583)) (node (lf 1089999768121016482) (lf 9002749775282748817420) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3359031)) (node (node (lf 1026919682631049378) (lf 8265006130714777223212) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1044953874296258696) (lf 1130522263792844822) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091627) (lf 7305658332095684329492) (lf 139104396091627) (lf 139104396091627)) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 1134996726765027356) (lf 1204359) (lf 1204359)) (node (lf 15637733513) (lf 8264952088618760306734) (lf 15637733513) (lf 15637733513)) (node (lf 16040681671) (lf 1130522264732368932) (lf 16040681671) (lf 16040681671)) (node (lf 13503584177088541573166) (lf 1107966880113098772) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 112711552868493) (lf 6346391609265000529936) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388627) (lf 7822338327135587500096) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 138004682096720) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204310192311) (lf 972867685371740196) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 5704491029) (lf 8855148809891132719132) (lf 5704491029) (lf 5704491029)) (node (lf 1548459) (lf 1130481580922486792) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 8707601867903835865096) (lf 8523620447) (lf 8523620447)) (node (lf 1157564759124345056) (lf 1062968266563715152) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 990878240020267148) (lf 100066161770526) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441906360) (lf 1130512367651176462) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 8559955861018387841038) (lf 7047274567) (lf 7047274567)) (lf 3424597))) (node (node (node (lf 1543626759) (lf 918828892922937388) (lf 1543626759) (lf 1543626759)) (node (lf 8633859947400709554314) (lf 8265096203806836424750) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192777) (lf 137999850012710) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211049) (lf 8560027923010472411158) (lf 7584211049) (lf 7584211049))) (node (node (lf 96216999387271) (lf 7379481334988652527632) (lf 96216999387271) (lf 96216999387271)) (node (lf 6936804533563976614036) (lf 123158187999296) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288969) (lf 1130534363923857512) (lf 6510288969) (lf 6510288969)) (node (lf 114852675792889672658419804) (lf 9002902911963730853926) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 30238650327059) (lf 100066027552796) (lf 30238650327059) (lf 30238650327059)) (node (lf 8389140541) (lf 1044920334828765192) (lf 8389140541) (lf 8389140541)) (node (lf 6510288977) (lf 9002902895471056437256) (lf 6510288977) (lf 6510288977)) (node (lf 3244301) (lf 9076861052532334362712) (lf 3244301) (lf 3244301))) (node (node (lf 253969) (lf 112160789856286) (lf 253969) (lf 253969)) (node (lf 12027736550504384708614) (lf 698140415546802196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 9076689875064563744782) (lf 15503777959) (lf 15503777959)) (lf 3342697))) (node (node (node (lf 13356032135) (lf 1080962877555081268) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 7896107282434980642868) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 138001057972280) (lf 1744981) (lf 1744981)) (node (lf 140753663525096) (lf 1107967979624726550) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 44531361898509) (lf 8265006115321614434320) (lf 44531361898509) (lf 44531361898509)) (node (lf 93696104730988573316399126) (lf 131954818023496) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2056413) (lf 1153059509691744372) (lf 2056413) (lf 2056413)) (node (lf 115457138711704186634616894) (lf 9445624779629170049080) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3825393685) (lf 116558702215196) (lf 3825393685) (lf 3825393685)) (node (lf 16980091037) (lf 1130485979237498892) (lf 16980091037) (lf 16980091037)) (node (lf 843843) (lf 9003074032256896827400) (lf 843843) (lf 843843)) (lf 3162407)) (node (node (lf 1351843) (lf 8855220876281263800364) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 1130537656821645332) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 8559964871516177481748) (lf 15906726059) (lf 15906726059)) (lf 3375485))) (node (node (node (lf 1155085) (lf 16107462768) (lf 1155085) (lf 1155085)) (node (lf 7583686701) (lf 105565330604086) (lf 7583686701) (lf 7583686701)) (node (lf 9003002018649834406036) (lf 1062958374113345606) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706483601589) (lf 9445831926520331796502) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724123619464) (lf 8855401004873196158992) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076653868811560468630) (lf 131955623329876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 666607517010395144) (lf 8389369941) (lf 8389369941)) (node (lf 70927023743041) (lf 9445831945212029468728) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 729145) (lf 9297933719155262193694) (lf 729145) (lf 729145)) (node (lf 17114325175) (lf 1130533258238197772) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 8560181039900245147660) (lf 7047258149) (lf 7047258149)) (lf 3391803)) (node (node (lf 10847144912193109418018) (lf 7527172396562072010796) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13758980235) (lf 1130533258909286422) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823917) (lf 7305739396888977145876) (lf 132507057823917) (lf 132507057823917)) (lf 783715955024183312)))) (node (node (node (node (lf 1335443) (lf 810737553727979550) (lf 1335443) (lf 1335443)) (node (lf 15637880969) (lf 7896026214343152943150) (lf 15637880969) (lf 15637880969)) (node (lf 16040648847) (lf 1130533259848810532) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735783) (lf 9003056024455457079316) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918828891648401546) (lf 7084261372214724771856) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1482805) (lf 112163071557696) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 1044953871208480856) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 1098968476817162276) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99516339626131) (lf 8855211860285916020764) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564843) (lf 1130485978969063432) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 8707610875103090622472) (lf 15101321431) (lf 15101321431)) (node (lf 1157563658807279808) (lf 1071984262045827152) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1302559) (lf 7896071241543333707806) (lf 1302559) (lf 1302559)) (node (lf 15369674957) (lf 1130522263255973902) (lf 15369674957) (lf 15369674957)) (node (lf 7986798663) (lf 6125057700878335901710) (lf 7986798663) (lf 7986798663)) (lf 3490135))) (node (node (node (lf 4764917767) (lf 11544059948) (lf 4764917767) (lf 4764917767)) (node (lf 7315234829) (lf 9298167915131978907694) (lf 7315234829) (lf 7315234829)) (node (lf 12396716465226405969936) (lf 1130531060959739942) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584194665) (lf 828744800177422358) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745239183) (lf 7527082309176361648144) (lf 11745239183) (lf 11745239183)) (node (lf 9002857884217955877012) (lf 9372026958916594040896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622493385) (lf 1153049058358591592) (lf 123709622493385) (lf 123709622493385)) (node (lf 141304224719085) (lf 1062940778772955174) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615985488007) (lf 7896071240443822080028) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094009373) (lf 1071941932593037320) (lf 4094009373) (lf 4094009373)) (node (lf 141302345490649) (lf 1062924286098538504) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277077) (lf 9003074085033454960744) (lf 3277077) (lf 3277077))) (node (node (lf 6509813777) (lf 8265105202209998159902) (lf 6509813777) (lf 6509813777)) (node (lf 15503909063) (lf 747682760227078164) (lf 15503909063) (lf 15503909063)) (node (lf 13282160193960349040712) (lf 1098956382189256718) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3285391))) (node (node (node (lf 9731907719) (lf 12215148598) (lf 9731907719) (lf 9731907719)) (node (lf 7449468943) (lf 8855355988668131672116) (lf 7449468943) (lf 7449468943)) (node (lf 14564368595) (lf 1130533261190987832) (lf 14564368595) (lf 14564368595)) (node (lf 16443662515) (lf 9076770944255903072278) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435957263) (lf 7896107262643771342864) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091735) (lf 7896161338824648720460) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056415) (lf 630578719991365640) (lf 2056415) (lf 2056415)) (node (lf 141304358887647) (lf 1107986671322398776) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 729111) (lf 9298167905236374257692) (lf 729111) (lf 729111)) (node (lf 8523358271) (lf 1130494775330652172) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 9002650696090946486284) (lf 1990885) (lf 1990885)) (lf 3309863)) (node (node (lf 1351717) (lf 7527082324569524437036) (lf 1351717) (lf 1351717)) (node (lf 13490512009) (lf 1130493676490096662) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 6789140490831622602772) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473789))) (node (node (node (lf 42334217707533) (lf 1144052854756982908) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362444817) (lf 112162400469046) (lf 4362444817) (lf 4362444817)) (node (lf 65426915254295) (lf 1130537660177088582) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135041812513980628) (lf 7969741127546529169444) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731948680) (lf 131951059927056) (lf 9731948680) (lf 9731948680)) (node (lf 4362543159) (lf 139652339056726) (lf 4362543159) (lf 4362543159)) (node (lf 8389369885) (lf 9002677715489687502856) (lf 8389369885) (lf 8389369885)) (node (lf 70926889394241) (lf 1098987168514834502) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1286299) (lf 8855220868584682405918) (lf 1286299) (lf 1286299)) (node (lf 1581121) (lf 1130537656284774412) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 1044912086343876620) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 11745419399) (lf 109962706092076) (lf 11745419399) (lf 11745419399)) (node (lf 59928820162573) (lf 1107970730551590934) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 8707691946493453205524) (lf 139104127590573) (lf 139104127590573)) (lf 1080953530431176720)))) (node (node (node (node (lf 2483101701) (lf 1134996726899245086) (lf 2483101701) (lf 2483101701)) (node (lf 127555698213000) (lf 7379562416274619760686) (lf 127555698213000) (lf 127555698213000)) (node (lf 130855441318030) (lf 1130537657895387172) (lf 130855441318030) (lf 130855441318030)) (node (lf 16175194287) (lf 9445795896623801139220) (lf 16175194287) (lf 16175194287))) (node (node (lf 81604190059559036492267526) (lf 86871082516496) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987297813) (lf 8855392024062220468288) (lf 64324987297813) (lf 64324987297813)) (node (lf 9076798001593970114710) (lf 1071975468972752984) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 8707836070477622345764) (lf 1024123) (lf 1024123))) (node (node (lf 116558702747794) (lf 95667980976156) (lf 116558702747794) (lf 116558702747794)) (node (lf 1466523) (lf 1130494775062216712) (lf 1466523) (lf 1466523)) (node (lf 1827031) (lf 8707691939896383438856) (lf 1827031) (lf 1827031)) (node (lf 3514795) (lf 1071986461069115472) (lf 3514795) (lf 3514795))) (node (node (lf 855771350710796430) (lf 9298023791147809767454) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15302557896) (lf 1130533258372415502) (lf 15302557896) (lf 15302557896)) (node (lf 16577798375) (lf 7969732108252646506510) (lf 16577798375) (lf 16577798375)) (lf 3408225))) (node (node (node (lf 10134560903) (lf 900815593925050414) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 7896026217641687826484) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167571) (lf 1130534359494672422) (lf 5839167571) (lf 5839167571)) (node (lf 7584161873) (lf 9076626829067826954262) (lf 7584161873) (lf 7584161873))) (node (node (lf 96217938911367) (lf 98965710602256) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772698647) (lf 112163608428616) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866671304) (lf 1130537662727225452) (lf 123159866671304) (lf 123159866671304)) (node (lf 9445872513900345131228) (lf 9003056034351061729318) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 819742003734659206) (lf 9371810766343270563868) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 1107970729612066824) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 1152996279988125704) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 9445831971600308535400) (lf 3522845) (lf 3522845))) (node (node (lf 4362313745) (lf 123155906297886) (lf 4362313745) (lf 4362313745)) (node (lf 48933703852103) (lf 85222083919892) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175145191) (lf 9003056021156922195982) (lf 16175145191) (lf 16175145191)) (lf 3277173))) (node (node (node (lf 109960827576454) (lf 1135012670153392192) (lf 109960827576454) (lf 109960827576454)) (node (lf 131404458745999) (lf 116560312827956) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832836821) (lf 1130538758749208632) (lf 14832836821) (lf 14832836821)) (node (lf 9224480056519836713138) (lf 9445777883324803252246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 139277) (lf 9298059812248247402512) (lf 139277) (lf 139277)) (node (lf 100617327796375) (lf 123158993305676) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 6789041405042750504968) (lf 1728667) (lf 1728667)) (node (lf 9445881521099733975230) (lf 8707908139066776682552) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 172041) (lf 139648446742556) (lf 172041) (lf 172041)) (node (lf 8523341871) (lf 1130512367516958732) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 675616915288408076) (lf 1892515) (lf 1892515)) (lf 3244337)) (node (node (lf 12148121765) (lf 100067101294636) (lf 12148121765) (lf 12148121765)) (node (lf 15638143177) (lf 891797948437413910) (lf 15638143177) (lf 15638143177)) (node (lf 68727060930605) (lf 8560027921910960783380) (lf 68727060930605) (lf 68727060930605)) (lf 3383707))) (node (node (node (lf 86321394720907) (lf 7379400270195359711248) (lf 86321394720907) (lf 86321394720907)) (node (lf 1369155863667130412) (lf 9298122883533751631926) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 135804250415315) (lf 1153059506604736582) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298262528114529304756) (lf 7969822192339821985828) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10134659219) (lf 6346391615862070296604) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 139653010145376) (lf 12953526455) (lf 12953526455)) (node (lf 15101304989) (lf 7969669054559328321544) (lf 15101304989) (lf 15101304989)) (node (lf 141304359002305) (lf 9076770970644182138950) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1286173) (lf 8855247890182446678046) (lf 1286173) (lf 1286173)) (node (lf 1056833) (lf 698140415144149006) (lf 1056833) (lf 1056833)) (node (lf 1941733) (lf 8707836057283482812428) (lf 1941733) (lf 1941733)) (lf 3342663)) (node (node (lf 15503515783) (lf 8855355984270085161004) (lf 15503515783) (lf 15503515783)) (node (lf 12249124504285802504204) (lf 1130494776941264932) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 8855504637150434525356) (lf 8560181044298291658772) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 783715955829489692))))))
set_option maxRecDepth 524288 in
private def p29561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15642c1855309a2132c1f1805b06960914126831d209a089c0c382b702123dec18e8f6702113f7681287a69f4b1e9c3e58779075d3d9e7b383029ef7086c1018f6782623d960d786d98386267233fc1b9038624f2333c76309f63f1a32ec50509f23f1a12fc177032508ee322857f07c20f8c02d805d077a097c11d86b70bf60e4c3b184071b2a0cfc32e8385062e1b647b2855d0cfd1976180868084770ef402e805b07c60f8412f86450afe08ec1d08fa91ece1d8c2008d95067e199c36c8385042240d41218fa5064a074c114904d044e1b5c32e46d98db20d94313466787c208ec7d4857f07421d8c6ca84011ece0ef402e805b07c6097c32286670632408a333c33f0cce0e126cac6bb1f8e241628e853c8d77070c0d781b91209199e10890350abe0f8402d805d04860c94114904d044e197436b84192055197681384e5018e041c6ca423b877a017402d83e307c2097c322857f089e0e4c2fd86ab0d461aec35e865d0abe16a411d90350486199c10d83171fba1064209902684771af435d86a307c2016c10881df04763f941c28f7b02f61114194810108dd3dee00c817d1ef6047423784d30a7a3f1a7f2c6a306323dec7f2811d08de134c829c53d20a307147f4c1b912a93f9618c844508de03fc8288d9581d603546ca465d8d7a1aec35186451fc619740e781df0476159c2218fe908de3dec08e810106521b6431383651f8f07147e3465da06a090c18e831703a641342b384451fca197a12fc6450afe102c11f8241047a0e842fd86ab0d461adc35d865d0db241647f1862704be414a82cc44f0abe199c0318095003204640c8465da0aa113c32e8f6d0652199c827905780c6025282ac17d02ee0252829c3a1089e199c36c862706ca1c526cacdb102ae36526dbc4430cbd19767b683290ace0a4c146865d209e047423746678b12169407580d51b3a36cc6dc8db70ae619442dc86670f521ef63e687bca0a3106420984e4a09f02140c8810100313f9636a865b1fca189a826c1d3045200627f4c4e309be1364191831f063205f40bd8fe90daa197a808c02d2021412e7a8811ca0930b040f9504786ca0e12822c0b101ed410e016801f20214106391871b8e361de41d5503f8b360eae1c883aaa07b136420e503b872200e41d650398e961efe3db87bea06f1c5c38886d70a7940d61888323048540ce0e885a90acd40c67ac8722a05f041c240844ca05b0f8c2e450238636408a815c70f1f4a169c814c5190839408e36c870f0a32408a813c4e50982041c01f80190452084412150258e361de41d5502389ca14f4810c4572005407e02a901d8e8e1f34392475f8f861d7a80dc5b7203307c480bcf590f4d1e2e3cd878aa02b1f2c3ad50139ff21e1a808c3910756403e02a87790f961c8a806c3cf07822c92805c22704c1402662d8299179d3e963888627067e3e92803c03d083940163ea878f8f921e3a801c3e1073d40062b386a70cb213927ffc3df0b913ff61c883a69ff71d147fcc7cb0ef13fde0e581da920f24cc0d889069aef037c0758d769feb00fc02f4dc782be054c0b58dc69fe700f47f8c04308391abe34f86ae9fdf011c7f34baf975e2c547f6c14b16212ebe0af8153175d3fae2ce85c89fd315742b286270032030c1308fe7809e10727f0c6a71fc13f9611383289fc7146429e4fe18caa13927efc2990ade008c0ee4fdd844e01a40634fdb8cea1b0a7ecc0ff023d3f5e29483750dc13f5635285210d1e1b7a338c6710cd6159a7e9c3390bc61aca260c17903450ffe2e5838e87f70fec26083fe9fa30da43704fcf89a213240d24fcd835e243a7e5caf91f931b9c57f4fc78372070c49c46c58a0e1b121c7c6a30d861b14329857d0acd0e361c7830b07193f160bb811b02320c0c1c0838300b6006428281931f870514031819e9f830dcc3714fbf8af20e627dec62f0b1616ea7ddc56f03b53ee623384b89f6f121c1dd4fb58a0210327d9c28905cd3ec63e587a680ef01cc4a3807712313ebe07f81448dc71a943714fad839e00627d5c44109c93ea62bf840707413e9e28084e49f4b089c12147b38f961eca5d0cba3174213927d1cf9f0f513e862c3839c9f3f1f343a34f9d82020ca2036c17d00d93e6e35282030b5216b43714f9983a2080a7cbc0ff027d1cf627f873c9f2b046400c4f93844e099a7c8c62508413e3e2938179018a06927bfc1771efd3e3635285250c4a1b827c5c1d10b5e080a7c4c34107153e1e19f83868e5f1f0c3974f8586860e2a7a5c1771e951cde3db87369f071bfc2fc89e69f030d243cbc6a30d891e4e3ef87928f2b1e8c3cb471d8e3a1e527bec1771ef93dfe2848f4b8682064a3b1c5091e951cee3b187c90e753df62858f7b869e064a7bcc7630f921f527bbc22704c53dd62cf85c89ee716943494f718fba1f3a7b7c33f07093db60e981d506513dae11382489ed30fbc2724f678d460d342fc86c69ecb077c1a282429ec7041c0d14f61887e11ea43fc1bb038621fa7afc193031e0d1c0904f5d8b060e7a7adc7451eb31f2c3a74f5781fe00627aac17903493d4e220846e8fa31f4c3e847418fbe1d023eec7df0fb93d461808f4f867a0e127a6c34504893d2e0bb80910e7b0d2c0c9471f8e3e1cf2039c073140201d4455407380e601e4472419182ee06427a4c5d7064613927a3c3f10835) (ReplayFast.packedGroup 6 0x161c0f341899f8e418c7b2831306220c2c26081a503121d1c0c580630032025c2018f628e8f3f1c0c785050a123ea41d085690b0e1d1a0c4c0ff031201ac00c474781be1d1a0c4c34706260c440c481211f9f11742724f8f868241426bac09b06160f841eb85431aea1c1438683412046241428e8fcf099a19742a98555018a409a6bcc5830cf135d61f0905883470c44185851d0349026e11d83e107ae016c04d81a320b1356605d80188e8f03ac3a38d7502c635620d1d0650a860e0438282ff1af205e4482851d0346132c267865d1eda155c2a985550d2612540a28013020a0ca47c7822ea0d3181c20d5065a0b20e141b38d7884070db41b88202a0b3418433f505386d60b9281bc565003140ae07f8140a04f189c20d4d799fc613fc8114d7789ae10726b6c7750f5d357e01c82398b72076e38d87a68327072c010823903b5026e04d819320691d1e06f8d771ac635d46b68d790b1e072c1c88637046a16dc3d487a70f9a1f2c3a3877903b607640008297075a048423a80ff1abd064e8288179031a064c26485050dae05e41b38f5103463f1607f81209ecf03ac06a80df1aa9026e7b3809a9f87172c3014f678dae0d9c81a4aad80c6031a34cc51f09c9026e11d83e107ae016c02e86990afe102c1d080970136141400a80650322046c36b838b070a0bfc5568fc52069365603180968d331a641c586d68d331a647e38f6520c61f9c6ca80970032100c20490369b2b1f9c0bb808700c6414c0d284c90a521b1c38947e78d4a1a8c38946999ea20e1417f8699155a414481a81771b2a025c1c984090322048407f81010fcd36560098fc2955b41440bb8aad1b2a3d9c09081910996133c24a8f6d0652196c14a4f678726110404b849700c6069409f4d9582ee134c26484d70a4606447b683291f2e0a5432d849a955b05dc0098449012e10240c880ff0202125c26b83288d330c8c19281d300ca006404b8093080610240c8810309ca149c81a46958d2a157434c423b87c20f5c1f1805b00ba08ec556833f1b2a41641b3838b070a084417f902b0c5241448329027048a0c94826824b1ecd40de2938f62a0570cfc1b3838b2056409c8329050a057192c1228325209a092c7b381b9038a254a7b1c1791ec613927b3c76320a605e40c886c701fe1c3c29481a2823304647b3502782f215fc205823d074241a42829037204e40aa834c179012a415c009819f034a148c0a2503782f214140c8902b08ba04642b2855f1eda1a4c81b5067835e07144de50658ec605dc0c6819308d63ea41d08587049941666ca9034a09f07442d68202a06b071481a4d95955a0f8402e8d95204b13ec7f14fcd83723f326cac33f1b2a3f8a7c9c3651f25408e0d781b91221365627f84f90cba3ea42c39022849713241254aad87c21b5c11d83d70ccf146429e824b899a106a11dc3e100b608ec2b185550496199c7e381770ec60d2c1d08505032606440428f948ccf197429e8d9509b21d8c1a5873d010a06447ca83a0849708ec2e585d30aaa0f8402d833f048a092412590511fc6197627c84fb0741092e042902484770f841eb83e300b608ec2a1824b0b4a197419f838d0a8a0e2c10882ff06d20914121869320a2102c04285650ca6416400c465d8a863f1c7b290630cce089c827865d1f52193c0e281c3144a09d4556466786961d8c333865d1f521b6e1d085870489199e1a5876320a605dc2d28193032240ac042836d0db6006407f810320b2149c24b869a84970f8411d854300b6092c8278666a0c707140e18858a09f0c5c1878323209a15147e38f65032203fc29381a28ccf0f842a186670dad40de26b8495028a068a815c1770696064c04281910032413c07f87e78652135c0d146d7838a070c557466787c2150c02d833f071a084412282430afe102c1d090510322021408c8019038a21a2125c3e10476150c1f1805b0dae40ac7e3865d0cce1f9c1a58fa9074202142c3824aa0570f842a1833f071a08441228fa90a0a41423f3cfc70cba0d2c8128fa904891b5e26784c9062e089c36f85450cba199c7d483a10aa6193c3134545861e0c5c1c545438a8a13242a1423b8c0e0f841eb805b00ba08ec36b833f20560c5c82682271ea20e1410882ff206e1d8c829905920b61f9c830c4ff1fc51f9e1c282f120c11dce3f383090eee1dca830c1af038a26fc51a8a6315020a1c8308af10892148c24a506186b21b94096827515f21c243818afd15fe1a7c28886870da2417e164905d8fc61dae3e4876aa0b7169436a8692a0b3155c22583a10a0a046423750538b060e84282846d032140de19f824d209a408c1c9840920a6149c091831d0646134c08481c5028e145c81a502b8dae0cfc11d83d700b6017412282490422077c1c28367205602140318067038a107428c81af03722432815c33f070a0d9c1b28fad018e409404a83930806048c20e836706c60c6418a84d3205540d60d789bea057147c0a38108a04b161c3b183a1204a3d9e28281908daf08ec1f0805b1ece36540bb8763069606440c980850dae409412250278d4a3db2812c5871f5a04641d046d79b2a0d2c0c88763064a413408c83a10b061b1c81286d71fc61c4a812d0370a7a186c3894f6784763d9c33f5023848a093411480949fcb0dc47c74f7b8d261a4417184969ecf197433383a10b0e)) (q (ReplayFast.packedGroup 6 0x1944344812b0149429674890a50ed942be00283bd1d221db42d085c90c5242ac71590ad214e00ac0e6876d1d223edc1418049216207b2855c04d09260eea141c7530f861ccc3a787cb0eb6429c0158e910eda3edc0248d9d01a2094c14181b10149429e73a8d63041a3a426b1d103214e39d4748876d220e010c5258e2b006a3edc74c85991cfa168400283bd077642bc2388d631d2e194434487c50f6e1d548244d63a14e39d4748876d220e010c5258e2b006a3edc74c85a1000a0ef473e85770b9241243a7805f0f9603243ad90ab1ac642c2886c39f073a11ac21151078432429e748820f1a163a443b6804f214e39f23b6d1071a161db4885c2171d2144263a987c30e6643923b6ce7d0eda441c685803f21e5441e7428005078e441c74747b18f9a1ec2211c3eb09c9107e20f84d508451db674280051d221db48848e8f078e085c68547318f961cc23dac7c30f69442674882171a16441e748909b2169441680a82808edb1db4881ce8f21db05bc73e50d9839a43623b6c76d1d0942fe23184baa13318343ac87750f711db674885790ed91f063ac86690eea1f023b6c76d2132342c8768e751cfa166c01c81cd072200141de90bf1b3a094c0f887590ea61dd43e1877f0e6644041d780a508e2065c81590e2a203032402f50bf8eda426468590ed1cea39f400283bd1d22302c60490fb01fe017c064837b217e1d3c3e5875b1ac617242af859d00323a5403580a704aa40ac14184850c62118474d8539097d42fe01c90bea1ff1c0487ec51b0a8143ee6ed90f982c239f2879c1551c5543960cc80a4a15718a484fc37b0505358e31480c901da358c1bd8283050a095411b90e51d29426600283bd1d2215e41cf8e7d08ca05946ed476da1321db47475099800a3a441e3820f1a151db674885791d2239f41078d0b02ca376c23290988e531f7c3b68308800b3a4439480050086342c0268e2b213e42b2850c5a1215500163948e912142085c00250b386d21c0c1c5509d88ca400a002ce910e52428468590f31cea3a142cd90b3008a367401280d1212e1d3c3e5872300aa42740028e8ea12f073484b50b3a166342a87bc12d075943d628c853aa1e7342c02590b2a143428401f90eca143428468550f18aea172c32185fe87530e441d450ef857e428a86fc3691ea1424e01c909321451ca63948d0b1d22437c87782171cf943be8778a4b21c143be10b90ed9c5643ae0aa8e7ca1a300e48685093a1261d62874c33f0485437e3948d0b1d22085c86f50e782c6376a86fd0df1d0943963218e92a1c705846ed50df9cfa083c73a90df07ca43860b78e8ea1bf39f401c81551c5605840b78ddb1d1e03fc86f90bfa146412415d90bf1d31437e2cd803907221d643ba877f075a11c486ec4650975436e282818ea1b307c41419015a02a1d3a394c0e50e51435e15f81f2a1ab136c24a50d388160e82868d09121024122867c3eb084141260e69048a15f0b0415f90af1d3143362388694949716841ec8a4aa197112424c50c98abe0062863c391058a41948519081a1021df2862c57507aa430e205839ca183102420184e4a15715e485550bf891605127dbc59f07b23eda85ec593075542ee01690908f4b151c80845518f9a1e942a850b98006028a85bc46d055619f285ac15f1bb542ce0a98e2aa15b056c74750498b324122855c3d50b9141ee2cd9010a0ef41dc2fd47299d2241ec8528e8f215a39d401590b50e521e6c3ab83d5005607342d083bb21563a642cc81f12166095474a50ab892642aa85ac5a11816302402a815b02ce41ac7158ddb07aa15e41cf839d07761104235840309221392859c4172163094c6ce50af892638aa856d0a7041a39f2855c15b1c5542a605b80f6a14f42940b88e8ea14b16841ec83bb0912427c7155095839a166416281f2a0f73a44742909520f5428e0e6859b03e5425684a8e75041a42860b58e7ca12b00b484a909d803a427284fc14d213b376c84dc4650af242661ef839ea12b425402a509784a607c284ac72b21271dd43bf903ea1230e442cb84730759423e1ba908d8a521302845d06d03e142263d685b8a0db41b43ac508788ca047a83ad0750eb14216007908388ce0aac09050818f361d5a83fc5a50daa416c2b08626a0fb15ac2dc4485890a12042724f8f8b72001e7fc87a6800b012c73a804d1d0a166c0228d9d00060004002800704a63e3c0f881970eb21dd43bf83ad08e211cc0a182dd1d3141ee0b68e8ea0f309540f850778ac219da83ac7750efe0eaa24ec3d7073d126e24d84d3093941ce32985830acd41c62c18463200541be16282b8a0db1dd43d785b4a0d7007c00d8d62a0cb165c23c83aca0c71e6c39442ed8b56010c1dd42eb85d60c541764d9581da36527efc1cb1fbd416602185a709060eea15cc1cd0571409e0a180b500bd3ea60e682c103e6405c2dd4f8f839a094c0f8809f1f1b1d4c7afc7c30e65292e24483ba8573164401a81f2856b0ae418682b4865f13e428b853c865b14642a0432b86e63e320a3c14714960ce44e94147865e0cac19689dc8287051c00781429aeb0fac20e474781fe0472340c4f90cf712dc29e46058d02155c33d46018026021c7af423b8c0a155430041a589fa1c1c2a041898b1e16e204dc09b04760f841eb83e300b601741de8d751f1e3d9429381888317) (ReplayFast.packedGroup 6 0x1dc63e987808ecf1f7c3b3476f8f6e1f12396c7c30f111c863e6872c80171f2c00544c78f32131a184c77106111c663b7830880771c8401d400b8e32002a73ec17721b539d601990bc9c5713fc482432f89620cba6edc039214536de1e390ba84070744101418b839e062a6cec6a71b6d064e2b88192981700e481f46c58d461b12604c3651edd292e3528fd08e7b05dc39e410982f6042232fc6a70cbd08be0e9822e8dbb1a9436e46df8d4a1b7a370c6a50dc106360bb818c831f05dc0c7419582ee06520f3c1cf03cd175e35485d68d871a8c36146c18d461b0235fc6a30d7d0a560ea8294834305e40d041a782f2069a0cfc179033d1b1e35186c68507149414147b98b5642aa3d7c36f1fa912463528fd688b7013c7c5424d806600e46cb41f3863a0c5c1734005800a3a3c12683e1149500160028e8503e600e473a8a4b041643b2126c0051d0a07cc01c8e7503a200cc6ce8a4b049a00fc02f80ab003203fc10590fa874f163c1c88f8f074d00165258005041639f422d8a4b049a082c73e85af007e0eec24490e0800b292c1eb800488b70f6c87040059cea38ac73e80050b220734525824d007e116c747912709120eec3d790270b4e0aec3dc8e9488b7116c20a84111496093401f8c091816017c05a81631bb603fc7cb8fcf05fa048222dc24d1b3a3a4c247849108b53a4e6ce8031000a1644525824d007e0eec3d785a70a923a54129862f21324212715c0050b660bc410d4775814e006222dc03108b600142c881cd04a61dd484547b984aa18bc83681ee8f5f292c126803f0776169c74a80050b223674018862f20da42123acc5490c1911a6055805e88b730245258005181615b422d8e96849b38ac3ac90ea848f091c187824c88b7160c24e839d08d2116c2114775949630240028c0b0c6e18bc7498e950afe103c24e8fa707391d66525820b1c5639d401a81f314960f5c01a81f3000a16440e68fb11b3a105c74a862f04aa07c43ac87750f5e1ee47eec60d0a9216d27d8c005149600d40f980430b2207348808253221207c27d2c62f0b693a6e30f864c9d3302dc07a4e9187b6121c17647798b9617ea3a7c4c908bf133420e42398b1e44847d8818883e708e474790e714963f7400281f31c5600fc742858f04723a3c1e290191d2a03fc89087cb0f4e429c2dc85bb20fa3a4474d85690c523a4c74b86b70b9611b42fe8121216e42720f9c0051d0a08e474783c51fba05440ae81f3218e376c73e856d1d32358c74b4239949600147428239077a449c2c78c0b18123e946ed912b0e9e16d431e86371d363a4c2bf9021073e0e7422f840109ca121429b84bc8e9f3e946ed8239077a292c0028e85225600fc02f858f1fba449c87183910f4e1f2c3a7877921460aec1d7803f077a11c481350e3800a073488c50c38afe430a7d2c0051d0a08e41de91270b1e0e4486e846508e20e7c2bf8e930c6e3e942da4239a24e0014742858f047107ce0e6858f072206243d387cb0e9e1de487b81f29fbb00147428a4b1cea07440208fdd077a0f14747820b1cfa438c525805f08ca0e7c1cd857f223a43ca7eece7521f244a473e8fdd21c142761a2904d04853f766ed80051d0a163c1c8909d1fb943e673a912921f144ae0a58e2aa253082c5255127949600142b690711d2d44963ba8758a2471b5434a5121839a0e443a7877903e60eb415d84710289447e01f805f223b03fc7ec8019011a14241f7840c85a30b44194509d949615a484e5019839a3ef412a9018a2370fac20651199b3a094c0f887590eea1ebc2da86371d2615fc86180f4a1a71694869501b839a0954317901aa02f405c2db4f478b963d1a83ac58f20e9076e2c781daa22f001c2db511587d6106a300c5090c011e363e9878ca22711cc56350ad872242b2888cfe109ca041c226510f820613927e7c46b1f9d44360e6825903e1442e2b685b8a20f07340f950d7839a164486b4fdd9fba0622881c58f2081434e36a86908197032c02a50b7800a163c0c4907d0ad2434c7494d0b8b1e0eaa525cd0b02da292a85ac5490b6d02f605e8018a163102c2fd50af85b23eba856c4750759429e31e85baa10b16bc2d38e751d2a41e60e690789f83164484b4a4b94963a3a7dbc0db00a93a462b681889ac7194c2c190b6949700142d9821d149638ac0258d631adb16bc24483d30775358e00285b30442292c715821d009607446858c0b18123a141c8858f079200b46b68d6308e212cc1d687790f961c8c0af8ddb01fe03947ec801900aa41ac0c380670909358e16c804b1ac535b602581d11812057c6ed80ff08ca0e6c00c84bf1fb213ec3004d63828a03fc85a4a4b82a6342a3b6c6cb16051cae3958d6d0b6d1cce6b6872a850718947e040059ac600148858d0a800b3a443b685a1000a0ef46058c09050638ac02683bb1496147c2478e8f0af24212141c733214e0b1474c90ad0e660aec853802b039a3a443b685a1000a0ef47db848700921a5c34a8d9d0aae1724314861b05063a54129859503e11cce74885790e6542960268a4a88b3116427247339d221db42d08005077a302c60487331d1e056c715804d0776147c2479085a21a059c6ed47c7882a1392399d0a7039a00ac8578e990b3207cc3a987c30e661d643ba87c70eda358c852804d009238ac6ce80d104a605346ed90851d2e))) (q (q (ReplayFast.packedGroup 6 0x39cc31f80330b1e44a26d1cfc10c7e3d6487749a5875618b488b48d78f4e22667fc8c0a8f1714a47aa42ed8b9641ca126c43b0f1616f2052c0a505da09346c9820b02aa3662052c2ed041e0292306d013086d0296002824d014a0bb430680411d1e082c7138005005e035c46b81551f623a02306c0411d1e38a4019912c85db183417690e11b36365c1268d93014a085c88c8d988c1b0bb4052824d0c1a3eec84282171ce1183610b90e11cf6055471442ed8c1a365c6d08005049a0294075863f0b22364c44c805705da366c60589a38ef63fe439687a713450bb62c8803505da42ec6d38da320de09543e487530a923a5a4c2c465073d183630680a5049a26124d1c4370b6e0fd48974985800a035c893802f113203d40cc8ddd207e086c4d1812d2126261473c82ff0b1e18fc4c883ab038e376246bc00508be0554875460d800a0934052804321760eec2c4860d1182269407a48c18086017a44cc8d7025a04ac44c460d9c5e3894718803104b218b40f887531eb21ed43d390b50c19029600280a51182365c0208e8f041e42da460c24d014a364c00288c11b4a426c6c48217029e36626d2d0b71b42010c17690bb0b2241c46d38da31b4a0b14316856d20da0ae2052c0a5041e0294020824d041600147478e93214d375e2bc839c9b8b187c20f40a5800a09346eb8f7b1182035c6e28217014a39c60aa8e70814b371410b8e270b3605547c580a49c4f055473d4dc5842e389c84d81611b893dee6eb8005049a23047bd908a9f1b13542a04f7ba1ba052c7bd4e9382aa422a73fc2531fa1375e02190bb0776154c6eb88c09c5b036405248c1800a38b446090ab1b3e43841df8d9a9c5b0104747820f1d2523064608005049a38b410b8e929c5b010c74283bb00be3ea47c685890192066405248c1800a093446090c702aa38b2460c0431d0a3ea40aa8e7e9133226489088c0a2630d040c84fbb80663eec712512f8ad20e72896ce2f2257163c31f91298756001c2de51279c4a00c47dd8e28a2430db40cf5119857e424a884c06701293a8e1458108934b40fc00290c30c96066475189a4a203191c2e44e7f9d020f2c73f50fb83a2006287cc28f021143de26a853ca1e70e741cd858308dd43be3d385bd8b7a151c2dd50ed8a3a0682875ce271cf639fc29784751589439e2bf911aa1c711b47ae50e180863a1286dc529034d431e73d83bf1cfd38b671683bf1c51428e6028c0709c9422e71783c11c5140fe29381a09f5338b41e58e2e9f1706647134e8b807e3d226eece891b3639cc7d485911f823d643d385b70ad6430c745424d807e09347428ddd000a083c10b8e711b3239ec0188fbb077e39fc2bc839d1aea375628c84bc849b377401f80051baa017c06490a3211609341058d991d0240fc73d424d800a12f4295824d1b42366c6cb863f0f0f3764605424d9f1610ec3c38f591ff209347448c0b1cf109367e08e73049a342a7e0c0311f8142f62c881f09f173ea431f8e790b3602947c590928f171e2c3d650bb8b4e0eea851c03f1baa017c0648ddd000a03d484590a30416429e74083c11cf5428e00290b7214e12f428c8d75214542de6d083c11b35428e85b83c1049a39e42cd90a2a16f3a2473985910062094c0f8839d1eb215a43d385b4a14f430c813508b8776154c2d38dd7897a146421083eb073937566ee8dd51bad3f6e019852f1cef163c31f83ab1bb3404c21d4dd7807e3d2407f8dd91cee082c73f81631bad376674381631bb139de0028e932116058c7ed4dd5807e00141dd8e8f0b12169c02f8f49019203fc7518dd5214e367c0b18d889bab39dc0b18dd4a157367c1e58da0a14f00c4851c253014a42760d890d89f1b39dc1e58e78814b00c412981f11f1a0292751c63f0c663a8a84cd0811bb5422e1268d9f1f7639da842c0331f753a5674a8c0aa0cb15fc1ce503f80663ec62c7863f1f61409e31f863b1d41406e07f8f48a033134c26d841c9fff01fc00c4fdb849a36247dd8dd49faf1c341c64fd58a3a3d527e9c4ff031d3f460518f8d03e13a4e7498e8707823a727ddcc0b0b36094c74ac77f224a07c26eec03f000a017c0648f4901fe05bc74a820f1d1e05846ee8d891bbe3764019863f0b1e0f047d8c3ab0ef61cb421d852b09793ea631f8e889d2b0bc410d8e85083e167474a86b50c8e12ec25e8f9b89f20cb27c7c5191ae93a56178837b1d293e2e0cb82bb02853e0e29383751ea93dee6ef83c11bb13d260a0814506da3a7e2938f549d2f1ed43064e959b3e001410d8e771d0a094c018841f1d0e16742cd90d90c5218ec74f85750b913a4e1e583bf1d113a3e2d783ba9d0b16841dd445f9fc6146422f47df8b5a3dea3e9c045204d1f362c88fa88f971bf47c147c98b22406a3e2c1d11f351f0e3548f488f77009c7e047b78056425a3d1c039218d1e861c890648f3700e4877479983963eea3c8c69f1fa51dde3518fda8d6b15e47ff41dd8d3e1ad20ecc1cb03b1060e0e581dc82e705cc0c1419b82ea066a0f6c1cd03d90eb61c883ac83e307340f841ef839a07ba369c6a10da51b3e35086ce8d9b1a8436646b18d3e1ac21d7c391075d1ace34f86b28da31a84368473f8eee1cfa3c4c7a30f411e163d187908f071e8c3c2477d8f361df239ac79b0e691e063dd878280771f2401d44c78fa6131a38cc7d30e31) (ReplayFast.packedGroup 6 0xbc6a88fdb005200ac732908b1d853f6e7ed90ab1c393f6e7ed8f23009200bc6a88cc3198244a4891801f00363a9c6c2857b07aa0e7c7d08e8508d6100c8565129805e35441e6909b1e5d448e7a08f230c6600bc6a880550e4e1cb421b83f5223f15e47c547c788221f1a83cc59520f13f6e7a0802f1aa2370c88f8ee91fb63d64891820d1d853f6e88f8ee9224e00bc6a880d1004e1c8c02a802f1aa23a1c78390ab1c3a426c7ed8f2ea24f00bc6a8801f04263a9a891c5950f6d446614d91188c2315dc2e4460f8c1e152c308511f805e35440b881651e5e426c70e51198ae6060a88bc59300360374808510185120ba2877c0ff098143ae0b68f2ea1cb00bc0b58d50a1af039c02a50d380aa42d681881f0a15700bc6a8814d02ce39948528f2ea11700bc6a8820d214a416677481711e5d3f6e1e68f229f170f541ce4e87805e35446d2c3c31e45357e01781531aa109367af8e86805f09347c58da51e0e010c0178ee907b6017c10b8f3904163b0c2c88d5f01da370c7e090711e861d4c7af87511f3e00c412982111d4e032473f8e87000639940c18489053e406c70e4da5805e3ba46d2858f1fb536960178ee91b4a3f6e10b8f389b4b357c6d28041007a3b0c6e18fc11eb21e9c7ed4da59f1600bc7748da500be082c0768ec31e46370c1e090849fb73c8c7e8c63f078216da7c5cf8b1b093ea639684369f1700bc7748211042e082c7538f391d8615bc11985911b321d143a48f9f1eb21d7c3d48fc11b863c8c31f80e30b6e0a041e08fda9ef700f473bc0ed00bd366601082331fed00be0178f39049a426c0b08e1c8f7f11c41d7454d806a0afc883402f805e3b0c12685910a9a3c1c1ed8fb11abe16d43d38f591f821efc6e18035082e39947a0848904aa07bc15d87d29abf09342b690711e851efe2c88fc103e2370c12a8d988a9b3dec12690711e8615b40178ec30b22357a017c24d07c2081c753802f053238741268f8b05363d0c233812101fe0554732402f841e3ce41038ea70ade3e2c020824d198633040178e1d1cee11940908f0702460e6c0818e8f0a120fac24184e4805f09341038ea7041e3ce48388f430ade072c0208cc31982008c7ef87450e963e7c3df87a91e4618fc2da854d0a9e162c2c786691e823c1c22790592176105c1cd847d0912370c2078e65005e139407e800b0812422a7c5c24d20e20a5c02082f1049a3d0c1038ea70ae6083c79c8da51cee3c1c2d78fb11d1e11f424184890082093415a805f01923d0c7538573052e330c660846507360fac27284090a12361408f8021046604040c182b10e920c2c3af82e90502093c7cc4e779d4e083c79c8f7b0b1e06243d487a71f3e3fe485a4da587c209324f8c75f213d09361268ea71e5e08447d4424d9b4a3cbc0eb824d01da3c8c6c28247004208cc73b8f07077e27c41f18f390ade18fc3cc858f13e73e7c3d485b693e33cbc6d2824d1e4603b40eb82471b0a08cc73b8f07077e14bc01e89f1105627cc73281631c3a1dd4197911f073539de1eb84171cee15e46eb90ab073d39de7918f410c663ce432583cb13e909367918f8b1cca370c797852f1b4a03247978e7700623b0c107824d1e7139de6d280c91cee00fc8698fd11e71434e6d280c91e5e09361e5863f049942de3d685bc9fa33cbc6618cc10af2375c1cf850107d642b47428f07077e42147e850ad88821a6273bc3bd07ae0f8c7838e771e7127c60928f2f1e0e126c23a83bf13e142ae280911a89a7134c29e4fa982de3ba26d2cf2f1f5242ac78390ad1b4a42dc79c50c78072166c83c50b7807e0f8c02f4da59d4e163c1e2856f1b4a3ba42dc87a90f4e3e7c7fc8fdf1c3a03fc85a8297053604842368f42a16b060c00083aa9b4b082c6d28ec2a15f18fc46b85b6a15b42ac7838f2f042a3ce46d282071d8536961e28da51e4542ae7d483d71fe9429e01882530b224362845c0611b0941b623a83bf075940ae2ce91009fb709546cc8f069fa3083c7614fbb800e0eb27d8c63f1e453ea67328f8b82ae3cba093c12700153dee1e08f229d3b147c24a4d9f8a4e13026ccc4171e81118616c846108b5365e3b482c89b27166c01c82551d29268e2c783c113460eaa6c4c25d0b523e623bac0ff0eea40aa2e7c0190262031a230c1f5018a050a22cc46108b1035e01b90ac814b035c2e78d93014a055c6cf40a587c202922e7c0d71b2e01041058d9902c2406c6c4423d847a173c0324e9787ea17ea740c363070d183630683aa9c531364271841c9bbf11b41d040d781ae38a401980051b2e02941de820f07c2377a717cfe50285377e8958e9c81af029406b8d9700823a041f1815702c638bc8578dde9d03029406b83e31d01035e7148005014a0ef406b4e938c7e001206bc0d71fb53a262ad85fa9cf718fc2de4e29814a39ec714406580ca08ba740c16f1d0139ee6cb8e89041605bc73d4e8987ae0292743c02f21c939e61b4838a9ce70d9c1c547878a5e1e1a738c3671d3d38c627c8fe29c530f841eb8e86886b302c80984349c4f10ac47b4e2589f614ea6eec40907411afe27e86be9bb30b748914da7861e097a6d1c57f07410b4e16981449b3700d486b4d97814a0f8c0528d971b35368632c90d29b370ef46d08e79210a0f5c7444d97814a00141de83d71b46365c6cd8da58c7e235c2de4da39b46)) (q (ReplayFast.packedGroup 6 0x11ea8a4c2ff0709451e27d853c86e7089c05b862506e6099a8a2c6090da1450e055806ca2831354206513f8afe0e7a89ed05d0d9d44ee04780f8a2731c042a15137866a3de4358512f869644ba89ac61f04c544ce2228108a25f13fc732512d867e3d5a895c369067e1bfc1c551298882125a893c08b1ef9448e045818ca1d713f419650e1808e00626a8c5571aa1264627f8990a16f1f643c48534920f06a40d9890721c242da872c5f5011e0922870cac921c239944a050e189fe250286bc2ab0c0942de0d788dca1572cf40a98bf493231c341964907867e0d2c48381bb03522642844c3431e853ba61b88ee8a0b31a1c5794f799ef20a82820c2b7063a09127edc385062e09127abc3690e0a0e2a7a7c11b0321256e2f1895a9e870d941c54f2f89fe44c2791c6870d9d3c1e14387289d4f145c7534113866213b403c811302e53ba60598fd49d8713e429f4ea7896214fa3cac7950fc91e0e3c187d89ccb022c12f4e1d8486361611585fa9aa315842fd473b86c60bec7a742a38e760a8a661c4670c0910d627f8f4a855b13fc12f418787ba4382050c0451ead00be6c282ad0142061c0178d511986330420c8413086a007c00e8ea71c3a15ec7e7839e886b39940c380a1082e3c1c0178d511e460f0c21a90d69ccb061c0508d85082e3c1c0178d511e460f0c21a82ad0e4a1c8c7cf8ff918160eac7618547041208347538ee9003e44640c18f430532438c70e4d85886a0ab4050802f1aa20ef41ea83df1e0e3cbc7ed87250e463e7c7fc8c0b07560ea4761854708ea07440238209041a39947538ee91b32007c0c18d850532018c7ab8e1c9fb73c8c1de8435005e354486b82ad07be3cbc0178d51224e44b27dbc0451e7303fc7d6446d8b3607c2230cd9901b6407a21ac187014200bc21a8d50855b02840c3802f1aa20ab421ac02d08690ab60508187055a10d214ac10105290ab679c858f005e35441e48fb7003a387400d8d85075600bc6a88f390792163c3be87ad08c23a9c2c38f3922163d0c156846d1d0e079c04881229f6f00bc6a88f390792163c82091229b87011c6c44461805e354479c8dc31e0e0f242c7801f08c13d7e00f80db203e3d026e1c0a1082e061a6d2c5910ade183631f85b688c33f6c7914435882e3c1a050cda50c1a3b0c0178d511b86009c7db8f2f21363ce40508ea7003e1182050c60d1d8636947db8f2f21363ce42c88465005e35446e180270b0e3a1c4c2839f07ea3c1c1de8f231816034c3bd9011086a3d7c00181b301413ede017816d1aa1369670e8da51f6e3ce2821c587073d3ede3068ec3005e354400e8dc3004e11860688fc10eae418c23080549b4b00bc6a8801d0c1a3b0c6e1802721563c1c2cd80d1212e1d5c8318da500a910f6296843c9f631d5c1de906300a918363068f3921ca08347744d6d8a463d5232bc657052918363068f07005e35446e180d1004e410c0178d511ada015483187ad1f6216f26b6d043005e354400f801d1d4e38742c38f230c7e35b44c2c3d3130918360178d511b8603447db8f2f1f6218327dbc02f1aa20f242c78dc3004e03448208fb69adb35b4797460d805e3544013872b1d4e163c1e4905907ea18347915059805e354474384651c3a00748084d6d9ada3ede0178d5100aa007c0b890591d4d3d062b78d989d0f161c1d04ddd80aa35b683190b68e57163c1e4801f0ade1caa6afc22f0651174e2e9822e93e715842aa867c8b7715bc2c5862f13e63662065c01b004e032a0c3c5bb1abe39940178d51030e0094015802d1d863c1c6b690ea830f37740178d51030e3614316c01b1f6d16ee6ee8f411d0e3ce42c590630f5a3c8c31685ba8e571cac02a5043805e11846a84ddd805e354474384611e71120e241847d09c9061e7438f39005e35440c38461879e3c8a0c3ce871e72061c753856f1e82162c2308ddd20c64222230d0431e0e00bc6a880290056009c7328ec31b8605b40b58f2f1dd212242304ddd9bba448e0178d51225201520c3c1871c3a00bc0af8d50a0b308147744187839e37748218f071e823a1c79c858b005e354482c8dc300c6012400c80ff1cca00a4894805520c61eb40c38f230c5a16dc2b691231e85061e0178d5120863c1c0e790591b860124031801901fe39940148ddd22520154393872d0206410c7838e871e723d046618cc10f8e3c8c0c3862d086e0fd482b5129a2563c8a82ccddd005e35440138f411d0e3ce42c5862f04ae034402a872720c61d7c3d682810b6e08c42b6818b055a3d0a12cc259217937768218f07005e35446618cc10002000c00f801d1d4e38747919129225637746e18f411d0e3ce4791862d0b1600bc6a8864b1cfe236c76183d3040a4162896c1711dd137762c3806300923eb40818411082a1f1c7e78ddca25700bc0738d50a2533c8c7438f39005e354400f8ea7003a38748918f430ada03248218f071e82162c31685b70f561cb421b843b07ea3e841e9852f1e5d448e2c3846d055a0e8404781e6a11711941cd50439e4600bc6a8802d1e823a1c79c858b0c5a269482180e7075615a42b6801d0ef63d0c70e872d08da10dc1fa83a0a08700bc6a88f411d0e3ce42c58fdb81d240424d2c58b13493a1e0178d5101ca3f6c7838e871e823f6c78390431b263b0a821cf411fb63c1c2c9802f1aa208248218ea69fb7) (ReplayFast.packedGroup 6 0x30f45fe86330466118421d828513ea15242a386490c161bc4623482f803601543918f5902fa05ec7d69079183208cc41580188fdb190c85045ed82f605f42f6466b82f605dc153811c8b77007c00d8b50839700b48078db6824f01d441785cb0b760ef4191817b06220c7c26f817d0afe3eb4121812716122c64593823300423d041e083cb01c61d245918b2b0e5e169c20b90bb161a03cc243919d0fd60fd42b383990c0619ac32f412786220c8c0be817b0b763eb4121882f077a05e41e883cf079243ec6408b6120d6001463181cb04663d0420b90bb0e8a03cc5c884890fda223c0308027024e2f8a417c17b02fa3eb42dd817d02f230045848b3716322c9c31782331e82038c3a4875f105e0a04586824f184303e40634c0182f605f41e790fb16c23234002862f04663d043a4875f23360a025dfc14d177d2e568c98f408b7732ec60090fb0b762d945b0863f236a46845a8856f003e46ec83187ad0b6e162c2c68b711842121c1e990ba8b7705ec0be8fad197643ec60091b70b7636248d68b949b1332ec87d91b70b7630048df8c0c8b7716cc27184d909a2137c8518f5f0b7600ac013802918e630a45c68bdf1b120b641104b959ebe16ec0138c9f082e2e528dfc17907a6237a8dec071001546b67af85bb004e00a48d68bf1082e2dfa8ddc055005246b45a651b582f605f47d691b4a36f006c8ca51b596a22d74395c02d0e553a4e27184d908351f2601c87c8998f105c0794cbb961205ec0be8cba980305ec0be8c01161232ee7d68b191e823e7c3d491b4980301d4191817b062205dc0be8fad048630045a8856f003e32ec3d48f9f03060a5c0ad8167169a1d1c5a44cbb8b7a18fc5b04c018afe331c06d817d02f63eb460090630f5a3a4c2de4c01803605ec0bc805502e2056c0158c0117aa32ec5fe4cc781b6006c1198f411ebe16ec3a4874d1f3e0024016872f20c61ea403d85bd07ea18a431f85ff236e172c6394c2196f230847af85bb005a009c6638c79082e2e9a8dcd1b90b52169462151b9998e16b461e51b796c232340658417172146d62de91b38c7e2c9a8d8c5cb206546be1d888dea35b05ec0bc8489028146ae2c685b8a06f05ec0be9036a19305ec0be90c8a353138c26c859d0b42106a8d3ca690dd629aa8d2cddb0eae1df41d751a382f2237a8cec061019a01ea8c8c3cf082e31aa8c7c0f91149462e7cf875ca1f703a406d8b6099770b6409f482f84ae0334140407582f605f47d6807506220c8c124817b063205f48ce882f21f6098a417d18b02f605f48c8918f105e32ec12a90fb187120be8c8882f02f605f41fb8c8d2337095487d8c2ca31f46440bd817d16e2095487d8b54a317462c8c78b6ca31708cc11b8c1497432e8412b825318792e8627184d909a2137c5c38255174101d60bd817d1f5a05ec0be801900ea465c2ac84e309b2466c20e407580ea0c441918249232e138c268840d082e05ec0be918b046e20bc1fb8fad185a318c00c80050b3600e42ac8193073a1d1438dc3bd0e35462e0bd817d02f22d8431d91a116a208d400c8559106a0e7430f918b00ba031a8d0c17b02fa3eb28cfd03100a920be0bd817d105e006203ac311064609248cb817b02fa30e400c81cf0ab2466c637859b16da073c60a823302ee1ff40108559233a20bc1ce8075077a1fac808805d1665467627184d10819466e27184d1233610341ce519b87ae0f5410e519980ba08728cbc17b02fa43ea8cac58f2021464e7cf87a90b6946460bd817d104600628c7c23516a14636811889f035222223bbc50306921dda8c5c5c70bdb3eb410e45e98bd217b42b34dc5876203146e251898d521744272518783a607441305185826604e400c5183845a099a339c5eb0bce159a336c66d0ce6159a8c0c36d0a4604ec260517f8a1a143c555455d8aba154c33e517d86da04dc0cf517b86ce0dd438a48df91be06c44d3517981620ee420f500589de19940ee900508a945de02b80f6a2eb120c20e5173869e1b0a22ac43f094a115246fc8df151945662859158a2bf142c8af42698a4a1b7a132c269062e09923c8c4e9216e1e428b8c1f505d545be52882f314e907ce0f98262a2db1b9419651638af6079a8b0c4fd0a361bf42a0515f869e06428a8c4fd22a1063e046818ea2b71c342a14ac189fa2b02568c44902112afe1dc8d74920f0d0c3cb47d586861c2c1c5478f8f1e1f523edc3610a2a1b4239fc3690dfe0e2219bc3f300d9044e19b81130cca1cfc3ed915a91bf269c483915f22c20d040d781b3159223744fb84ff086a1d9487e88df157e2b4c1b0851522c62b4419c84f30dce1acc3e787dd0da209bc3038a2d22d702dc1b2838501ee082c1344ac18e161e5a46fc4ff0682177c2f088df0e162b028b4c4f30d65459e32c844ca1fb13fc87e516589fa458e385832ca2c345844d3515f934e457c8b0c1a91281457e4d3915f13222b3a87ec70521f9457e0d98ac88ee70a1c3b948df8bb2177c2f0879711be0234560515d89fe0cb2753c4f91d4d1c7e38f81728f0b1c241c64765811a3dfa262c2a10ec21d943948785098a11528adc5e309e607728acc34f0f2d455e2798790a2ab181477751538a2e15028a8c70706591e3e3c78454a2870fcc8a1514f8c0a3cc28a6c3570d9d452e05b82608d630cd433286b0920f241c4d3447b8f2a)))) (q (q (q (ReplayFast.packedGroup 6 0xf0c8c84a7b8b560eea477c56b0b6d235e47e86f111a513de27b833b0d65223e0d4881880e701cc444483b89c613647f8483982f605dc84348158b222e52409cf410f4b462c14047218786445a2a4cbed02b23152124c311064615241248b09166608dc27184d1164e103435ac3f71401152635a8549166e18cc59345498b961c842ce86b50c5215d40388549161a011458a8047163a0124591801106460c4426887a50426090c2fe85c9077a1e8c59f8813071d1e960228b15008e2c740248b2316420afc3d2909290271b5406186268d6b1c840388549161a01245918047163a166c0228b151612118401284d906320c7c26f881304662c641098b2105ca0afc40a86430d6a2cac24b847514f5205658e832306322cdc131825521b2286c1be86491685204e39080710a922c340228b15008e2c740248b2308c2009426c84df0e6a2cdc32186b51656125c23a80b111dd1ad6390882f077a1ad239ac255220a41e235ac72100e215245868045162a011c58e804916461e8c6c98b3f166e167c32186b48e4301c42a48b0d00922c8c0238b1d0b36011458a8b0908c20044597872104aa2cdc59383c10f462cfc2d287350b9641cc59d856d215d1cd65938b0908c2138c191831109a20924599840d046e0fdc8c74721961a011c597821f161a011c58e802500922c8c2cd81f10ea61d7c39a8b330ea23e7c7a08b190b02011458a87210462079c1538fec8e432c340238b1d004a0124591859b03e21d4c3af91b30501152603887211646013458a804f163a094c18c809d064609842a44735846e18dc1404721813a1d622a4c09d08c205e407781991121118603880e501be0354584803d168d10be2ac801886ff00c473f4071a32e01c2093c111200901c61918319024e01c4131817b02ee05f40bc8019014720540d487fe80e301c4409831106464684121854902fa05e40518721018e2d741bf861f01c622a4447863f18d5028e03880750a92468418883230486204c44780a286ff138c26c84d109be2d7411990a2824f01c4409831106464684121854900ea049c44791a106220c8c121837e824f093c093837f885e0dfc5fe825518310dfe119837e885f2d5412a8b7086ff11845a8412782f205f406380a38192138c26c84d109be105c5ae90a318d608cc7a0863f0e921d7c142837f18fa2d44322883480e3204c18883232342090c2a4812700ea0c6413088d700e22e840518735004208cc3e58f410e921cbc3af80e30afe2d443f5805d073a038c1fa919d171a43245a8857f07ae20ac21786290c8a186c2f8883b10720a143758baa8f972e641298c34885f172c2fe8627106a18fc3208273085e1f2c65b473597fa094c5c140a389c6136432190a1083901c62a488d701c60c64191826110260c448d0824300ea138c0bb84d916a2208c3ff823300e230145fe8b830062108405187350eae1fb45fe8fc118212d460bd817d0031235e0bd817d0032152418c832304c22d545a380d904a603d43f7481389c613641d1841d07460c4419191a104861524093807510263a4c44780e302f605f400c88d723462d44119805d0fd52d46071817d02f2304431f805d018e187c3fb48d786220c7c1de83c1077e44fc6088c9708c611941198cb1178a0adc14f8824911f01d409385752352190c81648138746138c26c8b5516a2204c5b483e3105e106a409c3c111ae36923acc4e3074640f2390c323063205f40bc80c7082e098a2a4c17b02fa3eb45b0832302f60c440be8243000a08cc00c846182ee05e440981a90ff911461d18e92824f1144593854918c600b439090fb16c2049c3ac84e309b2106c447907b185a08242308004911f1524093875900ea1e961de882e8e4305ec0be8fad0b7511460bd817d0f4a11447d68b1880f71c8403d4831816e03ca228c3110646075c12187a500ea049c2a487590aea05ec0bb845116223a4c321859d21e217241c9811e88a3152427184d908360c4419181d704862c241198075024e15243ac857502f605f42e586430b3a43c42fe85c907260f7c5958019106a20c4320845116861adc59d482f8aea223a3d2c075024e15243ac85750f4a0ef41e1882f18e6223e3218fea905f138c26c90688f4b43ec2a487a516ba05ec0be882f1f5a2d42417c02d003e01543918ff9232e302c5aa47a58f4a20bc188832303ae090c87d817b02fa006407c87ea905f152427184d909a2137c8d090a3005a006c87d80550e463fe441747b38c6610da3d2c7a50e463fe411985490f664684417d19718162ff23d9c2330f651e9611985490f4a00b43d9d1a118091e9600d90fb00a91d665b48b2f190a31ac87d802d0786006c0bd817d1f5a3044230c7a508c117b65ac817116c915268cb817b02fa15245848b27163a038c4478b3704aa16543198fad1632008411982810eba1d6c7cf87b30eb23fda2a4c5ed0a922d5401590fb02f605f47d6888f0b762dc4305c055206241e22a4c5490bdb17b4447860b191a0f34417488f8bda1fb403a482f993e426c8528bcb029a2fc2305c32302fa138c26c831902f2181c1318c210841152687d85ed00ea0c8c0bd831109b20c640be8fad07aa090c3f68549005600a46168c3d17fa2f6431982330f7227d43718c430c9227ec3658c468a9305f40bd8fad0036015439187270f661d7c396882f185a) (ReplayFast.packedGroup 6 0x8c411f8ff720662ff236ac17702fa02542fc80928d6f167432185cb0aca40dc305c60b0b960c4426886b70daa0e3a1d4c07100160e8c8d18e29008a011c016846100aa1c8c7fc802d20f60ea45ec847507be30c2305c4e309b2182c313466b89c613642a7860b81861072176c59b1d290526088810f10f9002e03a800b02920ef486141498292002c03a817b02ee05f42bf840b21860e8404c9055046208fc0648c11003e182c61a81d1039a00646358025008e012c02a8b9917d21c943918f9f1ff23fdc73a87a10ae632b465991b905d9182e00f80c900a200ac02a87250e463e7c7ac8ff720f2151c2b98cad0f6e32c45cc8463082e0f9a0a4c00b00ea102c0a481cd0016014403a817702fa10de04c823f04390526005805100ea3a4c0a4801f003a102c0bb817d013208fc5d9857f21860e8423283e6829301d40bb817d086e03240a44437886e4654631443781d210dc3928055005a00ac0138029171a30a45ef8dc305b205ac62544379f3e03a4028807509c605dc26c84d109be05f42bf840b21860e8404c83e708c608c411f879921463074016858f0ada01543998fd08723102c04c41ed82ee05f40a4c40b012903f63cc8ffb0755032e205823f0131002e038800b0196011c07e814903da2d546148c3d222e30b20f6c0710196011c07e800b029207b40228391003600745ae8b4d16422dc45a487c902b215b45ac8d6316e90e46038802508c201543918f59217a09542c88461202231ca0f6c071004a11845b48c35195a006c30540fd80e2032c023800b08c22c2407e8c6b16d230d400d907a81fb002c06581ed161203f403a85cb00e2011402380250022118418884d10722163c80883ab00361dec2bf8b6116421cb431f85a50a9e0e3c74b84368723002c038802508c2318c31f87ca81fb01c40228047004a093c05780fd18d630a43dd90bc81fb01c40128461072203f45b48c350036166c86940fd80e20094230805102ee2ccc3dd90bd16aa2f647af863f00362ff43fa888700aa087c39187270cd61d7c5db828101fa46f23ddc071004a11843ab90630f760152599cb61185a006c8cf90bc96132c2464283c918c52c865b48b4d16aa2de41e487a283db01c4065804503da1eee00d801d0b762d345a481590cd62d620f6c46100e2009400580cb008e18a43e587bb03da41ec61a47cb98d62d74631801b079e377235bc4d906320c7c26f865f0d6e1b7a3ddc58f07921184808454f8b961b54322862685db0bb4658414982920f240f6c3c31909052663583cf18c5032e714800b80e20144027821d00a201c4027821f009a118400583bd00ea032c1e783d117c644fc6408465177d032e5f4866b0a9d002e024804d009e00940658b6917d22e6461a87cb0015032e012804f009a012403084e309b207b4210406197222f8c5b08c2d0196006c030814883db004403a85cb0b02169c2b38049009a013c012863f03da2e1c5bf8b470b22006c02a872320c63d643d6906f0b6e2e9c2b68653174907b6026804f01961c8c7ac8fc102a62f62065c0cb03d9153e0a68bc48a930b14217c47714f907b60a98b4c81bb20240d5881a819f03b403840a382f605f4217409f89c613647f9407580ea3222005c01b01960184005872280eb138c26c809f083a01d404f8b9d064605ec0bb831902fa05e40e68043187200641308253014501d604f80cf00ea2db41918311048a03dc06e41cd82f605f40e8804f003104be12280dc81a7407c7fb409f819e01d45b6832302f60c440be824501ba03b459980d3009200640e88c39013e00ac0678c15003e01d45b683230622091406e80c902f2237c02a83d520c632a43d68da481a705ec0be8c6f01a630e40e890e081a701d45b68323019e0c4412280d301bb05dc0be809281a7033c60a807516da03240768b33003e0f0c83d40cf82f605f47d680d3019e2fb2069c0d309c6136420e803d02a62cca067c0d318de03740678c39008a42145ce40d3809a01240218b33004a2e740698bed01ba033c61c812f1952056462a82530f7618fc3a987570ebe418c1408055046200740c582a7179104be5f68b9d18720c8c18c831f07aa084c1308c5505ca094c15f8a1481bb0374599809f879e0f340978ca919362fb484d809e81bb46840218c6f0782085465440cf89c613647f791a0813f05345e4407580de027c5ce80cf0a9e07b40e68b33013e2e7403780dd195201d402282130a9103760e68b3301ba006c01580550e463fe47ac81ed013e2e740bd817d0b22441c7d68049008a31bc5f6812d075907b60e68b33182a07b465483cf164230e40158f5e9643027c5ce806f008e01d20f6c09f173a01bc0f6854f9872011c03841ed83da033e0e68b3300de033a0f6c1cd166600ac00d80dd02f201543918ff911be0f546058c6e839b027c5ce806f1641027e04f8b33013a138c03784d9083a010c03a409f813a138c03784d9013e3f9c038409f80de027c067c4e309a210341e183cf18de447c654409f80c2033c0138c39013e2fb400d80cb02931c8c129800a813f30e4013812f01961c8c7fc8c0b18de05247ac91070576027a0a4c5910b3232a466083d50f7104be1e183cf079a31bc65490a51935027e3918ff902f605e46058c6f009a46bc0a4400b839a1cc47ac81f103da027c2a7812f00152c8601e80749613)) (q (ReplayFast.packedGroup 6 0x2b72642c3eb1f2126de0968129136d21b642c86eb10d932060e981d104c531f61f890ac98f3148437146d38d0e1b4a639c55b0bf931be09b813100312d565aa8aae8a0314047d54c35986a1fb22e9c0690ba531ae6358afc985b142c8ac8c2d0b961242635caff0dd62aba633c44108de12cc8614c63889213925ccc5271731180641d81770a12180462acb65166d312e28886870e4e129421f812d08f5311e1f98096968f0a245a34c43843608840208f98817f0da405f4c3d86ce3d5261cc5ab0d2502fe38180be986b0aac8af4c318a16457c15586c6985b17b424885a5071d30a62d48626984302140364c1d96ea40fa60cc21b0c920e3260ac70f071930462938c0c80c301841214c0d898201147aa4c058f9e30063ee872697fb2dd40cf4bf1807e04fa5f6c3b117d3147c20d4be3863a090a5d0d05d17412f7e2cf869297b311342724bcb807e0512165c76b05952f26110821b0082413a5e2c51116392efe2528f60976f04a41644bab8c3619325d3cac9095a2bb25a4c50516912e96284911a974304b434382ca96ab2d5457e4b9da07219a23c5c52906ea1e2a5cccb751ea92e563778af89723147c3dd4b8d83be091a5c3c36f017f186c05f45f18be21b125c1c3b1083d2dfe293861f018a433a5b4c1d516d1187630e849096f313248a04b678d5208ac194409181222d9a5bac0c11ab102fe29286e0817b030c05e40b9817e02e25b8c4a515d91f1617b8a808f171f14023878a817302e400c4a7989823d8c0a2498b94f204ac4c54b6d851a197a433c8670acd27f62ef89fc96d30a2c00c4b678a1206525b2c11700312d860ef821c96bb004c0a246598cb2159a5acc069045d2d5637a8af8969b14a41ba86e29693046c0ca47b38a0a1eca5a3c36d065120ee1a3883a968717748b44b3f83c6088259dc6150c32159a59bc34703212cce0ef82209657147c21042498b36092202dc3c100b523be2c888ee83970f1c0e549a587822692590c58f1fa12c761af91448beb14342fa40cb835e032a58cc56d2355027e2b9809e824f0cd40934b15815e45da12cc02b04b10b4e08282d2962300c484b477b8a2a1dea393c35d0e4d2c3628c90ce961314647124ac189f6446a236c03908d91ac627786b08e7f0d0c39f48af8696399241dc5051e9d1e8601b87a0886f0d9c7ea44018b021002152c2a5086d20be2c18dde8feb0d0c56047ed8a1645ca3e5c3e31bad1eee0278e8e8f6f025c12f47b38322097c0318f948ef70d84367475983ea414a393c5111e451c962d5848d07751b565b38b6509c917e609d91208a0f0fac28385f908191ade3848f848cd7147438685408caf149c305c0b51ea917d62518f608bdb14a41ba86de8b77186c248454f9eaa237a2a3c26304ce018c870452d808e413a228c4510841137e7e7913e88c3142412f4451955a012420d440786ea436a200c23f03cd0c1e200840709c90b362be91b085970b3418382ca887b080c26044378202195a1d4c50107d642b218cc03f1f5d092606b90810a9907c6095812d131d07b6243869481fb15f483b40cb835206cc442409f853e060a02dc0391349009680b81f0801701d4005805b0492027c01290c5164500960128758813f016c00580cb049201d404f83e72185027e005805b164e2cbc31f8025161a0364124807502ee05f40e68b1d04a63f043a9840b0ebe02641188280804b002c02d809f00922c8c0658b2b008a2c5423a8047163a166c26c84df092e009403a84d1164e0efc6c9906d0f462cdc3bf8b3f224a1694236824f0a9e14ec5a1852d15e1027e065800b00b62cac26c84d1164e14f4297817b02ee05f40bc8019101206a440d405b80b6027c067c03d019d027e03a809f10760ef418c409f80b601748d1405b80ea016c0f6807080b7016c04f805e81970ea407e804307b6032c03843d5811e17ea1d4c0fd07a6002c065824881fb002c03a80fd0752430c12443a981fa01d427184d9200e0c66861807081fb0f8407e42ed80720bb207ec319001601d40bb817d049203f42058436872303b420e40fd965e2c8c2c781d1077a01d40bd817702fa15fc2058019074202640128465046208fc5888b19004603f218cc3df00ea20bc74940618bea0252005c075001601841de882f1d26002c03a84e309b20e440388049063210821c8c061077a032e861807480c30e44065806100ea430c00583df02da319a1c8c0610016431403a43198b4215d432183b30b9101861c880cb00e211840308319004a004403a800b0aea2d7400d80550e463d647148047185241e463985cb0c8616742fd860b0acd0e46065807108c2018418c8075001615d47c54061804a318c0e6804d0092018218cc3f500e2118403a800b00a20c8c18c83a907220734024826101e622bc3f68ba0872301c401284610196002c03a8b5d105e006c02a87270e5a0e421d4c3f500e2009423080cb001601d41ea83df16ba319c00d80550e461c9c7ac872d072216747148047008a30a45ef83a918fa19ac84a8c788753190421e43918f6631ca065c00b0722006c00e80cb0b762d2484d82130bd9032e03a800b0722007c06590c307be05b460640cb80ea05dc0be80ca872311441d48075001615d42e5864321620ea403a800b0daa00b406480550e4a3e7c1d186b70aea05dc0be907b2022151c1c880750b96) (ReplayFast.packedGroup 6 0xc6c192826306420b9c8c3852f145a427e6198c27185e0c4c26b831b099e427a8c7c53d0fcd14be8c3918f145a314462784d7099e017429e852f01d622c28c7d1870626135c18d84cf058232946498a2d213f01741c2853d0a5e0dec07588ce8f9b4624103821105da1f343d5875f1eb2463c84f8fc117520b045c5509f984e2e24617863f01b2427a8c7c1eb1712095c61f918b8b4e45ca8c4c3d7040e0844190831b05ce29d23e9c3b70fa5461e1ed84890fa5442e2d5917285db1e9c1088207042a0c6c19087cd18a630dc8858c6d00720bb434187a320920b9c5f587570efa40ec238831922eb2f1c0b08c5285db085410382110f4e1f348858c6d22ea0bb461b5175842a32d48858c6d040e30dc35386a504aa32bc84982bb1ee545ce35486a7039e161c2b3510b842a081c1088a149f7b094c20b8b9a942b30dc62986a9064a1384353832709ae0c6c2678321039e161c1eb8bb70ace32d417385a70582098c657825514291f3635486a7039e1f342c385670b4e3ef23e6c7cd1f79316e2c7859118551f3635486a7039e161c2b385890b4a1f342de863f185d1f363e68c5b0b7a18fc64990d118c9316e2de863f189d1f368b980390f9a314462f90711632316a3e6d10b22ea320c652863f0f9945d68388ccd0f9a18fc648517398d2442c8388c769f7b3ef473d8c8ea2d308d47fb40258062094c012514b9fee45268c5828491cf160c7a9443d85b210f2471c8e711f2178c47148e78bc2177c4735145868206328a0c59d0b5208721d7c03708f20eba012c591004944f627d832ca02b130446f4fa78a3a0d9c260437f87d63e9a001c00306fd09fe01c825520f2405413f51379eb2376a890c01f00a9447e0158054a077166c81d4ed5800a3b5488bc29f1be1441668e815719f53e2e1a08f8aa1f7003c08f4f5389f212c47a94d59850e3562878c38d06d21c3a2f8c3430e1217c23c7c6b10cca1e3a714c36103352cae595841e972b1bc45ca409f8046027a149c2931c51438600f8004847300e411c45479902151a7eec51f22e91dd602287748b9f01142e7458b8b163f7286dc34716ca2da415b50d5816a03da807c489201d407e28f901e8bd307442f450d39f9643260d981bd122143161f98098a17b003404c50b18b060e8266bc7bb083d033606880cd01b2335a857c4d709c2108284bc51f092d334e07480e319a5403e02683ba9b6316bc2b34b2b96560eea6d1c40b1b45338e8078db101d2338a6d8d00f1b61421e2a983baa10b0fcc20e4315862a0c2c15850818206047a836c1cf20d941de28586c6a0e711cc1d34b4989ae138420d466f868e2d22146c28d0cdd2d1e0bc8b46a0db074c1225001868e2d945b49000a0d7176400545e98b5e17a2834c50b1efa018c3db505f8af20e7a82ec68715510b3e89e82cea0ab0d8c1b2845a81974144065889ea0a74104827c52b20693d7e0e281bd11112f660758f5e85170a2c190828d17b1411607580e51a6541060d9889ea063073c818503da07a1fc441e826d104d40f681e87ef04d61faa81ec27704e2208a6cec5590ac6180a337c66f1b3940e618586e2a06f017407b503183a20862786c2fd04413bc67788f0d079234ca816c3452081407e86a841a958715fc1cc44af838e3faa251c4a3155112ae25584af15853fb67f68703202f071c808c1b31339403e06880d91a65401625589b488c3023423044a389462a82800c1950032132c0844ffb9eca06cc0e388969fe3129c2558aea9fdf129c5544b5d801a2d727f6c1c70e0636dc7f5c1c511a53fa628288ae9cf30db432b4db7816a3e0a4dec5030ce21b0a195cdb706d23e247d58fcb1b6e0cac4de8e79067e3f9e51a826f140d26f64a981a9137936de5318fab1f963f3c3b283411e8636dc3f6915922be3df4893857d00fe17fc2b085630cfa3e547e8c057208936de4df8aff1b6e145457c8afd146a2b7c19a8f71963a3dc45a14fcf937e06a44aa4fcb8a4e0d9c3054fab9d2e23ca7c8c1f5229526de7b886b2931726dc4c5438f8a160e3a2c2c5850cf13e2e282825e9ef300f402f4c2d86ea05dc352834f1eda30b27b0c2dd06053d7e07280df19ad3d3e009800f018d196632c84e49d2f3a5c36b4f23867e39ca74bce9720693c1e19e838a9d2f2bec7f44091869602424a5c3671b3d1b4e1ae86d28f8704344a543f187e246243e141dd9ef2077274ac50521593226644805e976f16ac8004a8386b60d845414719844a0cc438c4afb868239ca570c28705ea2eda0eec33503b92b760098120940b0d3c73949fd93fa2b8450485e115f527f650285dd13f9281656e8a049d27149c0bb8f6d0a120fac7b18b989d1f0d341944e7f820e139273ac0150022031a164c2f5059139961ac8f0699772abc65d8a809c53112c32f40c586e203148c34c97992e2a026efc0130129377633284ef022244da366c6070d9936de7e58afc9b4b0d8c8a446d38a221b4a6c9c3b107cd252e088894a9b130cd45a14d63839e074410d486d90da21aa6acc12d1959330619f838a99770bcc5314cb78b8e193a658c5a10acd174e329855d0d25096e12d85d2995b0d74343905f0e4d32a62bb8678993f005404a4389869230d41c44c9b95022bfc64bc68715e132362e382209913003404b47c5869219d428186c68f071f1455743fb87f61e0c8ab4add8bc6))) (q (q (ReplayFast.packedGroup 6 0x4246194309a13240ea128c251075a00cc5989173163e0c9418d83210b3e16741738b4104c60c2459c475789161a42331c6a90d4e32c2234c417167110be1e4802d03b50eb68b986a504a2314c2df859f0b3a317c62c808918c218c43b64251806616cc10f41eb88c619da0aec3250636098c615830918e9042616086a30d4a29bc54486eb15150226189831b0d461a941c2871080771a9c3528bde80671a9c18d86a50642081c1088033007607ac172808918720424190831b05ca135c35284dd092e1a52084c3bd1d2245cc8218465021231342178be082133a44232907107820af42d2832106360b9435286951ea6316c35186a502123d643d385b50c521c3c0ae410984a204245ed814f177109466138c5904a241e2084c0390f3641e45f9409188ce19da044c1eb007600cc1de8211040e022408484d709ba127c18983210b0e410c1ce9071089e119415981e701220eb462f8bf9029e2f421d6c31306420acc18d82e5075a309c5ee8c4d17760b1423c8a3f021a24b21d6cc5b075a2f6c6158bb918820b0c23c829d147d0eb616083ad17ea2ec45f0856d053a19443e08dda875b366c3aa876f075a11e4217c14f17790eb616086a3029e29fc51f86890cc62f3a084c4d709ba127c190831b05ca0eb46348c4d18562f8463d82bf085d0226103821103d600ec01983bd09ae13740218089093242ec189831b070a0c9418d826306420b943be83cb186631446528ca106f60b0412a8a128113010c0f58033077a084419284e106260c8426e81cf0b0e0e748388757056604240f38019011211a4036477d97ca055462747578b0e261234ec56d0b69162e2c5893d0356234a2c5c1ad036a2222297d0170a5e06c40d489388a5f26640dd890c83d700cc1de8211040e0c6c190803f03d61ee4173852f0912461c85d90ae8a5f081c1088033077a07ac3dc803b22e616242d3852f186631446528ca1058218bc12a81ef0ea63d643da87a70b1514be10381eb22e6169c01983bd04221ee401d83cb0a5d15365058a3904d62aca297c3250636098c19082e7192630bc6278c8f06130b04176c255143907ae01d80330422081c18483bd05da410c7fa848b08ca07aa176c3bd06360c8417682e706320c247fa81eb98b60ef419283130642161c821839d20e2113c15981e721ca14bc1e08c93057a313c0f58c2f178232441608651220e0a743e0452f86260c84159831b05ce31346158c7b177a31dc63282c1053a18fc52042ed85da0c2618483ad878a0de61e08c82861331a41e58c6485db316c1de86a51fea03241768c4d18560c242d28c750c5e095434a82bb03de27c43a943098d4e1a9434842ed877a1a9c35283c10d223fd406483130642154c2d284bb03d630bc647862f20e2119439a82b30462079a15ec56d1921057631e862f199500ee1088207042a1a946298c37007631b401c859b02ba0aec1608cb522e6169465790790eae1df43df869482bb314c189831b02ba0e141bd8a6e82bb30dc192831b06420b9c8b985a504c632bc12a8c5306260c6c1c2837b144d00ee10a8207186e08440ae803b186e314c5f582bf06420c6c172832505da105c13182bc85db30dc6298beb057e0c8418d82e5064a0c220aec215040e30dc1088c5300660ef4192831b06421ee465a82e705820574176830984c20af6629831306360af2176c15d042a081c61b821118a600cc1de87b9196a0b04190831b05ce0c94189841704c60af61c2837b1425057610a8207186e00ee12a803a8067085401982bd02ba31b215ec033042a0bb41038899186d057610a8207042200cc50a403b9f7a32ba019c2ed1ff23d64108820706360c8401982e5007616447e0815d057a00d42a690791716316462880d7082e313215ec6a709ae1a9426e8bdd17020af45fc910b17c2125c01c869b20f216945f942bd97ce0b04868830882bb3f042c8815d17ba2e0415e8bf90582376c184c1ef17c2095420b8bf2857b3a446058be082bb16442a6906f18be3a446058c4c8077081c01982ed1ff22f6c01d8c5b185600dc1d5403b8066081c5ed8211184e00ec26b831b07b6405201dc15d186500ce019858922e500ce10882ed1eb21a9c352803300763f0488382bb057a0c242d584930d350c267fc8f5920f2441c15d83090d4e1a941bc869b0b4a302c63a437988e2122c1d6816f18d10c2635386a518b2169434d847109260eb462642bd85da3d6483c8211057a2e2c62c84171132313215ec2ed1eb241e47fc90491752332420b8c0b18f500ee019820705da3fe401d83ab185500ee103821106360c8488582e722e60f5c26b831b0fa6153a019c03b221600ec103821105da3d6401980390612095415e8c74861300e412881ef057605bc0b08c69177a122c18c4033840e084401d82ed1ff20c9418d81cf0066098c15ec5a522e500ce15e8c2b00662e2401f830911be017c0538c6e861300cc5c4803f00ba0de47a7830902810de60198b8902622dd215ecc2b06f2094201dc20704220bb47fc803b04a20c8418d82e706260e141bd82bd18560de60b08bb906320c262388ffc857b00e463d82c114dd09466268039184d07ae617803918c900ee190831b040e0844173812500a20c4c34e83a323121f3404e9187082e14bc0f58359184e2c1c622803b187e427c15e825106120de41c28a8c8a5f) (ReplayFast.packedGroup 6 0xda463c48138466204a63dc6a30d4a1c4263ac0830031316e6e38ceb029633ea62cc019188301fc08e4a9d89462a7261cc5812361309e57486f1152d2a7654e84a5154923fe0d981bd11fd302e27f916c97e71c441964be7899e135c2a04be58a52292a167c287059d2ea61b18ba897c30bec7d94bcf8a1e2c725e6c3651eed2f067a282551d892ede045824294971bfc5254ba985f644025d1c2d306512e2e05b82649713006c11a800496270c94589490d921a17ea3c7c4ef087e04443c74b8786ce1ada048c091055d266619e8998970308d43d049b7936e1f6a589c01b04892c3e00d832506260912583c34107092a2e1b486ff1f092a260598f8294ff1bec5c349f188c2449c4f84a41869a17cc3604a3f811a19ba50ac709120f17cc4834a0186020e320cac509011a06524f8c5ff22b126961a7819493330bec7404289867a0a220c7c509031d0ace38a8e9685130a2417d82b2925b1c142a1490d8ec617f2477c3671ad9233e1b2900a910b13fc29f47d38ae245a23e6c33f21650ebe2cb83ae8bcb148427242d58a321392168c2d505a1152e588854b0bc907be160825503dd034e016801f01a51f062b785b68f7f0d047a147bd8672177c27586b28f6b0d043d947ad8c96091c4fa47a18ae60a6c1bd914903b11e6e27c853c8efb15bc590476d816a237a399c60716911a6e5c48b81058a2ea2216c42d15c519a626b84cf231d0eb601583ac8c5b138426b90068c1f105c2a7460d8bba177c50045b189c235da2c8c6471691161635386a50b5a0b6c349446989ae0c6c80a43b58cae237a1bccfc7095e233c0dd8884864f403459483c918c90af61e583bf18d90ae663483791931076e31b8c8a806708fc632401b8066076c00d8205039e161c11f816b189908fe35486a71b6100ce0ed801b00662c942d7917283b7006c1d186a909c21a9c26b85872066106a084c48b0211057635386a50b5a0b8c34d41098d4e1a942d68690803b1a9c35281da803700cc0ae8b1f0212006c00e8c2b185e45cc2d38c3f0c5e135c0e78587099e1aa42708327176e31141e780e902da30cc11f83d318823e8458c83f51f521eaa00ec03302ba2c7c084801b04260e8c016801d07ce30bc31f80e913450076617823f188215b41e4802d22e6269459080e9187e1e9c3d685a51ff2418c62287a100aa2f6c00e8bb9054e11947e241ed880203e20aec033003616440ae82bd0f4e3d647e08b0f05720aec7fc81ed165a161459283b507962ca21dad173057616ac5a083250636169c1318b3908d209541da8a2c8b571a9c3528c388b0b1a9401c83c5212240ec8668b4083db006c019815d0212164415e87a71eb23f0458782b91ff21ea43de81ed168241bc58b8585164a00e43df8b25008a08fc59e86510ada0aec18984cf0d4a3ebc58981910b5640ec343895f021a043c33445aba01a2ca22c2c489082e11a6192831b0d4a098c59c825514761a1c51942b983de376c12a8469164907b60f682bb05ba0ae458b41ed8d4e1a940f68f73164a431c59c42bd82ba00cc084801b0b220af42da856d047e2cf21becb2907962cb215ec63f1651076e2d584870d21057600d81db02ba0f24015907482bb076c7ac87a70036164408486a70d4605748b9837d057a0f3c73d437d86fa0f3c306437d98ca169c7d28c8e83b700ac00d81db079e0f24154cfc120f2323c6328417172508fe35386a302b9076e015801b0b220424109907903b6323c31f80e9047e0aa41538cc5179a15b400e85b70e66447a11fc02b20f23f045d185870b22441c15d86a909c20c9c26b84cf0d4a073c1be8cc9176e31d42c2862d16e6100465e88ef0f4e3fe481d812d17e6011411f45858e463fe4866903a86fb00ac83c8fc1174645cc35386a30d0641bc2d88bf3009208fc5b9862d20c61eb458c837c847f00ac2008063197a3eb447780ff0f5a2f34831801d00a9076e00d8fc122e61644015910702121a9c35185a50c1e440c316876d03b608fc58c877d0f3610042c28b768f371a9c3518585197d1df62c386a90d460aa40ef8cbf16ee102c30141db8036042401581db0c1d1db6015862d05762ea46498b7b0c7e03a402a801d17a20a9c200802f11de1e9c7fc903b08e204b45fc80451f5d183e8b985a50b4e3f0435386a3171e31ec632906f01d22f8430790630f5a2c640ae8c768c1f0114015862d00aa2d7c00e80631e722ef21bec585198908fe31b88ee82bb0aa42c2401b82ba04241098033166230dc01586a70d4a321c074823f06fa32bc20b8c6d212641ec15d801b003a3dcc5b58bc7196a018c1628fb717d50df635186a50b2a095483c863321b21d4c1bb872d0f6a10ec307852b0de21c4c65c423f89c2135c857918b08390576084821300662cc411f815d18d908fe0848213186e00cc598823f03160a9c0af8bc6847f08c48b9802b0b4e32bc1be8b6b047e32ac64383ad8c5603a439a437da2e6169c65782310056036c39a8633190d094635386a50d221a4c23882bb061105761e18c8682130424019821e821309441d6831306360c848b985bf0b3e17042ce82e7021202241c38a7505ee2a32084c32106360b9c0e7857b0cc6410c084815d18f50426190831b05ce0c4c1e383c301120e1c64a876d2136118c159877d02122ee41be8c408efb2f44666837d86fa0a74524476d994a)) (q (ReplayFast.packedGroup 6 0x7c7fb87490e9a1d7c3969063050a0a041bb802707ea10e429587e6804f0b94189839d073615640138b9b0092018c3d98098804f006c609801f01d2009c1298055186e0f343dd8c9909621f9a160c2ed05ca1384267840d057e0b046438cab16622dac31d83f701d227fc4528cc70c950b0617682bf05ca006c1608387075a2c2a1c3c63f079e03a41c343ad8c7e0afc26784e1081a006c0718387079e1ad459a42bf80360eb415f8c16875b08d41198b6e870f1eb466388a285830e8c00d800519162ca45b185710c6e3d04154c7451f3e3d643d482a9058216342da42a980560aa2176c2e500361aa435386a30afe17f430185e904390b9600d83250626090c8618b12859b0c9418d84170416098a162c0430c590b0e10582608583324c2c28c2e80b71aa43538cb100b50afe11b8b5280b7001c354832506361a9415f805b0b42105c32382610c4d016e162801b064a0c4c26b831b099e1a8c352821700b6098c12282c1167232846478cbd041e0f3431d882b058627d2160c01b05ca0b346078c33165a0b0464e42e5803600146178c8b046a095431582e4859b006c31982cd163e2c6c59a8255046a0b964e7882305850b3600d83cd01d20b3461d8c1704aa165401590b522410b3616685790cc50b3600d882b107e08d412a8bfe858b0c9418d801d042e098c190831b214a0bbc1628bdb02a62c7a162c2cd058a054c5a042cda14a2c5c0af8579130a2ec2162c2c502a62ce2162c2c505d90b0e2e18662858308d41d642bf800e138426b841b04a315e481542399fca237a107c01b183608d465e405b8c9214f4387403b8b3600e48d2400780b6001c65c820f18fe00ec10b8b450786325202dc00719721aa4353805b199616742bc82be80b7083c3994007841e31fc00d8c250ade08e465383c5000e41cc668400780761614624820f18fe001c665801b184a15bc02d8c94800f083c63f8239194e1a9c26b86a509ba001c62487df041e31fc11c8ca7078a135c26e8cd1092a444a003c3c5003630942b7803904a233448d58007212109461e28cc48473083c63f82c30471092612a89ce847300ec11c85851892006c612856f041e31fc12885a50f92332a11cc20f18fe08e45a283c9003630942b7842f031108e6668803b0492082c1078c7f18920b0401f801b184a15bc8388ccf163208e43d480ff1f3e0b345e942c1841e0b0c63f424999a2083c63f8bfb0492312416187a28493082c01d420f80760924653820f1972429484d8bfb17a6085c0a68b44841f083c668801b184a15bc2c682c117a60b347cf87a9192a18fc2da42c18492329c27084cf130a11942bf839b081a0924653846507360b04189831b192a0f3c5a2804300be023432b8be7071614ba160c4d706360b0480a42cd8036309401186a70d46060c04f82971af2333a160c249194e083c668801b184a403c2448553217e26146678bd316323e8c04f40df84aa037c40942bf90c6159a124c2490b4232e4236820f049216bc2d082bf0036309465c856f0582334215fccd11892128426b831b064213745fd849905de1522124c4a1041e334400d8c2509ae13741248cb90ade0afc8d587a71eb20b345fd849920de1eec62442cd841e33441248cb9003630942b782bf058346ac3d38f590f523e7c160816d16890b06026803b003630941058c4900be3f047a08bad01da2df215fc599049300ec35486a70af2159c43182170491083e26b831b0f72405400e8ca7041e09265a283cd1929083e01d820f042e32e2107c01d194e11b40f7c7b908d100ee01d8b4502d6318201dcc61064a135c18d832109ba00ec01e8041008600fc5d68261189231fc5fd82e504a60afc5e48cd1093e11e450b403b98c207bc12482c10076083c353831b0d4a0c8417382e50b3e1d5a048c01b0d4e0c4c351832101210b0600d8c250d4e1a8c14b829b1952333a01dc24903de006c18986a70d460c8401d80918aee0244654403b80763344630801b06260c84158820f18920b04521424998c207bc124801b184a1a8c14b829b0532333c6618bd2849307bc8388cb903de09247488c7f00360c4c19082b114a20b0e1e08c948493006c10d8cb903de0c4c18d83870d4e092463f8c95058618fc1e08a2d159e2a34135864f0c9a27dc2f791b0858732e400d8c6106260c6c1c386a70642325431f83c1159e2a34327864d03ea45bc16682b0849332e46688c6106360c842d7900f17f60ba4161845b192a18fc74d8a8483df07bc624820f0492329c2ccccb908db0f2c64a424998c20c4c18d838706f62a320f7cca718c207bc5fd859918fe11b4124459986360c840f482e50b5607a400d84d709ba1264742821a83df07a4653801b18c20c4c18d8387064207bc3aa876f0f0e1ee466882e70b320b0410d86a90d4e3a142d084710d12194466785770ace0dec42a478798c2329c0f4831306360e1c1928c7f199a1e1c665826304aa11b41bd8a1e9793006c35386a517be2f22666c1e9194e318426b831b064213741738495063205a45e947878b4a0944236c3bf192907be35486a503de31fc01c846d20f241241278ccb19a216943138629192a0efc075878683df1ee4668859903de2c446658417175933262a98690998b16941284cb183a2168c2bc8566994b040c7b1830b0321124e2038493083d137e26f840c98f3) (ReplayFast.packedGroup 6 0x76600d832106260004158803314a10086019805b0002006c27084d7099e13746078c510ade092463481890f523e7c7ef8bc321c6328c126911903b2008436a90c3046a3272124c01b181e0004019827f03a20c4c190823f0b060ac41268a508067000402d827f0066198400d832106260ac40e88249181e093414e823f0afe32741728296853b16cc15c4249878a0f2c63283cb0066198400d832106260ac40e8823f0afe0aa4002824905ca276a14bc23513b500ce0e88297078a0f2c648858300650a5e65181d10b66160c11f82b884ff000400d805b0b66086a124c24d07960922126cc510536328a107cc7705363132048c091041e275c2ee89d8841f178c2ef8a568123296c4ee85e114cd016e02d8091041d0926627829b1921083e000857900361aa435390310ace168c10c409180b60004003801b06260c6c1908385041e0ac40488668841f016c18d86a30d4e001c654800106260e143528713041e15e41cf8f5318f6191c27084d7030e106a107c31b06260e1463d86470d461a9438984e1099e16442d08043030e017c1978b2b024603b412f41eb803607ac6018c1f053a2ed20f5d00905360a7c5dd41db8c9217f2071c01b18460a645e8405b800245d40718c5306f60c6c18983850036304c19082e521c60ac44e981db046a016a071c01b18a6037c6b1821b0082006c6098299178e0a5c02f81db18b203fc07141db8626133c12f874701c705545f540df8036088203ec29b14a101ee00c80630a9d016e8618caa804f1254563401d8d4e1a8c2c181ea80130df41e783d11905000602d80070d521a8c1728001003a15fc861913f20ca17f41fa86290c8a009c105801b064a138418984d70636133c19084dd04c600245b58b5316ae2d8c5b9825507961b548388465056e2ddc5a5829f14210026192831b04c6006c18984cf041e00240028c1317fe0f2c12a8c0f08ca097c5da8181123d0026010823300fa321c61b80e304aa1cd4140800900f61d7203ec23300423d043a4872f01be30bc0ed80e308ca01f40c08bb8841f006c6578c1b187e15bc40a40d396d62d8c1e08b5e804f007400386a905ca1a8c2bf85fd0c8a000401380431691009e000805f06360ed200ec001004e007426b831b0c16017a00ec01d11bd009e1628000803b000427084d71fe60072012c24d17350076003805b0002009417284e109ae0074105820f00be0924013827f195615c4069427f800e016c1728001004a0074105820f00be092401384e109ae15bc069c0d3083909365c983c1171d034e06490710036138418984cf064203b420682bf073a0e6c2a98465056e034c3a287491eb21d7c39680b7057e1aa435286270c520a141bb87e7060614ac15d8ddb18e231945af83f70871034e6cc81d916ee0a7c5a54027864a0c6c35186a50c96098c3888377049a42bc06980ed004d09366438cab18da32bc11a863b04fd092661b8c2b078230ba107c025003a092402f80c909c21a9c26b84cf0d461a9426e853d0cd20ddc17f870f0c52192c7b98495050a1d747cf824d1f5e050c1078c3d01da1032126c4cf09ae14f412482e509c20c4c18d84c1049a103412f839d11fe15a44c58d99169d093626b84e1072109261548235057a3272107c4cf09ba43ca0edcc2f079630ca00ec02505ca0c9418d820b003a321c6558c37046a18ec0ed84170c9632bc131824883b7321c655863b0ae208d461b8b9b04a600c406c82810eba1d6c7cf873121723fda00ec20b004a0b9426b831b0ade076c61d8c2f046a18ec1e58c33003a017c62280c90b1a16d450587ab0c961d7c20b82851eaa06c44b641db804a082c172832506360c840ed8261215e42ec10789d104a62e4c1e58b97003a1224177869b13bd083e154823507962e7c64e80d904a63f042448753049a2fba0edc3250636105c32582631cee009c069c63f03b5009e27084cf081a0afc4ff89cf04aa32f464783f716e50096172801b09c2135c26784dd000a409c6098c170ad6034c85180250796303c00e8c23041616345ff85b50f4e3d64588906f170a2f5c20b82cd230e192c17f854c804b1374270801b09ae133c60980d32146305c2b58005204e0c9418d820b17fe00945c28417004e192c107826304aa28aa069c01b000a0f0460b856b16421e9c105889917fd009e01e801b182e001427084cf1cee10345a983f713dd000602d80070036009c1768387000200148138c131636301c07482c08003034c19383ad0f521e9c7cf8ff90f32000400f8d0b16490eb673d8c8b18ca18dc2c787c081a7321c6558b3118da03a42b883c301a50e1e17286a90d4615fc2fe864516910bb6172801b0d521a8c176857f218617f43148645070e001458d8c0716a61c8460d438784662dac5b18b0b16be03a439542ed80360aa41c380e905da305c6558c710c7e1caa176c38701d2006c11a863b1826301c160c02d1345009e02d800700360bb401383870582304c11a8caa870f006c58d823516690b06003805b05da009c154863f079e03a416088db0eda03da160c4d70636183c32542a99712322a013c2ed0746006c01382c1000a322c594856f003e18dc1548798858303ac013801b05ca0bb431f82c10092105c32588a9043a16bc63d80b705fe3e62160c2e501ee22aa013c2c105da006c6098c8719562cc431d857101d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8d46f2442f846a057c68942e586ee073c217845d05ca073c11a815f1a2111766f18cf70ae218e411a80e5003e452a217c6ad10e509fe1c581db83a607540ed832903b60e140bb81790022005c17f904b027e2eba04dc873085e214202dc00b1eda016c04d81db870640c204dc341101a0cf404d8017068204740ed8851106e09fc89e8d9c84ff043400a845d046611b20edc017023a158c2ac81cf002a06a40ed8817104a09fc3018099109201e46b241db839e04346f0845d1b3902ce059826081370d04239405b80163db404d8341067a076c10b805a88e721a40de880c80b7002c7b6833d0682026c0ed83830ff20ddc00b805d2096016c40081a91f96205a02dc5590ac6073c41b805b101a117408686031bc1016e2b18559002a016c14f8233101a1174301846d8132356a22ec1a9037a207413f886880b715642b2867903a208cc02d80ed08ba11a67118e171bda364431e90a688bb0434406405b8ac615640e88d871b0635746b48d810bfa18f48538d571af6193420b8d710782016a0edc1db0ff110e674182331ad5076e1c685630ab2005c2b281cf0872358c0ed8ca9023a3b9c7418df705ca0a7c11988011ad606a40de80ed102e10dc42644399ac60e342b185590aca076c654855f0ab2005c0e7811d02c20ffc21c880107ca06f42e48fd7109910e60b78e10885f199443243ff9bee386c14d8de08137002c7b68341002a03240498bd90192004404d805e87f3004400a8177012601c21dac1d303aa0cfc836906b06510eb61b383431ed90e9e1d381c7037a200a1d3c809037621621c8c39102c605b40b78cea87230e4468e816119e10e460b5815f1be50e1e1c3839102a6057c6e64391870e33c40a58cfe870f058c0b6815719cd018619f81d3039e0054030906c86fb043440343578ac615643b1834b0bf641b21aac27704fa20d2193c80f0bbe1ff2148c68705210c960878111100106d619281ad036a1fa2192c80303561fc2177c1770d460d3c7b642ed90a6177c42742e98e961cdc08a42e5904a04343fe42cf8dd621ca164c45d0f8d0a4614382c884cf179c13386e1099213543cb830f0bad099e18583170f2e13342eb41098d1a037a06dc36b044e099c0bb834b06520a3c1488109010a0062066c0cd19a6338406d8d54859b238c45288a90bba22b205cc267190202e2162c01b064a2c4c12186450a8d0b060068094857b147c1d88d7485730d9c3ea429d8d3e13bc263429787f2130c229427f8a3a00ca126c35706aa2a1c5448a1a849302d481f423f86e202cc0cf420f86ca3d42027c04f0dbd07e605380a083df0d0427f82ad031206420f5c52703b33d5460687b283271a34345856683133e9c044843682e30d9c749415d8762425a084c22704c23dac61c824281c7146c38283690dbd037e29086dc81af14747ea80a10981034e31186210acd022603180a080fb3d5403dc30b04bd016e423810d1009013e2d283ff0f2d00ce27d8540804f368c1d085830d8d009602183d7077612741d4839c8043163434e4001800209fa003c87f119206e449940018066013c01280070002016c01084d706364054013801b0d520c9427086a70626135c26786a30d4a042403d9033185215a43228245083a3dec88d82bf13de20b441489f913f601f45a98b5f16de2d8c5bd877d0b1e176c3d485510d0a0e9a03ec01b00fa00146328c8b1e82163c7d1907c80fb006c189832107ee160c62b8c17056232fc14d89d480f7009c5a4404f800e000402d8021009e16cc0139071011218a4020801b0b62017c06480ed01a601f41e08c4d180e01ec63b407d8036313c0028c9100f708cc3d0404f800e000402d8021004e0c9a012c0250067016c2d9800101bd009600380010042016c189831b004a0e143f380330082017a019cee911bd00962d9808903a21aa4353802504ba192c2bf81f90acd0096013831b0b6641c4044862900360c9413380250c8a035401983c1189e001464882a90f4100ce00d8c4d180e31dc5c08c70804f009c2d787bb009e0c8418d900f090e0ba422d85b300360c941108267016e017a013c3210f76121c18d85af201e0ba422d861f01110086019827f03a2000400d831309ae0c6c19084dd004208fc3dd804f0b060ac4013849914a207ac07f801911be02ec2a74027804200cc0f7402184fe008403d84dd09c2006c26b84cf214601f401980d70d06009a06bc27f004201ec26e84e10036135c26790a300fa016c01981d10d521a9c61185ad0ace15a41d3407d803611c42398475184605745eb407b8002016c13f803303a2006c35486a70626135c352832109ba15bc03d858321c6159c15785890b5a16e424a87a91f3e01f45298a4f030607f40118a3d0d0e2f4203ec05b0ade000413f80330d4e1aa40e8807b0b06159c87185ad004201f48398c4d05322ef203ec0e318bd01ee02d856f000209fc010803303a207a400d86a90d4e0c4c26b86a506421374158807b0afe159c2c485ad0b7212543d38ac715a629447fc851103fa083c06b8a7508e60d74167407b80360c841898001056200cc03d8c5700fa32fa03dc01b06420c4c00082b100b615bc13f80210066074426b831b03b2083c0f5858f03121ea43d38f9f1ff2064c06b817116b62f7402580ff00f505c60e8829b02e22ddc5fa8b3d009603fc00c8c4100bd) (ReplayFast.packedGroup 6 0x1924076821c8a7713e425d42c78dca153c16385bb0a75158e7f685ba834b14740d2456184ee01822a8c1d3039e43a402d454f9032207c37b881a8a9b0d1c230432590ba0c94434453b8ac6157c2ac85650a76217443586f510cd152604685090a4e02d403e4547811a2e9229dc53b10b61bcc42f453b8dee1be443842c7858e21b2167c2cf10b9148627c84b70a7513ae27590b70d6113de81784e4858f0b1c43086e910bd0b8632685cb0c9d0b7e17082df0651138e1478ad089bb15842ff44d98aa60e72263c3bd0b7912663e982350f4912561d487ba87f7178c1fd4475869e41da03dc1a1033e132403d447388ca368a236c2f51ab111761b58f90885f1bb45e7423389f208ca133c6fb04cd0fe61b18be087ab145471443b58036305a1adc01b16350d5e37987bc863f303453c42c596ba025a145c31f051507e61ad8ae083ab0d8c35b40dd8a42013e1a18369009d035622084b302b9013e37f804f1495031e84681f91f05018641b8061018b031c06a406180c220dc0e881d3018a0754185833f069644d406e41d583aa0b140e981cf0486022c1ea8844858b074c0e7824303aa022c42e81c30ff107561d381b5802e21147a18365058a1172062c061106e0d5c0da81ab018a07543ff81b90fdd07561ab83b4818b031406e41b586ae07440e9830b067e037413080b706ae031606281b481bb0df441e40d5869a10bc06a40c7869a0372030c837018e11b4030885c836b06d41be881881ab074c0ea801507f1031e0e781d3075a0e9c030c33f20da1764005806101aa031c32481d303aa11d4239832888eb07440e7824fa3320002063c1cf03a60cfc836806101aa0eb479180c683831f843e884f7101903563fc824f01d603540e083671cea36ec32484738702358a0e0c1d103920e2c3228c8f04aa30ba030c33f038206ac1ab806103721fe2030c7e900c209d4405446d84e21fe21fcc6a31d1d0f5622e8b0f03a22f3403086450f7d0ed60e881d3039e117419f88cf161e090c2059056875b0d2c5db43a786fa21720d5c5630ab2074c0e7824307aa41b200ac30b038200542b185590356449c23080930bfe0dac1d341ab8356070400a85630abe0eb41ba80b322f6189c1fc43ad83820ed21d3c3ad074d0fe627e8011002e1c547f183b506da092405a81450912107a1d6cc3106050e9e1d6801483570c2c0d581c121d60e9a1dac3b507f206c43fd43b5911e200a1d6c55f0ab20ed20e0c1c1002a157c2ac83ad07020ed66b1903100ba17221d6c6a303930ed402d41c1875a0d0c0d580c6836f20840d48810835700542b1855913e100563fc801510ba06ac0e4886881bb17cc83640158356032400a83ad038211b40db80dc88db1c242f883430a16241c3db41c18356070417781c506ca158c2af85590aca210413a886688bb0d941da41c1875a06ac06e83ad036f07040db87fa8357070c0d541bf896a3f8a0d5c1ab0e1621720d5c1ab0fda13f400b885d1e5e0e3484190f4835720340df81ab10ba20741d6c1790d460eb2167c2cf10e910be835906c87f306b440e43dd8e0216ea1bec1bb10190d5625a8542864f0a1c6ee43258de221d2172c83304d62102059c1d103a60dc405942c78dee1bc443b42bf864a0df442542a98a1626920cdc19b06aa1fac13c87f683371fc442d827b104d024e0498823107a09e442140938126209c1398834812709ac137885a80b7066c18081cf00b60c2c0cd81d5055e0ac41b385590aca024c33b811b018f031c40e41db90e60aa443440c783522032049d0310336024c02d830b03aa073c158836506d20d9c2b1855f0ab2004400a87850c4e17240ed83dd018e107a0cdc05b06c6215c02d8365108a0b941938515057e1a7c02d835110a220dc14381750e321d0c3b4812905ea0b1c129819a864f016c1b4887485db1b9c58e42e585ca016a15fc05b057e0b961b3881c857f0afc8b28872857f06cc434427f88ae4302119c4b721e9016e02d86a31ea215642b28679106e0c4c1c5823301361b94000827f0726367213fc05b0d463d442ac85650cf220dc189838b04fe08cc04d88690dca000400a82bf0726025c0d98fcb103908ce35181cf183e08cc11a8b77197e102c6ce42a98dd221d213fc05b06260e2c41b8f510ab2016c35185630dca1c3400085fd05ca09fc438863b05510b962ac85650d4619e426b84cf197e19ec04d427f8bbe21ba049c3011ac5016e02d834301260c041c241db8abe1844180805d2061024e02d82ef002a00440e981d506860ca403880990be2134400585d90d8e157c2ac85650cfa024c1c986108127016c17780150022074c0ea8343065201c404c83f903a2073c10e800b0686176436286ff0be2004403884e309b2158c2af81d103a603b413086270841016e2ac856500b6076c172883708da0cf41a083830cf211741bb81cf002a10bc13f809301da085c00a81cf04fe024c06485d903a2193c23482ed021a0c9c405442f8bb2026c21785df10de085c327442f901e10bc27c81a9103e14742a0446d906e0b9402d81d303aa0ca418081cf02ee11740088179002e0bfc09f82351766052c5ea445d802e0472172c83705ca0e12217c80f037a21aa172c05b068221cc2ef886f1fae11ca13fc237046a359a0edc05b03b609fc1a0833d0ab2005c2b281cf209619e41728837085e)) (q (ReplayFast.packedGroup 6 0x79406940df8326037a36ac6d5138d1da6245908e8eb302ec842475782f6318a3aac3eb0836439c06946558caa127a3a9c4cb223505260a48883021a22e23a6c3e70af20e82390c79f0fa21c823a3c09b0b85172e28485ca8e6b169438b4731869606422b7c9f308e910ce219856f14dd1b5636a89b484e309f41388a38886715bc398413d827a04d400c442d886610b2399c1df1e991cc617c8a428e5f292455c866515411c8647d88bf0d6223b2182c8ed11f6199445f429d860a0a72381c4cd00d9197e223865e8dc31f1c24f46df810a006236ec05f1fea00f40d0469b8d36410434d904e8dab19944c046cd938e1bcc4e146cb93921ba44e346c783662272362c1b311211ad60d9889a8d5b06cc449469d9c4e239234dc68f095d1a4e12182470aea3612347c52306ce1a362608133039223ba310c367160d0c9e17a832689bb135411881c9027206d48268620854b0d8c6604295854a0a5423a855709b91a2e00781208d1305346fd4101802604046af46859fe22bc20e7c52721de073a33ec00f077519ee7f28a2285970b2c3f1467989de13cc56b46778e1e3e2233ac0871efd184630881c311e1198e1a5860a8c231844331467387b21932338c45706fd19b689f8ac08cd30cf47a1466392a206e447846598e0a44f2308c611137606bc478462d868e182a308c61103de2aa2310c3f31841184657881c511e1076e60881da8c1f04a453e460b855a098e1b6826300c63f52301d15f01123df2300c36305fe2c1a2fec50b142917ee38485f1986a0e322a7c4fb0cd505c61b386a30a4e05c42a78f548acb0dbc34785648733160c1cc45ef815a3d52133c61304cd176e38b8e968acb14942b242bd8a1205dc1f5851f057a139405580b1089200622e5c52302ee0fac15e84e5089207220d3c523036a069a154c5db1eba172c1544087810e0062063c375018d0c6e05d831a8bd30d2c89145dba1c644fc23a45d782ee42b48bc83f30335173e29185bc896712cc3e290c30cdd172e6d184748b870aa42858c6708e912ce28584410cea046c259846e8b7b142c05a81a100fa01fc0da404f8a16013a2dcc3690e063e222b2c6df0dc6186c38b44d5889204cc08b8ea2809f1494027407b80f602b605680a70031067e2da836d0a0a067c7aa813109aa102c2b285b28b6b02b48be45b3833639f22d8c34106ce0762013c34f0a16009c154882f074215fc23a449d8086421c24e45ab86ce005c89845a5a11e3df48af80891f050fb61f680928a7f13f4385853e8b431b94000459989fa1c4222fc3b108bd164627f834b0e7a02240c84589899605722c2c51d09fe15022bbcc6b0aee1bdc3788b048aef31ac55c86e9157515be17a82f7149101260248e848acf13f436345658816369c036456194c62bb43328afc8abf0f8c2bc87cb07520e7a2accddf023d098e28e824f098107d61b1875922e207d418e86830d9a098a18dc52707d614240e4855106360c4c26080a1032115460bb8ca509c905c61a081708a9f0d3c834446988d22b343798ad488d31bb43738aca8833146488a4183853e2e740c141eb8ade16d2008c01103d5013e008804e81bb004406e40c78022031a044c0110111034e00880d2832700440c940d78022035a0c4c0110311036e00880da83b300440ec41ef802207ba205c0111ffd0e9e0088c7481430044050438f80221ed21c0c0110cc50df60088c54864b004486d42ef80224002172c0110cb10b3e00889bc858f00445b242bf80220e3a127c01118dd08c60088c1c83b7004430041d380222cea0e8c01117f9073e0088b98817b004405e41c980222dd20e0c0110f6506de0088b50836b00448c241ab802219ca0d2c0110cd9066e0088f94818b00443ba40b98022173a059c0112239026e0088670812700442b340198022006201ac0352129016e00885cb0b4a106432c40178992130200ac4ff0a790046008809b00b6071c42e4011802a06ac0cb809b00b6004442c8017058e15843f9401783a6073c1d680b3036d004600a81ab0136004402d81d3039e0eb4059809309fe43fc00b40618b8e466200bc2cf00c202cc42e826b1089004604d84ff0ab2004419781bf073d004604d805b09fe06ac28e85410dca0184118819b1c5607440e98011002e073c06285c70c8e017c25d821910760c0c1b680b92079031604d81ab1c56074400881cf043a0f8402f4015818a026c00a81ab05de0dc40d2837500b60c9403081b5036f0b9442c41b5836a09ac42e41b5838e20f20d5c09b00b621740d8881c802b0054177405b83561b9457d81d3039e016c1d687f9035e20720d5c05b0462018204dc37d0136031402d885c81370df40e981cf0136217402d8551067e09142058c9e81370df442e81d103a6073c02d833f048a06ac60c805b067e06ac12781c9036a1f340e781d3048a08c41d3837d03a2004400b82ff060204fc08e8381036e070410e864300c215642b286790abe1a4c0e8809b17821b2c710814b1cd1070602d833f0356093c0e483810ab215941808679002e04743e685510192074410b80ed0c9a181c0e0809b08d2076c15f409b8136076e7cd81da8383016c19f81cf03a609142ec887303821f6c40e424f839e016c0e9833f048a074418d838b0dca192412743a783a2073c1d3805b0aa20d9c0e4833f1e46135c58781ab187a) (ReplayFast.packedGroup 6 0x179c7e587f3057e050c2538341036613a429587850fc21e3426a850b0e12457c361838d021619847dc8c3508aa396404d812d131113560d989c70a1a129c27481b30f0a1f943c48535084a237c3f087d122ae25b40458fe9228a03d407c805909aa06cc3f847f386c61adc39d84a70a1a06cc3f889c71fd21fcc3c8896c8fe713ac21286f911bd1fc64e389b506ba26022f3cfcb137515be058805901e504067be807f22be0d3c285817706da16d4205819b06fa04042f3856e8df302c437c47eb9cf224a23d9c1b313411e16393898e8edf3f2c55d476d837a071444042658bc22ad206ec0dd1fca09920fac2ff03e91d1e02e80f88df3016407b426584ca414a370c96b0bc62712368c791138d1b1e21589c284cb071c0d9826513391b1605480af00311b06534915713b51ad62ee89128bd714ac3b68b950df22c0a24bc9c90de22672132c0dd06ca4324583830101ba432429585eb066e142c8af86a306ca2c1c0bb8fc50242112405b851f2152139402e820b097e099420784968bd7037486486b50a560d947c4870f066e18942f5839a8d6b03741b290c9160e1ac605b861f01ee1a7610582648bd702dc5c144eb86823e2c08c840a866f0d047c58119162a102a167c09901e907fe0de81b31211037619b81ff01ba0da427540dda0a60cdc7e582cf03fe0cdc0de81b30bd6037428589108bd706cc4e3833703fe06cc86485b90d9a0da43008f510b72270c4c78981064e26d47f4826f12d907fe0ff85eb0d370714472468d838a1ad22f5c3371f9607fc2ebc1b3135d07fe0ff869a8ba7071436241ff866e3f2c0d981ff12f1136e29590670d8d07fe19b868f03fe0afe0d989c883ff06cc0ff82bf0dda270a15fc2bf0d350d7e7a385fe857f143c0d982bf09d20d7c215842f0fca1e24137853512da3fa4802435f83fe06cc4e142cf836625e20ffc1ff059e071445942cf866e136c0d9897903ff0cdc1678b8703fd0bbe0e2888883ff07148208337059e1c2429581ff21910b3e19b82cf06be06f40e28fcb15f62222167c1b3038a227c0d989c90ba60cdc86481b30d960b3c17745d386be0cdc17f838c86bf0cdc347835e89d7148c34644db86ce148c2608133015a30f21afc1c50366227c27581b3057e0b3c19b89c903661b94177c9c706be143c0d981770a3e25b48ab87cf0fba1b4436786070d061dbc8bc82ef200a1e4421288df07622fb45c1824b09b61b847cb913089d70afc300833685df14142eb9130859f0cdc1778f23071a330418b869b03661b2c864808b075a0b3c153914485df1b9434d833703660afc457808b1fd213248a284eb05de0d9c03d8fc509810bbe34d808b228a1b94167811701f203d45f8803d01560bba167c1b30d363fa480288af099a0b3a275c69b115e13347f491810e764014167c9b5138e27244c086b10a1e0d7c3e784eb0fba109436886070d390afe19b90d30d350aae2f0895a83ff1fb4285851f1f120afc167913106c60e3425f82ab02423f142e990ca813745642f585fd03ce1fb42f3809b06823df408c840b0b7e07fc02b821c8d3b2fb44d3465586760cd448145c3a1be1c3a281c5dd0bc225ba0e8c5dd0bc2278209ac13b026a0742249c6a309260fcc28181770fd60edc1dc809b0b850afe384850b22620b3c15f46458c2a19122aec6e71ee110b6216869c896718ec3c2449d86961eca249c1771d2905c67e5817086bb12943c7424d86ba09321ebc62316a90d4e1eb849c85230f5c460426786021812126c12d052106ae2498b4c834b0d4c12641938df6099c1a48747034a132c36085eb0356064c5b64433837a24f215fc3b10a3e0d3c3f69159096615744f981ab1f8a0afc32a42cf869e142c0bb87eb059e0d3c8bc81c10865191630c8644896712cc01347478692069436147038a5612be3f884ae8b87066c2e1466f811619ba167c619059e191604d864508e910ce0bb850b0fd61a8c20f85d7076e1d1a19bc1c7086504e605a865704920c5c099813908160cdc0da45bd836a130226ac0ab058d01ee29184d500f601fc05681b50341131634f866505ea0a1c08884c480f7148c26a807b036a02b438144338866460480844338a563fac219851f0b7a06f40d987f10fe626845388577157a02d432b8249061604cc09c840b00fa06343818505058e2a8c1938a4c8fe73fac0d98db7133916f62198feb0a5606f40d985bd0fe324fc6db852e88673fac364852b08661c4c0de81b3127a16f62e7899c8867147c364852b037a06cc49e899d016a195c12485bd06160c5c09981390aee102c19b818d058e16cc219872f060645523f7ca950dda2a6a381cf55062e1c0c03e4147866a051a3f5c6a918f91fa619f8da48fbf18dc79246898d1239023e4c9c30dda27223e2c57d056d1ef63de81bd12b91ef637481bd12bd080614d911681b7233c10080da8f731a8c28190ac8bcb1a942f247b59b52034468d47b382321b7a3d6cdc3043d138e02f803f008644a209ac13509c51e9610e91411f311e8e0d9897e83c3078410e47a18a3e130409981c88937126c223905a8f2f1ba457247878aa63a22317c7851e2a18bc78f47858c5618dc78b477d82f63e723bace1d048d1dbe2708bed00011bde54c86e91535188e3b786f90dee2c02084c62302111dbe55986f315711db655d86ed15651da63b485ec83cb))) (q (q (ReplayFast.packedGroup 6 0x1c9c0968452845f09ec11780c700221bc437481b3064a0c64027424d8ece0932192c6e50dee2bec4d84319864a309a117c01115d208bc0638011038e06cc18c83890bf6264a18cc0dd0022071c0d98319038a0fe419288cb148a04042368a6c87f306cc0e38011132625f423686b706c6261a18cc31913550406351912702010e2654b83258e12281218ccb87152108be0e38011045e2ba213dc01115d108be063827b045d0a763f1871d177d09ee0088a97009e0d9c7a8422f836600441178a59038a06cc008846d135e239453b8011014e2b9c12dc35d15b108be06e861115223f2c4d540c7838e013c00881bd0eda3f2c49a404f8bae00460e380110dca08bc02780c704f6096c61685ea84f7031c008852b04f61bb40de84ae84f7031c11781bd1275096e063822f0c460042063c04f00221b9457d825b009e004437280dd04f63c8c063427b809e08bc00881bd038a3f2c44686ed110d096e02780110dca2bec027822f002206f40e289590de63f2c445423f9f961842027c23f2192096c027901084b708bc00881b30d9908fe008822f03661f22117c0110dca08fc2dd825a81371244309861d0bda0dd40bc86a50ca6196c5208329045e2d6404d425b847e02fc80b419f825a1a1c5df40a78b6a067c05381c10b66066c186840b049e44ca11fc25b00221b9406e852b047e09ec3f6829d140a0714299915f11ae3ee40d0869515763fbc3618f12853b0374008823f0dca09ec3f6852b036614c48af84971f723e241b181430d2a13544dd427b802208fc86481bd170e24f211fc6e50a5615dc11f83671f121ef212dc25b00221b9413d85f322b206f4791893c84f70044372852b1e4615da12dc25b00221b942f991592191096e008823f83661b2a0f2c27311ed07664bb827912c100460e38010817b09ec4f5409b96ba101a008c1c5002202f40ec88d3013636dc05e41d9813614a406e852b018e076425381e5017e16c411d84b91f960b342168f0e83cb0764253850d01ba026c06381bd1f96222c43d8791085602fc44340bd836600444ce81b3013603741b48455094e02f486481e50a1a02fc4b686c70da102f606e809b017a013c06e809b08aa143425380bd036602fc23d823f04b6109421588df12fe27141ae89b30df213aa12dc4a70a1a06cc368423f89d225bc4b1843312d502f654580bf0179079637f838883b303747e588f0839f04b40958894818f14a41ba8c0d211e3e0c0bc86a506862f9439f825b1745004604d84e901ba06cc00881d9039e20ec25180c70c22225c466850d06ea14a47c1908f181a169409288d50ac6234421585dd0a6a1e743cf87930fa217d435786830cc2072405d8b4d0526079419240c78136073c0d9834501160634063899c83b300440d9809b01ba073c1a5823f0c2222d444b83750a5216940ec88d506ba233211fc09b01ba3fa48938db712f6265c4ca835d133d073e0de86c90e05004604d80dd06d200447a887cd067e0da40d981cf225608fc478850d094e0fe423d423fa2561e1414e41cf8f9a0cfc1b481b3037a1a9427481cf11e221f444388790a1a129c21581790a52423c6068535028a1e7c08287d10652362444586ff0a89073e3e681ce80231cec04d87cd067e0da40d984e901ba08fc895831911e21434253847b0a52076400887210a6911ee27484db0d5a2284219c42b216e362218cc09b225603747e5829d93763fa43f8423f837a222404d87cd01ba073e5458fcb017b06cc0de84e9047e243c489850d094e10ac85b83188137071c0e2809b017a234a0b8c36d01b502f604d80bd038a23f206dc1cf22bd02f604d829d038a037430884a7036610cc05e8171208102f635180dd0c2217f48af80bd06ce073a05ec3410a1e13a444e842b0a6a1e743ee8727085e22544488363044e036c3be80bc88a71a1c23d4433838a10cc8294011885623e445e835d002223aa219c3671ea20374308836706820fe647d88bf06ba004447642bf97520fe40258140853b3d7c04dc0dd013610cc2f382bf15562adc25386771fca28a414e826f13d90a768bf8aab0cae0c2c274842b0a6a1e7c3c6808b1fd20a740c68aa30986042c229429d8fa2449c7f48abd15462d0c21f829c8cef179c3d982bf9f960afa2f3c433013613a406e850f0cee1e8c3b787eb085619ec25385350f3a1f7421787270bcd19ee33d842b0a1e13a4295842f0fca1e24137853513ca3fa454e47eb950a2a9c393868708da04b43f18a470e3a20ec5df8a9e8edf143c274876f08561fac25381b30a6a260c600879c8fd706cc4cb47a38cee39e4808476f8366266a33bc433013606cc33b8fcb0edd1e161b3808b115e45142648c0d1f5e13023b7c50f09d203743b7842b0f46129c29a879d0fba1e123d1c0dd13751dbe54289b90e4e1a1c236812d0fc61e8c38e883b0bea26ca33bc601086519561b191270ced10ce864876f0866129c28690c9013613a47e581bd127610ac29a879d0fba1c9c3f545e79fca284a219c0dd21a606f449b43198caa2d0a11fc1bd0366242a0d0c6a302033df4080807f049e08fa04dc09b01ba179c21940ef83420c6407745e7816a39e432b82490616179a361d05d14dd179e07b83191796064408c83530e9d026e04d9010886710cc04dd0d301ba026a26ac9c903e2263c3438e5688ab06cc4dd409b8366) (ReplayFast.packedGroup 6 0x6ec48941a3896a09da0acc6710975013627f831b21da068c0ac804d203606422a8c55103923f722c8c4130dc515ce2c8908e8ac715d43bc45498d4e1aa404944398022255211bc439046a08dc6b044959f421254821454789fe2cda0f9c59d03e509de28b9146817b09dc05e8ab28a8b004430285611ddd14d60088faa8a671ed406c80e919bd14c60088ac88a5703ac78845298022176a13ec27d0a521bd43758b028a532acc3738aba84fb2c0458286ef157109de13e8277141514963028cce8a3f0044540450f8022281a286c011137d141e0088a6284b7004412d44e98022326a26fc5df0bba278a26dc011146913560088aec898b0044479432b80220caa212c01115fd071e0088afc838b004455741bd87d61a620d9c103024100462128011038e06f40d981c5127a26742a488d289871c5c3d7442589863f2c2128010898707148298011037a0bbc44444af9cca1f3a175c5a305d502a6054895086a30d4447e44ab807e0502253c4a71575040630f8101016e335a254cfcb11bd101e7f0829286d7020420342cb8d0e0b2a18ec6e7063907ce1b581f28633144418c44a788e21b0a251c6f31f91067e7f8819e826b0db409a449789562e9a114c341208d076e05881da809f013c5074081810208a2248c33509890a5e292875482e3008c0b842658bc609920ecc7710f1a0a5a03bc16503b101ce03b807285e70a1c1798cac88f73f9445943ef846a3822054c0a912bd0b2e165872681531a1c497408388ae0c1a036c22d01520fbc041806c88ab0f0c77d41598a4e35d20a7c159029d114e2e085c5012510960de81b3084a414a219c0b101560062211c6a50a4a108a216c61b083d10963b2891087db44fc2a343a980c6006218ec5df06720c721cbc0ab0839076e28f8abe82cb0594139826b12d505964cd826f12c9013e508804f02ca174c0088765036606f44804165809e0594008852b0a9a14ba0b2c04f1ff502e63608a58809f013c7e58396809f013c05c81da809f071c05c804f0dca2bec524404f8172059402743978172071c52441658172071c1778a4882b31a240b281591ba50bbe293831b1879076e0de81c510f9053e6848d25029e33e205cc0b91b6e076a05cc1c7037a076c7e580b90a9a24f20edc1c7037a3fac1b3801103b60bba1a8c687118d0d261d4839300010cc614383590e32365a15ec50905790a867da839707d90a5668f815f1bed075669a8ef1078a349a02cc059003106862168af08327026c3ca86d280ff064c7e5807f224e3f3a0cfcb710d09064e557807f224e064a084c08f0a0d026e288819e80ff01fc04d82950e1217c4198409b955e075403f82a1013604243c181930eee2bb436485cf0d2a325c57884b9186a129476e41098342075204dc07f0542075414a842515fe0d2424881090c2e026a150c1d500fe0a5437286fb03762bfc0d08955150201ec41d8af118962bb20d0c1bb052a06844aa41018c3e2e2a03fca0702020a5403f82a106632e1c7e742a18e122e1c2dc8f890a1644c43df87ed071a0d44085866105e22bfc5318331050e0a843b08a350d4208943948175137d04060808a8080ff2abc0c981d51efa01fc8af834f086604640cd80ad22ed10ce0ea915f1f8a09220eac433155d040614a81d5155e064c14a8101086706c44df442595fe29fc14acaf9084a3f2c7e78425052a1d9441d8026885f10bc0b581551a0510be69081531c790a5621282951f961d947e74295852a281a0fcc1f90ef50a567f38fe51f9e298c351842506863f9c1b2817722be10bc14a8329044610cc303834322d510ce198842521121b945458aff0d4226fc54081750fb60d843b9442f884a0d0c6d241f98fc61dac0fc4425884a2aba216c4a9159110ae29280b719090af628f808d02ee0fac15e84de884b2be413c8a06832706ec4aa41098df604240c9440781620062114c2292285038e07187050916150a1fcc70b22b90e2627e870b0a810c2e1d8824b037d01f627f851d0cae092405a8e79061601f40c8807f01fe06d45e590d486af30148ab4325867614442ae431d8c1226da13dc5230b79096e15987351d2d08fe0248420845f1c3479141ff85fe3f5a0e0cac31f7e193a0c1c347166e045c205825e81bb02d407a40db8eea0c743e240c78182070204dc5ed01361a5a008c18300221a6a027c183018e013c05c80110b4a1a32027c0110306013c0e381c51195013e06e8183018e184405c8011009e14a42d880da8307013c6db80b882e315cc0c140db95ce096c52c40bb8176248c0888942817704340878a54817309ec117801101ba143c05c80bb01b605c40e381bd152229b449a84a708da0c648af8a45087e046c5474171802202ec05c81c7037a06cc49a81711325036e37887ee817702e4008804f06ae0d9c06d40b98a1e08bc00880dd064a071c0de81b3038a02e45488993126a232c73c8a6d0e4e11b409686870fc6291438e883b177e2a3a05cc1c5002208bc192850f01ba07fc05c8357047e3f2c461872708da04b434387e3116e1c7441d8bbf11c102e60ff8fcb1fca0d9c2938c3d098202ec05c43579f961db20ffc1b3002208bc192850f01ba07fc34689ab06ae261c393846d025a1a1c3f1897d0e3a20ec5df89a886af26c44d6852b0caa259c1ab87cf0fba10bc4b9870f0f7d0c9637687968633)) (q (ReplayFast.packedGroup 6 0x5c01384410a0a04e401b804f07e613840bc807b01de014c2fc80c1033604d2029c7130aee1abc1818ed91d9e14c402983c11a4a157c77240d5899e005c01384410a0a00dc02783f30369013e291817909ca17942bb8000806f148c1d880d50eb206d2013c4cf002e1abc09c807b004e00dc2b285290ac2181418185bb0c361b9409d8dc50f160954027413b897e125c76d4037804e169426740278692133c0138139099e005c15986af00f615dc38985610c0a0dd418182bb027639bc01b84bf092e151201bc62908e20ef41d885c71e163cfc01b83090b1e1ba476382051d510d26267801700f605e428483490b8a172c35286a30fce15dc2b0852486930fac22087b90692108c2bb45c5899e005c03d84bf092e03bc15485458aee1c4c2b0914e809f013c33b44d7821e1872267c4cf1f8e04e2267c197027313147e581c5037604e421c437180fe1312124c1b90d2d01ee26b82490a8a135c7e581c500f603741b885c516fe133a1b8c4d71f96071403d80dd06e217160dd85da86e3135c05a80f509ae15147e581c500f602d426783710c3e460c04c454589ae3f2c0e2807b037609ac48c44d7898a13240cbc19703720aaa264c6d70989095675582551dd90dd62bb87130a890c961818c428487044405040ef9f060dd43d040dd9f963f9425382491f9614547f280dd1b6e03bc26b85e70ca6171432a83250be5036e1a2824701b6090a077c0ef049302040da824881df22bc264808b0bd239e405a80ee81bb023c06e451580fe071a176c51505d9174637a8ae682b738dc68d815b1da1173e2e8840c8b6b16c41e08d408b63075422a83cb077e34aa22ac3cf079a11522d5c6a504fa00020eac1d51de20f441e38ef289a71b540d8872e8997132c26943b387720ecc25d455d88c642c2243c48707a629ea295c5150ab90dae29581b103762442078c3450116063408b836b01e1151e2da81bb0352266a1acc54706b116662d88fa08afb1b94875827c8a8f06ec05440f181e20d1404088af031a0b1c021874e8a5726740d4893c8a4f160c2b344cd952e26bc0d68946892313347c64347899a43da0d2c1a50362270a198ca65022225320d2c8f71cf223dc2eb81a5150a256409682f711ee36dc7748377225e11c434a8a3915de2c0c505883b0d421a1c532830318ba0cc20d2c5d71cf20d1c2528a85034a14747748b0312b228e41ba84ff225e16946068a0b1602060c11284ef092229921a3c4a5087e25642eb8e79150a302c18c42ad868e0ab42a38f830112423a281c5d715661c2c58044a7894e17d413986a689cf1c3c78344d784e6133e0dd85ea894f09bc13c85e686b31b0c2538aaa85e714c4179827306b112760dd894086b33f2c54643298a86166429e42fb8c763c9a179cfcb1dd20d641798a21037609e4267891a85e70bec6db849d06521bbc7748e79049204945198a1d03760bcc48f883b1421133e89789ca893b0d64774832f14610d6617d83591dd206ec48f435986b236dc24e862922ba173c388449d9dd228ca1accdb705f60ca437784a5087e0c647748e7914390ca67748a3a85f73ba451342ef8c2601fc30b42c58dce0d72158c511053a4532155c50d002e10e214ac57d056105a66ad8d6b02d235fa13dc55318e5097e4e189c70bba26ba111c9150bbe25220f7c50312ce177c4d841dd8dc226b20a2c9170556251209bc12b025a2632097c07123420c8c188800b0bb204ba07fc32100360aba050c2f5050e19940ee40699f96131200bc68f002d013e34c8689064e013a00bcfcb00d2252c5ae801706820bbc29382c50142063200bc36706820e141b38d9f06820d9c0348017010a3f2c3088fe503de39c40448603008a44c407f85ed0dbe127427386ad0d520ca433d83590446129424883010c45005e12f801709923032034c3671b3e04c409b8f49026204dc33a81ef0c060e3c03491450dbe36540a2424f852a05ac0b08cf4828b12e40cf839105f615843028d4502be384a034c137071e0d04044825f099e3f1403482c6802f063412f8faf002d02861b38c3d0142130207fc08506ce09ec89885ab0992093c606814501fe457c310834102320d9c0cf84b91ea2099c2b0852a86530d9c1a0817709ae30f4260810501420ca4267913089af0d9c1a084c909ae1df4898406980d22d1a357c1c50d5e070c0d884c51cf21432376c07f0e2d06561a381948d8315e42bf864e8c5f0f5c38b86c10a8912ce259862f0c6618fc79a430d861a2f8a374cfbb0f81004600887c28dc700447e741a18022068203fc01100fd158600885608567004415946d18022262a366c0111d2d1b2e0088a828d8f00444fe46c1802232ea357c0110f051ab600888c48d53004445846a78022273234dc01112e91a660088a368d2f00444ab468d80222b7a21dc01108751a260088a188d0b0044539467b802223a233bc011145d196e0088ac48cab0044552465380222a4a311c011117518760088a5c8c2f00444534613802228222fdc01112d117d600889e68be7004449c45f1802224922f6c01111e917ae008891c8bcf004451245db8022254a2ebc01115f1174e00889c08b8b004455845c180222b322dec01111b116e62d883e68b6b24ec0d8890e8b6312dc74345a3835e267229dc1b1113d146e3888f2f0e1d0c6e28d85430a76150213bcab90362) (ReplayFast.packedGroup 6 0x302c393846d0fc61c7404d81dc83b313b40ec41dd917e046c47641cd83de07720adc20902b6006c0e685870b5e009416480f709890b2600d8587039a125428c865d07a614f2104c2c90412368c00d81cd092a1d1c00d81cd092a056c1648e87072210541e9853d0989082600d8209039a12540ad82c91d0e0e441e983e7082a14f21c8c4fb08120e421f3c41707bb192c25985d687231d1c26242c9803607341ee82c9040a006c2c381cd0b5e009424a83d307210f7600d81cd092a0f4c10285870b5e0094235839082b7006c0e6849507a608142c385af004a0f9c1ee815b084214ca0adc3dd0036073424a83d3040a161c2d7802502b603a4882442181120e4206cc0d919b90f7600d81cd092a0f4c2c385af004a0f721f3c01b039a161c2d7802517b10f760b7904487af33bc06c8cda821f1aec087437980ae00621a8c16102aa373a1a6c42702710be653282f915650d0e69c815f1c150bde3e380f6821325640dd8ab280ff01fc28c8109069a0bdc1a185f70d020e821a1c34d00fe042417b85190ace1a0485842f7a0ca149c1ce42d585ee13f416a43318c1a27ac3858a0c8597456416541d58c521b9436684c503aa0cc437283690d9a13147c480dd0dc50cc631486e50d9a131403f8331038d0cde6fc815f1a450c3e36083a086130d44478430791f623f437588d285eb1aac065411d87ce047409c42f3860e41920b8c65102e10b5635584c5019618a416a819704b63f1a16ad03509890b2e7c0812285070fac28c86250506106421080c30e4909ae2c286e5000209aa11cd16500fd04e611c8139151909ae715851909fe05dc1f58551009908e613588df002e08e2135c4a911b908e60dc894082731274298813911be3ba4516912f04d627da008c01109ae17c2004c997035224da003c20b000e08346c98008835b18fc79d4009835a0b640258f990416001c1068239023a2e4424782cb004e3e5c09f81cd0026002416a839d0736160c23785052152131404a8bd885ab43044188bd9098900260048c8719320f3459842cb8416083411c811d000e123c16c804b05963e5c0e682cf0496168458442cf873a239c1cd423985b2012c0d682391f310b2e02581ad05b209e67f28f98835b001c2d785ad0b52407a092c37901ba14ba087c58b113d001e00382d91c5e116a003c20d05b207a409282f1035a082c1f3810f000e09e432d86850b820b2c37284690d9a01fc2de4279800e043c16c8279059e10dc6e18666859f1474314832884f3083410583e7035a237a003c10f041a082c1f381ad0a62237c1798e2b125a001a087c2d9041a082c1f381ad03d20494298854305e2043a0d6c20d04160472087c6e5159e14c45638a750e020b2c56940b9835a1a6a03cc1af0daa01e400b80b90372253a05cc0170cca01ee0dc895c80f301e4372856122ba249c13c856100f206a436a83dd234e1cbc7e582f480f309e42b0807b1322249c16a807b04f229a452f84ef0ac2153c117801714b2276c15780b9124e1f6408780790e3d01ee03d856109a60b3c03e892680f722fc13c8561035e1b5403d822f1fca276c1368a1084f309e418788bf061206bc36a430f84f20c2436a8a6514d2297c2778561061e43f4897876514d60abc0488a590dce14ac4db8a110c0e42a411480b70d390c3e13c83090daa06a449342798ac20c3c27f872f04f2276c45781c3117d09e6397827914c90c3e16789268613005c7e5892705eb06e445f42cf83761cba161ca65160219945774261a11e01147c1424995121e2a065c1c706e2032c36b422d80623d640cd422780ba4352065c2270bae032c38485d3002e3f2c12485ec8197071c11385d700fe131406583431e8639cc2fd826d0d35032e03f85fd1e46032a113c515035e13120eac07f07ad01ae035845883a301b4604822706ca0b0a036c3371c6212dc19790a900da010c3dd90bb171501b6036822d016e3e3c167411d83aa16c422a85b51a5101b6036811d1e5e074400980b7059d0746197830900da04741b287d5061e1c3410782c31dd2050c11d8261049e316c04882f5150a074453b4261962a0174362801904c203d403387bb20510bee5819059150901b6036832f06123ba417d406d80da2c5400c42fb828604740bd9133088a0c84125411d823a119481241f7805e18ac17d411d9d3207dc27580990026083c08e41f786ca02bc0fb82608927246408681a912c50c3e1b2838b061e0e34161c0b7058642a222ec15302be3722220c15319e90ee609184591d850dd62ab8cc885670acc4ac434982460e42198c4a30bad0c2617f8365070a0c3c22e42f789fa01fa16ac1a90da90ace0d489c2855f0cd419c89da84ab197c1498140849713ec1f582d4836b06d40ee81a9028906d63068a0d0357178457341a78d4616aa0cdc5952219053e0af81531ba504ee67c814b1a11035647b80d511a504e60e188dc826b2994086833081df0c0415740d58dde23f2063c21d04420b6c29640c1928e06e4472407b83861cba010c0211d71014e125832c809f06ec444403791a60bdc4634027899e05e401380370f72124c1f9804f00a6069c8bd8645083d014e2678027006e0d3c063404f8d9a04e201bc4cf004e141422080170272032403d8037009e0fcc02983b90822103c0cd85f901aa06ac18185770e26017c0a74053899e)))) (q (q (q (ReplayFast.packedGroup 6 0x9c07886e502ce131431480cb0eca1a342798507066a147c04e81290c9e17640ec80f700ae13ac12184d483b3059c26287651b860764076805d1f160e6a0ecc1ed043904a601380f10dca059c26287650b8e109a04ec0f10dca18a415f80cb0d3e059c26280110c9a0764013850d0a3e05d436581290452141c14381a908723e243df8317071a136c10b821301ee0eb404e850f0e321d0c1ea842484531b9450040f1804e02fc078817f05d903c6013843902ce13143b2868d01e218a406584390452455c0b384c509aa3fa428740f1857e18a40658027087208a428f8167098a1d9419385070d1a455c078850e84530afc28f8439084a009c3e787dd0e82059c26282ab0fb604a41ea825709b61ac411442ed80221b8a15fc0110a1a0afc175c1a908710afe300802683df0044297406982ce0dc411d86c71dd5009e0e283c90023009c00882bf0d2a13a40b3837100d207bc2bb82eb097a068479942eb82ce089c26242bf82ce36dc262406980d2059e0dc8439079e1b5a074c1551a3503460b380d101d23632135c50b04d60324196853484d7005c385903483b713ec19686e507d614640ed81bf08760e9a026c4fb04d606fc026425b8ae63e0a126c34d027223da0e3c17b0031065e08982eb0b91044e2bc8f7481bb02e405f88fc8173037405c88f7067606a4262870d11ca13d40bf889f118e0d9c1178f0700e622fc086811302e63a9c39c824d11e1037626280b903fe23da05cc33b11ca13d42ee86e716861f3c3ee8197136e02e406e88e509ea0cec37385dd136e231c37384c5113e0d9c19788ed064e3d4445f40b98dce23c45e280b8832f06a430480b881bb460444f40b988f6227a053c0b90bcd004600884c5032e0afa008cfcb0022029c24b40118022175c06e84c504b611ac00885d701ba065c2624011862a0bb40e386ab2302004218ac73b057d0bb600b82bf9cf2132214ed13f16f20e6a0e3c495019213241b686b7038d07e61ef864e83b307641e480bf038900462b084b9033e00420eccdb7017e132208dc4a511d903f619e83011ea2077c18a80fd1fb5026e2628f2f023623b426284ed11ca0fe40ec84c5132223dc7978117002e13fc0df8611113e23ec095809b0a260d8437388c7057e1a0c14e86ce83b313144c888f7086a01bc797810b002e07e41a681d90fc21d0c44f84c5132223dc1a682ed02521cec46342ed898a0fe4276899111ee10d403783d5013a23ec37382ed0fb60fec45986071f2622aa276c4c521fa23f2245c24f1a3e02240a98e3a88e711cc08e43c38916376202ac01f00a904e61e1813915c5114e129849884e308d4790402b805600a471a41e584e2234c0f288b2868718ac1a142778bba09da1f8ce4d02a634da1c7c6fd0d7d0a4e129909d1c5908e64d781a9128d01b603690611076141426f406d80fa149427f88af00da18a427682390476418428c8f4b226214240bb8cc30a4603b4058838f081612ec08186010d2a0a4c0c5852707e2114a293c7a50965148e7e8807d20c213ac2914525a0c2074405b8523a06e12ea03ec07d155113b603e8765155101b6579850909fe01f45548af70e1a19ac1a0838b13760d8c0368a7c80fb01f4276451580ba3232284cdb721fa13b455445058df212ea004c009036206ec485450199aa0fdc69644fd99e60ce467644ed836226ea26fc4ff0305135e1ae8a48899f350c1ab8efc856b419415a44ad95720e464f585e3152d0ad615a84ad07220efc6a144ad9a5a0bd477e42b59a8e3cac1d28f0084470bf415a4145828a24642f0822284cb2ae426f826513d11106220815f02963402220c4411ba109962ef826515c512a61e9908b059e0eea253cf0f1dea403c72643d187a2351a0b2c165152d128e0b08163029638e224ec4a70bad125e7e384959cf21312235c52f1cf211aa247c1270c2111be3b2808b0d2511ae82884c48023181400881231c2511a627d80f701f201141d3851907d605ec73f41ad8c7606b222ad0e7200603e221dc0010ead10de2c98633075510c60758e0c88530a6470644278d820e7206cc0d919f9108628c8d75221240a2138c271144e09d45594409961a094458443ab88120eaa20ac5170a01102680983c487db015438d872287cf352478c83571e050f4669a83f719b10f3e00b9034879b239445585e311f5044e47d88e5111223b408988aa8797118c08e43c9836214321dec5891fc50e5e28c839680ab0ef402a43c7877a16da1e2c3bd08750eae1de83aa827310a409c43c3886204e21e0c3cd02710efe1e48138874b0f1c09c4391878a04e21abc3c302710ce61e0813886630efc09c431d874a04e217ac3d102710b961e78138829f0f2c09c413b829e04ea12dc01704b503be19e80ee859328fc1f640258a9200920cdc03103350a06321856281ff0c4c07f42098a920b920b2cae90dd62b9a03bc16500ee25c20fcc4ad027107560ea85d683df1c54389862905e906ae11a857104a60a043ae875b0f623d642a5406d80da026c308406d981645743b284ff115e43f415d86951e5e0ddc385870d047601b40f7811b041e07e401781ab066107e63438a0315ea19e418e8a32835718340d541ef9602282c571835715e501b611d82bb0d2a01b40fc8091005d01b6343905914062b6c57a8a6106720c9c2958aeb00da28ca04dc1af1e5e) (ReplayFast.packedGroup 6 0x2640638190836b0aac83284b308b20e741cd82cf08c6155c2a981b50a8e0784348802f05f60a2417f8a6507fe058411b84928323095c0e2851b20720642257c0b51bae419425982af056512a60b08cee894b381c0b08ed2893b06ec4ac449b9d1602b425543fd86da04c42f7414789e60ff43c087d7028e1aca035c2ab00d616ca24bc15f0296341224ac27309c511de23b86108853061c02480f6839b07340d882648403126c84b41c7840210a20decf9f013d056e139815b038e06f20adc1ad02fa3da2026c21f02b60882008c04d0021096e12d8010871f0e3c00844918952004203ec07d002101b6036801088f7137c00843bd877a0042204c4090021105620a801088431084008445f88be00421cbc397002111a6234801088df198c0084283850600420d1c1a3002111ae32c8010859f0b3c00843b987720042230d0290021092e125801083a30744008405380a6004215cc2b9002111662cc80108897454c008443b8c5a004200ac01500210d561aa8010887312440084435899600421a3c34700210ca61948010885715f400842ad855a004218dc31b002110962dc801088332fcc00840e381c60042185c30b002107fe0ff801087130e2400843fba1fa0042117c22f00210fe6442801084c7098c00843dd8c1600421eac66d00210f3e2c280108793456c00843ad8a7e00421b9c56700210dc620c801086c33e3c0084353a28e00420dfc1bf00210d367cd80108697148400843459322004219dd151002108ce119801081af035c008418983120042197d13d002100ce0198010865b2f9c008432ba25a004218ac79b00210c36797801085df389400842ed96120042175cfd700210b9e8b08010859b1fd400842c9a1fe0042163c43500210afe7538010857b44e400842b59eae0042157d12f00210aae7e98010852b38ac0084291865e0042147c65d00210a1e482801084f71a0400842738a2e004212bc537002109362588010848712dc008422b896a0042114c5190021089627c801084331c1c00842158e0200420f9c6fd002107be28e801083db1c3400841e78e1600420f0c7050021076e2a1801083b3150400841d58a7a00420e2c539002106ce27f8010835b13ec00841a1835a1f7c78e419f802216a427d91b10b9e024a0cbc3c11e550656812801081a7112c069418d80220fac0ed818c82cf004405381672049020e041913e831b004419784fb037e44fc20641758022023407c84610626063c81282bd02cf004427d851902ce3e3c07680cf0ce211520b3c0110a32010c1a981b70ce10096008851909f6059c8678f8f0b4e0a4402183bb036e00940ed90e682cf004428c8f79204a029c07680cf0ce219b209cc339077e34f2094cac1002104960b1815f1a85044e0a281b9059903c6180871081bf06e44ac40db89ca11640d940a7802200043728be6813b3f8c008408b865a0042040d15d002101a609c824d11c9009e39e801180d2009c008809d01bd01a617680690c0201a4008809d03aa059c1b884c50dda130c04086050ac212e40cf8f308103059c2628fe9014d01a600880a7013a059c262837100d20c0c3178fe903dd01a617680a702ce131404587651fd203e402e839a802301a400880a702ce13140ef8129011607ba034c1250102044c053834500d202740b384c506e203c4045866f03be0bf45c680db0eea1764163805703c2116c2b78069097e0ad2078c1ef0023004437180f102ce13141b890df013a139c18b80a7068a022c0c682a7075903c607880a6825304940538345013a059c1b88247061a0a543ba4125813a04a40538167098a023c04085d7024a0654164856f058d04a60b384c50eca0bb2040c0a702ce02042624113804e029c0b384c506e604a2053c113014e059c04e83710e1e009c334832a82530d941b8809d09cd044e0538167098a01a404e83710c4a10ac11d83dc814f143c04e85d704de136a034c02700d2083400880a706d22c1c37140a7804e01a410681d880d301a410a80a681bf079c19540a7814e0bb404e8167098a0dc41a5808b0ec61a4a053c069013a175c008816706e213140538579042e01742e481130ab6167413d812901be1b440a184bd0342394c3158e54825302740b383710e1e0e3401340df813a059c26280df18f21bb2053c069014e02740b384c50af2085c02e8196814f01a404e801102ce0dc426281290e1e1bb41b78579042e0174815811318f2029a094c12900d202740b384c50af2085c02e85c9022607ca094c129013a1272094c09d13320caa053c2e7051e12aa034c09d02ce13141b8806903da029c26d82ed0682084c237812902ce13143b2830105fe1a7c04e81d50022143428785070a3e0abc3468175044a12bc8ab4129813a175c0b3837105de09bc34c40a783da027424e806903da08640948439038a02742eb801104e6029a094c575042604a210cc167098a07bc0458213048d07b60b390a90989079e04e816706e21c3a0ecc16706e2027460a4129813a059c1b884c5121a08ac1d640698432059c26280692276059c262806922c6153404e837103de170c1c640698af602740b38371025201a41c6870f06d20e1419e81e680d304a404e816703aa131437686af00d104a601380f1813a059c1b890f11edd032e5d086d2813b03c437280271402004428682eb057e)) (q (ReplayFast.packedGroup 6 0xa6c00f8029005638dc1068e4a80ab0194121810b01f203dc03183d307be193c3258257038a08640f68605020614540309141060607ec16c825d048a00640bd841300aa036c26990aa80ab1814064845d005a007c2698154803f007c3e9901d00a905560af8de2829f057c0b58df08217065c07b80f90486042c0a78123011a171c28a864b082e10920a7ccb70432042c1218605024a43542694125866e058467b410b81ee03e4314806504860c0c2e38cb70576192c12b81c50432085420b860504c6042c2698d2f1a9204942c7856b05b20f1c68c91370f4d049624b8cf6821703dc115841701f2090c09180c5107201b404684130742036c1ba8b25162e11e45a04103884a01d689d818a80cb090c0aa81230366022c0aa819904861a2c09183e101f2102c081818501ee0abc0d9814f00ea095c08587110d4a1394092830306de1df42ea80b700c90496121815502460f8407c80f700ea095c345840b020606cc0cc814f02161c4435284e5082608ac06283f1024a10bc31982f88333090c09183e101ee032404081990b8e192a0ccc2570c52090c09181b300ea105c323841301b62cd46388cab0e560ed20aac3e101f206640aa814f07c201d407b824f0882018c1818f61008a006416b810703360714388825718f61644272419b84d209f46a9815f1c3d06660aa83e10456042c7e5830d01ee1104196846900c6050c152809882ab05540cbc1ed03f105561f080f7049e110418182d90b8e01843258417084a023c0c5414f87c203dc0a78441008a457c07c806300fe1a8c03a80190132041c125414f84860f8407c80f700fe0b3416a822b02460b2c0468475043208dc0a790d5016e01da092c0f9091603da085c2cd04861814115810b1f96049416186d5029e093c22083831b4a050a0a7c0f700ea071412b81231f8a01b41f8812b17de036c31984131cc104960af81531c363f14731410b81ee0b343028d4f024a0b0c16681e1038a095c02480f71a6e2cd406480750c7e18cc6a38d4d07b203c40858cf5029b104c06d41259a3e0124115824f02aa0314680410b82be05340858125049e042c0a78d371aa61904024820d1a2e166c01c83aa829f012411582431a6e2cd403a8257038a03dc220824f008a0b4c1068d17007210dc6a6841307861394888902f04aa067432b414d82be34b2024c049029e0d5c1d28f0f029a426c0af8e088093053c0a680491dea0f04267909b02be38020c0c34d20bd05be1288370829f053c0248d2d1a6e0cc42678b35029a01d40c0905e829f375c0a6c049029a34b469b83391a8d05360a682e506ae3c020a6cf15077e3bd2024c075029e01240cc814d035a08a41f5816f05da065c82f90ad04a208fa0b7c3eb045206b4338848302dd05360a7814d033332ac2bc8380829b08a4024814f029a01d41cd8dd7044a3c5427283c108ae3caa0a6cfa10092053c208840f029a1eec1cd8dd71e2a0f04795846321163a846de8f351d7a3cdc70a819b1eb6027a0a6c049029e0edc0cc900f049a422c7df8e15029a396a0cccdd7032f065c78a4049829e351c2bc839d0af22cd403a83eb04960e7c22b8415009210220a7c1ab0332350c0a78d3683330664244821121161102108c19908fa2cd403a824a83332cd403a81990f76345c59a80751f42422c1cd8d0f19ea0894231845704521f1c6a784e519ca027c2078745045a35320d5c2e50422091c3dd81ab1f42422c1cd822508c6115c704814d05ca0bd41d1807519163adc0028f21094e1f1c04f85a71b6a1d1478f8f5904b106ae03a81aa848f0b9424483f084230b9417a8f0e8357322c0ccc16f0303115c125416f84960e7c2ab85530cfa1132059c15502de05ac6e68ce707c202ca09cc0e111c902ce0b5815519ce04e46e480b31b9504e60b781551b9a05ac0c88ce681670ce43e58350810706e4497403f89fa33ba012c03f083e009477f83391e25009604180b3004a0e6a059c03f08ca02cc126844f010641c40a5816102720ce47848e451d9a3fd4105821109363ac474680fb053e008c04f87450e963d6439b8fc1022a36bc0c080ed1ae504e68388ed71e52393c10582111fea3aec002849b053e008c04f80fb0e8a1d2c7ac87371f8204546dc818101da35f2059ce050672383a04bc22502ee1cc473e90c1012d020e01f81391a620b9477c403f9e0a00fc6a583571e3500fe65a8cb3083e3cb401f9065227e020c020c257069900fe7828f1b007e3974059805f1ef201046e08ec10b36066471640b3807e397478d802f083e3cb4064863b01663864232908b20860fd475281551dc6082c76081ab1b8203b414e8753093e4372059c03f0296397201fc41f1e5a3c6c8388f3d005e00fc7fa863b0166091c70c40b388ca02cc8454247819200bc08581611dc6082c1088ec11d4a08d4011809f09321d24129875f1b820a1407681bb0556091c48c441f894209da1ffc3bf067233ba191c17b088a4302188c445049509de04e8225035a0e6a122c1ef043a088421e8f988407080c74f41cd839a0abc26682770a8d01f60bb83110646028c12290bc801301f40044289a11603e407b806300fe457c04c423788ce08ac302812315ba1aac16a91590d7205fc3db80c900da069428140c7818e03dc20f81918086136424840c7815602dc05a84af2116375c22c81b501da) (ReplayFast.packedGroup 6 0xc3cc40b580463fdc04f8270804318a43a28f9f1eb21ea46ed802080cf00240b9827700ae06dc2328457008203243148e07016a321c6d982f31e2a03d413f8fa1094a0294105802308a63ad2004c277067202d40048067031603d2033c17304ee081c052846308ca082c1758057036e115c112844f0082193c32586e5043216a400080f50406139413f806706f203ec1b5817f055e033c6fa8e1501a30dec25640cf82c2008c76f8ee10fa60a7c174400982e609dc2328463089e01041d18629085a35d42309065073a3e8421383f306ea086c05281ed004a03d409b8303057639e419c80c900120c742cb80cf1bb60a4c3a88d8f037a36fa067cebf02e237aa05ac0b502e60d340f680a704ee0104067805701da01ac1b540cda0ca1f2c209864a819705cc83287cb073a3e843258553082603d4033810106f204dc87c8324818b014c10a831a81830d340b940bf83da0bba05dc61106120c140e78e6c80e305ec03883a7025d01962a483950001018e04581b300c6019419f809880cb022c0d980630132022c11281db07160c5c0c586da807302ec57181650dca00e41c6821703fa0314195823a807300e4372834d073500e605d8ae302ca1b9401c88e503b60d340fe822b06560ad411d833d00c900e605d8ae3017e03943728641007218c469b82811a7102fe05d8ae301ca190431e8d348177059406681ab0c0e1b9432780c1038202fc57480d903d2034411082f105fe370c53b8e7101ee032c47280bb0c21036610e821f0b020c047e18401045e0b1c11c40d1884a160410290551f0e3f0a066c1c10dca0f7c0ed40bb819a03240d2822b057e15641608ddf19c603441eb8151017603644cc813e8183059406081c10dca0f241ed843908c103060e080bf02ca1b9406083c9069a03b411583e5058e06ac3038ad915d22b6c11c819303de252c1fe8a7681830704372823302ca1b94060838d06020d1409140c182ca0c3406041c18dca084415f81c084231b940b484bb03b505a6372834c817f02fc0b2c16502d208440298dd6842305940b486e5175507f657486e715cd05a657185d1152d03460688ce2823f368419740b3a14205ba04ac275123d01b6036861080e708a41c681e103ce09ec0ea81b3031a01cc04a855916ba02ca039c38d03ce3d9c039838506ca0d9c0a18f4f023e02ce05984a301d637c2039c2eb067e0cf409180730476044c0b441f99fea3de481f41e3890205020cec39b049a12520b9c4bb04ed02c60588460815b0b9426380e70f561cb41e282e4803b05cc0c5801d015a050c84d83df0976118c111418b9b46090c8614173845609340b940ad803a3c340a1401d82f207bc07b8063008a02240568b6908f6007408390c101321574816401d86260072025c1430036062c02082fd043e012c0fe82e302820a3422c83230541062e04680f881ff0f4c25d408d82e608ac02a818b07420a3c04684031fb206740a182fd01fe11a20cec1ef1cf20a2c07b819d063e0c4c00d801d803a0ada0c5c55303c62cfc10e82fd009609e40a1408f8316023c74341f184860272029c2bd042a186c339805283a307c430789ba838f193436085a70a92092c1ce41ab83da193209cc3e702720efc19c8d3a827334bc1728ef681c304e419c82e501c214044724139809206ac1e8813919b106ae073835711ca0fdc6b7416f82de0cba0d2c1b303da112a0d0c1a106ae0b9463641a196620ce459241038d16017a059c1610165031608180c48337071c76a40c58c7203120cccf7906c1065e0d781b91f9a1ad4484418d817223f20c2c1b3014e0e6c0c682aa807f00fc0c28dff06ae381a0c6c403073e028c2ab84f6831308a420d4185807e0ffc1728dfc82e70e7c2ab902f073603dc05380450146092a05cc889017223ea0aac22502ee39f43988c4709c9038619c80e119a90536219817b062104de41d902d013104d62aa855303c20744313412588ae090c053822503220bda085c215175504260d981d8820719040d040c58c7a3c5203ac18d0975019625d805587c200a201cc63b0c7234fa00fc01f000900ae0af8e06805303dc07c805500ca08ac12180290072048c0c280c502ee06cc157808d0056042c11b8373058500ae31d8b290c7218ac69f802b1a7100e6121806500aa00a403a80f7021218ec002834319de040c09b8023082e08343e98d271a2a1d142cd80390e35042611582430192018409a8cef19d215c411a83d307be33b46798b210f561d7c24e828480eb04240928137029a01d4571414d87ea3a1a09bc6370c7634d2092c21322c601fc3028125058618ec081c4a91a3500a61ef81030051042609182af0315040e1e981028057095c0a64029805603dc07c805500ca08ac0648109018a042c31d8637000a007c014802d1c960f64721410b8486048c04682af045601b40bf818500ca03240d2823706e609946d2818907f604dc17d86951cd9042607c806f00aa0194115824302be0424532806102160b3403f895915de0be42788333141605cc11a82a28217090c064860502aa007c01683d31c050186064817f00da0c348af82af031e0694132402b81ee03e402a80650456090c015815f00c2042607b80c90c7600141a1801f082e00b46fe406185860b348af81088057198409180c5055e023423a80910586032431d8637000a))) (q (q (ReplayFast.packedGroup 6 0x1541ef8009003a001c0ba807100521a8c166824b2102110431d854680531c44078873b0f59008e1f08002803f2d8404c4009844e000a003c0030012001c02e811c800f002400380030046055c00f8003000e017467e401f8012001c001801f00ba34ca011c3e31a65007e0b18007004203dc07c808919dd002601180070052008467e802d0012346c0018243003e052c67782fd007d007e01180070052008467e802d0012346c59480030486007c12b81c501f2052c67782fd00aa048c06d840508e615d415785cd0c9217fa016c2f101d1002668d8003048608ac67e814b19de002434a8d3d08f201b4091830106b1002667e814b19de03dc001805305ce423c86b8d3b001243ec05782af00da0fec095807680130b9c07c80f7001207842358062805300a4015c3df000500a6001824300ba00ac07c401f800605f40bd8059164d001e011800300a200c4003824301f2007c014802b83160232014c20d0426014407c80f70112012c2cd802d0006032487083ec803f001c00183df02a6001c0af8dcb00a203e40188023005a000c064847300523934153801e800f054c003816d1c91001e0188051023a008c003857900060a3c14381bf0285001e00382bb05ba00ac10990e0805703240158eb303963aea015c02d00060324015404b82be37a201fc0810245007600182431b4600a4115804b003900c60b581531c6e014407b80f90112053a015cfb11bb5008e0108d2701ee03e40a9815f1c8602246fe402180ba000a004c4d308f60daa001c003001200fc13b8075211602cc1cd82cf073a154c1ba8025032204948078bae8007000c01f827700ea422c059839b20ca0b3c1ce834d0966154c2aa81350c4e3f94015400980ea3e8405980090442000c01f827721160e6c14482cf069a1c4417f82fa8013000c01f827700ea422c05980b501620b3c1cd80570dca07141ce82fb08ae06dc0008e7909ca008409a8389061a1fa486281b4800700fc03a8fa104ee027c84580b3016a18a403080b1059e0e6c83281910dca07141ce8003089e115c000855306ea015c01281b709ca033405280090416080c03e40098062008c06480091e0236ac2298eac801303242c681711dee3abc0048dac806303246c58dfd1bfe379c018858d052501f60308277016201d484582cf03da0644001821920ca0dac0bf82af00fa38040688dee80fb018413b80b100ea422c167809f0736115c0f681c50dca000405a8057036e1394065849b01f63e8406680a5073a15a422780030322419403e8161046a3b2203ec0231fee1d2c39b8115053e0a64765406180ea3e8405980b504ee018437281c520ca00041cd80f901ee192c1ce8457082601f4272406180ea109a01fc0b302161a94067827700ea422c05980b5018e024401f8225049a115c024817700c2139407b84130965033e03a9064807f01d47d08277013e422c05980c7049a0244110803f205a0cac1818e790055024613b80c7049a02c40f08db7005500fe13b80c7049a01d404f838f1f42422c059821d044201243dd8145007e0434048830105fa092401540c7873601d60538074816b09dc1398dd480eb09dc03a824d02ce053407b407580ea09da059c0b30302191c13b8dd720be09342148370816702cc6eb40b183b60f840608273057e00cc1cd409f88c60e6204bce51065e076c04b809f1a120b946eb8e5e813f025c0c88e4706721f2c72f409787c20f7c72f83d31c8e39441218d0901ce0cbc22c83a11c6615fc39586351ccd019e1e78017049a019c037c2a90e21019e126827304c2423c156818502660482020c27304560bba015c4bb02d200861b5802109760d340208225034e119422b8177055e063c41d915f1cfa139428d806f07d2031c31281cd00ee06c455c8147152d008625d81a708ca115c0878229002739f40bb90c102a900367f281e4801300c41494005800a004c010800900be0e8c1cd8f7908c213840069019044a08a404e8465012d008600280130f96002483282290c9e07b436e810e8027001400483a3033100161d1800502de375c002c0090746047425d845708ca089400281a106720d5c597824b0452139483281550c9603842098420800b0e8c08e84bb08ca004c1d1811d0976115c1df858f16522c9c002824b1f41001608e84bb08c604e42b68465007e18a40029193013d004e0158d34801305cc13b80030012115c020802100ce0d6c0588339164e004c00240b186b62cbc0098d0c80cf00841d18009000605cc13b8465007e0f2c09c844f03ae088410e8067067202c416d81711a9502c613b80b10c9a193c6e1818b01e502c60b981ed042a0c0c34a883b06b2352a033c3a30012000c0b9827708ca00fc1e58139013e3e7c3d480210c5234d42c781ea804300240b9827708ca0d5c1df802a80273e8486080f8801315e41ce817304ee15e42df854900820e8c004827f080602c4038400981f2000e0b982770082015c22b81b7000615e42df87cb0a920dfa001c17304ee015c0db84570082000c05382f28007059c0b9822504ee010402b81b708ae193c372800109ca08540f680670b1e0024232846301920e8c314839d1f42032c066856906ea029424d80f5004a004c09b80030416066c0109193016900866f8837b1491000e32781ed0b1e086c18182bb004202d41f78de91b1a) (ReplayFast.packedGroup 6 0x2ab420b8018804708a41f5841d08fa0ecc0114029804e1b240ca80210016068c000802504520fac0d6875702ee19d40618fdc804f001400182290d9223dc37380d5071223ea012c0032319002e00183090015008e0d6815a803f001420c401d835a108a002c00304520074002833b004a184400f82eb03da07fc18081d9018232dc0dc81b3044a17644988921024e24aa00fc2290006009419d86110046001401481b303b21b9455c801f004e00ac13d906503f20124537846f072100ae537843b09ae2a8200fc0230052007c00e40298cfe0072012c02503fe4604013c01d0046168a012c023000a00940d28a6e804b007400280828047070c00e40138452000c22b8465002500760018005003a231a010c00311a5007600181ff11a6000c29d800303fe234c00e8003009d00760018021067607fc8c080c5060e184400e829508761284476878f117d0086114800306760db474f84c1026230340bc831504f6029c0dd888908de07e40358087079a002200ec003067623ea002c229000a07b40ec82eb06760894133832d09a206cc18084390772007403c81b9129e249c0888430803b08a4001800503da07640d681b3067623ec06e8888800b000c11482bb0676007401b88d3004218440628309025a0c1c47e82b1037623b4444800506290086001801d11a60a440108889036606fc0d8889f00220e6a010c0030376234a00ec67f0452070c00e8abb06762ae415d81b303b21b940108a49045220ec0d981d903aa06bc4ce8fe5144e09b44f58731004e021406b831706fa137408b8733076608c45e5864908e50086001846d064e18441488aa0803f06bc008899c800b000c0628695048620ec00283031d9a38fc8528ff50099007600182c9042a014c0d981db06361da4087401580f606e44a78003002a06e400e8039231a25648c085dd091d0076001801506ba18448c09022802b005404184ef02220cd40cb80a0802b000c2778111066a0d9c0dc892f01420c9c08986e51981003e0078015003a007c591833920be2cba00fc01d0496417c0d0401d87d608a420e81ad045601046c9815d1d3a1b942cf804500ca056a00ac015032a00661f58229083a011c115904320be087200ac449088e005411583eb045210741d483d4802b0dc41f58229083a06b408e859d0af20ea40498f470819003e0ca8b29164e092c00783eb035a121425d83d3020e0fac114841d008a07240f1400f800633f400a800f1a7a006469384790c21006667e8015001e34f407f800308ee34ca007c19516522c9c12580150032459c00784868033047c1b8401596522c9c12583eb035a08a42388757002a123423f8be9083a349c08e82ed0af2080402d82bb025200ec1d481fb1a2900565948b2707d606b400a84830329005669e8b29164e092c223822907d606b43ab8cfd17d2107469383af0efe449401a8d15008e0ea4873819e8017074400181430d2a393c00a88f100160064683801d00060e4c08d8e5707be397431f80ac803b08a45fc8bf7083e056472b401980061a540a18015001608a47278019219e0d840c385a7008639741dd863f07b602fc47b401980061a540a18bf917ee0054005824b035a23c400c90e72042395c7bc839302350066001803d0452050c34a805f155a0e2413d820f0006181405d400b8006050c34a8bf71c9e002c72e863f11ee07b40d5861905c21b04049830f0466110c0e38024802b03ac727400b80061a540a18e4f003201a400a800b042e0f9403940198b8e07b421340158006050c34a88f7002a025c0f386330c7639ac140802e802b000c32088f68017039c6834009a0ca0122003c22b00cd000e003801d000608a413d86f91d0e42c41d08579014615fc325800903aa0f8402a80f701f211ec055841300320264587910f20590026003801d000608a413d83a10d8207142bc857f0c96017481b84170e99001e00e800b000e0b9c00a801f001202c407b80f900c60daa00fc00b000e00240f082e7002a0daa005c00304560d541d8830b077a117c21a83471d3a0e5c05b813d20fd001e00e8229000e02c408480f701f202ac031842b00160264001822904f60074058810901f203dc055801f016e022c268832d0872076c37c800900420ee402a813b048208f416f814280432ccc0ef82fd0f4a116c0c4401f843a007c047400b800e00ac0ed4007804203dc05b80ab01f2001c388807f04520ca400e80030df2002c23d809880171c4403f86a30452000c02a85d90d7a100411e800b004615d41ec835e8047088410e82d10605001e00e80030df200240f3800702860504082836302f6008c11d87871aa20cfc5b3857f0125008e0f38003045209ec004800702861cec00a805500420bfc1a44007800601740f380150dca000c114827b01f2008c6d18003045209ec004802d0e761a540148006805b000c114827b024601541c34029815206a44da89bb1392312c4c7400781ee07dc01784170c76001a011c1e70046005600e80030df208a40d982af002a060c11d805480470024159401d800608a41a983d30452000c1a986f9035a09ec22a83a707d601c40c48395003a186430a81d30412101a00ec0030df201c41148353035a09ec22a83a707d606241ca801d035a034c211401d8452000c1a981ad04f6115401986f9004603dc1f581890316)) (q (ReplayFast.packedGroup 4 0x79c0c681b3037e09ec014401b8452000c000800d003a006c1d68026803708a400683890452000c005834b045600a2005c229001a0e240028003001a0074364800111ca23dc00d802311e21444015844f031a23ec00b830d068204642ee889f001607746c4833520ca1f3c29580490fba22cc25581f48057000c011802991e200140018001001a007436488f7031a23ec476809b058a22fa013c3f90171008e00180050002419447288f70046177447d4023800600040ce8048803b000c47e8005000600340f083fb15160da400088e511ee23ec2ee918d211e038c18d88f1046623b40938f07117d003600188d3003a0014001837700190076001853a800f00140034019800612ec1f581ad003a120c7ee844705060a5c7bc8019155900861148005035a01bc0ec40018042000c29d80008043000c008804f0003000c00088d300061fa445582ff06c60084583918c8043001400188f71fca09bc459400180020084001846b11f9006e0028003003623da000c005000623dc01180210572000400dc6e711f500061148003129639c4022801706ce1b240d683eb032a009c190801b000206fc13d869506123ebc5e880ef0291009e1148179090a0c7a011c0030052234c01386c90016068c00080030452068c1f581950522008c7bc83d508a2) (q (ReplayFast.packedGroup 3 0x2562001c00303e2000c05380130139000e11481d50016001c0df800d00060b1c0044003800e000c004cf650001000e002800104d60c340018009035e097a001c003000a040c07e8c88801b00040df80a702ee0fac008819509063f7400c802101ca0b1c7bd800e80170034000800b136a005c0e18aa0801b000404e808b00161284036800d003600740f981c31575007600280010e221b64002800104b602f200dc06d013a1284005800d087e1b2418c801f069e006c1ee8a6f0386000200dc6d900010036000843f04d6005c1fd89c713920d7418c89810e76263a005c1af000308a40018001003a1b24006800b0036) (ReplayFast.packedGroup 2 0x280030dca0cbc04582d50366001c012800906ce00047838926800b05a40014001800a0054000400983720002001c001000606cc0048fe5204500260008009000606cc0dc80948013000400280030366037a003c67f0001000e0028001000600947f281b9012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29561 : (runProg 6 (evenMask 217) (s29561,get4 s29561 0) p29561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h66 h76 h80 h84 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s29561 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4138,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,(R (R Z5478 u60 60) u124 124),Z979,Z979⟩,⟨(R u98 Z1956 98),Z6358,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2784,Z7260,Z2784,Z2784⟩⟩,⟨⟨Z276,Z4759,Z276,Z276⟩,⟨(R u24 (R Z1224 u20 20) 24),(R (R Z5699 u60 60) u124 124),(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2219,(R Z6602 u104 104),Z2219,Z2219⟩,⟨(R Z2998 u124 124),Z7516,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z5059,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1450 84),(R (R Z5869 u60 60) u124 124),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2360 109),Z6774,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3298,Z7782,Z3298,Z3298⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z5244 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1639,Z6108,Z1639,Z1639⟩,⟨(R u113 Z2555 113),Z7024,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4250,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5535,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6394,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2827 103),Z7287,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z322 u39 39),Z4782,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1330,(R (R Z5735 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2242,Z6640,Z2242,Z2242⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7552,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z5115,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨(R u93 Z1495 93),Z5986,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),Z6835,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3343,(R Z7809 u104 104),Z3343,Z3343⟩⟩,⟨⟨(R Z772 u80 80),Z5267,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),Z6154,(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,⟨(R u113 Z2604 113),Z7089,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4402,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,Z5594,Z1141,Z1141⟩,⟨(R u109 Z2110 109),Z6440,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u24 Z2860 24),Z7352,(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩,⟨⟨(R u103 Z344 103),Z4839,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1369,Z5759,Z1369,Z1369⟩,⟨(R u45 Z2299 45),Z6682,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3206,Z7621,Z3206,Z3206⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5154 u60 60) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1529 93),Z6024,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6863,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3460,Z7844,Z3460,Z3460⟩⟩,⟨⟨(R u16 Z792 16),Z5305,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1824,(R Z6204 u104 104),Z1824,Z1824⟩,⟨(R u84 Z2664 84),Z7161,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3849⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4550,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1195 u88 88),(R (R Z5640 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2175,Z6532,Z2175,Z2175⟩,⟨Z2946,Z7388,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z368 16),Z4869,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1403,Z5809,Z1403,Z1403⟩,⟨(R u109 Z2325 109),(R Z6740 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3261,Z7720,Z3261,Z3261⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),Z5208,(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u29 Z1569 29),(R Z6070 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2515 113),Z6948,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3563⟩,⟨⟨(R u84 Z922 84),Z5452,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u98 Z1859 98),Z6260,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2750,Z7210,Z2750,Z2750⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4170,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1019 84),Z5501,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u98 Z1968 98),(R Z6370 u104 104),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2796,(R Z7267 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z283,(R (R Z4765 u60 60) u124 124),Z283,Z283⟩,⟨(R u93 Z1281 93),(R (R Z5705 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2224,(R Z6610 u104 104),Z2224,Z2224⟩,⟨(R Z3023 u60 60),Z7533,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z455,Z5064,Z455,Z455⟩,⟨(R u29 Z1483 29),Z5954,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2364 109),Z6778,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3305,Z7794,Z3305,Z3305⟩⟩,⟨⟨Z716,Z5251,Z716,Z716⟩,⟨(R Z1655 u80 80),Z6120,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2575,Z7039,Z2575,Z2575⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4329,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1076 93),Z5541,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2043,Z6414,Z2043,Z2043⟩,⟨Z2840,Z7311,Z2840,Z2840⟩⟩,⟨⟨Z329,Z4809,Z329,Z329⟩,⟨Z1348,(R (R Z5740 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u12 Z2251 12),Z6654,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7565,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z518 12),Z5127,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1499 93),(R Z6000 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2424 109),Z6849,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3357,(R Z7815 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u12 Z778 12) 16),Z5278,(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨(R Z1787 u39 39),Z6164,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2614 113),(R Z7120 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4434,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),(R (R Z5605 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2122 109),Z6448,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2877,(R Z7370 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z353,Z4849,Z353,Z353⟩,⟨Z1383,(R (R Z5780 u60 60) u124 124),Z1383,Z1383⟩,⟨(R u109 Z2313 109),Z6696,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,Z7700,Z3211,Z3211⟩⟩,⟨⟨Z564,Z5163,Z564,Z564⟩,⟨(R u93 Z1533 93),Z6034,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),Z6871,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3491⟩,⟨⟨(R u16 Z797 16),(R (R Z5311 u60 60) u124 124),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1828,Z6214,Z1828,Z1828⟩,⟨(R Z2675 u124 124),Z7179,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4698 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1199 u88 88),(R (R Z5650 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u98 Z2179 98),Z6576,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R Z2970 u60 60),Z7392,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u24 Z372 24),Z4884,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1409,(R (R Z5815 u60 60) u124 124),Z1409,Z1409⟩,⟨(R u45 Z2331 45),Z6750,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3267,Z7725,Z3267,Z3267⟩⟩,⟨⟨(R u12 Z581 12),Z5217,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1583 93),Z6078,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z6968,Z2522,Z2522⟩,Z3574⟩,⟨⟨Z936,Z5460,Z936,Z936⟩,⟨Z1871,Z6270,Z1871,Z1871⟩,⟨Z2763,(R Z7219 u104 104),Z2763,Z2763⟩,Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4186,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1029 84),(R (R Z5518 u60 60) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 Z2016 103),Z6378,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2812 u39 39),Z7273,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z293,Z4770,Z293,Z293⟩,⟨(R u93 Z1293 93),Z5719,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2233,(R Z6620 u104 104),Z2233,Z2233⟩,⟨(R Z3046 u124 124),(R Z7540 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z5070 u60 60) u124 124),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1487 93),Z5962,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z6803,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3312 u124 124),(R Z7800 u104 104),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R Z720 u80 80),Z5258,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6138 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z7050,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4342,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,(R (R Z5569 u60 60) u124 124),Z1095,Z1095⟩,⟨Z2049,Z6422,Z2049,Z2049⟩,⟨(R u24 Z2849 24),Z7316,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩,⟨⟨(R u103 Z333 103),Z4821,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1355,Z5746,Z1355,Z1355⟩,⟨Z2269,Z6662,Z2269,Z2269⟩,⟨Z3181,Z7603,Z3181,Z3181⟩⟩,⟨⟨Z550,Z5136,Z550,Z550⟩,⟨(R u29 Z1505 29),Z6008,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2454 16),Z6854,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3382,Z7831,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),Z5283,(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u103 Z1796 103),Z6172,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2626,(R Z7145 u104 104),Z2626,Z2626⟩,Z3811⟩⟩,⟨⟨⟨Z141,(R (R Z4458 u60 60) u124 124),Z141,Z141⟩,⟨(R u24 Z1152 24),(R (R Z5614 u60 60) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2152,Z6508,Z2152,Z2152⟩,⟨(R u49 Z2895 49),(R Z7376 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u24 Z359 24),Z4855,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1388,(R (R Z5786 u60 60) u124 124),Z1388,Z1388⟩,⟨(R u109 Z2317 109),Z6712,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3235,(R Z7705 u104 104),Z3235,Z3235⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z5180 u60 60) u124 124),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1553,Z6046,Z1553,Z1553⟩,⟨(R u49 Z2505 49),Z6876,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5428 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1838,Z6228,Z1838,Z1838⟩,⟨(R u113 Z2719 113),Z7183,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3874⟩⟩,⟨⟨⟨Z255,Z4714,Z255,Z255⟩,⟨(R u24 Z1209 24),Z5662,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2189,Z6584,Z2189,Z2189⟩,⟨Z2989,Z7490,Z2989,Z2989⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4891 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1413,(R (R Z5854 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u45 Z2336 45),Z6757,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3274,(R Z7769 u104 104),Z3274,Z3274⟩⟩,⟨⟨(R u12 Z585 12),Z5224,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1593 93),Z6086,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),Z7006,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3593⟩,⟨⟨(R Z959 u20 20),Z5467,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6278,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2774,(R Z7240 u104 104),Z2774,Z2774⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4210,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5527,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R u103 Z2023 103),Z6386,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2819 103),Z7281,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z298 u66 66),Z4774,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1321,Z5723,Z1321,Z1321⟩,⟨Z2238,Z6632,Z2238,Z2238⟩,⟨(R Z3050 u124 124),(R Z7544 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z492,(R (R Z5099 u60 60) u124 124),Z492,Z492⟩,⟨(R u93 Z1491 93),Z5974,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6815,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3317,(R Z7805 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u16 Z729 16),Z5263,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6146,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u49 Z2590 49),Z7084,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4362,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,(R (R Z5581 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z2054 u39 39),Z6430,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u24 Z2855 24),Z7346,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z340,Z4831,Z340,Z340⟩,⟨Z1359,(R (R Z5750 u60 60) u124 124),Z1359,Z1359⟩,⟨(R (R Z2291 u76 76) u124 124),Z6672,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3197,(R Z7609 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z556,Z5143,Z556,Z556⟩,⟨(R u29 Z1509 29),Z6016,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2473,(R Z6859 u104 104),Z2473,Z2473⟩,⟨Z3451,Z7835,Z3451,Z3451⟩⟩,⟨⟨(R u16 (R u12 Z788 12) 16),Z5299,(R u16 (R u12 Z788 12) 16),(R u16 (R u12 Z788 12) 16)⟩,⟨(R u103 Z1809 103),Z6184,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7150 u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3825⟩⟩,⟨⟨⟨Z174,Z4534,Z174,Z174⟩,⟨Z1167,(R (R Z5622 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2166,Z6520,Z2166,Z2166⟩,⟨(R u113 Z2933 113),Z7382,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u24 Z363 24),Z4863,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1394,(R (R Z5799 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u109 Z2321 109),Z6725,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3246,(R Z7711 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z5187 u60 60) u124 124),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1564 29),Z6058,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R Z6909 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3506⟩,⟨⟨(R Z905 u20 20),Z5439,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1852,Z6242,Z1852,Z1852⟩,⟨Z2734,Z7206,Z2734,Z2734⟩,Z3878⟩⟩,⟨⟨⟨Z267,Z4751,Z267,Z267⟩,⟨(R u24 Z1216 24),Z5693,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2209,Z6594,Z2209,Z2209⟩,⟨(R Z2994 u124 124),Z7495,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4899,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u12 Z1425 12),(R (R Z5863 u60 60) u124 124),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2356 109),Z6763,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3284,(R Z7774 u104 104),Z3284,Z3284⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5232 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u24 Z1617 24),Z6094,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z7011 u104 104),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3642⟩,⟨⟨(R u84 Z969 84),Z5471,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1946 u34 34),Z6288,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2780,Z7245,Z2780,Z2780⟩,(R (R Z4038 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4146,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z988,(R (R Z5496 u60 60) u124 124),Z988,Z988⟩,⟨(R u98 Z1957 98),Z6360,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2785,Z7262,Z2785,Z2785⟩⟩,⟨⟨Z277,Z4761,Z277,Z277⟩,⟨(R u24 (R Z1226 u20 20) 24),Z5701,(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2220,(R Z6604 u104 104),Z2220,Z2220⟩,⟨Z2999,Z7517,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z441 65),Z5060,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5870 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2361 109),Z6775,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3299,Z7784,Z3299,Z3299⟩⟩,⟨⟨Z696,Z5247,Z696,Z696⟩,⟨Z1645,Z6114,Z1645,Z1645⟩,⟨(R u113 (R u98 Z2556 98) 113),Z7028,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4314,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1042,Z5536,Z1042,Z1042⟩,⟨(R (R u103 Z2028 103) u104 104),Z6396,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2830 103),Z7291,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z323 u39 39),Z4803,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1333,Z5737,Z1333,Z1333⟩,⟨Z2243,Z6644,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7553,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z5118,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨(R u93 Z1496 93),Z5994,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),Z6836,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3351,(R Z7810 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z773 u80 80),Z5271,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1765,Z6156,Z1765,Z1765⟩,⟨(R u113 Z2605 113),Z7091,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4406,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),(R (R Z5595 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2115 109),Z6442,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2867,(R Z7362 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u103 Z345 103),Z4840,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1370,(R (R Z5771 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u45 Z2306 45),Z6684,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3207,Z7625,Z3207,Z3207⟩⟩,⟨⟨(R Z561 u76 76),Z5158,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1530 93),Z6026,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6864,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3462,Z7846,Z3462,Z3462⟩⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(R (R Z5307 u60 60) u124 124),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,⟨Z1825,Z6208,Z1825,Z1825⟩,⟨(R u84 Z2667 84),Z7165,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4578 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1196 u88 88),(R (R Z5644 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u98 Z2176 98),(R Z6570 u104 104),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2953,Z7389,Z2953,Z2953⟩⟩,⟨⟨(R u24 Z369 24),Z4872,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1406,(R (R Z5811 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2326 109),Z6741,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,Z7721,Z3263,Z3263⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),Z5209,(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1580 93),(R Z6072 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2517 113),(R Z6951 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3566⟩,⟨⟨(R u84 Z924 84),Z5455,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u98 Z1860 98),(R Z6262 u104 104),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2754,Z7212,Z2754,Z2754⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4174,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1023 84),(R (R Z5503 u60 60) u124 124),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u98 Z1969 98),(R Z6372 u104 104),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2808 u39 39),(R Z7268 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z287,Z4766,Z287,Z287⟩,⟨(R u93 Z1286 93),(R (R Z5706 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2225,(R Z6612 u104 104),Z2225,Z2225⟩,⟨Z3037,Z7534,Z3037,Z3037⟩⟩,⟨⟨Z459,Z5067,Z459,Z459⟩,⟨(R u93 Z1484 93),Z5956,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),(R Z6798 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3306,Z7795,Z3306,Z3306⟩⟩,⟨⟨Z717,Z5253,Z717,Z717⟩,⟨(R (R Z1656 u80 80) u88 88),Z6128,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),Z7044,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4330,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),Z5547,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2044,Z6416,Z2044,Z2044⟩,⟨(R u24 Z2844 24),(R Z7312 u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4810 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1349,Z5742,Z1349,Z1349⟩,⟨(R u12 Z2255 12),Z6656,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3158,Z7585,Z3158,Z3158⟩⟩,⟨⟨(R u12 Z519 12),Z5131,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1501 29),Z6002,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z6850,Z2435,Z2435⟩,⟨Z3359,Z7818,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z779 16),Z5279,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1788 u39 39),Z6166,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),Z7139,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4442,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1146,Z5606,Z1146,Z1146⟩,⟨(R u109 Z2128 109),Z6498,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7371 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z354,Z4850,Z354,Z354⟩,⟨Z1384,Z5781,Z1384,Z1384⟩,⟨(R u109 Z2314 109),Z6700,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3216,Z7702,Z3216,Z3216⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),Z5173,(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u93 Z1534 93),Z6036,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2495 49),Z6872,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5424,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1835,Z6218,Z1835,Z1835⟩,⟨(R u113 Z2708 113),(R Z7180 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4702,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1203 24),(R (R Z5651 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u98 Z2180 98),Z6578,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z2978,Z7393,Z2978,Z2978⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z4885,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨Z1410,(R (R Z5840 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2332 45),Z6753,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3268,Z7726,Z3268,Z3268⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),Z5218,(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1590 93),Z6080,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6987,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3575⟩,⟨⟨Z953,(R (R Z5461 u60 60) u124 124),Z953,Z953⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6272,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2771,Z7221,Z2771,Z2771⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4194,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1030 84),Z5521,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 Z2019 103),Z6380,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2815,Z7275,Z2815,Z2815⟩⟩,⟨⟨(R Z294 u66 66),Z4771,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u93 Z1299 93),Z5720,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2235,(R Z6624 u104 104),Z2235,Z2235⟩,⟨(R Z3047 u124 124),(R Z7541 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z478,Z5071,Z478,Z478⟩,⟨(R u93 Z1488 93),Z5964,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),Z6805,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3313 u124 124),(R Z7801 u104 104),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R Z721 u80 80),Z5259,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u98 Z1749 98),(R Z6140 u104 104),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u49 Z2587 49),Z7054,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4350,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1107 24),(R (R Z5574 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2050,Z6424,Z2050,Z2050⟩,⟨(R u24 Z2850 24),Z7319,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z334,(R (R Z4823 u60 60) u124 124),Z334,Z334⟩,⟨Z1356,(R (R Z5747 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2270,Z6666,Z2270,Z2270⟩,⟨Z3182,(R Z7605 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z551,Z5138,Z551,Z551⟩,⟨(R u29 Z1506 29),Z6010,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u16 Z2455 16),(R Z6856 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3385,Z7832,Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),Z5294,(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨(R u103 Z1798 103),Z6178,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2628,(R Z7146 u104 104),Z2628,Z2628⟩,Z3818⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4462,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u24 Z1154 24),Z5616,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2158 u34 34),Z6512,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u113 Z2921 113),Z7378,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z360,(R (R Z4856 u60 60) u124 124),Z360,Z360⟩,⟨Z1389,(R (R Z5787 u60 60) u124 124),Z1389,Z1389⟩,⟨(R u109 Z2318 109),Z6713,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3237,(R Z7706 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),Z5183,(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1554 29),Z6048,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2506 113),Z6877,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3501⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5432,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u98 Z1846 98),Z6232,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u113 Z2720 113),Z7187,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3875⟩⟩,⟨⟨⟨Z261,(R (R Z4722 u60 60) u124 124),Z261,Z261⟩,⟨(R u24 Z1210 24),Z5667,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2197,Z6586,Z2197,Z2197⟩,⟨Z2990,Z7492,Z2990,Z2990⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4895 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1414,(R (R Z5857 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u45 Z2337 45),Z6758,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3278,(R Z7770 u104 104),Z3278,Z3278⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5226,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),Z6088,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z7007,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3596⟩,⟨⟨(R Z960 u20 20),Z5468,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6280,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2775,Z7241,Z2775,Z2775⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4234,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5528,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6388,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2821 103),Z7284,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R Z299 u66 66),Z4775,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1322,Z5724,Z1322,Z1322⟩,⟨Z2239,Z6634,Z2239,Z2239⟩,⟨Z3051,(R Z7545 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z504,Z5108,Z504,Z504⟩,⟨(R u93 Z1492 93),Z5976,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),(R Z6831 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3318,(R Z7806 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z750,Z5264,Z750,Z750⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z6148,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u49 Z2591 49),Z7086,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3756⟩⟩,⟨⟨⟨Z113,Z4366,Z113,Z113⟩,⟨Z1128,(R (R Z5585 u60 60) u124 124),Z1128,Z1128⟩,⟨(R Z2055 u39 39),Z6432,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u24 Z2856 24),Z7348,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u103 Z341 103),Z4833,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1360,(R (R Z5751 u60 60) u124 124),Z1360,Z1360⟩,⟨(R (R Z2292 u76 76) u124 124),Z6674,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3198,(R Z7610 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z557,Z5144,Z557,Z557⟩,⟨(R u29 Z1510 29),Z6018,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R Z2482 u104 104),(R Z6860 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3454,Z7836,Z3454,Z3454⟩⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R (R Z5300 u60 60) u124 124),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨(R Z1815 u97 97),Z6192,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z7151 u104 104),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3830⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4538,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1190,Z5623,Z1190,Z1190⟩,⟨(R u98 Z2170 98),Z6524,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u113 Z2934 113),Z7383,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u24 Z365 24),Z4864,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1395,(R (R Z5804 u60 60) u124 124),Z1395,Z1395⟩,⟨(R u109 Z2322 109),Z6731,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3255,Z7715,Z3255,Z3255⟩⟩,⟨⟨(R u12 Z574 12),Z5188,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1565 29),Z6060,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z6912,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3545⟩,⟨⟨(R Z906 u20 20),(R (R Z5440 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1853,Z6244,Z1853,Z1853⟩,⟨Z2742,(R Z7207 u104 104),Z2742,Z2742⟩,Z3879⟩⟩,⟨⟨⟨Z270,Z4753,Z270,Z270⟩,⟨(R u24 Z1217 24),Z5694,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2212,Z6596,Z2212,Z2212⟩,⟨(R Z2995 u124 124),Z7513,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z406,(R (R Z4901 u60 60) u124 124),Z406,Z406⟩,⟨Z1440,Z5864,Z1440,Z1440⟩,⟨(R u109 Z2357 109),Z6768,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3292,Z7776,Z3292,Z3292⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5236,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z6096,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u113 Z2552 113),(R Z7013 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3645⟩,⟨⟨(R u84 Z970 84),Z5472,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1947 u34 34),Z6292,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2781,Z7247,Z2781,Z2781⟩,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4150,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1017 84),Z5499,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1960,Z6366,Z1960,Z1960⟩,⟨Z2786,Z7263,Z2786,Z2786⟩⟩,⟨⟨Z281,Z4763,Z281,Z281⟩,⟨(R u24 (R Z1227 u20 20) 24),(R (R Z5702 u60 60) u124 124),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2222,(R Z6606 u104 104),Z2222,Z2222⟩,⟨Z3011,(R Z7531 u104 104),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z446 65),Z5062,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1471 29),(R (R Z5872 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2362 109),Z6776,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3300,Z7785,Z3300,Z3300⟩⟩,⟨⟨Z714,Z5248,Z714,Z714⟩,⟨(R (R Z1653 u80 80) u88 88),Z6116,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z7029,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3677⟩⟩,⟨⟨⟨Z88,Z4318,Z88,Z88⟩,⟨(R u29 Z1044 29),Z5537,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2041,Z6400,Z2041,Z2041⟩,⟨(R u103 Z2833 103),Z7307,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R Z325 u39 39),Z4804,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1343,Z5738,Z1343,Z1343⟩,⟨(R u12 Z2246 12),Z6648,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7555,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z512,Z5122,Z512,Z512⟩,⟨(R u93 Z1497 93),Z5996,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6838,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3352,(R Z7811 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z774 u80 80),Z5273,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1774,Z6158,Z1774,Z1774⟩,⟨(R u113 Z2612 113),Z7092,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4410 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),Z5599,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2116 109),Z6444,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2868,Z7368,Z2868,Z2868⟩⟩,⟨⟨(R u103 Z346 103),Z4844,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1380,Z5774,Z1380,Z1380⟩,⟨(R u45 Z2308 45),Z6692,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3208,Z7630,Z3208,Z3208⟩⟩,⟨⟨(R Z562 u76 76),Z5161,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1531 93),Z6028,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6866,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3488,Z7849,Z3488,Z3488⟩⟩,⟨⟨(R u16 (R u12 Z795 12) 16),Z5308,(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,⟨Z1826,Z6210,Z1826,Z1826⟩,⟨(R u84 Z2670 84),Z7174,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4662 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1197 u88 88),(R (R Z5647 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u98 Z2177 98),(R Z6572 u104 104),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z2965,Z7390,Z2965,Z2965⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (R Z4873 u60 60) u124 124),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨Z1407,Z5812,Z1407,Z1407⟩,⟨(R u109 Z2328 109),Z6743,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3264,Z7722,Z3264,Z3264⟩⟩,⟨⟨(R u12 Z579 12),Z5211,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1581 93),Z6074,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6954,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3569⟩,⟨⟨Z927,Z5458,Z927,Z927⟩,⟨Z1864,(R Z6264 u104 104),Z1864,Z1864⟩,⟨Z2757,Z7214,Z2757,Z2757⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4178 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1024 84),(R (R Z5506 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1974 u104 104),Z6374,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2810 u39 39),(R Z7269 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z288,Z4767,Z288,Z288⟩,⟨(R u93 Z1287 93),(R (R Z5714 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2229,(R Z6614 u104 104),Z2229,Z2229⟩,⟨Z3042,Z7537,Z3042,Z3042⟩⟩,⟨⟨(R u12 Z471 12),Z5068,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1485 93),Z5958,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),Z6800,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3310,(R Z7797 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R Z718 u80 80),Z5254,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6134,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R Z7045 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4331,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2045,(R Z6418 u104 104),Z2045,Z2045⟩,⟨Z2846,Z7313,Z2846,Z2846⟩⟩,⟨⟨Z331,Z4811,Z331,Z331⟩,⟨Z1353,Z5743,Z1353,Z1353⟩,⟨(R u12 Z2257 12),Z6658,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3169,Z7599,Z3169,Z3169⟩⟩,⟨⟨(R u12 Z522 12),Z5132,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1502 29),Z6004,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2452,Z6851,Z2452,Z2452⟩,⟨Z3373,Z7821,Z3373,Z3373⟩⟩,⟨⟨(R u16 Z780 16),Z5281,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1789,Z6168,Z1789,Z1789⟩,⟨(R u113 Z2616 113),Z7142,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4450,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1147 u88 88),Z5607,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2133 u97 97),Z6500,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7372 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u24 Z356 24),Z4852,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1385,Z5782,Z1385,Z1385⟩,⟨(R u109 Z2315 109),Z6704,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3232,Z7703,Z3232,Z3232⟩⟩,⟨⟨(R u12 Z567 12),Z5174,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1535 93),Z6038,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2496 49),Z6874,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5426,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1836,Z6220,Z1836,Z1836⟩,⟨(R u113 Z2713 113),Z7181,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3868⟩⟩,⟨⟨⟨Z244,Z4706,Z244,Z244⟩,⟨(R u24 Z1204 24),Z5654,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u98 Z2182 98),Z6580,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2979,Z7395,Z2979,Z2979⟩⟩,⟨⟨Z380,(R (R Z4886 u60 60) u124 124),Z380,Z380⟩,⟨Z1411,(R (R Z5844 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u45 Z2334 45),Z6755,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3272,Z7727,Z3272,Z3272⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R (R Z5219 u60 60) u124 124),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 Z1591 93),Z6082,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R Z7001 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩,⟨⟨(R Z957 u20 20),Z5463,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 Z1905 109),Z6274,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2772,Z7224,Z2772,Z2772⟩,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4198,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1031 84),Z5522,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 Z2021 103),Z6382,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2816 103),Z7278,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z295 u66 66),Z4772,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1304,Z5721,Z1304,Z1304⟩,⟨Z2236,(R Z6628 u104 104),Z2236,Z2236⟩,⟨(R Z3048 u124 124),(R Z7542 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z484,Z5093,Z484,Z484⟩,⟨(R u93 Z1489 93),Z5966,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2398 45),(R Z6810 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3315 u124 124),(R Z7803 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z722,Z5261,Z722,Z722⟩,⟨(R u98 Z1750 98),Z6142,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u49 Z2588 49),(R Z7060 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4354,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1108 24),(R (R Z5578 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2052 u39 39),Z6426,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2852,(R Z7324 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u103 Z335 103),Z4827,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1357,Z5748,Z1357,Z1357⟩,⟨Z2273,Z6668,Z2273,Z2273⟩,⟨Z3183,(R Z7606 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z554,Z5139,Z554,Z554⟩,⟨(R u29 Z1507 29),Z6012,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2456,(R Z6857 u104 104),Z2456,Z2456⟩,⟨Z3388,Z7833,Z3388,Z3388⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z5295 u60 60) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1799,Z6180,Z1799,Z1799⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z7147 u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3821⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4470,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u24 Z1155 24),Z5618,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2159,Z6514,Z2159,Z2159⟩,⟨(R u113 Z2927 113),Z7379,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),Z4857,(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨Z1391,Z5788,Z1391,Z1391⟩,⟨(R u109 Z2319 109),Z6722,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3242,(R Z7709 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z5184 u60 60) u124 124),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1555 29),Z6050,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2507 113),(R Z6893 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5433,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u98 Z1847 98),Z6238,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2726 113),Z7202,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3876⟩⟩,⟨⟨⟨Z262,(R (R Z4726 u60 60) u124 124),Z262,Z262⟩,⟨(R u24 Z1211 24),(R (R Z5669 u60 60) u124 124),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2198,Z6588,Z2198,Z2198⟩,⟨Z2991,(R Z7493 u104 104),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4896,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u12 Z1416 12),(R (R Z5860 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2338 45),Z6759,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3279,(R Z7771 u104 104),Z3279,Z3279⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5230,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1595 93),Z6090,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2549 113),(R Z7009 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩,⟨⟨(R u84 Z967 84),Z5469,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1924,Z6284,Z1924,Z1924⟩,⟨Z2776,Z7242,Z2776,Z2776⟩,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4242 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5529 u60 60) u124 124),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6390,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2822,Z7285,Z2822,Z2822⟩⟩,⟨⟨Z300,Z4780,Z300,Z300⟩,⟨Z1323,Z5733,Z1323,Z1323⟩,⟨Z2240,Z6636,Z2240,Z2240⟩,⟨Z3105,Z7546,Z3105,Z3105⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),Z5110,(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R u93 Z1493 93),Z5978,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),Z6832,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3333,(R Z7807 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z767,(R (R Z5265 u60 60) u124 124),Z767,Z767⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z6150,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,⟨(R u113 Z2602 113),(R Z7087 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4378,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,Z5588,Z1131,Z1131⟩,⟨Z2056,Z6434,Z2056,Z2056⟩,⟨(R u24 Z2858 24),Z7349,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨(R u103 Z342 103),Z4834,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1364,Z5752,Z1364,Z1364⟩,⟨(R (R Z2293 u76 76) u124 124),Z6676,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3199,Z7618,Z3199,Z3199⟩⟩,⟨⟨Z558,(R (R Z5145 u60 60) u124 124),Z558,Z558⟩,⟨(R u93 Z1527 93),Z6020,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6861 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3456,Z7840,Z3456,Z3456⟩⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z5303,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1818,Z6200,Z1818,Z1818⟩,⟨(R (R Z2654 u20 20) u60 60),Z7158,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3843⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4542 u60 60) u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1193,Z5633,Z1193,Z1193⟩,⟨(R u98 Z2171 98),Z6525,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u113 Z2939 113),Z7386,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z366,(R (R Z4865 u60 60) u124 124),Z366,Z366⟩,⟨Z1396,Z5807,Z1396,Z1396⟩,⟨(R u109 Z2323 109),Z6732,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,Z7716,Z3258,Z3258⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z5190 u60 60) u124 124),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1566 29),Z6066,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),Z6914,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3546⟩,⟨⟨(R Z907 u20 20),Z5441,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1854,Z6252,Z1854,Z1854⟩,⟨Z2748,Z7208,Z2748,Z2748⟩,Z3880⟩⟩,⟨⟨⟨Z273,Z4755,Z273,Z273⟩,⟨(R u24 Z1221 24),(R (R Z5695 u60 60) u124 124),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2217,Z6598,Z2217,Z2217⟩,⟨(R Z2996 u124 124),(R Z7514 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4902 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u84 Z1441 84),(R (R Z5866 u60 60) u124 124),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2358 109),(R Z6771 u104 104),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3293,Z7777,Z3293,Z3293⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5238,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u24 Z1624 24),Z6100,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2553 113),(R Z7014 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3649⟩,⟨⟨(R u84 Z971 84),Z5476,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1949 u34 34),Z6350,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2782,(R Z7257 u104 104),Z2782,Z2782⟩,Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4162,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1018 84),(R (R Z5500 u60 60) u124 124),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u98 Z1967 98),Z6368,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2787,(R Z7266 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z282,Z4764,Z282,Z282⟩,⟨(R u29 Z1255 29),Z5704,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2223,(R Z6608 u104 104),Z2223,Z2223⟩,⟨Z3018,Z7532,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z5063,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1473 29),Z5902,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),Z6777,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3304,Z7789,Z3304,Z3304⟩⟩,⟨⟨Z715,Z5249,Z715,Z715⟩,⟨(R Z1654 u88 88),Z6118,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z7035,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4326,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1070 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2042,Z6408,Z2042,Z2042⟩,⟨Z2835,Z7309,Z2835,Z2835⟩⟩,⟨⟨Z328,Z4808,Z328,Z328⟩,⟨Z1347,Z5739,Z1347,Z1347⟩,⟨(R u12 Z2249 12),Z6652,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7559,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5124 u60 60) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1498 93),(R Z5998 u104 104),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6848 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3353,(R Z7813 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z776,(R (R Z5274 u60 60) u124 124),Z776,Z776⟩,⟨(R Z1786 u39 39),Z6162,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2613 113),Z7093,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4430,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),Z5604,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2121 109),Z6446,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2871,Z7369,Z2871,Z2871⟩⟩,⟨⟨Z347,(R (R Z4846 u60 60) u124 124),Z347,Z347⟩,⟨Z1381,(R (R Z5776 u60 60) u124 124),Z1381,Z1381⟩,⟨(R u45 Z2312 45),Z6694,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,Z7631,Z3209,Z3209⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5162 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1532 93),Z6030,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6869,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3489⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z5310 u60 60) u124 124),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1827,Z6212,Z1827,Z1827⟩,⟨(R u84 Z2673 84),Z7177,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4694,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1198 u88 88),Z5648,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2178,Z6574,Z2178,Z2178⟩,⟨(R Z2967 u60 60),Z7391,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 Z371 16),Z4874,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1408,(R (R Z5814 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2329,Z6748,Z2329,Z2329⟩,⟨Z3266,Z7724,Z3266,Z3266⟩⟩,⟨⟨(R u12 Z580 12),Z5213,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1582 93),Z6076,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6956,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3572⟩,⟨⟨(R Z934 u66 66),Z5459,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1869 u104 104),Z6268,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2762,Z7218,Z2762,Z2762⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4182,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1025 84),Z5516,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u103 Z2015 103),Z6376,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2811 u39 39),(R Z7270 u104 104),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z289,Z4769,Z289,Z289⟩,⟨(R u93 Z1292 93),Z5718,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2230,(R Z6616 u104 104),Z2230,Z2230⟩,⟨Z3044,(R Z7539 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z472 12),Z5069,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1486 93),Z5960,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),Z6801,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3311 u124 124),(R Z7798 u104 104),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5255 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6136,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),Z7047,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4334,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1091,Z5567,Z1091,Z1091⟩,⟨Z2047,(R Z6420 u104 104),Z2047,Z2047⟩,⟨(R u24 Z2847 24),Z7314,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z332,Z4816,Z332,Z332⟩,⟨Z1354,(R (R Z5744 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u12 Z2260 12),Z6660,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3179,Z7602,Z3179,Z3179⟩⟩,⟨⟨Z524,(R (R Z5135 u60 60) u124 124),Z524,Z524⟩,⟨(R u29 Z1504 29),Z6006,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u16 Z2453 16),Z6853,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3375,Z7825,Z3375,Z3375⟩⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(R (R Z5282 u60 60) u124 124),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,⟨(R Z1791 u39 39),Z6170,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2617 113),Z7143,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4454,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,Z5611,Z1148,Z1148⟩,⟨Z2136,(R Z6504 u104 104),Z2136,Z2136⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7375 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z357,Z4854,Z357,Z357⟩,⟨Z1386,(R (R Z5783 u60 60) u124 124),Z1386,Z1386⟩,⟨(R u109 Z2316 109),Z6708,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3234,Z7704,Z3234,Z3234⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z5175 u60 60) u124 124),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1536 93),Z6040,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2497 49),Z6875,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3498⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5427,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z6224,Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z7182,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3873⟩⟩,⟨⟨⟨Z247,(R (R Z4710 u60 60) u124 124),Z247,Z247⟩,⟨(R u24 Z1205 24),(R (R Z5660 u60 60) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2185,Z6582,Z2185,Z2185⟩,⟨Z2982,Z7396,Z2982,Z2982⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4890,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1412,(R (R Z5847 u60 60) u124 124),Z1412,Z1412⟩,⟨(R u45 Z2335 45),(R Z6756 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3273,Z7731,Z3273,Z3273⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),Z5220,(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨(R u93 Z1592 93),Z6084,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),Z7003,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩,⟨⟨(R Z958 u20 20),Z5464,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u109 Z1906 109),Z6276,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2773,Z7239,Z2773,Z2773⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4202,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1035 84),Z5526,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u103 Z2022 103),Z6384,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2818,Z7280,Z2818,Z2818⟩⟩,⟨⟨(R Z296 u66 66),Z4773,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1307,(R (R Z5722 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2237,Z6630,Z2237,Z2237⟩,⟨(R Z3049 u124 124),(R Z7543 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z491,Z5098,Z491,Z491⟩,⟨(R u93 Z1490 93),Z5968,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6813,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3316 u124 124),(R Z7804 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z724,Z5262,Z724,Z724⟩,⟨(R u98 Z1755 98),Z6144,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u49 Z2589 49),Z7082,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4358 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1111 24),Z5579,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z2053 u39 39),Z6428,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u24 Z2853 24),(R Z7345 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u103 Z336 103),Z4829,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1358,Z5749,Z1358,Z1358⟩,⟨Z2279,Z6670,Z2279,Z2279⟩,⟨Z3195,(R Z7607 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z555,Z5142,Z555,Z555⟩,⟨(R u29 Z1508 29),Z6014,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2467,(R Z6858 u104 104),Z2467,Z2467⟩,⟨Z3417,Z7834,Z3417,Z3417⟩⟩,⟨⟨(R u16 Z786 16),Z5298,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u103 Z1808 103),Z6182,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2651 u20 20),(R Z7149 u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3823⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z4502 u60 60) u124 124),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u24 Z1158 24),Z5621,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u98 Z2164 98),Z6516,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u113 Z2928 113),Z7381,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z362 16),Z4862,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1392,Z5796,Z1392,Z1392⟩,⟨(R u109 Z2320 109),(R Z6723 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3245,(R Z7710 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),Z5185,(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1557 29),Z6052,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z6898,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3505⟩,⟨⟨Z883,Z5434,Z883,Z883⟩,⟨(R u98 Z1848 98),Z6240,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2731,Z7204,Z2731,Z2731⟩,Z3877⟩⟩,⟨⟨⟨Z263,Z4730,Z263,Z263⟩,⟨(R u24 Z1215 24),(R (R Z5677 u60 60) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2199,Z6592,Z2199,Z2199⟩,⟨(R Z2993 u124 124),Z7494,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4898 u60 60) u124 124),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u12 Z1419 12),(R (R Z5861 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2339 45),Z6761,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3280,(R Z7773 u104 104),Z3280,Z3280⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5231,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1606,Z6092,Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R Z7010 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩,⟨⟨(R u84 Z968 84),(R (R Z5470 u60 60) u124 124),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1940,Z6286,Z1940,Z1940⟩,⟨Z2778,Z7243,Z2778,Z2778⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4246,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5532,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6392,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2823 103),Z7286,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z321,(R (R Z4781 u60 60) u124 124),Z321,Z321⟩,⟨Z1327,Z5734,Z1327,Z1327⟩,⟨Z2241,Z6638,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7547,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R (R Z5112 u60 60) u124 124),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R u93 Z1494 93),Z5980,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6834,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3337,(R Z7808 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R Z771 u80 80),Z5266,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6152,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u113 Z2603 113),Z7088,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4382,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z5592,Z1140,Z1140⟩,⟨(R u45 Z2084 45),Z6436,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u24 Z2859 24),Z7351,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z343,(R (R Z4835 u60 60) u124 124),Z343,Z343⟩,⟨Z1368,(R (R Z5758 u60 60) u124 124),Z1368,Z1368⟩,⟨(R (R Z2294 u76 76) u124 124),Z6680,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3205,Z7620,Z3205,Z3205⟩⟩,⟨⟨(R Z559 u76 76),Z5147,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1528 93),Z6022,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2484 u80 80),(R Z6862 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3458,Z7841,Z3458,Z3458⟩⟩,⟨⟨(R u16 Z791 16),(R (R Z5304 u60 60) u124 124),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1823,(R Z6202 u104 104),Z1823,Z1823⟩,⟨(R u84 Z2661 84),Z7160,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4546,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨Z1194,(R (R Z5635 u60 60) u124 124),Z1194,Z1194⟩,⟨(R u98 Z2173 98),Z6528,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z2942,Z7387,Z2942,Z2942⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),Z4866,(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1400,(R (R Z5808 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2324 109),Z6737,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3260,Z7718,Z3260,Z3260⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (R Z5191 u60 60) u124 124),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u29 Z1568 29),Z6068,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),(R Z6924 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3547⟩,⟨⟨(R u84 Z920 84),(R (R Z5451 u60 60) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u98 Z1858 98),Z6258,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2749,Z7209,Z2749,Z2749⟩,Z3881⟩⟩,⟨⟨⟨Z275,Z4758,Z275,Z275⟩,⟨(R u24 (R Z1223 u20 20) 24),Z5696,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2218,Z6600,Z2218,Z2218⟩,⟨Z2997,Z7515,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z434 65),Z5058,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1444 84),(R (R Z5867 u60 60) u124 124),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2359 109),Z6772,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3294,Z7780,Z3294,Z3294⟩⟩,⟨⟨Z671,Z5243,Z671,Z671⟩,⟨(R u24 (R u16 Z1626 16) 24),Z6106,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7017,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3651⟩,⟨⟨(R u84 Z972 84),Z5477,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1950 u34 34),Z6352,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2783,Z7259,Z2783,Z2783⟩,Z4134⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29561 ok29561)
